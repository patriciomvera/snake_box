import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2756146 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 52228882915351) (lf 13087719478) (lf 52228882915351) (lf 52228882915351)) (lf 139101174472861) (lf 9150593986187843141784)) (node (node (lf 110511187435657) (lf 3440961) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140078370853) (lf 138552827412566) (lf 29140078370853) (lf 29140078370853)) (lf 97926090784102505085681668) (lf 15101321375)) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (lf 1433773) (lf 1794253) (lf 16712016103)) (node (node (lf 118208171532423) (lf 136349911810076) (lf 118208171532423) (lf 118208171532423)) (lf 12282405043) (lf 14027399313) (lf 2056371))) (node (node (node (lf 13221568645) (lf 3440925) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140627843072142) (lf 123158187999296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356146207) (lf 53332555817045)) (node (node (lf 112709673787525) (lf 3457353) (lf 112709673787525) (lf 112709673787525)) (node (lf 810742502202318980) (lf 16643981419) (lf 810742502202318980) (lf 810742502202318980)) (lf 1630279) (lf 123710025212113)) (node (node (lf 46730922074117) (lf 86871082516496) (lf 46730922074117) (lf 46730922074117)) (lf 12685025453) (lf 7315628109) (lf 9150634525732254580904)) (node (node (lf 119307817394327) (lf 15771877406) (lf 119307817394327) (lf 119307817394327)) (lf 103366241173652) (lf 1531274456545656852) (lf 16712007896))) (node (node (node (lf 11208302727) (lf 3506473) (lf 11208302727) (lf 11208302727)) (node (lf 35736342732817) (lf 15302418532) (lf 35736342732817) (lf 35736342732817)) (lf 12819325087) (lf 139103053766869)) (node (node (lf 9961593105863934074886) (lf 3391829) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 127004935774343) (lf 127007486173319) (lf 1603340847951945764)) (node (node (lf 117110136316053) (lf 86871619387416) (lf 117110136316053) (lf 117110136316053)) (lf 11879702671) (lf 7449747535) (lf 139104127590605)) (node (node (lf 50031738740763) (lf 16912449571) (lf 50031738740763) (lf 50031738740763)) (lf 12819341499) (lf 119311441649815) (lf 139104999932092))) (node (node (node (lf 40133852274697) (lf 3522869) (lf 40133852274697) (lf 40133852274697)) (node (lf 106113677893785) (lf 136352864600136) (lf 106113677893785) (lf 106113677893785)) (lf 106115624206496) (lf 9298167940976811278492)) (node (node (lf 44533509398541) (lf 3408225) (lf 44533509398541) (lf 44533509398541)) (lf 10920940892388331913224) (lf 119311039013063) (lf 1071984270166999206)) (node (node (lf 47830433718279) (lf 136349643374616) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783081) (lf 53331750395977) (lf 16040960209)) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311901) (lf 119311441666201) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 86441664369572614550798358) (lf 123157516910646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905906333) (lf 6376087579)) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528894341157) (lf 15772418144) (lf 55528894341157) (lf 55528894341157)) (lf 112713432342661) (lf 14967038159)) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (lf 1925295) (lf 1925327) (lf 136904835915945)) (node (node (lf 7895918115861830975622) (lf 98966650126366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 14698586323) (lf 137454121795762))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 18144022470673) (lf 15772155968) (lf 18144022470673) (lf 18144022470673)) (lf 11732417495893667069982) (lf 53332555767885)) (node (node (lf 95118293049477) (lf 3195211) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368103) (lf 138555109113976) (lf 1368103) (lf 1368103)) (lf 47833655336967) (lf 123710025113761)) (node (node (lf 46732801122309) (lf 105562780467216) (lf 46732801122309) (lf 46732801122309)) (lf 11611185293) (lf 14832771277) (lf 1925347)) (node (node (lf 720660063086346376) (lf 12080021539) (lf 720660063086346376) (lf 720660063086346376)) (lf 1499191) (lf 121510599237781) (lf 2056411))) (node (node (node (lf 13355835527) (lf 3244331) (lf 13355835527) (lf 13355835527)) (node (lf 53328528744465) (lf 1597547) (lf 53328528744465) (lf 53328528744465)) (lf 12819226783) (lf 139103322218709)) (node (node (lf 113810124972175) (lf 3539285) (lf 113810124972175) (lf 113810124972175)) (lf 819750800968704134) (lf 8486466154191170060422) (lf 1062977070778040516)) (node (node (lf 117110136283269) (lf 100065759117336) (lf 117110136283269) (lf 117110136283269)) (lf 16040452263) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 102815008792731) (lf 11274838056) (lf 102815008792731) (lf 102815008792731)) (lf 12819325107) (lf 999917878962176150) (lf 16040845503))) (node (node (node (lf 92918464454791) (lf 3506487) (lf 92918464454791) (lf 92918464454791)) (node (lf 123708011454621) (lf 125358553464916) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 53332690034719)) (node (node (lf 6493974569610265067656) (lf 3514795) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318121808009) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 100615582834835) (lf 92369446043676) (lf 100615582834835) (lf 100615582834835)) (lf 11879702673) (lf 123709085573321) (lf 16040730801)) (node (node (lf 103914654638229) (lf 109963242962996) (lf 103914654638229) (lf 103914654638229)) (lf 95509714830349899516968988) (lf 123709622493337) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 105014166282391) (lf 15772074038) (lf 105014166282391) (lf 105014166282391)) (lf 9298023808194401632412) (lf 16846135515)) (node (node (lf 15944059559941) (lf 3342661) (lf 15944059559941) (lf 15944059559941)) (node (lf 125905692598437) (lf 15301697636) (lf 125905692598437) (lf 125905692598437)) (lf 125908377247941) (lf 8265145767599913156766)) (node (node (lf 15944596496403) (lf 3391869) (lf 15944596496403) (lf 15944596496403)) (lf 3288703013) (lf 1679437) (lf 15638241449)) (node (node (lf 10330320810210796666888) (lf 13087522846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328817643556) (lf 14698569875) (lf 843863))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 35736342749209) (lf 13423370312) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372719) (lf 53332555702301)) (node (node (lf 918820095555379332) (lf 3342667) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540153895) (lf 118211393167559) (lf 1013431976714698912)) (node (node (lf 99516339626131) (lf 117657408552976) (lf 99516339626131) (lf 99516339626131)) (lf 15906218125) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 972865490711134344) (lf 13422362659) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015642742935) (lf 972894631594852500) (lf 8389501021))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (node (lf 106113677910173) (lf 16913031292) (lf 106113677910173) (lf 106113677910173)) (lf 4362592305) (lf 139103322218653)) (node (node (lf 783713206245908614) (lf 3539287) (lf 783713206245908614) (lf 783713206245908614)) (lf 1384489) (lf 12101532530700077023300) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (lf 8781505959783715618958) (lf 13893165199) (lf 16040911023)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 9224227824150620029082) (lf 123709622509781) (lf 15973728446))) (node (node (node (lf 110512261111943) (lf 3244349) (lf 110512261111943) (lf 110512261111943)) (node (lf 123708011454609) (lf 136353669906516) (lf 123708011454609) (lf 123708011454609)) (lf 1859779) (lf 123710025195735)) (node (node (lf 7674638256168252850312) (lf 3457381) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 66527500738633)) (node (node (lf 118208171548823) (lf 13087506460) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 123709085556937) (lf 130857723298000)) (node (node (lf 8117288054694580748428) (lf 125356405981236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399665309) (lf 136904298930377) (lf 3350935)))) (node (node (node (node (lf 4630683653) (lf 3490073) (lf 4630683653) (lf 4630683653)) (node (lf 122606218043535) (lf 13087801408) (lf 122606218043535) (lf 122606218043535)) (lf 35738356244535) (lf 14698569883)) (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 99517413499013) (lf 15435915366) (lf 99517413499013) (lf 99517413499013)) (lf 7822338331541218279556) (lf 6510338081)) (node (node (lf 15944596496389) (lf 3383707) (lf 15944596496389) (lf 15944596496389)) (lf 3020201997) (lf 5436448781) (lf 16712016073)) (node (node (lf 1261025489527685128) (lf 123155906297886) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136010772) (lf 186923151433796) (lf 16712007896))) (node (node (node (lf 4765048839) (lf 3309863) (lf 4765048839) (lf 4765048839)) (node (lf 53330676293663) (lf 14362894422) (lf 53330676293663) (lf 53330676293663)) (lf 12953575599) (lf 105181121517887267174711324)) (node (node (lf 43432789811215) (lf 3244369) (lf 43432789811215) (lf 43432789811215)) (lf 96218610196615) (lf 118210990497927) (lf 1053968771944571074)) (node (node (lf 99516339658901) (lf 15771762704) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 15906480269) (lf 15906676909)) (node (node (lf 32437673631771) (lf 15301640227) (lf 32437673631771) (lf 32437673631771)) (lf 104465886920854) (lf 1540282755446259734) (lf 1711436585126035516))) (node (node (node (lf 40134925950983) (lf 3391797) (lf 40134925950983) (lf 40134925950983)) (node (lf 106113677910161) (lf 125357748158536) (lf 106113677910161) (lf 106113677910161)) (lf 869299194305052832) (lf 139103053652125)) (node (node (lf 1187857) (lf 3277149) (lf 1187857) (lf 1187857)) (lf 10920940892388331929636) (lf 12101532530700077006856) (lf 131407277777063)) (node (node (lf 17044108140551) (lf 125354526933016) (lf 17044108140551) (lf 17044108140551)) (lf 35737416605737) (lf 8781650092566125265038) (lf 16040911055)) (node (node (lf 981886983818403986) (lf 11275165736) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 123709622509769) (lf 8389402689))) (node (node (node (lf 92919001325701) (lf 3277119) (lf 92919001325701) (lf 92919001325701)) (node (lf 8265006124671624773776) (lf 126458199326806) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 46734143692805) (lf 15101321431)) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (lf 385069) (lf 745551) (lf 15638257893)) (node (node (lf 100615985488019) (lf 123155772080156) (lf 100615985488019) (lf 100615985488019)) (lf 12953460905) (lf 123709085556881) (lf 130857454665904)) (node (node (lf 8117414157133615890572) (lf 136351522422836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 9150593986187843240136) (lf 3358983))))) (node (node (node (node (node (lf 1106053) (lf 3326221) (lf 1106053) (lf 1106053)) (node (lf 52228882882575) (lf 109963377180726) (lf 52228882882575) (lf 52228882882575)) (lf 103915996946589) (lf 9150593986187708924056)) (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (lf 97926681079912863791333380) (lf 14967070935)) (node (node (lf 14161191059) (lf 3342701) (lf 14161191059) (lf 14161191059)) (lf 1532077) (lf 1925325) (lf 15638257865)) (node (node (lf 118209782210711) (lf 138548935098396) (lf 118209782210711) (lf 118209782210711)) (lf 12550840499) (lf 15101206673) (lf 1859795))) (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 125357211287616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 34638576148511) (lf 68725987057755)) (node (node (lf 95118293082253) (lf 3490121) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026915284316102788) (lf 16644923512) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 47834058006599) (lf 123710025212065)) (node (node (lf 46732801155093) (lf 9663963152) (lf 46732801155093) (lf 46732801155093)) (lf 11879686285) (lf 7315496973) (lf 893035)) (node (node (lf 88520954912905) (lf 136350046027806) (lf 88520954912905) (lf 88520954912905)) (lf 99517749035156) (lf 1531274456545656852) (lf 2072827))) (node (node (node (lf 13355786375) (lf 3522857) (lf 13355786375) (lf 13355786375)) (node (lf 53328528777233) (lf 15435874371) (lf 53328528777233) (lf 53328528777233)) (lf 105015642808479) (lf 121510733455517)) (node (node (lf 87420906365063) (lf 3424597) (lf 87420906365063) (lf 87420906365063)) (lf 100617059360903) (lf 127008023044231) (lf 1603338648727093284)) (node (node (lf 99516339626117) (lf 10200834072) (lf 99516339626117) (lf 99516339626117)) (lf 16040468655) (lf 5436465167) (lf 139104127590573)) (node (node (lf 10404368998033204142098) (lf 98967321215016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107379) (lf 122609976631447) (lf 139104060407996))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 40134926016521) (lf 40134926016521)) (node (lf 123705863938201) (lf 138551887888456) (lf 123705863938201) (lf 123705863938201)) (lf 106115489988768) (lf 9298154428528259072156)) (node (node (lf 82209907356971112272592904) (lf 3440993) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 92919941079177) (lf 114912455614601) (lf 1044962122311188646)) (node (node (lf 47832447000599) (lf 138548666662936) (lf 47832447000599) (lf 47832447000599)) (lf 11879702697) (lf 53331750363153) (lf 16040960177)) (node (node (lf 85837127663781805736230924) (lf 105565196386356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810925) (lf 136903762043033) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 1597575) (lf 1597575)) (node (lf 86441664369572614550798350) (lf 125356540198966) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7084401006900703232156) (lf 1558297154291458074)) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88253503491431971867082756) (lf 136354475212896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377215173) (lf 122609976598687)) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (lf 1925307) (lf 1794243) (lf 128108608430249)) (node (node (lf 7896026205551489900690) (lf 100066161770526) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 837769598330101906) (lf 14295916691) (lf 991335))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 35736342749213) (lf 136352327729216) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405495) (lf 68725987057749)) (node (node (lf 112710479093893) (lf 3244363) (lf 112710479093893) (lf 112710479093893)) (lf 30239724216359) (lf 56629748359175) (lf 123709890961569)) (node (node (lf 86321931657363) (lf 13087408144) (lf 86321931657363) (lf 86321931657363)) (lf 15906218149) (lf 15906513101) (lf 2056427)) (node (node (lf 7969714099905612644488) (lf 12214255651) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 121510330671253) (lf 2056379))) (node (node (node (lf 11208417415) (lf 3260715) (lf 11208417415) (lf 11208417415)) (node (lf 53330676293657) (lf 16643981379) (lf 53330676293657) (lf 53330676293657)) (lf 7084410014100092207262) (lf 123709890928797)) (node (node (lf 113811198713999) (lf 3359063) (lf 113811198713999) (lf 113811198713999)) (lf 1035923583082487942) (lf 8486466157489704943750) (lf 1062977070778040484)) (node (node (lf 6641530511650192507012) (lf 105563317338136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226767) (lf 16040730831) (lf 1957999)) (node (node (lf 120407194837147) (lf 13087604776) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 972895731106496662) (lf 16779165918))) (node (node (node (lf 110510650499207) (lf 3522871) (lf 110510650499207) (lf 110510650499207)) (node (lf 106113677861009) (lf 126458065109076) (lf 106113677861009) (lf 106113677861009)) (lf 1614019) (lf 53332690001951)) (node (node (lf 7674566190327676371080) (lf 3539297) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 128104984289445) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 14027448521) (lf 15906709713)) (node (node (lf 121506840682645) (lf 116560312827956) (lf 121506840682645) (lf 121506840682645)) (lf 106115557187765) (lf 136903762026697) (lf 3285391)))) (node (node (node (node (lf 872488965) (lf 3408153) (lf 872488965) (lf 872488965)) (node (lf 122606352326807) (lf 136351656640566) (lf 122606352326807) (lf 122606352326807)) (lf 9298010295745849426076) (lf 14832853147)) (node (node (lf 24740957921293) (lf 3211591) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517145063557) (lf 15772450916) (lf 99517145063557) (lf 99517145063557)) (lf 117111747289221) (lf 1843297)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (lf 4094042157) (lf 5436448837) (lf 136904835899593)) (node (node (lf 10330320810210796666888) (lf 109961766567966) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328817643540) (lf 8043744303020015894674) (lf 843831))) (node (node (node (lf 4764852231) (lf 3162407) (lf 4764852231) (lf 4764852231)) (node (lf 53328528793625) (lf 14227767363) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372703) (lf 68725987057693)) (node (node (lf 918828892453707908) (lf 3457357) (lf 918828892453707908) (lf 918828892453707908)) (lf 56627600613383) (lf 127007486189767) (lf 1013431976446263456)) (node (node (lf 117108525670547) (lf 123154966773776) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488437388) (lf 13758931085) (lf 13429788191944845393964)) (node (node (lf 972865490711117960) (lf 14227767331) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465887019174) (lf 990909030104334484) (lf 8389500989))) (node (node (node (lf 22541129293831) (lf 3211569) (lf 22541129293831) (lf 22541129293831)) (node (lf 123705863954589) (lf 116561655005256) (lf 123705863954589) (lf 123705863954589)) (lf 11806208975238779502624) (lf 139103053717709)) (node (node (lf 927828394321764486) (lf 3359067) (lf 927828394321764486) (lf 927828394321764486)) (lf 26940786663461) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 17044108140563) (lf 116558433779736) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 16040845519) (lf 1958095)) (node (node (lf 837756402579759250) (lf 123156577386536) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 119311441764553) (lf 137454927200446))) (node (node (node (lf 84122371432581) (lf 3326269) (lf 84122371432581) (lf 84122371432581)) (node (lf 7084274890716363292816) (lf 138552693194836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1613893) (lf 15101321435)) (node (node (lf 7674638256168252833928) (lf 3506533) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044928033423917192) (lf 8560262142083443753096) (lf 66527500738601)) (node (node (lf 100615582834823) (lf 109961632350236) (lf 100615582834823) (lf 100615582834823)) (lf 12953460909) (lf 14027432137) (lf 130857723297968)) (node (node (lf 8117414157133615939732) (lf 126455917625396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 123709622395033) (lf 3416479)))) (node (node (node (node (lf 9463472261) (lf 3522841) (lf 9463472261) (lf 9463472261)) (node (lf 7010483411371519295630) (lf 109964048269376) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356244511) (lf 16846119067)) (node (node (lf 9887797121271134789636) (lf 3375433) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 125906229502117) (lf 15772467302) (lf 125906229502117) (lf 125906229502117)) (lf 8412634141899923931268) (lf 6510321745)) (node (node (lf 29139004497941) (lf 3244417) (lf 29139004497941) (lf 29139004497941)) (lf 7315234853) (lf 6241755205) (lf 16712016041)) (node (node (lf 1261025489527668744) (lf 125354929586206) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103915996995749) (lf 1531274456545656852) (lf 2040040))) (node (node (node (lf 79187223900077411688054791) (lf 3408169) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 18143888220177) (lf 15033172035) (lf 18143888220177) (lf 18143888220177)) (lf 12953575583) (lf 123709890978005)) (node (node (lf 25840603750407) (lf 3293521) (lf 25840603750407) (lf 25840603750407)) (lf 127005338443943) (lf 127007083520135) (lf 1876069)) (node (node (lf 117108525703317) (lf 136349106503696) (lf 117108525703317) (lf 117108525703317)) (lf 3288719375) (lf 8707854109071898083468) (lf 16980484301)) (node (node (lf 50029859676187) (lf 15435874339) (lf 50029859676187) (lf 50029859676187)) (lf 855784546461073558) (lf 122610110882003) (lf 139104127525053))) (node (node (node (lf 22541666164741) (lf 3424565) (lf 22541666164741) (lf 22541666164741)) (node (lf 123705863954577) (lf 126457259802696) (lf 123705863954577) (lf 123705863954577)) (lf 106115624304816) (lf 9298167940976811344076)) (node (node (lf 44533509398543) (lf 3211615) (lf 44533509398543) (lf 44533509398543)) (lf 89464347790445215167578120) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 30238650343447) (lf 126454038577176) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 1712209) (lf 16040911023)) (node (node (lf 981886983952621714) (lf 15771959336) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977645) (lf 136904298930391) (lf 8120967233))) (node (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (node (lf 303139) (lf 14362173526) (lf 303139) (lf 303139)) (lf 55530236715013) (lf 123710025162911)) (node (node (lf 1234000593027235859) (lf 3178861) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 483373) (lf 12175328519692063703106) (lf 136904835916005)) (node (node (lf 118208171532435) (lf 125354795368476) (lf 118208171532435) (lf 118208171532435)) (lf 11879653521) (lf 14027432081) (lf 129757943038128)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 8265118743802991411352) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 52231030431767) (lf 116560447045686) (lf 52231030431767) (lf 52231030431767)) (lf 139100905971885) (lf 1794139)) (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 55528894308389) (lf 126458870415456) (lf 55528894308389) (lf 55528894308389)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 1925293) (lf 1695939) (lf 15638257833)) (node (node (lf 118209782145159) (lf 10603487262) (lf 118209782145159) (lf 118209782145159)) (lf 12148170899) (lf 8265082710607389065360) (lf 1859763))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (lf 11732417495893935570990) (lf 53332555816989)) (node (node (lf 112710479126669) (lf 3539273) (lf 112710479126669) (lf 112710479126669)) (node (lf 1026919682362613892) (lf 16912449643) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 56630151028807) (lf 123710025179345)) (node (node (lf 46731190509573) (lf 92368640737296) (lf 46731190509573) (lf 46731190509573)) (lf 15906250925) (lf 100344827939109294114897932) (lf 1941739)) (node (node (lf 119307817394325) (lf 138549069316126) (lf 119307817394325) (lf 119307817394325)) (lf 846776247694688404) (lf 121510599237843) (lf 16980599003))) (node (node (node (lf 10134610055) (lf 3162411) (lf 10134610055) (lf 10134610055)) (node (lf 53330676293661) (lf 15436636262) (lf 53330676293661) (lf 53330676293661)) (lf 12819292335) (lf 139103053766813)) (node (node (lf 113809185431687) (lf 3473749) (lf 113809185431687) (lf 113809185431687)) (lf 127005875364007) (lf 7896134315035445444742) (lf 13134568226422339960868)) (node (node (lf 117108525670533) (lf 92369177608216) (lf 117108525670533) (lf 117108525670533)) (lf 12819226791) (lf 5302181903) (lf 130307497500845)) (node (node (lf 10404369013426366930962) (lf 100066832859176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685107355) (lf 122609976533143) (lf 16846282975))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 106113677893777) (lf 117661971955796) (lf 106113677893777) (lf 106113677893777)) (lf 1597507) (lf 9298167940976408625308)) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 128104447402149) (lf 119311039013061) (lf 1071984270166769830)) (node (node (lf 47832447049751) (lf 86871887822876) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783057) (lf 12396576851988690042896) (lf 16040927441)) (node (node (lf 88521223397525) (lf 12080144436) (lf 88521223397525) (lf 88521223397525)) (lf 68723570810909) (lf 123709622493385) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3490065) (lf 1597587) (lf 1597587)) (node (lf 86441664369572614550765582) (lf 126456051843126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9298023808194401697964) (lf 14967087323)) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (lf 117111478853765) (lf 14967038111)) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128655344124076) (lf 1925339) (lf 16712016101)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 14698602707) (lf 991319))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528793629) (lf 138551351017536) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405471) (lf 53332555767837)) (node (node (lf 112711552966797) (lf 3260747) (lf 112711552966797) (lf 112711552966797)) (lf 56628003282983) (lf 98531217821735768226848834) (lf 1013431976714764496)) (node (node (lf 99516071190675) (lf 109960827043856) (lf 99516071190675) (lf 99516071190675)) (lf 12684992653) (lf 14027432077) (lf 1941613)) (node (node (lf 972865490711134356) (lf 12885426211) (lf 972865490711134356) (lf 972865490711134356)) (lf 1396149973036613654) (lf 990910679573217476) (lf 16846119099))) (node (node (node (lf 13355901063) (lf 3309867) (lf 13355901063) (lf 13355901063)) (node (lf 53330676293649) (lf 16644595832) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 139103322218701)) (node (node (lf 96217938911367) (lf 3408215) (lf 96217938911367) (lf 96217938911367)) (lf 1035927981128999046) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 7822122132367603810436) (lf 10201096216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 14966972615) (lf 1958119)) (node (node (lf 120407060603027) (lf 109962437656616) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 999917878962077846) (lf 16779165886))) (node (node (node (lf 92919001325703) (lf 3506491) (lf 92919001325703) (lf 92919001325703)) (node (lf 123705863905425) (lf 14227955796) (lf 123705863905425) (lf 123705863905425)) (lf 1630403) (lf 53332689936415)) (node (node (lf 7674638247921714299016) (lf 3391845) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 792726454291169416) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 87421443301511) (lf 100066027552796) (lf 87421443301511) (lf 87421443301511)) (lf 97318390276241) (lf 15101206735) (lf 15906709681)) (node (node (lf 121508719730837) (lf 117659824472116) (lf 121508719730837) (lf 121508719730837)) (lf 106115557187741) (lf 119311307448473) (lf 3293443)))) (node (node (node (node (lf 2483101701) (lf 3424537) (lf 2483101701) (lf 2483101701)) (node (lf 122606218076311) (lf 138550679928886) (lf 122606218076311) (lf 122606218076311)) (lf 9298023808193998979228) (lf 16846151899)) (node (node (lf 42333143965709) (lf 3227975) (lf 42333143965709) (lf 42333143965709)) (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 125907840311429) (lf 6510338141)) (node (node (lf 46730922074131) (lf 3441021) (lf 46730922074131) (lf 46730922074131)) (lf 3288702989) (lf 6241787981) (lf 136904835899561)) (node (node (lf 1261025489527685140) (lf 116558836432926) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328347742228) (lf 1744981) (lf 712759))) (node (node (node (lf 2617434119) (lf 3211559) (lf 2617434119) (lf 2617434119)) (node (lf 35736342749201) (lf 14228676692) (lf 35736342749201) (lf 35736342749201)) (lf 12953575607) (lf 68725718556749)) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (lf 88859811120685952352403462) (lf 113812943986823) (lf 1013430876934635680)) (node (node (lf 117110136283283) (lf 125353990062096) (lf 117110136283283) (lf 117110136283283)) (lf 1433647) (lf 15906611405) (lf 16980484325)) (node (node (lf 1269787) (lf 14362001443) (lf 1269787) (lf 1269787)) (lf 104465887019158) (lf 990910679573102740) (lf 8389369917))) (node (node (node (lf 22541666164743) (lf 3244337) (lf 22541666164743) (lf 22541666164743)) (node (lf 106113677910169) (lf 117661166649416) (lf 106113677910169) (lf 106113677910169)) (lf 106115691421857) (lf 121510330736797)) (node (node (lf 927837190414786694) (lf 3539291) (lf 927837190414786694) (lf 927837190414786694)) (lf 26940786647049) (lf 12101532526851584983048) (lf 13208364209916567142438)) (node (node (lf 30238247673875) (lf 117657945423896) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 14966972559) (lf 1958063)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 136903762043093) (lf 8389599329))) (node (node (node (lf 92918464454789) (lf 3162431) (lf 92918464454789) (lf 92918464454789)) (node (lf 8264866511433774596240) (lf 123159664394326) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (lf 1044931881915957384) (lf 647245) (lf 57731139051561)) (node (node (lf 118207768879239) (lf 116558702215196) (lf 118207768879239) (lf 118207768879239)) (lf 11879686289) (lf 114912724066449) (lf 1071986469257216176)) (node (node (lf 8117414157133615939724) (lf 12080472116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 136904298930329) (lf 3514795)))) (node (node (node (node (lf 10000343173) (lf 3244315) (lf 10000343173) (lf 10000343173)) (node (lf 8191075032088930599054) (lf 116561118134336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356211759) (lf 9224371956933029675162)) (node (node (lf 86321394720901) (lf 3408201) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905692565637) (lf 136354877866086) (lf 125905692565637) (lf 125905692565637)) (lf 8412670170696942895236) (lf 6510321697)) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (lf 7315234829) (lf 7315497029) (lf 15638012073)) (node (node (lf 88520954929301) (lf 126454441230366) (lf 88520954929301) (lf 88520954929301)) (lf 99517816152213) (lf 186923151433748) (lf 2040024))) (node (node (node (lf 9597689991) (lf 3424553) (lf 9597689991) (lf 9597689991)) (node (lf 35736342732825) (lf 15033983072) (lf 35736342732825) (lf 35736342732825)) (lf 105015911309471) (lf 139103322218715)) (node (node (lf 43432789794823) (lf 3342673) (lf 43432789794823) (lf 43432789794823)) (lf 100616656707719) (lf 127008023109831) (lf 59930162274341)) (node (node (lf 99516071190661) (lf 138548129792016) (lf 99516071190661) (lf 99516071190661)) (lf 11879702695) (lf 1695823) (lf 16980484269)) (node (node (lf 50029725442067) (lf 1925155) (lf 50029725442067) (lf 50029725442067)) (lf 4228341787) (lf 122610110881991) (lf 139105000063196))) (node (node (node (lf 40133852209157) (lf 3473717) (lf 40133852209157) (lf 40133852209157)) (node (lf 123708011454623) (lf 13422649416) (lf 123708011454623) (lf 123708011454623)) (lf 106115624304800) (lf 8265136760400524181660)) (node (node (lf 26939175837705) (lf 3318163) (lf 26939175837705) (lf 26939175837705)) (lf 10920940888539839889416) (lf 119310502125765) (lf 131407143297191)) (node (node (lf 47830836387863) (lf 10201423896) (lf 47830836387863) (lf 47830836387863)) (lf 35737416572945) (lf 53331750412361) (lf 16040714415)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 123709622509721) (lf 211114555015264))) (node (node (node (lf 110512261111941) (lf 3375425) (lf 110512261111941) (lf 110512261111941)) (node (lf 319523) (lf 15772336214) (lf 319523) (lf 319523)) (lf 55531042086981) (lf 15101321423)) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (lf 483375) (lf 1695949) (lf 128108608659657)) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (lf 12953460881) (lf 15101206729) (lf 2056419)) (node (node (lf 17044242358287) (lf 105565330604086) (lf 17044242358287) (lf 17044242358287)) (lf 106115557073053) (lf 9150593986187843240088) (lf 3178761))))) (node (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 86441664234464075638292494) (lf 117659958689846) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139100905971869) (lf 6241869851)) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528088969221) (lf 15033262176) (lf 55528088969221) (lf 55528088969221)) (lf 125907840344261) (lf 14967070879)) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (lf 1532079) (lf 1794255) (lf 136904835915977)) (node (node (lf 6715326495144419672198) (lf 92369580261406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550856883) (lf 14430150867) (lf 1728691))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 18144022470681) (lf 12885778496) (lf 18144022470681) (lf 18144022470681)) (lf 11732417495893935570974) (lf 68725718605909)) (node (node (lf 112711552868493) (lf 3162443) (lf 112711552868493) (lf 112711552868493)) (node (lf 1026919682631049348) (lf 16913358972) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 46732801187861) (lf 100065222246416) (lf 46732801187861) (lf 46732801187861)) (lf 12684992677) (lf 14027432133) (lf 1958123)) (node (node (lf 119307280490633) (lf 11274616867) (lf 119307280490633) (lf 119307280490633)) (lf 103366241058964) (lf 119311307530389) (lf 16980598971))) (node (node (node (lf 11208351879) (lf 3195179) (lf 11208351879) (lf 11208351879)) (node (lf 35736342700049) (lf 1925187) (lf 35736342700049) (lf 35736342700049)) (lf 12819292319) (lf 123709890928845)) (node (node (lf 96217938927759) (lf 3490133) (lf 96217938927759) (lf 96217938927759)) (lf 127005875298439) (lf 8486430125394151096454) (lf 130307766132933)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 11745419407) (lf 14027448519) (lf 139104127393965)) (node (node (lf 87421711769747) (lf 105564391079976) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 999917878962176198) (lf 16846151871))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 123705863938193) (lf 123159530176596) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 1826911)) (node (node (lf 97317584773257) (lf 3490145) (lf 97317584773257) (lf 97317584773257)) (lf 128104984289447) (lf 119311039013001) (lf 1071983720075411622)) (node (node (lf 87421443301523) (lf 10469269532) (lf 87421443301523) (lf 87421443301523)) (lf 12953460911) (lf 12396644407632502292496) (lf 16040927409)) (node (node (lf 103914654638235) (lf 13087703092) (lf 103914654638235) (lf 103914654638235)) (lf 95509714830349899919687724) (lf 136904298930389) (lf 3227907)))) (node (node (node (node (lf 106662426886276) (lf 3391763) (lf 106662426886276) (lf 106662426886276)) (node (lf 88521357615255) (lf 12214689846) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401697948) (lf 14832853203)) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 95119098552453) (lf 126459138850916) (lf 95119098552453) (lf 95119098552453)) (lf 125907571875973) (lf 14966972575)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 1053962173398220994) (lf 15638241481)) (node (node (lf 13745439023113) (lf 10603749406) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674136010772) (lf 14430134419) (lf 991287))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (node (lf 18144022437905) (lf 13422362691) (lf 18144022437905) (lf 18144022437905)) (lf 12953575611) (lf 68725987057741)) (node (node (lf 774704907479523460) (lf 3293515) (lf 774704907479523460) (lf 774704907479523460)) (lf 30239321546759) (lf 98531217821735768159698950) (lf 1013431976714764448)) (node (node (lf 117108257235091) (lf 116557896908816) (lf 117108257235091) (lf 117108257235091)) (lf 15906349229) (lf 14832738501) (lf 68726792429645)) (node (node (lf 972861642219094152) (lf 1597475) (lf 972861642219094152) (lf 972861642219094152)) (lf 105015642841255) (lf 990910679573217428) (lf 2072701))) (node (node (node (lf 13356032135) (lf 3326251) (lf 13356032135) (lf 13356032135)) (node (lf 88521357631633) (lf 16912449603) (lf 88521357631633) (lf 88521357631633)) (lf 35738356162593) (lf 123709890863261)) (node (node (lf 113811198828687) (lf 3473751) (lf 113811198828687) (lf 113811198828687)) (lf 1035927981531652230) (lf 44535120453641) (lf 1062975421309026468)) (node (node (lf 7822230220957683957892) (lf 13087473688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452239) (lf 16040714439) (lf 16040911055)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 16845856923) (lf 999917328870719638) (lf 16779034814))) (node (node (node (lf 110511187370119) (lf 3522875) (lf 110511187370119) (lf 110511187370119)) (node (lf 123708011454617) (lf 15772319828) (lf 123708011454617) (lf 123708011454617)) (lf 1728707) (lf 12913148743045081579550)) (node (node (lf 7674638256168252850316) (lf 3424613) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1044931881915957412) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 100615985504407) (lf 105563585773596) (lf 100615985504407) (lf 100615985504407)) (lf 11879686313) (lf 123709085573265) (lf 15906513073)) (node (node (lf 6936696433977169445004) (lf 123157382692916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472891) (lf 136903762026649) (lf 3326211)))) (node (node (node (node (lf 4630585349) (lf 3473689) (lf 4630585349) (lf 4630585349)) (node (lf 105014031999119) (lf 12885450816) (lf 105014031999119) (lf 105014031999119)) (lf 1564735) (lf 14967070875)) (node (node (lf 9887652997286160605188) (lf 3293511) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 125905424130181) (lf 138553766936676) (lf 125905424130181) (lf 125905424130181)) (lf 125908377182341) (lf 6510338129)) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (lf 7315267629) (lf 7315529805) (lf 128108474212521)) (node (node (lf 1261021641035644936) (lf 117658348077086) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387141674136010772) (lf 51132995510293) (lf 2039929))) (node (node (node (lf 4764917767) (lf 3227943) (lf 4764917767) (lf 4764917767)) (node (lf 53328528793617) (lf 14362001475) (lf 53328528793617) (lf 53328528793617)) (lf 106115691307167) (lf 68725718556701)) (node (node (lf 17043571204103) (lf 3211601) (lf 17043571204103) (lf 17043571204103)) (lf 100617059377319) (lf 127008023060679) (lf 15504023779)) (node (node (lf 86321931657349) (lf 126453501706256) (lf 86321931657349) (lf 86321931657349)) (lf 3288719399) (lf 14832738445) (lf 15906676941)) (node (node (lf 17044376608787) (lf 15033172003) (lf 17044376608787) (lf 17044376608787)) (lf 100617260679318) (lf 1761367) (lf 68726792364093))) (node (node (node (lf 40133852209159) (lf 3309873) (lf 40133852209159) (lf 40133852209159)) (node (lf 123705863954585) (lf 123158724870216) (lf 123705863954585) (lf 123705863954585)) (lf 106115557105825) (lf 139103053717661)) (node (node (lf 927837191354310790) (lf 3244381) (lf 927837191354310790) (lf 927837191354310790)) (lf 10920688686960707141640) (lf 12101532530700077023240) (lf 131407277777095)) (node (node (lf 47830433718291) (lf 123155503644696) (lf 47830433718291) (lf 47830433718291)) (lf 26941189333009) (lf 16040714383) (lf 16040714415)) (node (node (lf 981886983952629915) (lf 126455112319016) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311931) (lf 119311441764505) (lf 8389599297))) (node (node (node (lf 110510650499205) (lf 3244351) (lf 110510650499205) (lf 110510650499205)) (node (lf 8265006124671624773784) (lf 125358687682646) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (lf 1044931881915941000) (lf 745549) (lf 66527500509225)) (node (node (lf 118209782161559) (lf 117658213859356) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 15101206733) (lf 130857723101360)) (node (node (lf 8117414155484147122316) (lf 15772057652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138605) (lf 136903761928345) (lf 3547567)))) (node (node (node (node (lf 11074084997) (lf 3391773) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140627843104918) (lf 117660629778496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211743) (lf 1810525)) (node (node (lf 95117487743109) (lf 3424585) (lf 95117487743109) (lf 95117487743109)) (node (lf 125906229436549) (lf 138553901154406) (lf 125906229436549) (lf 125906229436549)) (lf 8412670172895966150788) (lf 12986944728738600452128)) (node (node (lf 29138736029701) (lf 85771570872336) (lf 29138736029701) (lf 29138736029701)) (lf 11879686309) (lf 5167947789) (lf 136904835670185)) (node (node (lf 88520954929289) (lf 10604077086) (lf 88520954929289) (lf 88520954929289)) (lf 103366241173668) (lf 186922681532436) (lf 16712007896))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 53328528777241) (lf 15301640259) (lf 53328528777241) (lf 53328528777241)) (lf 12819325111) (lf 123709890977949)) (node (node (lf 43433863667727) (lf 3375445) (lf 43433863667727) (lf 43433863667727)) (lf 127005875314855) (lf 118211393151111) (lf 1603340847951945796)) (node (node (lf 117108257235077) (lf 85772107743256) (lf 117108257235077) (lf 117108257235077)) (lf 12819243183) (lf 5436465223) (lf 15906480301)) (node (node (lf 32437673615379) (lf 16643981347) (lf 32437673615379) (lf 32437673615379)) (lf 1414164371881811994) (lf 122610110881943) (lf 139105000063164))) (node (node (node (lf 22541666230281) (lf 3506485) (lf 22541666230281) (lf 22541666230281)) (node (lf 88521223381137) (lf 15772221512) (lf 88521223381137) (lf 88521223381137)) (lf 869299194305052832) (lf 9298167940976811344028)) (node (node (lf 44531361882121) (lf 3375457) (lf 44531361882121) (lf 44531361882121)) (lf 10920940892388331929608) (lf 128106595147973) (lf 1071984270166999238)) (node (node (lf 30238247673863) (lf 15771828248) (lf 30238247673863) (lf 30238247673863)) (lf 11215908654132681342992) (lf 53331750412305) (lf 16040960233)) (node (node (lf 85837127537679366701088780) (lf 138549740404776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723839311925) (lf 136903762043081) (lf 211114555015232))) (node (node (node (lf 92919001391241) (lf 3408193) (lf 92919001391241) (lf 92919001391241)) (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 55531042021381) (lf 123710025097375)) (node (node (lf 10403094675) (lf 3244397) (lf 10403094675) (lf 10403094675)) (lf 10994736881380318609442) (lf 1679555) (lf 128108608659625)) (node (node (lf 100615985488007) (lf 15771861020) (lf 100615985488007) (lf 100615985488007)) (lf 7084346957107568115856) (lf 123709085524113) (lf 2056403)) (node (node (lf 34636696870935) (lf 12214362166) (lf 34636696870935) (lf 34636696870935)) (lf 139101174472877) (lf 9150562459341049888920) (lf 3178765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x50c14c8403074d 0x2ab61c083b49557 0x2abe0a18293074d 0x2ac6193832903dd) (w 0x2ace21784390619 0x16e2476c91311d9 0x66440887fb1196 0x16e255ac66b0ff7)) (q (w 0x48c1c94ab78cd6 0x2aee34485c69573 0x226c465c9191195 0x218e48c8862957b) (w 0x244c4884abf9022 0x2b063c286e09223 0x3b2561c1630329 0x2b1628780b3018a))) (q (q (w 0x126a563c77f0f95 0x16b42d787350052 0x2b262c487a50f7a 0x3fe0f280ff03a5) (w 0x7c40fc83c503b5 0x2b2e465881083cb 0x2b363de877f0b5d 0x1722567c7a30f79)) (q (w 0x4c40f74ad182e2 0x12c42e64ad3838e 0x12342d84ad58cee 0x46c1c94ad78292) (w 0xe241c381d895b3 0x2ade0ae8ab695b7 0xc3256ecacf13f5 0x2872216c42d086e)))) (q (q (q (w 0x10de5158a1b0bd6 0x2b7e2f785f714a5 0x2b7c53085ed14e1 0x25442f5895295bf) (w 0x295a56fcadf12c2 0x2982570c5f70bea 0x2b865708a8b0be6 0x25844a885f112ad)) (q (w 0x244c40f4ae195c2 0x2b8e3d187c0903f 0x28aa572c1410b5d 0x2b9e54589a304ba) (w 0x78c42d890b1041 0x244c43f438f871e 0x2bae48788a895d3 0x2b8a576c57d0d59))) (q (q (w 0x10143e04aef87f6 0x17b45334af18f46 0x17a45294af394ae 0x216a579caf30be6) (w 0x10ec3e7485b9216 0x2bde3a687cc95eb 0x269457cc7a3086a 0xee257dc98b133a)) (q (w 0x1c7c3d04afd888e 0x2bfe22383b48e3f 0x2384580c9131181 0x166e34f859b1607) (w 0x1b22582c7350d91 0x23a44734b078e2e 0x114c574885891cf 0x2c2657f89fc95d3))))) (q (q (q (q (w 0x230a585c4b70b95 0x2c3641088c39216 0x2c460f18b0f8b42 0x1a7a589c67b0b91) (w 0x12142d64b039606 0x2c5e3d187be962b 0x1a3458cc4b90b99 0x1fae3f588089637)) (q (w 0xe62404c6791631 0x2c76229888110b6 0x1a7a58fc7190f41 0xc32304c6090c0e) (w 0xdac1864b21851a 0x2c9639d8ace9647 0x118a593c4850b69 0x15f435a4b2986f2))) (q (q (w 0x2cb605681f49657 0x1efa597c7350f85 0x1fd44114b318f02 0x2b741fd87c28feb) (w 0x213446e88ae9047 0xc32599c2ff09f6 0x2cde3938b358eaa 0xeda59cc79d14c1)) (q (w 0xe141d04b3b857a 0x116a59fc135167b 0x12e40074b4186f2 0x2d1614683a69687) (w 0x77e3168b0f03bd 0x2c3e12a843b08c1 0x213e17f87f1109d 0xee25a3c5870b5d)))) (q (q (q (w 0x1f025a4c433057a 0x1e9c1864b4b880e 0x2b463468ad0969b 0x13c25a7c6570b5d) (w 0xc325a8c4ef0a4e 0x244c42c4b53863e 0x2936526800e96ab 0x2d5e32c873b0f85)) (q (w 0x231c5acc8e910bd 0x167c5aec39516b7 0x17842fb8a7e96bf 0x29842f18a5496c3) (w 0x241c4624b6196c2 0x1b0c2cf8b6391e2 0x2d9e3d18b4a96cb 0x101c1d04b698cae))) (q (q (w 0x2db615b83b896d7 0x231a5b7c43f0619 0x18ac4b14b7191d2 0x2d0e2368b4296e7) (w 0x2dd653a826f143d 0x2c625bbc37905ed 0x19ec2e64b798ce2 0x23de48c88f696f7)) (q (w 0x1ab25bec787076d 0x187c3e04b7f8c9a 0x213642682fe9703 0x2e0e12b86810d65) (w 0x2e1638582c105e9 0x143a5c3c6511695 0x1ad42a6860d0a5e 0x73430e4b898d66)))))) (q (q (q (q (q (w 0xde423041cd8b22 0x1cf41b7877a9717 0x98409c81b2971b 0x26464c8800e971f) (w 0x1dca5c8c63303c5 0xe045b54b938656 0x1c741bc82f4972b 0x9842008462972f)) (q (w 0x2e6e48589149733 0x11625cec655164d 0x20ea5cfc345067a 0x6ca5d0c8591226) (w 0x242c4404ba3826e 0x122c3664ba5907a 0x2ea63d68788974f 0x12145d5c57309e5))) (q (q (w 0x2ebe2f5879e975b 0x227a5d8c2391281 0x1e8c3e5489f9216 0x219e48588669767) (w 0x1f9a5dac0631239 0x44248bb79212 0x2eee202830c9773 0x2eea41ec90b1079)) (q (w 0x2edc4554bbb87e6 0xe8a5dbc4fb0002 0xe041d14b219642 0x2efe36d879a977b) (w 0x2f0646089131139 0xc325e1c0a501d5 0x1b0a1fac3f50812 0x1fc43f74bc5850a)))) (q (q (q (w 0x1fc61c2810c8fdf 0x1fce3f988c10b31 0xc9c18648c1913a 0x2ab41d183a1087a) (w 0xe1c3c44bc78702 0x2cf60988b3c9793 0xb625e5c1311729 0xe1c1864bcd850a)) (q (w 0x2f460a18b94979f 0x16725e9c7a50f11 0x1b0a5eac62d024e 0x11725ebc2850dea) (w 0x16f43d04bd98856 0x288c23b8a1a97b7 0x151c39f850e97bb 0x2f7e23687790ee6))) (q (q (w 0x2f863bc83250ee1 0x1d225f1c5d50f31 0xc325f2c77117c2 0x151c3bc4be78f56) (w 0x2ad60ae8ab497d3 0x2104451c8e91145 0x206e3fb881a97d7 0x118c23083fd0859)) (q (w 0x11dc2cc4bed84a2 0x2fc608e896a97df 0x2461c8c31229 0x134a3f3c7e90fce) (w 0x66a3f4c5a31782 0xcf422d49159026 0x2f0426a4bf3868a 0x1de4295874897eb))))) (q (q (q (q (w 0x1bd426a4bf78ee6 0x2fee02f819897f3 0x2fe25fec58d1751 0x11dc4f84bf980ca) (w 0x11dc5014bff93d2 0x1944b94c019416 0x2f3c1da4c0392d2 0xac24e4c05858a)) (q (w 0x30261c0839e980f 0x210a605c3cd0f11 0x1fdc43548438fee 0x303615d830c90d7) (w 0x2182607c1230729 0x2ee417f47f78fee 0x2ee614d8c0890c3 0x1352424c84905fd))) (q (q (w 0x22ac27d4c1180ca 0x304e1f5830c9157 0xfc620183f10619 0x2c8260aca2912de) (w 0x2c863958781078e 0x1ea434381cb0c39 0x3066028819a982f 0x204a60dc7350d95)) (q (w 0xa8242cc8591226 0x23b444e4c1d864e 0x30862948770983f 0x20ea611c11d12e5) (w 0x9c1d04c2591da 0x30a619383a0984f 0x205c450c9071141 0x2fc60918bf09857)))) (q (q (q (w 0x2492616c0a70665 0x1b2a617c06500c2 0x8fc4b74c318e86 0x2afc0cc4c338496) (w 0x30d65808812957f 0x1f863f187e10001 0x205c3f1c907107d 0x30de0a885b8907f)) (q (w 0x6525f3c72b17cd 0x167261cc59d186a 0x9ec6074c3b986a 0x30fe2398598987b) (w 0x1162620c15f0331 0x1b345114c4384b2 0x2ad2622c27f050a 0x242c40a4ab58466))) (q (q (w 0x242e1c383d0902b 0x1f3216bc27f05ad 0x21641ca4c478f46 0x125c3664c498336) (w 0x313603281989897 0x313e14286f505b9 0xe4a628c0a301dd 0x1fea5acc81916b2)) (q (w 0x207c4094c5380ca 0x30ac0cc4c5583c2 0x31660ae899298af 0x16d262dc37501dd) (w 0x1944c34c5d892e 0x1946274c5f9326 0x162c1c4878898c3 0x4cc0e3810c98c7))))))) (q (q (q (q (q (q (w 0x27f415f89c698cb 0x23a447986c498cf 0x31ae2f7879898d3 0x1722636c5e30f41) (w 0x2bac46d4c6f8b0e 0x3a2575c66f09f6 0xf142064c71868e 0x31d61a380d498e7)) (q (w 0x1042609c3f71825 0xc0c20a4c77864e 0x2fac26a440f881e 0x1056032847705be) (w 0x1dca5f5c5870b61 0x35a63cc7790a56 0x20fc0cd4c7b868e 0xb7a63fc2df18fb))) (q (q (w 0x4744b64c8180ca 0x321631b859c9907 0x1e6a643c5e70f39 0x1d0c5594c898e1a) (w 0x1e8c1fd87bf08ba 0x118c1b88ab29917 0x1e72646c3f908ba 0x1e143674c8f8bb6)) (q (w 0x1e0418f839e9923 0x64a649c3250f7e 0xd9c2304acb9596 0x325e06380f0992b) (w 0x2cca2bfc57f09d5 0x64a64cc1b90376 0x1c043cd4c9b986a 0x140018188993b)))) (q (q (q (w 0xe141c0818a993f 0xa9415183270742 0x1d6c186418b993e 0x2f065e084d89943) (w 0x89c08e8c9b0b3d 0x23be5cd88ee9947 0x30225cdc6770b8d 0x171a613c381184e)) (q (w 0x172a652c58d0ce2 0x2cb2653c17d0b1e 0x11dc2cf4b2d8c9e 0x32ae0be8a4c9953) (w 0xc7c1d34cad8096 0x19e43e74caf88c6 0x17c4964cb1886a 0x2a9c6094cb380ca))) (q (q (w 0xff41864cb587f6 0x1a043e74cb787da 0x32ee1b9830c9973 0x64a65ec37308c5) (w 0x2f742cf4cbf9876 0x2c26584898c9983 0x1e7a445c90f1115 0x330e2f8879f8e26)) (q (w 0x2c260a8815d1611 0xc0c1c182a3073d 0x331e1348462998b 0x3326026804f076d) (w 0x302407e80271499 0x13ca665c3810742 0x17c458f4ccd8afa 0x334638087a0999f))))) (q (q (q (q (w 0x6c2669c6b70dc1 0x7c1d14cd58082 0xe5a66bc13d0366 0x3366093839787ca) (w 0x11842318431196d 0xc3465b8bd899b7 0x2f6666d837306ce 0x32f266ec3671825)) (q (w 0x15c435a4cbd87ee 0x1ee2670c64d19bf 0x1c6452f48c39186 0x339647488f299c7) (w 0x782673cb630d7d 0xdcc2164ce98376 0x1aca675c45d08c6 0x19ec3594ced8ada))) (q (q (w 0x15b433b86b299df 0x19c431f86ae99e3 0x33d638c8a5299e7 0xed419e81730595) (w 0x12843734cf78766 0x1f3436c83b299f3 0x31a44634cfb886a 0x31a642e8cd8918f)) (q (w 0x33661548151076d 0x6b267ec90711e1 0x16d267fc1b1003a 0xf0463b4d018c3e) (w 0x118263bc3a30742 0xdc42164d03867a 0xe82682c45d08c6 0x10c465d4d078f02)))) (q (q (q (w 0x32ee22e84630856 0x31a448388f117ad 0x31a614288f188ee 0xc32684c2c50765) (w 0x7241e84d0b8856 0x343e21a83b29a1b 0xe9a688c5d118dd 0x7ca689c01d003e)) (q (w 0x12c16441f38392 0x345e1a283b11a2b 0x6c268cc7350f7d 0x43c1d34d1b8bba) (w 0x2d4e19f8b529a3b 0x43c09c8c851301 0xe9c1c18b529a3f 0x16c2690c4630742))) (q (q (w 0x1df43e64d238282 0x2acc64a4d258dce 0x349e3c2839e992b 0xe8a694c74d0f95) (w 0x161c6914d2b8f0a 0x34be1a187cc9a5b 0x34c6387857d0ef1 0x2a723f7c7ef0001)) (q (w 0x19e42e64d338562 0x34de03184d89a6b 0x340e2188d030765 0x304a69cc2c7076d) (w 0x34ee23184610862 0xb2a69ec0c301e1 0x1f341d987550e9a 0x2dbe2228b6e9a7f)))))) (q (q (q (q (q (w 0xe8a6a0c3070821 0xd241d94d43853e 0x1e8c22287cd1a8b 0x2ab41a283b69a8f) (w 0x1e9c1868d498702 0x30a661483a29a97 0x1e226a6c6790b91 0x221c4424d4f878e)) (q (w 0x354619e83b8910b 0x3ca6a9cb6f1559 0x10d45564d558b06 0xe046a38bba9aaf) (w 0x356e5f387cc9ab3 0xe8c2d8848b0545 0x15f438184f09abb 0x339667288189abf))) (q (q (w 0x3a264dcc9b0b45 0x1e226b0c041008e 0x10b42304d638206 0x12c1d9442d84ba) (w 0x359e32485ae9acb 0xc326b4c34317cd 0x32126b5c3ff07de 0xc1c2094d6d824e)) (q (w 0x1e043e644138602 0x35c635b86de9adf 0x35462188d5108c1 0x35aa55ecabd09ad) (w 0x842d84d7386ce 0x20b6443882c9aeb 0x357a463c8c70b31 0x1d545f34d5f8976)))) (q (q (q (w 0x2bfa6bbc7d10f9e 0x32ea6bcc38102de 0x1b3a65dcd3b19ba 0x11043e74cdd8efa) (w 0x1efa69dcbe7061a 0xe8469087810e4a 0x2a5a690c3fb08ba 0xa8a6bdca6308ee)) (q (w 0x31ea6bec0230652 0x11c63a4c7b808e 0x132e23684ca98eb 0x1ae2263c46d098d) (w 0x11b426246b988e2 0x164e2378592898b 0x126224fc46b093d 0x11ac24d449988d6))) (q (q (w 0x1276235849c8937 0x132256ac5d915a9 0x1c943a444c988da 0x301e2358c068e93) (w 0x1cca696c5d71a59 0x1c8c39847338e46 0xad613e82b48e63 0x12ba241c4670905)) (q (w 0x11a425644af88d2 0xa2e13d828a895b 0x2022240c4670901 0x5fc5a448098bb2) (w 0x2c6e0c08b1a9693 0x324a5c2c0711709 0x11ac5c44c93880a 0x2f7e1828bde9713))))) (q (q (q (q (w 0x3412584c1631611 0x142c5644d0584b2 0x208e3d788229593 0x2f1a20ac6f50829) (w 0x2c5624bc79a92 0x1fb63f68000958b 0xea000c7e50001 0x203c07d403b8ff2)) (q (w 0x1f9642282fe81f7 0xbfa3fcc84705fd 0x21b41df42ff9096 0xefe43783be901f) (w 0x13ea422c8a709f5 0x22b427d48479152 0x21b645784fa9097 0x149227dc8b109f5))) (q (q (w 0x234c30545259166 0x182e46a860a90df 0xea413c919104d 0x2464437403b9232) (w 0x3ee48980fa90df 0x1492405c9071015 0x23a44064525920e 0x20664748818901b)) (q (w 0xefa412c8871049 0x243443a43bf910e 0x2016486880490eb 0x1f92419c90d1065) (w 0x243442247e5921a 0x221e48788fc908b 0x1fe2000c90f0001 0x243c42347f9921e)))) (q (q (q (w 0x20c64848830908f 0x223241bc909106d 0x242444a488d9212 0xbfe48282fe912b) (w 0x223a425c9051095 0x237444b488f91ba 0x229e46e88ba912f 0x21b23f6c8dd0fd9)) (q (w 0x21ec439486d91ba 0x200e43d880290e7 0x3a282c505001d 0x11ac007446f88de) (w 0x21ee4d7800e88d7 0x3a454ca49001d 0x11b4007446588ca 0x11c6238800e88db))) (q (q (w 0x3a27fc4ff001d 0x272c007450b8a16 0x22be520800e915b 0x3a458ca31001d) (w 0x286400748b3946a 0x234e528800e9177 0x3a46aca39001d 0x291400748dd9402)) (q (w 0x23f64a7800e91d3 0x3a482ca3d001d 0x24ac007490793ce 0x3e4b8800e9213) (w 0x143a006c00d0a1d 0x2c2874007800e 0x143e60283b88017 0x2b12486c5011591)))))))) (q (q (q (q (q (q (q (w 0xa141ca490f8006 0x2c003846e9227 0x162c56387531233 0x253e14286c49257) (w 0x24624b8c2850721 0x1c9439d892b0cfa 0x16bc566858b0b12 0x1bc6af49198c92)) (q (w 0x1c3c24584f29257 0xa8a4e5c57d135f 0x279e1d18c29003e 0x2932500cb5512e1) (w 0x2a8c003800b001a 0x28c647686c09433 0x1c3c2be848f09e5 0x5cc0b4846a946b))) (q (q (w 0x5cc0b48a4c9473 0x290615f86e2947b 0x291639b85770ee1 0x2926339867d0015) (w 0xa9a528c32f0f81 0x1c2c5c282f3063e 0x10441d042c18582 0x2b163c087ab1852)) (q (w 0x2b2614a83850745 0x13c2566cb6f0769 0x1dca5c2c57d0e3a 0x112a602c7050e9a) (w 0x1e8c5d987cf069a 0xe0414983a29abf 0x36062b686ac9aff 0x107c5014d838cfa)))) (q (q (q (w 0x1bc45314d859326 0x2445884d87952e 0x10fc5a94b1188fe 0x2b0417a82f30766) (w 0x362615f874d0e0a 0x362e3a687051581 0x1d346c6c2bf0dc1 0x364638886b71b1f)) (q (w 0x1f3c3e883211ad1 0x1a3421d846108ba 0x217467e86c09ad3 0x365632b87c29b27) (w 0x35cc6cbc43908c1 0xdc46854d739ad6 0xdc6231845d06ca 0xd946ccc43108c1))) (q (q (w 0x11726cdc3711ad6 0x35841db4d739ae6 0x367e0a885ca9b3b 0xe0c6d0c027073d) (w 0xcfc1868cc5998a 0x3484231845d1926 0xe9c6be81f89927 0x368e08e85a29a43)) (q (w 0x66c6d2cc350b45 0x36a6316811d1b4f 0x2d326d5cb550725 0x2d363e187c1064a) (w 0x21826d6c5d50f39 0x1f3a159c2ad0566 0xfec64948618f46 0x9c19582a29927))))) (q (q (q (q (w 0x1f043c0839f0742 0xaa416c4daf8f86 0xe0460483b304fe 0xe0c66283a09b63) (w 0x36ce0aa87e6998b 0x172a6dac0f90385 0x4640cd4db78efe 0x34361c18d0c8233)) (q (w 0x36e60cc83ab05bd 0xe142c7817b0219 0x36e26ddc131038e 0x25b26dcc8431036) (w 0x1fba6dec92704ca 0x664090811502be 0x10cc1da4dbf8336 0x370e1c08dc18306))) (q (q (w 0x16626e2ca131346 0x33640ca4dc78c42 0x1a3443042d985b2 0x37263968b1699b3) (w 0x372e2338a3f0d7e 0x109e21382fd0851 0x10a621a843b1315 0x373608a81530329)) (q (w 0x28626e7c43b1345 0x21842a98dd18d06 0x2c042ce4dd3988e 0x375e0ad8c389bab) (w 0x21826ecc7a70f81 0x11aa6edc68d0876 0x6626eec4b9026a 0xa1c2404ddf82b6)))) (q (q (q (w 0xb626f0c6bf0d82 0x30241d0827f021e 0xac24d42d98702 0x1e042e98531074a) (w 0x1f043e185af0b66 0x378e2c38657028e 0x16ba6f2c1491175 0x14d43e04de7828e)) (q (w 0x37a63d18b171ba6 0x2c526f5c4b11575 0x1a1450c4ded8ca6 0x3445d46858d16) (w 0x13626f7c0070016 0x3ca6f8c06508ee 0x34f26f9c09d00ee 0x10ec22f4d3d80d6))) (q (q (w 0x1540ac81989beb 0x9ec36089b89bef 0x36ce0af8db29bf3 0x16cc29980250935) (w 0x16ba6fdc14703f2 0x286c0a38dfd8ba6 0x17326ffc58712de 0x34f45264e018d16)) (q (w 0x6045264d3d9be6 0x6146554e0382f6 0x381623385989957 0x2eda703c73d162d) (w 0x2acc4304e0982b2 0x66a705cb170e7a 0xd416e4e0d821e 0x210c40d80550332)))))) (q (q (q (q (q (w 0x383e39e8ab2806b 0x2692708c44710c1 0x9446fa4e139b86 0x1ccc44388529c2b) (w 0xc5c28b8e1786be 0x211447d87329c33 0x1c8c18b85171c37 0x387e02d82dc9c3b)) (q (w 0xc5c70dc7231c35 0x388e13f82dc9c43 0x38961af87e510a1 0x1cca45ac8451169) (w 0x56c4ca4e27862e 0x12043f788909c53 0xe82715c4670032 0xfec6e44e2d8702))) (q (q (w 0x161c2e985c89b93 0x38c63a68bb29c5f 0x640cd4e33941a 0x38d65088e0a8033) (w 0x38de234846717f1 0xe043c4874d0d71 0x27f42c387a31766 0x35da71cca1d1452)) (q (w 0x38ee21a845b07ee 0x2b5c0c2817d11a5 0x2bae7048aea9c7b 0x9f613e827b05b9) (w 0x2632704c2591be9 0x38cc50a4e3f8d1a 0x39066e18afa9c67 0x28b4721ce111319)))) (q (q (q (w 0x39163c58e331c82 0x4840cd4e478cce 0x1e3c7234e4980b6 0x6fc0a980fa9c8f) (w 0x38944298001022a 0x38ec5074e4b86be 0x4545db4e4d944e 0x38142cc859d08fa)) (q (w 0xcdc01d8810976f 0x15405d8df7095a 0x215c3f7889306be 0x21b427d884715d6) (w 0x11dc23e847f022a 0x2baa05dc5990b3a 0x54c36086c30a3a 0x215e0cd819505aa))) (q (q (w 0x2c5a702ccb5074d 0x9fc7028a2d182a 0xcd429286c30e5a 0x13ec1af809708fa) (w 0x1f843f788530ffe 0x43c08e81150002 0x33f47248df710ae 0x2ec46488c51036)) (q (w 0x25e33383531c9a 0x38cc04b8e3b142d 0x25e33383530f16 0xd45b88e49176d) (w 0x1b0447a88f31036 0x393404b83170622 0xd633383530f1e 0x26b404bc3fb1c15))))) (q (q (q (q (w 0x378205dc9bd1382 0x240c2578e2709ae 0xa1c3f788911132 0x16c00c452585aa) (w 0x66407a87ee8033 0x3d616a82870336 0x260a42bce391459 0x38b25dbc3fb07f2)) (q (w 0x38ec7194e0b87f6 0x393e21a845a9c73 0x1e2c71c4e5187f6 0x394e71d89fe9c73) (w 0xd4c42bce3910ad 0x19a433680350f1e 0x2ec34b86991c8e 0xd63ed87d50cce))) (q (q (w 0xfa41df88c90b31 0x2bac438884908fa 0x54c100811d0fce 0x6640cd8e49040a) (w 0xea102c05f1bee 0x1f9c16984ad016e 0x22ac57586c1112a 0x11f423f81151c36)) (q (w 0x37c43c585990b3a 0x205c58088ed1142 0x17c10288131022 0x285a102c35706b6) (w 0x81442b447d9ca6 0xd4c1c68e4d08fa 0x1e3c72386670176 0xd472386690cda)))) (q (q (q (w 0x1f543ed86990d2e 0x111c34687ce806b 0x26344fe80bb8f46 0x1a3457d4205945a) (w 0x11f61028e450f16 0x2692256c74d188d 0x144c240466d8d1a 0x215e28b8e268d33)) (q (w 0x1de244ac7251c1d 0x1e3c23e4aeb8e9a 0x2bee3ea87db08fb 0x240c3f080f51c3d) (w 0x2eec1d24e1f91f6 0xe047028a2d1452 0x39160a980009c73 0xb541438e478332))) (q (q (w 0x221c713851d0d86 0x23b418b835f10a6 0x23ac40d8df711c2 0x6647228852910f) (w 0xc4416a828706be 0x238447688870d82 0x221e475881b1bee 0x293c50b83fb1b95)) (q (w 0x27f41fd8b169b97 0x66c0878e39142a 0x1474361827f05aa 0x23ac40d872d1c4e) (w 0x311a28ec8e111da 0xfec3a68b171c1e 0x28544fe8a11141a 0x38367068e389c1f))))))) (q (q (q (q (q (q (w 0x1474360827f05aa 0xcec10681531c3e 0x221c19a8339066e 0x2384476882d1086) (w 0x1476475881b1bee 0x27044d68dc91bf1 0x23844768dcb0a3a 0x221e6fb8e468a3b)) (q (w 0x157421280c10419 0x167407d8699037e 0x15740604dc99602 0x45407b8699040e) (w 0x8cc00081531b92 0xfec6044dc99116 0x21140e0860a9bf3 0x387e1af88511c4a))) (q (q (w 0x39165528df9144d 0x387c29f85430075 0x209c6e481591c8a 0x221c40988111036) (w 0x214c4288875100a 0xb4c143851306be 0x1afc13f831105aa 0x37261198e190d82)) (q (w 0x1f9a07acdf701e9 0x209c106815302b2 0x240c14380f51022 0x45424040f591fe) (w 0x54c0cc819500ca 0x38666fb80190fc2 0x54c0ac805b0fcd 0x209c3f1820d05ba)))) (q (q (q (w 0x1b0c70c8811102e 0x240447f888f01ea 0x3d628b885711f6 0x28744b78c151bc5) (w 0xf9c0f18d57145a 0x2004438859d0132 0x56471c87e7021e 0x209c106815102a6)) (q (w 0x204c408881f1602 0xb5414385131c1a 0x3d436086bf04fe 0xbe419c83370676) (w 0x372c6e4833505fa 0x8cc28e869f071a 0xcd4429835e911f 0xb541438e0d110e))) (q (q (w 0x302443c27f0622 0x10941068c158a86 0x201c42a835f05f6 0xbec2124dc990ee) (w 0x1fac428887906be 0x81c2a180c1100a 0x37243f380f70412 0x37dc0cc819500b6)) (q (w 0x13e427b856481ef 0x71460a820a8a87 0x1940c781e30a86 0xc5418982dd084a) (w 0x20e41af82b505f6 0x201c40e88551172 0x54c3f387ed10ee 0xb7415483b68627))))) (q (q (q (q (w 0x3dc0a8831300b6 0x3de6fb8e0f0702 0x7140f185190131 0x21c445c83e70a86) (w 0x54c3f38801103a 0x82c032805b031e 0xcdc19d82dd041a 0x3dc17e82f90672)) (q (w 0x37dc707838d110e 0x285c57c8a4281ef 0x209407b418f949e 0x23d440d8843105a) (w 0x8cc28e869f111e 0x26ea07bce0f031e 0x3dc4e089ad15f2 0x311a07bc78b1c1e))) (q (q (w 0x355c5168755088a 0x1fb441c418f9c72 0x1b0c16e8019056a 0x1e2c707818f04fe) (w 0x372c0a88153021e 0x23b46fb81990336 0x23ac470881b1086 0x2c00688dc8033)) (q (w 0x14d4344820b800e 0x2b8c58b8e350c1a 0x28544fe8a1107f6 0xbf61c083b685f3) (w 0x387407a81ff0c15 0x23b43608dcb01eb 0xaa416e883b1086 0x43c0c7827f05fa)))) (q (q (q (w 0xbe40cc819b02a2 0xbfc43c84248627 0x81e1068207077a 0x43c444859d0d31) (w 0x3d40c787e10d7e 0x81c0a8815302b2 0x9fc16982871c8a 0x7043f240f585f2)) (q (w 0x215c70e88fb0c16 0x372c07a86c10e46 0x206c58088ed104e 0x157c18988131022) (w 0x6434f856301b6 0xd5c1ad805f0466 0x39444d6401981ee 0xd4c17c80191382))) (q (q (w 0x1f5401a8afb0f1e 0x148436240198fb6 0x44431c40358a36 0x212c3f388d9022a) (w 0x28c18640db9156 0x3de18b8e1681eb 0x37f20c7c3810765 0x12bc26b42ff8b0e)) (q (w 0x1e043e043138902 0x240a1f3c3a5077b 0x14763918e27109e 0x150e5528aef144d) (w 0xc4a2afc5971c55 0x22ac44888990c42 0x62189c7e70fde 0x37fc50e45658d3a)))))) (q (q (q (q (q (w 0x1a665db83a68c17 0x149407d810f0c16 0x203c0718427016e 0x21cc40183e90136) (w 0x1884312860710ea 0x3dc26c88fb1206 0x1af4713851d1c42 0xc4413f861f071a)) (q (w 0xfa6476828705aa 0x109e17c8e410409 0x2dc18981bf01f5 0x214404d835f01c6) (w 0x165c4228b330ffe 0x135a04dc62d0c42 0x201424080c10066 0xd7c42988511116))) (q (q (w 0x18240df8b328067 0x28b42568a248183 0x105c08781110d32 0x1494060820901f6) (w 0x26c1038033016e 0x1e2c1f486bf084e 0x209c40588a111c6 0x205c40a881911da)) (q (w 0x150c0cc88131022 0xb54188827f0c3e 0x35643e04033850e 0x355c5168a290f46) (w 0xcec106409b85f2 0x148435f40c18672 0x109c06080330a36 0x204447688270f16)))) (q (q (q (w 0x26c0a881991026 0x1e3c34d82d50c3e 0x214c4458de08067 0x3dc1af8e4b09ae) (w 0x81c05e80b90a8a 0x1a6c3c584270182 0x205c47688271142 0x5440cc88131022)) (q (w 0x13d430f85430136 0x2f63a687d08173 0xa1c019878f0171 0x38b2019c31105aa) (w 0x38e30580b9976e 0x3ee30f86210c4a 0x36c314863101c5 0x16c02a810f01f6))) (q (q (w 0x187c0cc819500ca 0x2dc15a82dc81b7 0x81c07b883300be 0xc5c71380c111f6) (w 0xd43c586c1084e 0x205c47688270fc6 0x187c2a188131022 0x8147058e12806b)) (q (w 0x223446b8638816f 0x165c2af84810222 0x10940e2820881c7 0x207442a835f05f6) (w 0x18b408a87e710ee 0xbfc53940f78182 0xbfc50d40fb94c6 0x3dc07d8e0b143a))))) (q (q (q (q (w 0x38c36188f5105a 0x43c27a84f9016e 0x19402d805500be 0xd40cc819501b6) (w 0xd617c861f0a86 0x81405bc4290769 0x54404d40db8702 0x1a54019861f006a)) (q (w 0xce00c85650f1e 0xd64e08aef1359 0xcc5278aef142d 0x6600c861f006a) (w 0x1d3438185810ee9 0xce49e8a9f14c6 0x1c0c01ac4b70dbd 0x161c2d9409b8e9a))) (q (q (w 0x3de346898a81c7 0x62088ce270d89 0x19426b40198fb6 0x716015846a837f) (w 0x280a102c0650335 0x1362103ca0505fe 0x1f5400c42d58ac6 0x2dbc16283ba8033)) (q (w 0x1f0419786b91776 0xe043d187bd0f12 0x1f0c39e82a285f7 0xbfe6fc8e0b004e) (w 0x22ba189c0551881 0xce6003800d0016 0x311c43085530d06 0x2c5c39d873d1566)))) (q (q (q (w 0x2a4c3ea8a9707f6 0x643ed8a230677 0xfa63a687d28033 0x1096143805b05c1) (w 0x25b45028147040d 0x147640c81948a37 0x2ab4420810f02a2 0x146c5db8db11c5a)) (q (w 0x37742e5451b8c16 0x174c56b85af0b5a 0x148650e8a1b0b0e 0x237439e87a5121d) (w 0x4d46f687c30f82 0x161c2e983fb0292 0x280c103837d0b02 0x28444938a05142a))) (q (q (w 0x38a292c521155a 0x22ec50e8a1b091a 0x3ec0c2817d1c16 0x379450e4207840e) (w 0x29cc0a488d28a87 0x1f8c1fd8db08a8b 0xbe40c285430a8a 0x43c07e8195102e)) (q (w 0x17c2928151040e 0x81a292c05100ca 0x14840c2817d0a86 0x1f8c16f420793fa) (w 0x14860cc82a9102e 0xe0455681510766 0x182c21a851a8a87 0x25bc2038de28a37))))))))) (q (q (q (q (q (q (q (q (w 0xb822a2ca2d143a 0x43c13f819b107e 0x2edc2afce2d1812 0x146e28d80650a8a) (w 0x281450a8bb71bc5 0x146e28d89fd12da 0xb8413f8d591811 0x15160328a29145a)) (q (w 0x20640cc815105f5 0x161c03285451082 0x28b45148a1d040e 0xca103c7d50c3e) (w 0xc7c195878b1046 0x38b460480270546 0x17c2928431196a 0xce168838d00ca))) (q (q (w 0x150c2188cb50abd 0x1f5430f82070066 0x1f5428d81dd05f2 0x81e3ed861f0032) (w 0x3ea17dc74d0dc9 0x2bbc53940fb95de 0x81e3c782068a4b 0x25bc2a2cb671459)) (q (w 0x157e316862b0c3e 0x3c422f834b0619 0x16041be87a70e7a 0x249c6de8b4b0f86) (w 0x284450a896d1406 0x10ac07a434b976e 0xdf422c80f30862 0x298c49e82650b02)))) (q (q (q (w 0xbfc07acaa71306 0x144032805f0696 0x1b0a17fcbb705a2 0x116641d834b91da) (w 0x1a6413f856585c2 0xbfc0cd810f0b2e 0x2b8c07a45978c3e 0x3d65db805100be)) (q (w 0x3d416f82a91a1d 0x1a6c17c8df10702 0x165c40b87e31142 0x1f6c30f80190abe) (w 0x3d6103862d0c56 0xc32103c25103b5 0x1e3c07a455f86ce 0x161c0a385b281eb))) (q (q (w 0x3d634e80f48b2f 0x28b2303c1830775 0x37ba305c7d515c6 0x1a0c59286259452) (w 0x2eec3aa8bb30d12 0x28a430587d5145a 0x1e3c28d460b8fb6 0xbe228dc44d0faa)) (q (w 0x1e3c3ea844d0066 0xbe41c08d0e8067 0x1f8c16f82a90f1e 0x43c019819b102e) (w 0x77422687d501f6 0x3ee3ea85248067 0x19b44d2878115e9 0x56c13f83e7074a))))) (q (q (q (q (w 0x38b423982f90aca 0x66c0cc810f01c6 0x30247074525889a 0xb8413f878f0f16) (w 0x113429288170fc6 0x1e3c2a18e0e8a4b 0x1d545fb87210da6 0x32d45538ab306ce)) (q (w 0x1f5429283fb07ee 0x194266844d05a2 0x64305851b0066 0x1fca019c60b01f6) (w 0x375c4fe40fb8a26 0x311c5d98b6f1c7e 0x4742028bbb0eaa 0x15143d1896f0f82))) (q (q (w 0x1f6c3ea8a29145a 0x28b2289c03301ea 0xb6228dc7db0faa 0x23246a48843196a) (w 0x4740ca859d02a2 0x1e3c3c582ff1c1e 0x1e3c17c42d9889a 0x4745db8e2d05ff)) (q (w 0x113416c819b021e 0x43c08e80b885b3 0x1e3c3c5859d1c1e 0x113416c88131602) (w 0x56c6ab82f88173 0x2e216cc44d02a2 0xcc07a80190faa 0x1f5423e40338a26)))) (q (q (q (w 0xce019824b0466 0x189205cc7230d7d 0x194c32085d31bd6 0x146c50e8a1b0b0e) (w 0x174c71e40f58fb6 0x298c5538d530b0e 0x11f61fd83f714e6 0x9c151831f1c9d)) (q (w 0xbe423e8c091c5a 0x16c4297866088fb 0x149638182fa8a27 0xb4407a878f08f9) (w 0x2eca07ac7d50fb6 0x150e344847d8ea6 0x287432986410c4a 0xb2a2a2c7db0a36))) (q (q (w 0x63c4d281851a8e 0x1b4c1c08dc301b6 0x36e21382f90852 0x10a616884278f1e) (w 0xe0416c85211a1d 0x151421482ff05b3 0x1f6c3ea80f500ca 0x381a07ac0330032)) (q (w 0x14d458b42ff880a 0x1a243aa86251776 0x28a46bb8c470c1a 0x1e3c4fe442985fe) (w 0xbfc2148b6f0a43 0xcc3ed851b1452 0x38ec306865e8853 0x24f465d837d04ca)))))) (q (q (q (q (q (w 0xcac58b4545954e 0x159670580270546 0x17c2a283fb1bf2 0xb4417c80db05b2) (w 0x10a43ea878f089a 0x6434980f50b2a 0x331418640198066 0xb443ea84268067)) (q (w 0x10a400c82330496 0x36e006846c8033 0x6407ac7db1445 0x21b4480873085b3) (w 0x6419d82d8884f 0xb662ad84f08033 0xcec00c86f301e9 0x1b8200cc0190de6))) (q (q (w 0x1d545dd40f58e9a 0x213219dcae31766 0x1b82214c35506b2 0x287a2a2c751058a) (w 0x35da305c0190fb6 0x18c621a8e3b06e6 0x34003800b11a9 0x2acc6bb463994fa)) (q (w 0x25e53e80968d2b 0x183431c87530f99 0x2c5c5598535012e 0xfec57787a305fe) (w 0x25e53e87d51502 0x182a34cc43108b5 0x385200cc019012e 0x34f204bc3f906fa)))) (q (q (q (w 0x1e0c36f460b849e 0x1c0c25b874d0b9e 0x1af63be87d28d3b 0xbec34e86df1a2e) (w 0x28aa34ec4b70e9a 0x1fae00c87318fb2 0x3572402ccab0b91 0x2b5c1c281351852)) (q (w 0x12e40c285ca900f 0x15cc24284ea901f 0x172c341803f1432 0x12e42c38deb0b8e) (w 0xbfc5b787ce9047 0x161c2e7482d8f46 0x12845fa85989067 0x29c430184770b9a))) (q (q (w 0x2eec019484b94c2 0x1ddc29487bc8067 0x1a2419f8a190e76 0x1d545d987cd0d06) (w 0x2a8c3d182ff0066 0x11dc538484f9552 0x19643228a1890a3 0x29fc3f5884e90ab)) (q (w 0x31e23f5c01905a2 0x304c22b82c50e42 0x34fc50c87c51996 0x343c0c286830d12) (w 0x10d46ab86311976 0x34ca427caa30702 0x105c68b83ad0dce 0xb443e587d10efa))))) (q (q (q (q (w 0x21c63c98a9c90af 0x173c42b88738e9a 0x218c45084d70942 0x56c0cc8811102e) (w 0x215e33380650dea 0x21d621d88730fa1 0x161c34b88571346 0x213c5098a61152a)) (q (w 0x37c242bc66705a2 0x54434b81991856 0x215c538862b1096 0x2a5437a8693031a) (w 0x29fc3338a6100ca 0x2aa234bc0190fd6 0x199c34a869705fe 0x1a5e00c87eb1546))) (q (q (w 0x212e40b88a109b1 0x24ec42bc1990ac6 0x11cc4d1826502b6 0xfe42cb8e151bf6) (w 0x18cc53889810b0e 0x165e530861f0c56 0x23b418b83110d81 0x8240e088468623)) (q (w 0x38941af842310a6 0x158c2ae85610622 0x209c47180c10d3e 0x6644098811102a) (w 0x1a3443a40c182b6 0xd4c2cb80c11346 0x11345258aa1137e 0x29840328a950dea)))) (q (q (q (w 0x306168884f1426 0xdcc1b38ab31ab5 0x286425e86e68383 0x1f2c39f877d0f52) (w 0x1352104caa30d2a 0x1dfc25085ad10a2 0x2acc3e68d250b7a 0x286439f85310a6a)) (q (w 0x1ddc10486830d12 0xaa4158855b153a 0x228447182df0d3e 0x70440b88150fc6) (w 0x82655186f510e6 0x268c346843b0fa1 0x165c104819902b6 0x2a8c06088730382))) (q (q (w 0x29840328a950dea 0x306168884f1426 0xfec17f8ab31bd1 0x2a8c34b80c11552) (w 0x3063f5801914fe 0xb72104c47b09a9 0xac418bc6c3184a 0xfe40a38e2c86bf)) (q (w 0x165e15882dc8847 0x21c434bc7030d39 0x205655f83ac8d3b 0x279a413c37d1885) (w 0x12242b984eb003a 0x16fc2e28cad1432 0x355c68786830d12 0x2052427c3810c62))))))) (q (q (q (q (q (q (w 0xb4434e4851882e 0x1c0c3a68c788d3b 0x21c4429c74d0382 0x1a7434186891432) (w 0x2a8c168884f1426 0x3043f5801914fe 0x1b7c1a4830c8183 0x1cf43be87a70dc6)) (q (w 0x13c234ec7c30f82 0x28623f5c703096e 0x24ea427c56b0ae6 0x260451589a3012e) (w 0x8fc12582330492 0x35da00cc0190182 0x25e1f88403088a 0x286c3ec882d14c5))) (q (q (w 0x21ce03280c194be 0x16fc6a482ff0065 0x286c3ec8a630f3a 0x1941688a5f10e6) (w 0x21d60c18afe90e7 0x16c443bc52f0935 0x1409a88798b5e 0x222e3d387be910f)) (q (w 0x1d34446c79314b5 0x22c245ccbb3111f 0x22e453148d7801a 0x22e60328a030fb2) (w 0x21845d9834d1a75 0x1f6453188d985fe 0x2f8c380888c921f 0x2d2c60149e780ca)))) (q (q (q (w 0x235a55fc61f0c5a 0x2d2c32c80070016 0x2afc6eb811d1806 0x297c3d186830d12) (w 0x279c52987d914c6 0x19450182d118be 0x6443988b90d1a 0xb2a439c0651436)) (q (w 0x2ab41d98755030a 0x298a45cc3810fa2 0xe0443a48d78fb2 0x2afe3d1878893cf) (w 0x1e7438085bb0d72 0x3043ec8a630f36 0x286c52f8a030702 0x2bd63ec8a728183))) (q (q (w 0x33940cd4afb905a 0x9fc08786c3164b 0x2a9c04b8c090742 0x20b204bc3811306) (w 0x25c5b3cbb30e4e 0x36b45378afa812f 0x302461382a295f7 0x36a43ec809697eb)) (q (w 0x25e37a8afb08ee 0x2a4c41687d9152d 0x1cf43df4097812e 0x173a57dc30d1776) (w 0x1340c34c158b1e 0x221c615c5c90b8e 0x2852620c5870baa 0x342374c438fb2))))) (q (q (q (q (w 0x19643c480070016 0x1ae41c187530c8a 0x357c3d18bb30676 0x1f647198a150da6) (w 0x25c6d4896d1422 0x39243f34cad8032 0x32b2672cdf71b9a 0x6346208a051802)) (q (w 0x6443980c1012e 0x16c423984d4995b 0x11b440b81491142 0x5440c084a10332) (w 0x175444385c90b8e 0x23646214d338b0e 0x30404b8cad1422 0x2ef204bc01910e6))) (q (q (w 0x205c0a187e31c46 0x5f415481991176 0x2ab41d98151030a 0x30a45b74c438702) (w 0x28a43158da7021e 0x20b45164cad8702 0x25bc6218a29195a 0x36b450e8bdd1b52)) (q (w 0x25c51189fd0dea 0x25e00c88730182 0x1ae455687c70f11 0x1e7438085bb0b7e) (w 0x1e22060c3810f36 0x1e7439587290b76 0x712060c3810182 0x1c24d47c78016)))) (q (q (q (w 0x310e2d785b10a5e 0x1a2457186590415 0x28542038a110d06 0x30046d4896d0fb2) (w 0x3044fe8dad140a 0x25e4398019012e 0xeb41588d3314b5 0x131c3a987d1082e)) (q (w 0x171c5f186e90e02 0x6341d48c410302 0x5440cc881110c6 0x82e2c385d50b92) (w 0x1d343e5877d0dc1 0xac45358cad8e02 0x204443183ad0552 0x34f620f815b0332))) (q (q (w 0x2efc3e5877d0dbd 0x32b63808cad0e9a 0xfc46aec4491aed 0x236457a4db18806) (w 0x82c69e899514de 0x34cc620420b8032 0x288c50d8a1d0dea 0x21cc00c818d0416)) (q (w 0x235a105c0970752 0x264a620c41710c2 0x310440a815b121e 0x297c6568a5b0562) (w 0x3106580859e921f 0x15742b08dc710d9 0x228416f8df10852 0x204c40b8b010fc6)))))) (q (q (q (q (q (w 0x37c2699c4770dea 0xd7c45284af0aba 0x114414184151b72 0x36fc6d988991092) (w 0x34cc0cc83131c92 0x106423b86f5082b 0x11446dc4d33883a 0x26ea05cc0b911ea)) (q (w 0x34f613d835f195a 0x23dc521874b0da9 0x38dc44d8cad0fa2 0x2e469e8d3308d2) (w 0x2e623b86f5082e 0x2a7c54d88d91339 0x2e94229474b995a 0x1f643c9874a9137))) (q (q (w 0x2e605c881502b6 0x116613d845904f9 0x1fe4214828305c1 0x15742578893112e) (w 0x1f8c4508df109aa 0x10641d58199102e 0xac437a847708b2 0x204a1d5c2af0556)) (q (w 0xcec0cc861f0fe6 0x1d2c54f8a9b02b6 0xac43ec833b995a 0x2e648784770172) (w 0x266c3a5c15b1029 0x218446c84170ff3 0x224e54987d9152e 0x224c1588cad151d)))) (q (q (q (w 0x289205cc0190172 0x1892449ccad0f26 0x2d5c34e87a5097a 0x18ac51684071696) (w 0x1a763808a290c3e 0x6410580b91125 0x265205cc09710e6 0x114463f420b8d1a)) (q (w 0x161c2ea85b1021e 0x82a449c41f0416 0x224c40a815b1b5a 0x2f8c529489388e6) (w 0x224e44986e90dea 0x16ba44bc68d1b09 0x367a47bc5870baa 0x20645fc81990942))) (q (q (w 0xb7c6dc8841114a 0x82c37a85870baa 0xea420f8451112e 0x225e346899288a3) (w 0x43c2d8887711ed 0x2fe4452881b0336 0x15342638003112e 0x2f8c2e587010942)) (q (w 0x56c10585870baa 0x224c228881502a2 0x1a344cd420b8032 0x114243bc41f08a3) (w 0x82c43b881502b6 0x1c045ed82fa8417 0xac46d68a6b08a3 0x82e00c820b0552))))) (q (q (q (q (w 0x641058dad1439 0x82e05c809710e6 0x12bc31088c117f1 0x224e23b889909f6) (w 0x1d2a487c68d133d 0x1a344c7474b883e 0x106420e8414931f 0x105623b86f508b2)) (q (w 0x23b416f8e270d7d 0x37c4452889d1086 0x11dc37a84f50aba 0x1584472869e933f) (w 0x2fe444988a10c52 0x226423b8893895e 0x20540af8903133e 0x2e963f182dc933f))) (q (q (w 0x36fc3f78817050e 0x20540aa815f133e 0x11643ec84150f26 0x4420aac4770dea) (w 0xf4c1f3411185a6 0x444170845304fe 0x23b4472869f0c3e 0x227445088851086)) (q (w 0x13d42ae8df1114a 0x224c37a84770fb2 0x36fc08788991206 0x11dc37a84590336) (w 0x5541d582af0562 0x136434d85988223 0x205c58088a102ab 0x11dc37a81111026)))) (q (q (q (w 0x225c487898f0cda 0x296a088c7d90cce 0x1bd40aa42d388a2 0x2c0445082d308ee) (w 0x204c40b82a90562 0x107c0ad8199102a 0x114454741118222 0x56c40a82a90562)) (q (w 0x44443b868d1336 0x1a743f941118032 0x6644098793144a 0x36a44b78e3f02b6) (w 0x2e4105811117ba 0x25e4398019012e 0x2e643488190321 0xb7c088c83f0331))) (q (q (w 0x82e16583b682ab 0x375a169c6311405 0x18ac62f8c03023a 0x32f45318d0504ca) (w 0x297c34a82ff07ee 0x33d41688cb305a6 0x264a1d5c79b1b5a 0x105c21d881502b6)) (q (w 0x1a541fb837308b6 0xeac16982b114be 0x25c3cd870114b6 0x18c450242d38032) (w 0x1d9c1fc845a8757 0x105645c87d112da 0x22746de85631be1 0x18ac3f98cbd08a3)))))))) (q (q (q (q (q (q (q (w 0x10bc50882f9061a 0x36a420a84350872 0x1ba422682d108ee 0x18c4505441580ca) (w 0x204a1d5c3ab082a 0x38b4087819b1882 0x157e1b9855e882b 0x1e6c3808dad0755)) (q (w 0x10ec71488148757 0xfdc1b9845b082e 0x29bc53586950562 0x21ce39587ca8d3b) (w 0x18ac13f8d1d1b4d 0x21de4ce89a506be 0xac43f9862b0675 0x56c0cc88151026))) (q (q (w 0x1ba434a82ff10ee 0x105c21d879b0e02 0x1c0434e855f08b6 0x21ca19dcdad0f36) (w 0x331419d48738e4e 0x1a5219dc87305a2 0x1a7423b833b07ee 0x36b43cd870100ca)) (q (w 0x10ec3fc433b90e6 0xfdc1b9845b082e 0xcec54782b10d2a 0x1943cd870110e6) (w 0x6404b82d30756 0xcee3c98a0285a7 0xeae3808a5b0182 0x114234ec0c11409)))) (q (q (q (w 0x157c31584630fe6 0x331420a8a1105f2 0x11dc6d4844d05a2 0x25fc6a942f980ca) (w 0xbe41fc83f712da 0xbe603284771b52 0x1a7417c80c11415 0x16fc3cd86e91b5a)) (q (w 0x1e4c53542f98f3a 0x1fcc3158a9e882b 0x66440a88130562 0x2aca228c87702b6) (w 0x10ec228869d85fe 0x1fe62af845b082e 0x1efc346841708a1 0x1cac39387250f9a))) (q (q (w 0x11461688cc50ff2 0x43c3fcc7810745 0x1d546d387cd04fe 0xc343158ab306be) (w 0xfdc5db897d12fe 0x36a422883f907d6 0x2a3a1afc06508ee 0xbe420a835f0f26)) (q (w 0x1c043748dad0756 0xb4c00c80970f36 0xb4e0f5814c812f 0x285217cc75b0fa1) (w 0x238434f435f8c56 0x1e4c4f389fc8757 0x263471f8cad144a 0x248220ac2330496))))) (q (q (q (q (w 0x35a44d08965191a 0x21de1be846288a3 0x8cc11f822508a1 0x6404b84150492) (w 0x12c425c80da812f 0xe946be81ee81b7 0x11461b480ee882b 0x13ca449c58715ad)) (q (w 0x127c27748b98912 0x1ca435c48e596a2 0x13c401084e88d73 0x25fe24f84e8921f) (w 0xe824cfc1350b61 0x15d427549a19b42 0x2c7a2bac0770912 0x6404b8b518bbe))) (q (q (w 0x12e40c285cc812f 0x2f6e2c7846e976f 0x1f325f2c75317c9 0x1f645404c038eaa) (w 0x1cec3298ace98bf 0x32363cd801898ff 0x2ef4614818b1599 0x11243e6418b8702)) (q (w 0x317c50f4d058eaa 0x35645fa4d1d812e 0x2c5c3af87cc9a67 0x341457d8bbb0882) (w 0x281c158874b132e 0x34743d182ff1a66 0x29f4168870114f2 0x295464680650496)))) (q (q (q (w 0x347600c8097143e 0xe8269ec4431a11 0x287a6c2c14707e2 0x1c645d74d9f8fb2) (w 0x368606180e8975f 0x34cc3df832b1811 0x3472699c7a31ab2 0x643cd80190e32)) (q (w 0x62c09a81889a3b 0x355c68782130096 0x32ec3ce85fb0c62 0xb44349818d0702) (w 0x3474646871914fa 0x281a0c5c0970032 0x29e40c58d1d8f26 0x6404b8c8d0e02))) (q (q (w 0x62e38c85fa8033 0xb52646c899095d 0x1cbc35f42d580c2 0x14c424d4db388ea) (w 0x23cc5b885989b73 0x36fe22283b29b7b 0x1d343ba4dc7856e 0x372e15b83b29b93)) (q (w 0xa2a6ebc6830b8d 0x1c0c36f428b8636 0x1c146c74ddd8e9a 0x1b7c5df86e09b1f) (w 0x378e2a784c69bc3 0x171426246d78dae 0x76a6f2c04d0a9a 0x178c3ce4def820a)))))) (q (q (q (q (q (w 0x1994280865e9bef 0x3c400d80b28cbf 0x15a435940b381de 0x35a6fdc67f0ccb) (w 0x132a022c555008a 0xfdc6574dfd8a9a 0x17d43ce4caf9566 0x383639a87bc9bff)) (q (w 0x6c40a780090115 0x35ca707ccff035a 0x5dc0d64d73886a 0x38563a681c09c27) (w 0x2c4a70bc47709a9 0x1dea589c5dd02e2 0x1040d74e198e6e 0x5dc2e44e1d876e))) (q (q (w 0x116c3b18b169c3f 0x388662387551ad6 0xb2a711c73d0f85 0x389e02783490dba) (w 0x172a714c0730365 0x11ba715c17716fa 0x15342634e3380de 0x172c71bc5c91c6b)) (q (w 0x2acc22e4e398b1e 0x1d3436f4e3b997a 0x1f8444484829c7b 0xe8c61482a28907) (w 0x390605180f29113 0x391639c829b0d95 0x1f2a463c477118d 0x1adc3654e478ebe)))) (q (q (q (w 0x231467e86c29c97 0x31c19e80e89c9b 0x35161a68d449ca3 0x2ab2729c5870b95) (w 0x3b26b2c3811aca 0x9d40228189007e 0x388272ac2130b7e 0x11dc6d14e578d3a)) (q (w 0x396625385b89b47 0x1d6c72dcd6f1a1d 0x12c1654e5d858a 0x398615483b89cbf) (w 0x398e37d86b71bc1 0x16b218dc31b1c35 0xd0c65b4e658b0e 0x94421d845d0fa2))) (q (q (w 0x35145f34e6797da 0x39a65b787d10f9e 0x116a735c47716c9 0x122c2d64e6d86ce) (w 0x10ac5a94e6f8bca 0x39ce19e82ca9ce3 0x1f0a738ce711811 0x15f43bd4e758c92)) (q (w 0x39e6673859e9cef 0x2ee26cdc2711b35 0x6147294e7b8806 0x39fe23b85a29cfb) (w 0x856109821503e1 0x15a633b85690d59 0x1764740c57d0d65 0x116c34c8d0a9d07))))) (q (q (q (q (w 0x11741e58b529a17 0x1adc3c443cb88c6 0x147628e885e9d0b 0xa42d74e878726) (w 0x8fc6d44e898b5a 0x3a2e6d281949b53 0x3a3608e823f0c5a 0x1aba747c26f0d5d)) (q (w 0x1e45d14e9184c6 0xe841c281c49747 0x46c0ca4e93874e 0x3a5e12581949d2b) (w 0x3a6608e862d0b45 0x2c7a74dc795146d 0x2d6c1c94e9d8bee 0x3a863aa87d09d3f))) (q (q (w 0x1ab2572c5e915c9 0x27fa751c57d0bb2 0x3a9e5258ea58f1e 0x3aa60a2848d0b69) (w 0x28d2755c5830d61 0x12cc36f4a3580f6 0x175c5684ead8eb2 0x2ac0f24eaf8b0e)) (q (w 0x3ace33e87d09d63 0x1c2324eb58ea6 0xf2c1d34465801a 0x3ade09383928797) (w 0x1f0a75cc32b0541 0x2140d74ebb8802 0x3afe3ac86e69d7b 0x1f02760c6790d5d)))) (q (q (q (w 0x122c2d84ec38802 0x3b1e1e281d69d8b 0x3b2625b857d121d 0x1f42765c6810fa1) (w 0x25fa766c7530d1e 0xffc3df497f921e 0x2e1a767c7430f46 0x178c74d4ed18f46)) (q (w 0x3b561e98ae29da7 0x1aca76bc7a31a09 0x1fdc47a4ed98ade 0x17242a685ca9db7) (w 0x3b7e2ea85c89dbb 0x1e72289c5130b5d 0x12f455d4ee18bde 0x3a943ce8a4a9dc7))) (q (q (w 0x3b9e3c98a429dcb 0x3b9a774c7530fa1 0x9a43584eeb995a 0x3bbe32385b49ddb) (w 0x1aca74dc5db1d35 0x1342e44ef184b6 0x12fc2e64ef38b8e 0x161c2ea8ef29deb)) (q (w 0x3be65ab84989def 0x1e6277dc6b71c79 0x12c2e54efd8bb6 0x3c062bb86b49dff) (w 0x167a781c2530d5d 0x3782782c4670246 0x1d347314f078e9a 0x3c2e38d879a9e13))))))) (q (q (q (q (q (q (w 0x3c3639a873b0935 0x37b62c385d31bd9 0x2d3a787c4bf0b9d 0x3c462c385d70276) (w 0x117a789c56b09e5 0x187c57147638ec6 0x3c5e25d84ee9e2b 0x13aa78cc77f1de5)) (q (w 0x3a0a78dc571090e 0xde43bd4f1d8cf2 0x3c8639a8ace9e3f 0x3c8e0a0848b0b69) (w 0x4b41c2858f0219 0xd8c1674f2582d6 0x2a793c2f705e6 0x1ab256acad516f2))) (q (q (w 0x162c2d74b798cf2 0x119600584649e53 0x1182445c7351115 0x291c2324f2b9566) (w 0x3cb619f877688cb 0x2b5277ac1751de9 0x1bc0ba84b91e36 0x3c6e2c58ec495ab)) (q (w 0x3cbe33987a90c39 0x3cc62a4854b0fa1 0x1ef2799cef308d9 0x9bc3594f358efe) (w 0x3ce63808ee69e6f 0x3b9a778c6811de1 0x3bca773c9ff19a2 0x3a6c4ff4f3b8b1a)))) (q (q (q (w 0x3a6e7528a4b1dca 0x27fa752c58f1615 0x2d4451b8ee58f2a 0x3cfe3d18d189e7b) (w 0x3b9a7a0c7190f35 0x3ca769c9ff1da6 0x3d0e2bd8ee7814a 0x48c7828c35032d)) (q (w 0x1e4c7848a429e0b 0x28ec4ff8ee50032 0x3a6e769894d1d36 0x3c140ad898f1dd5) (w 0x2f8c5198e9b13ca 0x28bc0328ee5146e 0x27fc769894d1e7a 0x27224c7c9ff1e72))) (q (q (w 0x263e753898f1e16 0x1de24ffc753188d 0x122c2744e9b8ad6 0x3a9e258856b0e1e) (w 0x1c82769c7570ee5 0x1bc0d54ee585a2 0x3bae26385c68357 0x3c8a782cf310eed)) (q (w 0x10e46014f238bda 0x3cf63d18c029e73 0x2d1e0a085d7168d 0x1722732c48b1cc9) (w 0x1e0c3644f458b1a 0x293c21a8e209e8f 0x291c3ed87d5142e 0x3d2e3d18cb09e93))))) (q (q (q (q (w 0x2b1a7a4cf49131d 0x3ae43644f4d8e9a 0x3d3e3c18eb98d9a 0x33da7a8c2bf05e5) (w 0x38542af8379070e 0x263c523843508c2 0x3c6e0978f1a9ea7 0x1b4270ec1731c39)) (q (w 0x9bc7a94f558e72 0x2bfc3c087ce9ea7 0x32745214f57888e 0x3d663c68a4b0f22) (w 0x292a7adc4350771 0x3d6451b8f491bee 0x3d246ff8a3a9e93 0x1f5c7a98a169eb3))) (q (q (w 0x3d645258f491476 0x19343a387bc9ea7 0x1634430846516de 0x353469a8679097a) (w 0x290c0bb85dd0f46 0x291c3c6878b146e 0x292c7a48a3b131e 0x19242d644659eb2)) (q (w 0x291e3248ace8e8f 0x11967a98465149d 0xe8a7a4c2bf076d 0x10c7154f538282) (w 0x4b41d14e2b8082 0x19f423e4f59852a 0x20de41b82b49ebb 0xeea7afc7390d95)))) (q (q (q (w 0xa545de4f61888e 0x3d963c88a8e9ec7 0x14c424f4f6794ee 0x2b0a7b4c4e9121e) (w 0x15b45f24ac38246 0x344594be589fa 0x3dae537800b000e 0xfc4686c4411a19)) (q (w 0xdd41b4830d17ce 0x17242618bda9edb 0x2940f84bdb8b9a 0x1c346364f6f8c9e) (w 0xa541c1839e9ee3 0x2c8e1b08b229ee7 0xfd43a883630ee5 0xd8c17a4f758f86))) (q (q (w 0x10c2654f778576 0x3de627484f30a9e 0x3dee01485ab093d 0x278a7bec5e70f31) (w 0x474091896f1696 0x3e0601582a09eff 0xe8a7c1c6b71481 0x24827c2c381028e)) (q (w 0x2ec27c3c24d0472 0x9746b44bb18496 0x45c09487ee9ad3 0x2c00688fc9f13) (w 0x311a7c5c95f000e 0xf041864f8d96de 0x3e3e3e087bd065e 0x375a74ac2271d29)))))) (q (q (q (q (q (w 0x17742e64dd78b1a 0x1bfc7c14f9182ee 0x2c563238b148dff 0x103618083070819) (w 0x269c00c8c8f136d 0x5f443d8d430526 0xe045de89b5030a 0x3e4e25085b89f07)) (q (w 0x3e561d080fd10f5 0xadc5dd8f97984e 0x26f45568d650766 0x4f46a14f998702) (w 0x2dbc1468d329f37 0x26f42228bbb073e 0xf346b14f9d8702 0xafc186887b0d72))) (q (q (w 0xe044de828d057a 0x3e766448f9c9ac7 0x3e644de8c891a65 0x50c43d4f999f3a) (w 0x8f44c2896702fe 0x26da7cec0fd0462 0x11dc31589b1199e 0x204c580859f0b3a)) (q (w 0x2dbc73d89b9032a 0x50c4d9887b1aca 0x3e644e089bd028e 0x3e7407e810f02a2) (w 0x3e861468b6e9f3f 0x1e742f387d9136d 0x3f40c68003029a 0x3e8e7cc89c11f3e)))) (q (q (q (w 0x32164098b011909 0x5244d98fa5832a 0x3e7c4b38fa310f6 0x270408780fd1f3a) (w 0x11627cec1511f32 0x269c4dc806508ee 0x116637487090df6 0x26c422c87911375)) (q (w 0x321c2f889b51366 0x11663cd879d191e 0x16542fd85b71f05 0x1e747ce8459031a) (w 0x36b43c889b488b3 0x116626684591366 0x26c422c87011375 0x9f222cc79b0e32))) (q (q (w 0x129c55a427d907e 0x16fc7344f8380ca 0x1e444da879d137a 0x304c1fb82c51376) (w 0x11644d68381137a 0x343c1c0804b1f2e 0x116622c89ad0702 0x66a6e5c4311b95)) (q (w 0x26c413ec06504fa 0x1e6c3748f978e32 0x8f40878f0b134e 0xfc44d6896718ee) (w 0x35247cc89bd1826 0x3e7622c8aad0702 0x26c213ec10f04f9 0x9f6374827d0e32))))) (q (q (q (q (w 0x2d4c43d83291ac1 0x248c21e8131061a 0x8f4123898512ce 0x248e4de82250462) (w 0x9f6172827d134d 0x1e6a172c2951ac5 0xe7c1db892304fa 0xe047ce83a1184e)) (q (w 0x9f622c8aad1a92 0x118c37482251f2d 0x9f44d68e710f36 0xe7c08782e5134e) (w 0xedc7ce8c270742 0x26f422c8aad1a92 0x68465d427d8702 0x26dc3ec89ad1aae))) (q (q (w 0x27044de879d0bea 0x9f613e89431f32 0x26b2172c1770b95 0x174c44944598fae) (w 0x248e3ea89b69127 0x1b0a4b3c6791f21 0x9ee13d898588ee 0x9f46b0c7d7137d)) (q (w 0x39c64d08f949ac7 0xb147cac78b1375 0x9f44df89bd1826 0x358c4d683811a1e) (w 0xe04687804b1ce2 0x358e6b189ad1aae 0x37e414682eb1a15 0x358c4e089bd07f6)))) (q (q (q (w 0xbac3ed89ac85d7 0xca175c27d137e 0x35646a382ff1a32 0xce3d18381137a) (w 0xbae1758d631382 0x1e344da86791059 0x270413e89bf137a 0xbae17589b71ac6)) (q (w 0x116660984591381 0xa5418686b91815 0x1162416c9bd051a 0x10fc186839f080a) (w 0x35244de8103105a 0xe041db82bf155a 0x268222cc27d137e 0xbdc21f830d0642))) (q (q (w 0x116443d8293003a 0xedc6a48aad057a 0x11661758381137a 0x20b6149801d05e5) (w 0x21ec01f8fa105e5 0xbac4de83b1105a 0x1f5c4e042eb81fa 0xecc15f8f9490f7)) (q (w 0x26fc1c0845905d6 0x10c45b642eb84fa 0x26f45dd887a88b3 0x62213ec27d137e) (w 0xe8243dc2bd020a 0x371c175838104fa 0x304c1d0427d8702 0x26b41758381137a)))))))))) (q (q (q (w 0x9f44d68dcb04fa 0xb14669427d8702 0x26f61628dbe85d7 0x3c2605c72d0d81) (w 0x26a669c58304da 0x9f40194d0b8d6e 0x9f602f819a8067 0x27026dfce2b0361)) (q (w 0x2c5a019cd630066 0x19e44304d638e76 0x39c63c789aa9b8f 0x26ea7cbc7870745) (w 0x1c263c9879b0e12 0x3e662c385d31d89 0x25a7cec28d05dd 0x1c243cd89a70df6))) (q (q (w 0x37dc4a187931376 0xcc4d58795136a 0x26dc2ed8cd0812f 0x1e4c4da89bb012e) (w 0x25e01989ab0f2a 0x20ea384c5310931 0x18ac2ce4f9f9462 0x25c3c789be9f43)) (w 0x19c0331356 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(12,8412530502476195242009),(25,1482787),(26,8781695141208057897161),(29,124824173590529663033212935),(34,1004398385019674767),(77,127008761372873),(89,515044718053547161499015979150),(91,7121267469050297368606),(92,11474018942780788867080),(93,139102650818719),(94,15503966398),(96,9187505492032373579957),(109,70730204196258027646017668),(113,990910129817288852),(122,127558852821158),(123,1004420926617862174),(125,1878051627853291597),(127,837758051981418645),(136,1337586683192983560),(140,10330320812410021150725),(170,257506036793998641153001570312),(197,75264229462674642682151064),(199,104465887043750),(213,65289410570967669760229511),(223,99135754491495030974652441),(224,130857588760753),(226,108312969494662),(230,9224371956933029240979),(239,240186059803931909357631078412),(242,544759509646406076895413289100),(249,66497856896837421320347796),(258,10330505466592283009044),(259,65893578449967793822720146),(260,99135754586070623149162501),(261,69519986937908557700579462),(266,67405731727066671241920652),(317,13134550210373489336355),(318,10330361346455935025169),(325,10773389459995748507652),(345,17614360195764927671581866039235985412),(346,10847144912193109417990),(352,571997214337965579348380541060),(361,66800973678358627643179140),(362,99135754568056224505602065),(363,10921215611965601529864),(364,8560262138234951237713),(370,7969961829224420925593),(373,8781695141208258961583),(380,127008492732591),(381,127558852591782),(382,100617462005910),(383,16980025517),(392,1878058225996537901),(393,10330424401798990340103),(395,31435797858550565071781896),(397,37480722203628425615786021),(412,8634103167071704154212),(413,109963377434696),(421,1878058225996693540),(431,9297978721614351212598),(440,8633945524590527905937),(455,227799103071321209012989624332),(459,11363757328497979400212),(469,15348127970173423058976),(478,139102986404019),(479,1950092727538901018),(485,70729281737444505093890196),(499,9335043396581295685780),(500,137454457438398),(504,1053946228801650845),(506,1139539361270186141),(518,1135012671898681519),(519,1135012671898681500),(521,1135011022027219100),(522,4624854909797813294788254985568404),(529,959372835784401053),(530,89464348029139843910148101),(531,269902968788186869195566759980),(532,122105418783587037975224354),(534,8634089642526913167519),(539,8006751685094735937600),(552,7674633752568625479820),(556,869295345141883030),(562,1253443),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(574,16980361423),(576,11953868503918762827780),(577,2028429149014349121198275170451460),(588,954875284611965060),(589,1026932878649892996),(590,1026937276696404100),(591,1026937276964839556),(598,16980435134),(599,12027736550504854511622),(610,963883583378350214),(611,1035941177416278150),(612,1035945575462789254),(613,1035945575865442438),(637,15053020595190753755202),(639,112709740839044),(642,113809252466820),(645,120406322233476),(647,8634116662475879710870),(649,623989487689483388551901184148),(653,138551350992993),(654,1391629878721429524),(656,105565331071040),(658,127007083511974),(673,16980304079),(674,1044962122311065775),(687,128655813984433),(690,626466575771410442761209708709),(692,8302025743849005637833),(698,7969916788280344584325),(703,68010047252095123510665352),(713,981902380739747986),(715,89464348038150891455676424),(717,240188780772708476631948460052),(771,7932955736241568268447),(772,12986944727088527310875),(773,5030552625516973389041000359534712),(786,981897982156210240),(792,122058744193205),(796,981902380337037398),(815,1135030266232471708),(818,8302034751047723458720),(822,1135029716073283614),(834,9150589481488032718968),(842,128657760198828),(843,1040453574143320232),(844,869298094457880751),(846,1139539361538760885),(860,15436906723),(862,130857119236286),(875,1076488417469587590),(895,1040457421293019305),(900,1067469673342738564),(911,136903694819497),(920,1116998269093740641),(921,1639378441399271468),(931,9335065929974743187652),(932,1135037413527748780),(933,19647073881740212246355976),(945,8818611126460476784800),(975,136904567357641),(995,70730204155725630730969234),(1008,14351864145614343290884),(1009,3481897),(1010,14352044302795457003554),(1011,14647012050793696116740),(1012,227806659853984634505198206984),(1013,8523368657784785150088),(1014,14942159955973048942596),(1015,15089733908562725355524),(1016,7748447747163028619411),(1017,229254349103172),(1018,3514653),(1019,3547445),(1020,138000857333908),(1021,28412966809682178847457288),(1025,3350797),(1026,614085362838499057492575682680),(1027,65289853518031810517598355),(1028,1013428127148458119),(1029,3481873),(1030,3514641),(1031,7969961829224622252167),(1034,18740379517029239962648584),(1036,3514649),(1037,3547417),(1039,3416349),(1041,74961370777937882721083512),(1042,3547421),(1043,869299194304913553),(1046,8560104494653659848837),(1048,3252517),(1049,999917329072046230),(1051,14647174191377277050886),(1054,3449129),(1055,2433305),(1057,3547433),(1058,14352044320389790793794),(1059,14499618272979467206722),(1060,14610298719827390726178),(1061,10367538587771379154952),(1062,14905446625006743552034),(1063,1117012568382709880),(1064,57728237199601030846922760),(1065,1053969320156668097),(1066,9335169515514481582200),(1067,2109610781212800197153784948989960),(1068,2531609),(1069,3449141),(1072,16980361406),(1073,3383607),(1075,3449143),(1077,3547447),(1078,14942340130748496445506),(1079,1860038329325281306),(1080,136354877866039),(1081,1925342),(1082,118209782366367),(1083,106115489857681),(1084,68916741670855888258367620),(1085,529893651406141811864989008023),(1090,3547457),(1091,68916741670855888258637971),(1092,8412530547011919970436),(1093,139103590383803),(1094,126457259556919),(1095,131405061881911),(1097,968391031363379333),(1098,139104127295679),(1099,1004420927825969182),(1101,10957658747848140128288),(1103,3449161),(1104,3481929),(1105,3514697),(1107,3318097),(1108,80273342496875),(1109,14610298737421724516418),(1110,756685010740740136),(1111,1026900988382969956),(1112,900800198816596040),(1113,954843394345042004),(1114,12433582936723997425730),(1116,70125667467949770584162437),(1117,864771401797632064),(1120,180875837481028),(1121,1535796199658586172),(1123,32644834507276464907952164),(1125,3383639),(1129,1134987379439861884),(1130,963850593599782998),(1131,1135017063770292289),(1132,1139539363484835999),(1134,819735405523927094),(1138,574473094970082794893887996036),(1139,3514721),(1140,1035908187637710950),(1142,3416421),(1143,3121509),(1144,309515538334565622554674102301),(1147,1121517267924459668),(1150,684627416702812184),(1154,1008886589873487968),(1155,810728206269186100),(1156,657604719426961424),(1157,9224227824150620070042),(1158,9335043413626075128008),(1159,8560262142083443769477),(1160,3416445),(1161,1387164214124421140),(1162,1873515038850056200),(1164,1139534415280119956),(1169,123153691910179),(1173,8523409190730717143175),(1191,107598382910851808959569961),(1203,1013428126947401881),(1208,1387164214594281513),(1215,574473094970082798742581878982),(1218,13134550210373489336356),(1223,1491011),(1224,711649014467035166),(1231,7969952822025031950483),(1232,103366241173637),(1239,8449581680390435315848),(1246,127005875388591),(1253,8449622214436684636296),(1267,118209782390943),(1279,16980238526),(1280,1878056573977665577),(1292,1117012568181407864),(1304,1878060425221546020),(1306,8449622214435878936709),(1308,887309742174822532),(1310,9150409303414520447096),(1312,8560329705973257527465),(1314,1071984270032773325),(1315,139104060448981),(1316,1053966022829768839),(1318,1116972980930379896),(1320,1139548160584810669),(1365,99517413433477),(1366,104465887043734),(1367,846776247090651269),(1368,6383316631413488566420),(1369,128655814025388),(1370,3579060201952221798408),(1371,12618009843414641926169),(1372,1387155418501259289),(1373,972895731106570438),(1374,12654934852911363571720),(1375,139103389237426),(1376,1071984270166614182),(1377,84628017489329076144701465),(1378,9298289522221348257940),(1379,15973728467),(1380,1031423831812767891),(1381,12654610563498200170504),(1382,1053942930065424534),(1383,16980476124),(1384,972895731106177177),(1385,56826191963905616159858828),(1386,579425157690738635072842440839),(1387,7969952822025367494789),(1388,1387141674135953433),(1389,981885336094474395),(1390,1062970470419103796),(1391,977347095474798616),(1392,977347096280104984),(1393,16980345020),(1394,8302025742199402438809),(1395,9150310206077084893214),(1396,11400380605617169367072),(1397,127558852673712),(1398,1013431976714764489),(1399,139102986444981),(1400,139102986346669),(1401,977365238222061640),(1402,1135023660840157249),(1403,16779108542),(1404,139103724642487),(1405,9335178529859219923118),(1406,100616455315606),(1407,100617260621974),(1408,3416405),(1409,12581116359116990316576),(1410,1139538264443338948),(1411,8707894651363880632489),(1412,7084351412871190749207),(1413,8523368657784919367830),(1414,2793757),(1415,106114684543129),(1416,2048751176627934643020101264220165),(1417,1013428127752511641),(1418,8302007727800893153481),(1419,16980476092),(1420,8191327264457543041159),(1421,972895730502197383),(1422,160950945671151468505186172948),(1423,16711876809),(1424,9261116804849248575636),(1425,1053948428160475305),(1426,1607802660835196936),(1427,8117540287063462060180),(1428,106115489931424),(1429,1013430876934578336),(1430,68009641365164960433545370),(1431,139103590645948),(1432,139104060145843),(1433,2150158270771006118241827568320546),(1434,131407344517292),(1435,16040542380),(1436,118760678555720),(1437,824256599686299783),(1438,103366241001619),(1439,117110606307475),(1440,106115624304809),(1441,968384434159108228),(1442,846776247359185044),(1443,990910129817165977),(1444,869295344739147911),(1445,1139548159443640477),(1446,9335106464568734785710),(1447,9335025395928627650708),(1448,16711868617),(1449,1053947328648847525),(1450,3416373),(1451,139101979771037),(1452,154485410668564),(1453,2793781),(1454,187470289600532),(1455,382843355278901268),(1456,977365239832690760),(1457,2924885),(1458,3837377677627759034388),(1459,139103120580789),(1460,139102516584605),(1461,1139510223473713300),(1462,855784546259771542),(1463,128655679742124),(1464,3514709),(1465,9297843613625530097688),(1466,7895931627206777421888),(1467,1044941227764777096),(1468,1013430876934693072),(1469,8302007728899599098006),(1470,116010759012502),(1471,9335065933273479381197),(1472,139104999669853),(1473,1013428677374107801),(1474,8302007721203017785480),(1475,1139548159779184797),(1476,70730462455180858096132256),(1477,106115624149152),(1478,1139538263033618601),(1479,7969862734086948462728),(1480,703187724824897537175839735820),(1481,1071984266475577509),(1482,1139511323186667668),(1483,905329639316308104),(1484,1139516820409262233),(1485,8302007728900404797638),(1486,7969952819276588228756),(1487,869298093920936096),(1488,2531625),(1489,7969754636151019479173),(1490,15680200859556904206344),(1491,8560320698775009566884),(1492,1017933926403367090),(1493,8560262140434176311432),(1494,8560262144832491298952),(1495,16711852233),(1496,711652310518341665),(1497,16980492510),(1498,5608458756888971116553),(1499,8191327264457543311495),(1500,1031427681043259565),(1501,1139539361270243502),(1502,100617461989524),(1503,136904701436071),(1504,12581147876616525348872),(1505,62871706505693199774892168),(1506,13134550210372348321833),(1507,8633900484744352809108),(1508,1126024165750956215),(1509,1139511323186667667),(1510,89464348029142593159110694),(1511,1053942930132549804),(1512,1139511323186667653),(1513,1139534965237235890),(1514,1531277205324603421),(1515,13134536684180303421481),(1516,1053948427959009437),(1517,8523395679932774531204),(1518,8412616123095850721344),(1519,8781695134059420057773),(1520,130857454665901),(1521,136904768676053),(1522,9298212983021070196943),(1523,16845750444),(1524,1071984268556165296),(1525,972895731307806868),(1526,1053948427489239197),(1527,1531279404817883209),(1528,810733700538114069),(1529,106115489980583),(1530,8412562074958963245224),(1531,76171108339870595208839340),(1532,99135643779503741924089881),(1533,10330361346455935041553),(1534,1017933926738911410),(1535,8412616116498780954676),(1536,8412616117598292582454),(1537,16778772655),(1538,129757875667113),(1539,1026937276696404133),(1540,103366375415972),(1541,1603411766451937316),(1542,8634116660276118233255),(1543,1387155418031357977),(1544,99135754459968184181399577),(1545,1053948428361834670),(1546,999917328065020051),(1547,990912328638914717),(1548,1261083214357930004),(1549,1139538264443338916),(1550,851279296895164548),(1551,2924873),(1552,1071986469257322701),(1553,7379400237759766667285),(1554,2924841),(1555,103366375415941),(1556,99517749108884),(1557,549710667370013839713662861458),(1558,71334187369106840803901585),(1559,756683907134595081),(1560,9335097462319832473764),(1561,864776896871931929),(1562,2793753),(1563,1540314091997552710),(1564,3394583733124747935764),(1565,154487558414356),(1566,1387155418031349785),(1567,186930197921877),(1568,229253879201812),(1569,4746648413806832134428326526255252),(1570,574472489769213077312093102117),(1571,16980492478),(1572,1955517018993661739016),(1573,8560320698775009263749),(1574,10330505466592283009046),(1575,89464237222577360865640456),(1576,62870636653085369849487502),(1577,232759024215768019143231741974),(1578,84930433299070833855250452),(1579,1481701871268839432),(1580,7379409246058533036055),(1581,7674624745369370738828),(1582,8449599696438547349637),(1583,1135024760351801409),(1584,89464237222577360865640473),(1585,1126024165952250003),(1586,64383048328718116948459667),(1587,8523260544995784310824),(1588,37782658488106155097006109),(1589,136904768659609),(1590,136904768675993),(1591,999917878962200726),(1592,53199193175658590463164552),(1593,9298023808193998979227),(1594,113260906021007),(1595,76169411045732989051043988),(1596,130857454641328),(1597,113260906135695),(1598,1337586683192967176),(1599,16980287693),(1600,89464347903039054343880729),(1601,6715317451105014849557),(1602,1265580220472336404),(1603,16711950549),(1604,2040037),(1605,9335106469516872687776),(1606,15053002578593220976646),(1607,16711950551),(1608,1062975419295621284),(1609,76473192193778621430956192),(1610,1053948427422236832),(1611,62870636662092569238446216),(1612,17613853160286055090968586459025743899),(1613,227806659411078104409348145160),(1614,2040039),(1615,963857191877664901),(1616,1076488969305669804),(1617,25692182563632427506515976),(1618,1013430327178879174),(1619,972895730301067411),(1620,1531279404348022804),(1621,9150553435095270719608),(1622,16711999710),(1623,8633945526239661129876),(1624,1126023616330735799),(1625,900799093062967305),(1626,869298644079460476),(1627,1053948428361777309),(1628,137454054523039),(1629,1053948427959181472),(1630,106115020202144),(1631,27808429941757935089778696),(1632,102767107283366575700705300),(1633,136904567431369),(1634,1026924081684324520),(1635,1013416031648350365),(1636,109413689344135),(1637,74960337616136971368841336),(1638,8560302678878136598664),(1639,16711950537),(1640,16711999704),(1641,8301827550826086908040),(1642,7969745628951496278151),(1643,7969808689242353901701),(1644,139102650876063),(1645,8633945521841279074461),(1646,1130533264211607716),(1647,8302025743848334500000),(1648,9335065929974206242976),(1649,136904970149960),(1650,8052809884763821792955880461033497),(1651,1535786853541388356),(1652,703177750965524787600768081940),(1653,1053948428294553759),(1654,1013431976446255264),(1655,8302007728900270194847),(1656,1013428677844263072),(1657,8302021240249377882269),(1658,1121524414547656776),(1659,69520245214845787398537369),(1660,1071983720075149383),(1661,9224421502574499651762),(1662,3481957),(1663,972865490711134341),(1664,972894630654935133),(1665,869295345343258784),(1666,16778649759),(1667,138001327235220),(1668,1040435979809603759),(1669,127008962699465),(1670,9224218816401206665373),(1671,106115154460838),(1672,1013431976379195542),(1673,103366240837765),(1674,819750800968704151),(1675,105014636109975),(1676,139105000005820),(1677,8302003195060381991048),(1678,117659958829142),(1679,841874186793285181288087486549),(1680,564567155771003225575670390932),(1681,7969952822025031950489),(1682,1071983718196297894),(1683,124807187701924),(1684,16779108574),(1685,124806717800596),(1686,968391031027835033),(1687,137451705606319),(1688,1071982620496699568),(1689,9335106468966445785256),(1690,1013428677844189334),(1691,99135754491495030840434705),(1692,1040432131183132807),(1693,1053964370273730719),(1694,1040432131183337631),(1695,9224227821401236897926),(1696,9298023808193663434908),(1697,1031423832416747653),(1698,131403921899695),(1699,139100503294127),(1700,100617462079638),(1701,76473819410093227761827990),(1702,1013428677844287638),(1703,1017928977191755954),(1704,869295345141809302),(1705,1053942930266751126),(1706,8301827554674377588872),(1707,106115154485398),(1708,1139539361270259893),(1709,130854635815084),(1710,122057536143519),(1711,9335052405979909374110),(1712,136347830984739),(1713,16980222140),(1714,104465887043719),(1715,9335065929974743187604),(1716,123709488111775),(1717,1139539361538744494),(1718,1531292598487392285),(1719,15973466291),(1720,1071984270167023814),(1721,1139539361538695328),(1722,7969952822021810364549),(1723,14899724460),(1724,100617461948569),(1725,9298185943824139460677),(1726,125355601207437),(1727,824258248953725061),(1728,1013431976714764495),(1729,123709823844559),(1730,8634035592734449189021),(1731,9298185943824139755625),(1732,1053969318680010888),(1733,127005606879398),(1734,8781695141208057634985),(1735,127008761110697),(1736,127008962437289),(1737,1391671665465532452),(1738,1139540462392541341),(1739,106114684674208),(1740,869295345209041056),(1741,9335106467317849448593),(1742,453139858071396603970599354503),(1743,963875881762955350),(1744,53198639737299335484866695),(1745,102762421323924269040902169),(1746,1265562078530797588),(1747,27808430103891370167140360),(1748,3579051193653321211912),(1749,229252201357332),(1750,16711868629),(1751,9335079442970970595496),(1752,8634076129529343238301),(1753,13134644787616005333065),(1754,10404368998033204142103),(1755,1130522268155822230),(1756,1067478469435760772),(1757,968373436358566035),(1758,196269000269892),(1759,65289927183388373549236359),(1760,968380035039117471),(1761,968380035039142047),(1762,74961333785352945877303326),(1763,139103322169534),(1764,1062977070912110768),(1765,869295345343258793),(1766,10330559504839942021139),(1767,1116998823278739486),(1768,9150589481488167305336),(1769,9335169512215812751480),(1770,229254349103124),(1771,120411020517574),(1772,139102986404027),(1773,139102650900639),(1774,127008761258182),(1775,10330424396851120906248),(1776,1121527164670107874),(1777,1076486768202145926),(1778,122608969900183),(1779,8117540287063797440669),(1780,9335169512214873211000),(1781,972895731106570441),(1782,1139528917520589001),(1783,981886983952621719),(1784,812120101569144593535388164121),(1785,62871559003799854209179781),(1786,869298093987987615),(1787,16711868569),(1788,1139516820879220900),(1789,8302007724501753921695),(1790,1035950524204638342),(1791,16711950489),(1792,7969961827575153287318),(1793,9150553421901131186296),(1794,7121258459652959666300),(1795,16980082861),(1796,869298093987979409),(1797,1139516820879220884),(1798,139105000005852),(1799,35893456252259126297394106196317880464),(1800,139103120580767),(1801,7969961814378463568020),(1802,128658364178609),(1803,99135754586077220420763656),(1804,1044961021591658672),(1805,37480722203628425615786028),(1806,7969817696441138839687),(1807,8191327264458147291289),(1808,139103925969086),(1809,139102986404013),(1810,262462633281657466569179283472),(1811,131404995559591),(1812,7969714099905478402181),(1813,7969961814377993674887),(1814,103366375415956),(1815,999917329072070806),(1816,16980435166),(1817,7785431306752970793092),(1818,1035950523265114246),(1819,569517707998579934010404946054),(1820,69521204589664901186871430),(1821,1053948428294725792),(1822,127558852821190),(1823,1004420927289032734),(1824,62870636653085369849487496),(1825,9335052405979707080734),(1826,1044961022799421613),(1827,137454860181726),(1828,10330559509787811454981),(1829,1062977070912282788),(1830,1535784654316535844),(1831,106115490046128),(1832,52896666541324006669254792),(1833,972895731307823254),(1834,2497987030166251831632300418811723147241472140),(1835,139103925969077),(1836,12618036868861838041110),(1837,1071962826938441894),(1838,1040437629546848431),(1839,1035923583082487959),(1840,104465886789671),(1841,136905171460325),(1842,8449599696438682099913),(1843,1053964371548692637),(1844,1053964370877759660),(1845,3837377677628094578708),(1846,106115624304815),(1847,8449622216635707965641),(1848,12214804515),(1849,1035925232349929606),(1850,1139540463198052540),(1851,1062977070509400240),(1852,3984965149813551693844),(1853,1031424932129906845),(1854,7969961830873688367239),(1855,12544240884268099248148),(1856,1013431976446206112),(1857,1013431976379097248),(1858,1126026915805282482),(1859,2213847997219260776468),(1860,990910679573217413),(1861,27808430103891370167156756),(1862,3579051193653321211926),(1863,8302034753247350628505),(1864,8302034753247350333593),(1865,887312492832915590),(1866,10330415389101976133654),(1867,10330613566177009647636),(1868,12544222866020157857817),(1869,1071984268556181680),(1870,16711753881),(1871,187470759501844),(1872,14899724463),(1873,1013431976714756297),(1874,8523368657784314970259),(1875,8449581681490282537161),(1876,8117540287063193264261),(1877,1013431976714305681),(1878,1044962122311262409),(1879,118211795476633),(1880,4462669916623847844076646281920645),(1881,130856984895678),(1882,15101190334),(1883,1387155418501259293),(1884,70126147164355531113824388),(1885,1139540462862344349),(1886,7969898756286629200020),(1887,1040455772629680294),(1888,1013430876934693024),(1889,1139548159443738781),(1890,8449581680390569533588),(1891,981888633220071579),(1892,70126220946839223790018693),(1893,130856984756383),(1894,13893091487),(1895,139103590424749),(1896,139103321890973),(1897,1062977069301235887),(1898,16980344893),(1899,16979976351),(1900,8302034751047723122833),(1901,2924853),(1902,972895731106570390),(1903,9187478466036428849302),(1904,16711852185),(1905,1040450275608510671),(1906,9150634525732254580777),(1907,62871706577752443885592712),(1908,14899863742),(1909,569519521424225367597751271558),(1910,8302034753246813757597),(1911,8302007727800557535380),(1912,1013428677374107793),(1913,999917878962176135),(1914,8191327264457945718919),(1915,1121518367436087431),(1916,76472380410940788137238660),(1917,127558852845766),(1918,136904768757975),(1919,7969961829224420794503),(1920,1013430876934611104),(1921,8302034753247350349981),(1922,1071986467579347120),(1923,136904768807138),(1924,16711999717),(1925,2039977),(1926,1139541011276013700),(1927,8191322758109539254407),(1928,1139528917520195737),(1929,8560262141533687939208),(1930,16980082781),(1931,70126220906298579530875015),(1932,1130525566757953671),(1933,8449581680389965160595),(1934,123709488177312),(1935,1062977069368484009),(1936,16980418780),(1937,8449599694788474871961),(1938,968373436022988947),(1939,70126183859670450447646854),(1940,990910679572709523),(1941,1053948427489345696),(1942,1071986467646464175),(1943,1013430877135978650),(1944,14027448510),(1945,67103352950441143683924100),(1946,139104060408019),(1947,8302034751047790502041),(1948,16778797231),(1949,999919528296767623),(1950,16980099247),(1951,16980418748),(1952,2040009),(1953,7563957791726800871560),(1954,999919528296767638),(1955,1062977070777917636),(1956,1040432131183288470),(1957,1139534415212847287),(1958,15503966419),(1959,70126147096801536703266948),(1960,8560329682331811217544),(1961,959366238378950809),(1962,1044961020786090148),(1963,122058072907926),(1964,8449424035159406223507),(1965,106115154362518),(1966,16980385999),(1967,1044961022799356068),(1968,824256599485046934),(1969,1031424932129874068),(1970,126459138834519),(1971,126459139768420),(1972,586853704731496090487578239174),(1973,981901280825409620),(1974,8633891475346074869905),(1975,68009641239055374371422353),(1976,136904567349401),(1977,1031427681311695017),(1978,626468995135880870838242975901),(1979,1044962118888398984),(1980,591805464962424588981524570308),(1981,1026942224767164565),(1982,136904768757973),(1983,626473225859560463716573192213),(1984,887308094182588581),(1985,31133418915280303409061913),(1986,959367338091905181),(1987,711647912471830561),(1988,123615801299355078483943430),(1989,981897982155882520),(1990,1139541563313414316),(1991,9335178529861501706414),(1992,8302034750497363517593),(1993,1540340480276619286),(1994,15436029987),(1995,116010624778388),(1996,1031442526463664276),(1997,1031423832416788613),(1998,8560104498502420471974),(1999,1337628469937086500),(2000,1531292599292960788),(2002,37782067953580825005703188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756146,get4 s2756146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201a04bc74d17ed 0xfac7b948078b16 0x3e8e11d819a9ee7 0x38ec65e8c951825) (w 0x38ee21a8b8a992b 0x3e9e370854f0989 0x3a6a7d4c48b0b65 0xa3c17b4e9b8ea6)) (q (w 0x17cc2be8b829f57 0x3ebe1c383b29f5b 0x26b27d8c5f10f31 0x2caa57cc7db15f2) (w 0x1fdc1c84b2b8be6 0x6a404285f89f67 0x2d8c5f74fb5835a 0x3ede32887c096c7))) (q (q (w 0x1ad27dcc7551ad5 0x179435a4fbb8a92 0x32744dd4fbd8afa 0x3efe3c689bf0f22) (w 0x3c1a7e0cb5b0b39 0x1bd413d4f078e02 0x26ce6d689b284f7 0xce0198c3d1351)) (q (w 0x1fdc0198df71285 0x26e44d8827b11ea 0x26d43cd870d0e32 0x26cc78589a71f7e) (w 0xee2019cfbf136a 0x98c760427b8862 0x269e0b58ea49287 0x1e2c4d58af91375)))) (q (q (q (w 0x26dc01989bf0f1e 0x26ae01584989353 0x26c639d85770ef5 0x1f2c4d9c74d1f29) (w 0x26d401989bf0cf2 0x26a64d487a31f7e 0xe5442f8b7117a9 0x160c35949b7824e)) (q (w 0x17446b349b984da 0x10045ab49bb8b0e 0x26a64d489c095f3 0x27064d480331ac1) (w 0x3cec3e5874d098d 0x26cc3e84c3d9bae 0x39c24d9c033137e 0x26d433c89b3086a))) (q (q (w 0x26fc4e089ad1f7e 0x26fc4d489230066 0x11944a640338066 0x11610c804488cb) (w 0x3b7a10cc52f1ef5 0x174c73249238b0e 0x26a62f68f1a929b 0x272a4d3c5e1134d)) (q (w 0x17cc49549ad8bca 0x26ce1be8e089257 0x3dda4dac5f31469 0x99c7b749bf8e0a) (w 0x272e2e98ea69383 0x2b12486c6411219 0x2471c4a358f46 0x2b562f08ad4958b))))) (q (q (q (q (w 0x2f922b4c5d90ad1 0xc1604be58a12 0x358637a8df08583 0x2f62411c5d31045) (w 0x4945884df184c2 0x2c463828f74824b 0x3d62704c6a71ca9 0x162c4434e39870a)) (q (w 0xb0603882c0910f 0x3ea281c50310a5 0x111472e40fb8a2a 0x214e0d08e088a2b) (w 0x3826277802911c9 0x39564ee80711499 0xb4a72ec28d1bf1 0x13ea169c0030012))) (q (q (w 0x1f1a732c6210c52 0x2ed44a847c7801a 0x2f042cc4bb59966 0x120a752c4771ce3) (w 0xdd43bd44838066 0xe62760c73d1d4f 0xf4c2ce8edf96b6 0x3c6e3de87bf0c3e)) (q (w 0x199c33588d91319 0x94c0ed4f599452 0xa8c0fb81f9000a 0x1e045b54f6f9afa) (w 0x43c08e8f7f12de 0x3dd66ff8a2096d7 0x4745b5865112dd 0x2dae5108f751296)))) (q (q (q (w 0x3dd63d286451695 0x101c5978f0b1b5d 0x37dc00c894a9eef 0x28944e38791143e) (w 0x1e6c38d87010e1a 0x3dfe35c87889ef7 0x3ddc3288f7b1441 0x159c45389009eef)) (q (w 0x1afc28b82830e66 0x33f411d8d610d86 0x1944628da71142 0x37fc4a549019b46) (w 0x19743498b6b1202 0x1ebc27e85070a7a 0x271c3748f7712de 0x1c645ee8a1b0e36))) (q (q (w 0x187c3868a23143a 0xb5404c81de8a7b 0x19340de8a211866 0x240c31287e11006) (w 0x386c399860511f6 0x14fc25582870506 0x2fe436186bf0a2e 0x23144508cfd1ac2)) (q (w 0x37dc4a58da3023a 0x187c29e8791143e 0x3ddc4b787af142e 0x286c38d89c70dd2) (w 0x1c645ee8701144a 0xcc3868a23143a 0x1afc3968ace837b 0x368c46281df99fa)))))) (q (q (q (q (q (w 0x1e4450f8df71296 0x77c4628cc08a2f 0x6f428b862d16d6 0x3ddc4b78a1d17ba) (w 0x288c3808a250dd2 0x6f638c8a1b0e1a 0x287a0efc5310f85 0x16a46d745179b5a)) (q (w 0x2f1c6a4879d1776 0x26340a8816313fa 0x30cc7ac8ab50ff6 0x3ddc5148c871442) (w 0x1c340de8517094e 0x286c0328701144a 0x252c38d89c70e32 0x26aa0dec1bd1dc2))) (q (q (w 0x6f43cd45178a5e 0x167c7c48e64837b 0x1b0a29ec03317de 0x17fa302c3951db6) (w 0x200e35786b10afa 0x1e34480c7911539 0xce654983389207 0x35da5b5c63d0c9a)) (q (w 0x2ecc3aa832f1f1e 0x1ef439d83390ce6 0x2a4c7ae8b6b15c6 0x17943564b6b8f46) (w 0x17744dc4bc78afa 0xc0a74c338cf2 0x16342e74cc18012 0x38a609e8e289eb3)))) (q (q (q (w 0x3dde0b5812d0359 0x32527bdc37905d9 0x1e3c5034f95954e 0x29fa7e1c78d1f7f) (w 0x3f0c5098fc58f2a 0x248412189649f8f 0x8b411b891e9f93 0x1c9c65042379f92)) (q (w 0x1c0068908923f 0x1aba49cc9390016 0x19e42e74ca19f76 0x15dc32786b09f77) (w 0x3f2e2e887469f93 0x221a7e6c43b1971 0x1732564c1351592 0x32927e7c03f0086))) (q (q (w 0x15bc0034fd1896e 0x1e0c2d94fd38af2 0x3f5e11881989fab 0xcc64c4fd982ba) (w 0xace01982b29933 0x23f0c0330fc1 0xcc3f740018066 0x1f9e01987e68fdf)) (q (w 0x21323f6c0330fd9 0xcc424484d8066 0x1f9601987e49093 0x10a2599c0331665) (w 0xcc71244298066 0x33960198ce49c4b 0x1a42019c0331f11 0x156c3bd4f898c1a))))) (q (q (q (q (w 0x25842eb8a7e9fb7 0x17542f789549fbb 0x178c4a94fdd9fba 0x4dc5264fdf94ca) (w 0x3f747ef4fe18256 0x2b041db4fdf8f2e 0x29dc14289d09fc7 0x298c2b1893c9fcb)) (q (w 0xcac18f8774927b 0x19c3f087fc8eeb 0x293403681b080cf 0x24123fecba3147a) (w 0x2a2400680070016 0x1cec2b987709747 0x3fa63f784fa9fcf 0x3fae32c86451f15))) (q (q (w 0x3fb62ae84a309a1 0x3e2a663ccb7198d 0x1a54623860d0aa6 0xfec58b8aef0a6a) (w 0x3fbe17f895f0d3a 0x3e2a7f8c26508bd 0x5f42e44ff38cfa 0x1cd43bd4ff58b1e)) (q (w 0x77e29781de9fef 0x1efc3e187a50cb9 0x3ee67dc8c469ff3 0x3fee17a801f05dd) (w 0x25927fec7810f79 0x25d27ffc22f0476 0x1ad2800c1230236 0x7e2801c26f0bba)))) (q (q (q (w 0x762802c331065e 0xed2085c10b0c32 0x31ba30cc78702ee 0x131c2e6500782ee) (w 0xa74368500997b6 0xc04183840aa017 0xed415b8bcea01b 0x2dbc3e94bcf8772)) (q (w 0x3ade1ee8eb6a01f 0x3782808c4351421 0x404e39487270e02 0x404c551878f2021) (w 0x405602184c4a023 0x1b8280bc78d14f9 0xa1417050198df2 0x407633c8872a037))) (q (q (w 0x5dc1db501f9512 0x21cc21d8690a043 0x29f2811c50d0a12 0x1e2c54d50258f22) (w 0x6c407e81b2a04f 0x28463c98a10a053 0x40468088a9b086a 0xeb2815c22f0335)) (q (w 0x40be158902d82b6 0x662818cc8f1511 0x48c0cb5033845e 0x1c9c39587cca06b) (w 0x161c7755011a022 0x397c1da50379dee 0x129c6294e5f8766 0x217c40c8e9498a7))))))) (q (q (q (q (q (q (w 0x40ee13886b4a073 0xa141708ba10721 0xeec2508c36a07b 0xa424c4c378dce) (w 0x1c9439587bca07f 0x1b2c7c086c8a083 0x410e09b81a89f03 0x6ba66ac04b19a9)) (q (w 0x1dc2822c16b025e 0x1c9c6f050478b06 0x5dc0d850498e52 0x1c943939046a097) (w 0x4044184830506fe 0x411e3ed8a88860b 0x28a48248aa3060a 0x1f6c5144305a022))) (q (q (w 0x407e80f9049a022 0x405c18287011546 0xc1618287011546 0x413622586811511) (w 0xc12827c64b0d61 0x1c9c6c650518e0a 0x1f6c5514d8d8e52 0x3f2e2c38fcaa0a7)) (q (w 0x415632485871d11 0x1b825becb7d0b91 0x1ca4393804f20a2 0x407c3d08aa2a0af) (w 0x131443985bd20a2 0x1b9280fc50920ae 0x1b7a372c72720a2 0x1ca439386e505ce)))) (q (q (q (w 0x41343e642e7860a 0x1cac5df8aa30fb6 0x28a418583090e4e 0x1c0c6c688732022) (w 0x1b8418282e7203e 0x1c9c173901f0e06 0xc1681382e78e52 0xc16182879b1545)) (q (w 0x2f12372d041154d 0x18ac372472988ee 0x284454d46e58c3e 0x37dc348487385ce) (w 0x1f342868509088e 0x2846393872b0f96 0x2844225868d2049 0x1a4c1738a9b0616))) (q (q (w 0x1f2c18490110f9a 0x27da184c7270e56 0xb8434882850182 0x2204439883d088e) (w 0x1a4c1a9850d0a12 0x2a9a185c0651526 0x114c1e987d9162e 0xd4c392824b0616)) (q (w 0xc2e20b90111452 0x1f2c185830912bd 0x1c9c395870d0f9a 0x28a482983050dd2) (w 0x338c8294309a022 0xc148088a290612 0x412438d8aa28613 0xc16182830913b6))))) (q (q (q (q (w 0x4092184c4471971 0x407480b430ba03a 0xc141858a888a13 0x369a173c2e71536) (w 0x6403289f70246 0xc1654984770496 0x3bfa185c1770771 0x13c263450d809e)) (q (w 0x28463c88a9a90e7 0xb9c39287270ee5 0x2efe6fb9024954f 0x1c9c39590230f99) (w 0x1ca2395c6930b6e 0x6444e89f711da 0x1ddc4ed855b1ac2 0x175452f8a6f0e36))) (q (q (w 0x257c3958a7d16a2 0x1c94393879d177e 0x1aec55386e905ce 0x2842173d0131536) (w 0x323c392ca7d2026 0x2a4a173c2e71512 0xb9e55382e70e1a 0x1342393c1231b55)) (q (w 0x276a395c6bf183e 0x257a4edcaa70e36 0x338c37283051bee 0xb9c51489db0b6e) (w 0x1c343928dad14de 0xb9e3929031154e 0xc1608784731a01 0x369a372c049098d)))) (q (q (q (w 0x4044514472588ee 0x1b0c14586be92bf 0x276e0898fe88517 0x27de23b86270b31) (w 0xb82508c7ed0851 0x159a141c28306b2 0x5e46324359916a 0x2a8a45ac58b0712)) (q (w 0x257c82382e70a12 0x1f9a173c2e71546 0x1fba284c849055e 0x11824afc15702c2) (w 0x194475d4a298866 0x29be0a28c5c94bf 0x410a53ec5830eed 0x17143734a8980f2))) (q (q (w 0x2a6e2f08ebc9527 0x3ada551c711054d 0x4a43f34aa78fee 0x31763408e10977f) (w 0x88402383470595 0x1a041298f61088e 0x96c3408eaa98cb 0x154406184ca9973)) (q (w 0x1f42671c4ed01e2 0x34063a68681088e 0x26326c6c4470959 0x36ae51089fd18ba) (w 0xad277fc3fb1b5d 0xad616e82e1066e 0x404631f864f0c49 0x382c6fc80270299)))))) (q (q (q (q (q (w 0x405e0258d0ea027 0x35f413483cb03dd 0xb9c35d83f9074e 0x40761fd84628797) (w 0x2662721ce4313f9 0x117280fc25104d2 0xf741cc5023886a 0x128c27d5025850a)) (q (w 0x55c4af8483204f 0x1172234c46902c2 0x120e21d82510802 0xa261ed82890731) (w 0x255c49f8ed112c5 0x35e44cc495f928e 0xb9c6a94ed19412 0x1c0c2be84e89aa7))) (q (q (w 0x41062148452a063 0x234a821c4031a41 0x4e45ca504780de 0x20de41b8848972b) (w 0x258a824c7db13c5 0xed27f7c9471fde 0x355c50a504d886a 0x352e1738d4aa0a3)) (q (w 0xc32829c2c70dc5 0xb9c1da842b0862 0x416617e8a14a0af 0x212241ac8350569) (w 0x9bc80e505b86ae 0xa041ed8398a03b 0x15f438784e8a0bb 0x1be477d505f8be6)))) (q (q (q (w 0x2a0c62e899aa0c3 0x98c59550639416 0x25b420089fca0cb 0x3e361738f8ca0cf) (w 0x22aa5b7c2e716dd 0x416a834c6350c4e 0x19444bd505b86b6 0x1c3c368506b9506)) (q (w 0x1944790506d8e6a 0x41c61ec8390a0df 0x106e20d84211091 0x3caa210c8a70acd) (w 0xf0459a48a785ce 0x41b41938d771766 0x2cd617387a31a32 0x2182740c5f31d01))) (q (q (w 0x282c5118f2b886a 0x1adc3a69018a0e7 0x41d621a87cea033 0x41de254805909a9) (w 0x255a83cc54f0ee1 0x1df43644ed19da2 0x41f637c86c8a0f7 0xb9c1378caf08b9)) (q (w 0x42063a182a0a0ff 0x2aca83ec6b720f9 0xb9c1864ab385ce 0x2e261738b88861b) (w 0x2fb2287c2e70a1d 0xb9c5fb4bed85ce 0xfd617383f497ef 0x304a1f8c2e707e1))))) (q (q (q (q (w 0xb9c65b4c1385ce 0x322e1738c8a996f 0x33aa66dc2e719b5 0xb9c65d4ceb85ce) (w 0x2d4e1738b529977 0x35aa216c2e70859 0xb9c5dd4d6b85ce 0x34ee1738d3a9777)) (q (w 0x2b326acc2e71ab1 0xb9c6c44acd85ce 0x1e17380069b13 0xdc2649c2e71925) (w 0xb9c5a6437185ce 0x2e173800a969b 0x2922006c2e70019 0xb9c46c4a4985ce))) (q (q (w 0x70617381c091b3 0x310a57dc2e715f5 0xb9c34a4c4385ce 0x36c61738db08d2b) (w 0x32ba6c2c2e71b09 0xb9c72b4caf85ce 0x38861738e209caf 0x34ca2afc2e70abd)) (q (w 0xb9c64a4d3385ce 0x1a76173869c992b 0x35ca70ac2e71c29 0xb9c5ec4d7385ce) (w 0x36e17380da97b3 0x2b52734c2e71cd1 0xb9c7334ad585ce 0x366e1738d9a9ccf)))) (q (q (q (w 0x3e3a6f8c2e71be1 0xb9c5914f8f85ce 0x2c461738b109647 0x3f4a7b6c2e71ed9) (w 0xb9c3e34fd385ce 0x25e17380968f8f 0x331a5e7c2e7179d 0xb9c8074cc785ce)) (q (w 0x30361738c0ca01f 0x2a92173c2e71f71 0x10ec05e4fb98faa 0x59e0b388d2a107) (w 0x241a768ced113dd 0x35e44b24907800e 0x1074426508592da 0x421e6b5845c883b))) (q (q (w 0x4226003800d11b9 0x422e1c08d590741 0x234a846c25b1d55 0x1d645d9508f801a) (w 0x3400588e8a123 0x112469d5093800e 0xbea84acaf110c2 0xd8465b50978e0a)) (q (w 0x9a421a846108ba 0x426e5808beea133 0x118423183f71565 0x304c559845ca13b) (w 0x427684e836106d6 0x427e042871d1999 0x15f466682190d59 0x9744b250a18e3a)))))))) (q (q (q (q (q (q (q (w 0x34c280fd01f12f2 0xadc60950a38eaa 0x340058906a14b 0x1c441488f5e920f) (w 0x1c441488f549ebf 0x5be0b78f569eab 0x2c8a7abcb6f1aed 0x3445650a787de)) (q (w 0x2c8c23048ad800e 0x2ca41ff83ef1566 0x10ac59150a984de 0x3662855c46308ba) (w 0x42ac1f78d6b1646 0x42b66828d3a9b33 0x357a857c4491d41 0x1d845d950b18706))) (q (q (w 0x21ea859c6b10f86 0xe1c1e883b3041e 0x423a107cbcf061a 0xc3243dc0070016) (w 0x42d6224908f8882 0x42de4ab812313dd 0x2e1a85cc7551775 0x1b42683c4071a0e)) (q (w 0x427a85dc7110e6a 0x17cc850509f8be6 0x42f63c889d6a143 0x251a5b5cb6b1505) (w 0x42fe5f8893f024e 0x252a859c3f52165 0x1f5c51050c18fae 0x39ee73d9042a187)))) (q (q (q (w 0x11145b783f11689 0x410e11a891c968b 0x6ba862cd5915c5 0x42ca863c0850be6) (w 0x42ce3d187cf088a 0x43261b1836f0619 0x2f9a865c15d1d29 0xa5460450cd86d6)) (q (w 0x110c21e830ca19f 0x9a420090aaa1a3 0x429e8538a28a1a7 0x428604290a1218d) (w 0x83a7f7cfef1295 0x10d422d836106d6 0xde4173845a841f 0x153c3e5436b886a))) (q (q (w 0x311c2a98690a1ab 0x2dbc5e750d790c2 0x43668648e9a979f 0x436e343868f0c49) (w 0x3a86ec28d1811 0x437e003800d0016 0x2522870c3270f85 0x433422d4c839906)) (q (w 0xadc84e8c13041e 0x42761c084351a1e 0x13cc026870b0995 0x433633e86a909d6) (w 0x23f2871c75b188d 0x439649f81310286 0x1de2873c3811675 0x2c22874c57d0e3a))))) (q (q (q (q (w 0x2de0ae8151016e 0x2b3a584c26f1ae5 0x1dca875c651200a 0x43b6382874d06de) (w 0x4222456c00b1159 0x10ac18650898016 0xde422d869921df 0x290234cce5d07f6)) (q (w 0x29067a487850e0a 0x42aa878c3811e91 0x43445b650a7a14e 0x429a855c4051776) (w 0x10c487750a784ba 0xae403682eca1df 0xbb455182f48573 0x6ae2f981aa9547))) (q (q (w 0x43ce08a81210fdd 0x41ea87ac56d0d61 0x41ee70687110e6a 0xfd44d883431fcd) (w 0x3fec15382ee9fcf 0x43de1348bd89ff7 0x42ce32882632165 0x230a875d0eb179d)) (q (w 0x230e6b6863707ca 0x43e60bf81791499 0x25827d3cfa70dc5 0x38b287dc981023a) (w 0x2d141d982b707e2 0xc845b750fd8702 0x13aa87fc3b305da 0x354a880c5710912)))) (q (q (q (w 0x32744f95103947a 0x372c60951058f22 0x43761f890dc9b97 0x440e14682932205) (w 0x4b451e8b3b1499 0xe046e54b3b827a 0x405680a82f49b97 0xee259dc3811675)) (q (w 0xbcc19f8e5501fa 0xb4438b882d05de 0x2eec15b82951ec6 0x2aa454a8a61219e) (w 0x441e1488c309ec7 0x2862884c7510dc1 0x3f242b6910b8c7e 0x2862886c6b30d5e))) (q (q (w 0x3432887c56f0af2 0x2862686c30d17ce 0x444633e86730c9e 0x99c2c1910d0d6a) (w 0x445611e8fa4a227 0x286288bc5830d69 0x26fc48051198cfe 0x446e33f90f4937f)) (q (w 0x1eec1b187570eed 0x8f461c511d9776 0x258488fc98121f6 0x448e0368a4ca243) (w 0x2602892c6871431 0x2d2e30f862d1696 0x44864c0862d2241 0x234a61fcb01187d)))))) (q (q (q (q (q (w 0xe9a893c07900da 0x1b0a894c13907e2 0x43cc27d4dbd9b7a 0x1b2c014870889f7) (w 0x18ac61c47098d9a 0x44b63c889f2a257 0x2862673cce70b31 0x1f4431f912f8ea6)) (q (w 0x662898c8031f92 0x99c755484b9096 0x2ecc1a68f8e9d57 0x357469d513390c2) (w 0x2aa459d908a9abb 0x34ac6c78902a26b 0x25843c68b3b2206 0x363e785878d1426))) (q (q (w 0xecc22290dd16dd 0x4c40a18a4d057a 0x18dc4c090dda1fa 0x268a87ec3810f1a) (w 0x44de0a8815d15fe 0x43763c6838121b9 0x14489ccd891205 0x260487d823d197e)) (q (w 0x4274515913721ba 0x1e340c685b721fa 0xfc4df50dd8702 0x29343d38d4b061a) (w 0x2bc45e88bcb170e 0xbbc3828900937f 0xa547358a949797 0x432415b8bcb04fe)))) (q (q (q (w 0x2f2e3c683f31776 0x1f040a680fd1a95 0x2f461c08e2d1342 0x5440ae90ab1345) (w 0x64c51888129cd7 0x39dc13f80510e5a 0x298438e82ef05ea 0xadc7358bcb1ec6)) (q (w 0x2f441f98bbb2192 0x26fc4c090fb047a 0x2aa40c6859515e2 0x434c5e843f38f1a) (w 0x28aa4dfc3fb1cba 0x6342ca89bf07e6 0x302a1f9c78d1552 0x352c46287bf19fa))) (q (q (w 0xa340a680fd0b3a 0x30244d08a9504fe 0xe042ca90cf1c5a 0x15b488e49bfa1f6) (w 0x18f43268a19137e 0x2aa41f9861f0ca2 0x1e345098a8b21ba 0xfce6c78f0b031a)) (q (w 0x2cec8818dcb074d 0x28c689a87d91456 0x28c43ec909d1455 0x2dbc68690d695e3) (w 0x2d2c3e089bf0c1a 0x1e8c6ac8b6705fe 0x28c41c086931a8e 0x1e342db8af11552))))) (q (q (q (q (w 0xfcc785878d1426 0x187c5b143f38f2a 0x28c6327910a937f 0x44c4518844121b1) (w 0x1c7434082531006 0x1cdc24386d095e3 0x19cc33e8a189677 0x2f2e34791249697)) (q (w 0x1e725e8c7b10d7d 0x44144fc4c0b8bf6 0xff43aa8bf69b1f 0xfcc6c74dcb996e) (w 0x303488443f38f1a 0x432480a4c0d861a 0x29041c38ac10a9e 0x284a520c2bf1e92))) (q (q (w 0x5b40b34e5d8f2a 0x13cc2a384ca82cf 0x91c49d416d89de 0x3d8e2b88a189cd7) (w 0x11b280ac2bf1201 0x2d6c75b509d9992 0x42ae19e82ce96b7 0x2932869c7150f31)) (q (w 0x1e489c50d98712 0x1e344b0878d147a 0x5be340816ea1bb 0xe241db878d2029) (w 0x44e403c806d149a 0x1e344b090dd0f1a 0x43f62db8fc6a1bb 0x15b450c50dda1ba)))) (q (q (q (w 0x442e3ec8aa8a207 0xeea88ec5771431 0x364454e44438886 0x1c9c40951258f22) (w 0x24ec1239131832a 0xf7c88a89812226 0x16dc26685ff0246 0x44da889c595031a)) (q (w 0x1a0422387cf0f02 0x284c889815d1346 0x1e3454583f30f2a 0x268c1188e86a227) (w 0x165488a898115e2 0x48c0c683df0b6e 0x39da88aca611516 0x26041b788c30e5a))) (q (q (w 0x1a042238af11aee 0x58c0ae8a131346 0x444c530871d222a 0x6341f985b70b2a) (w 0x4374554878d1516 0x28ac3ec878d1456 0x2402461c78d1552 0x1184559832f21da)) (q (w 0x1e344b0826f08c6 0x158c58150dd86f2 0x9ac4c0893b17aa 0x3f1a581c22504c2) (w 0x19ac58191139c76 0x2a2c3158b0f1346 0x1e344b085b721ba 0x9545144b0386f2))))))) (q (q (q (q (q (q (w 0x21489c8fc69453 0x25842db8b0314c2 0x1e3455483f30f1a 0x28c47804b039186) (w 0x443433a867f1432 0x4436117893aa1bb 0x1a043e8874d1201 0x89c61c51158876)) (q (w 0x44de4c091358c6e 0x32fa889c5b72225 0x260449d863700c2 0x444c112826904e2) (w 0x1e3488a89a302ba 0xf4c55c51138246 0x135a88ac3791bea 0x18240c98ea508d2))) (q (q (w 0x158c16a80950122 0xf940f181e100c2 0x94412c89811276 0x1fdc40d9115044a) (w 0x231445088c9104a 0x48c2ce8b0111c2 0xfcc8898a8b0c56 0x133c34f40958f1a)) (q (w 0x19ac1198ab7197e 0x238404a89a302ba 0x167445f8b011196 0x1e348898a8b0c56) (w 0x35b204ac3f30246 0x44544c0885f16e2 0x16dc2ca825d15e2 0x1f2422f4469831a)))) (q (q (q (w 0x1d545188cb71006 0x6342db8595226e 0x133e0ae83790246 0x8941348fa51301) (w 0x11a44d1815d099e 0xde409190e91d36 0x199c7ab44698e3a 0x37c17b869f064e)) (q (w 0x15cc3bd44cf80a2 0x88c1978bcb0c13 0x133c0c98151179e 0x6d422d841301aa) (w 0xf945c881e11692 0x2b0c4c0893b1426 0x4454112825104b2 0x1fdc40d838d0876))) (q (q (w 0x238474d88c9104a 0x18ac091859d1602 0xde455484691516 0x14416c40d58e3a) (w 0x2adc65f869f0942 0x268c0ae866b0466 0x2c0446588e101aa 0x17f4315859d117e)) (q (w 0x298438e84691516 0x2aa42db8595012a 0x48c0c688c30f1a 0x286204ac3f31606) (w 0x1e544a440d58ce6 0x11a63ca89fc85b3 0x133e64e879112b5 0x296a461c2310329))))) (q (q (q (q (w 0x1e445124ac38f22 0x256785809495e3 0x2c0e0ae82312261 0x3a1a5a4c41708a5) (w 0x32745784cbf82ba 0x204c5aa8eb69d4b 0x44563ca8a14a227 0x1e44898c7951419)) (q (w 0x3c0e3408f02a26f 0x2a7a89dcc9d226d 0x32dc594513d8f22 0x44fe64e8a0c9653) (w 0x45061308cb708c5 0x2ca27edc72d1fb5 0x32744ad4b2984c2 0x10e41b08460a287))) (q (q (w 0x1e4454243619652 0x11728a2cc9d1653 0x9841b0501fa03e 0x2a2486c8f4886c3) (w 0x1bfc4658f929513 0x65450989031022 0x1bfe091824b0f2a 0x3e4e51e80791b11)) (q (w 0x1e4454e87051482 0xec46bb50d98b6e 0x28f45c6802b05e6 0x1c74850857d213e) (w 0x199c35d90d9010a 0x1e345458961012a 0x18f43268a18971b 0x16dc5c68fc6a13f)))) (q (q (q (w 0x268c7088fc6971b 0x16dc3338b8d0cd6 0x3f1a5c6c78d012a 0x260404a85b72166) (w 0x258454583f3024e 0x131437350a18f1a 0x5a47588a3ca167 0x3f1c131865121d6)) (q (w 0x1a0433e86731432 0x43c09389812142 0x258404a83f30b6e 0x240a850c78d1516) (w 0x436604a87a31a52 0x2a2c5308ae119c1 0x43fc03c8a3ca1d7 0x1cb43e18ffd1e92))) (q (q (w 0x240c5b28e7904fe 0x39e63c68477202a 0x9fc481870b1ea1 0x33042654f5196ca) (w 0x13cc27590c70e16 0x98c7a88473219a 0x2b8487580850ae2 0x28643268e7914c2)) (q (w 0x165486c867d0ce6 0x2541f9838d0b6e 0x1e344b08a8b2142 0xc32385c5b71f8e) (w 0x3d463e18e798e7a 0x1ff26c5cd8b1e91 0x2a2409582c10bf2 0x16544818f931f6a)))))) (q (q (q (q (q (w 0x1aec1c6878d0b6e 0x67c6c442c18d26 0xb0448182bf1b16 0x128484b42c187e6) (w 0x232c48185b9057e 0xb044c08bd5117e 0x16dc7e383f30f1a 0x1c2c5c6878d12c2)) (q (w 0x106620c841c8583 0x10763ad8449188d 0x2f3c39e90ed1205 0x2543ca878d1426) (w 0x2b8a160c2c102a2 0x3ada224c65107ea 0x19444c081271f82 0x2dbc86b45f98c3e))) (q (q (w 0x3644481470b8c8a 0x1e341608a951426 0xde47fb42c18f2a 0x28647f38b568ffb) (w 0x200c2ff86750e3a 0x94c328911b21ba 0x63404a85b70b2a 0x200e3c68a8b0582)) (q (w 0x2d54544ced50725 0x57411881951026 0x25432888031346 0x2a2c1f982c10246) (w 0x317404a48038f1a 0x3a525c6c78d1516 0x268c0ae8d8996b2 0x200c4c083dd171a)))) (q (q (q (w 0xfcc16081230f1a 0x2e36884830c9007 0x240a588c73d1621 0x2542238d8b895a) (w 0x2dba6c8c78d1426 0x240c30f8d8b1622 0x268c0ae91211872 0x254401824b1b22)) (q (w 0xfcc1608123031a 0x1bfa401c78d1426 0x200a37fc15d0cd6 0x1e8c10748038f2a) (w 0x14546b5420f9b32 0x6342db8903041e 0x18b411f8c389623 0x28ac5888fc69b17))) (q (q (w 0x1e342db82c11006 0x20c6714095812a 0x230e0ae88c28583 0x4222588cf0b0129) (w 0x1f02671c6870d1e 0x1a3c69d4d9187ea 0x1f043df8feb0e7a 0x1efe3d18d0507ea)) (q (w 0x118c22e833f1699 0xa1423b8b5e9a0b 0x3a562008fb696bf 0x450c6ff8c9d1509) (w 0xa145ae859c9dab 0x283437d8a0a96bb 0x3e4e2b18d369e93 0x3ed6380870d151d))))) (q (q (q (q (w 0x25427f3cab321ad 0x1e4476a4feb9e82 0x1e742fd86931dab 0x16dc2ca8feb099a) (w 0x3ff63b381c09fef 0x2e6280acb63129d 0x1834723476d8eda 0x2c5c6b18ae30cba)) (q (w 0x2acc7104e478f46 0xa145b250a187fe 0x1db47234b6588ee 0x42846ff879b162e) (w 0x391e7fb876d8b2a 0x286c5118bdd2029 0x1f04396861f1912 0x271c74e87a3162e))) (q (q (w 0x2dbc2344ff79e16 0x3fdc20483f51e7a 0x1e22234c12712de 0x183c3e78f3d8792) (w 0x1d0c312830d0c1a 0x1e8c58b8d630f82 0x286c5b28a228c1f 0x11a474e8c8916cb)) (q (w 0x3c2c723894b138e 0x324c3558dae88d3 0x1db47f74e4787f6 0x278a3b6c4690f5e) (w 0x11a43b681bd837a 0x1db61248bfa88d3 0x9f25fdc3730ef5 0x62c3cd4fef8492)))) (q (q (q (w 0x6342db85950f3a 0xeda0c5c69308d2 0x5341658ff781fa 0x36bc0f582d30602) (w 0x382c6498bf5184e 0x3ec20a6c3fb0702 0x366c6594bf58e0e 0x1c1e383879aa02b)) (q (w 0x17ec38387130299 0x5363cd879d13de 0x1c1e46487f71225 0x431e1d98bf31cbd) (w 0x3c6c1cc872d1b25 0xd241dc50cd850a 0x437621a8e20a1b3 0x206c83190cb20d5))) (q (q (w 0x187c2ce88c90e0e 0x280a831c12315c6 0x282450585f116be 0x14543538b28a0d7) (w 0x41ac7958d6b1ae6 0x418e09190630f3a 0x35ca7a4c7911e91 0x3d267a48f2b0d4e)) (q (w 0x1e743cd87131816 0x16543ca90630d76 0x62c234818d0b6e 0x5360a68a088e27) (w 0x1e7486e8e4713c1 0x418c35d8f48a0c7 0x1e543ce879b029a 0x63478585b70b2a))))))))) (q (q (q (q (q (q (q (q (w 0x536389818b08d2 0x2d542ce861f1511 0x89c0ca88131602 0x57474a8969023a) (w 0x274c3d18fcd130e 0x1aac6458e468e27 0x1c4c4e18aef0f3a 0x3c2c0c5814d13a6)) (q (w 0x1d547c6414d88d2 0x1f040c5c3f50812 0x2f542ce896f0c3e 0x183a383c7a30e0e) (w 0x398c3ac875b07ea 0x362c4b78af10d6e 0x9fc38686d08c1f 0x1d043de8f1b0a5e))) (q (q (w 0x5744c68e4321b6 0x1e8c3838a230c1e 0x5344e3879513fa 0x183e78584690246) (w 0x1aec5b28bf515e1 0x3c2c2348123138e 0x1c1e0a6860f1442 0x303c2cf84731889)) (q (w 0x2d5458086fb0d6e 0x65c3c88813144a 0x288c6618a1b00ca 0x11a409189c70e0e) (w 0x5343078a211e16 0x58c0ae8daa8df7 0x534234860f0df6 0x13b20a6c14d037a)))) (q (q (q (w 0x1ba43cd41bd893e 0x1cf45b7414d829a 0x21640cb4469895a 0x183e3068a18893f) (w 0x35ac58b8ae30a6a 0x218462389ff0eb6 0x2e6237dcecf1566 0x25844db89811c2a)) (q (w 0xa140a6878d153a 0x5343c6809513ba 0xedc1638a4c8e0f 0xe0409e812d033a) (w 0x324c3ca8a131c16 0x258404a870713f2 0x1aec0a6878d153a 0x1c4e31689808e0f))) (q (q (w 0x2a2c3ca8b091425 0x534383878d12c2 0x1c1c37d8a948e0f 0x1c1e0a6878d153a) (w 0x26de36490810d99 0x1d3425688950ee5 0x1c1c37488959c2a 0x2932383c14d153a)) (q (w 0xa7c3664a8980de 0x15ac3bd4b65891e 0x1e942af84870f8e 0x35aa3e3c6cb0d92) (w 0x2c8c17a4bf58ea2 0x222c3be87c6988b 0x1c1a3e3c7351a32 0x1e3455047078f1a))))) (q (q (q (q (w 0x1c1e3c88707029a 0x1dea645ce4121dd 0x1cd45978ff90a52 0x362e5aa89129987) (w 0x2a7453087031129 0x2acc8714895829a 0x2a526d5cd6b07fe 0x1c3c3e34e41850a)) (q (w 0x22563c888948f8f 0x22c2721c03f0111 0x398e00680070016 0x3fea44ac78d1129) (w 0x21641cc4e95856e 0x2fd65fa87729d9f 0x116c445c88b0abd 0x37e41fd829b21de))) (q (q (w 0x2a5437d89009e93 0x1bee4fc812316be 0x43f4107843505cd 0x6342db86fb13ba) (w 0x35cc1698cca85cf 0x2bbc1fd8e0b1aae 0x5342ca82e71cba 0x1e3444a8707031a)) (q (w 0x5343c68a2a85a7 0x3a7c2ce414d85a6 0xb9e7c68fc685a7 0x1e6c3a68b170e7a) (w 0x247c6f046fb8b6e 0x1c1e39e877d0f4e 0x3d4244ac74d1f19 0x1f043be87a70a8a)))) (q (q (q (w 0x1c043818a60923f 0x1e6a37dc6fb1bc3 0xc843b94f519bc2 0x1d341738fcd8e7a) (w 0xda464b42e78b6e 0x37847a882e6992f 0x1ec54446fb8df6 0x1d7c7c6833a9513)) (q (w 0x1c6452d8b170e7a 0x27a219dc6fb0f36 0x10243854f519e82 0x3c6c09190bf0f7e) (w 0x1c2e3de85b70f76 0x62c4b981272199 0x1ba438c8a590f46 0x1b023ddc3d30f36))) (q (q (w 0x1eec19d46c18dda 0xcee7a886fb226e 0x2dbc3a9860f0f9d 0x1f0439e873b1f1a) (w 0x3842307c7a3162e 0x1d7c7c647bb9796 0x1bec19d89028f7f 0x1bee18f877a8677)) (q (w 0xcea78dc23d12f1 0xb9c4814f519912 0x3fe63878735162e 0x3fee7c0831f0d95) (w 0xcec7a88ff914c1 0x27747a089cc8677 0x1cf43df433b8676 0x16dc5af8f668f7f)))))) (q (q (q (q (q (w 0x1efc58b4f518e02 0x25f27fcc79b1ecf 0x3fe40c590638f22 0x1e6c3808f51024e) (w 0x231e14288c69ea3 0x1e6c3808f512259 0x1e545054f518676 0x231a835cb5f1ff3)) (q (w 0x1c1c5c090818dea 0x1c1e7fc8b170e5a 0x1cb47b28f152101 0x1c1e3838b81962e) (w 0x11dc3628fb311e9 0x36f2362c6f5050a 0x3fb483b87ef1cca 0x1b145008723113a))) (q (q (w 0x263c37a828508ee 0xf4c7fc81170252 0x1c045c046c5a0d6 0x339a362c6c50e0e) (w 0x2c5c3e0872d0c3e 0x13345ff89f10f46 0x1cb4250872a8e0f 0x1de43b982fb0ab6)) (q (w 0xc3419f83450e47 0x1d342568fcd0782 0x1bd4383912d0e02 0x3d4436289f117fe) (w 0xc32362c33b099a 0x48c76a47078a8a 0xcec3628b6b16be 0x77c4d546c5a20a)))) (q (q (q (w 0x34643be86c90d96 0x1b12395c70d0e6a 0x1c0485e46c59912 0x1b163628b6b8f36) (w 0x2dc47f690770a79 0x14f623b86f51146 0x14f423b88f317ad 0x247a29ecaa11496)) (q (w 0x260248fc6510316 0x2e065af81270316 0x247c5c087bf0f85 0x260429e8a8b0ca2) (w 0x240c72e8b5f024e 0xac77c8cc28a7b 0x1b243658ffb064e 0x1cd437c86b71f02))) (q (q (w 0x277429e8a951206 0x1334362859513f2 0x1be4725491f8676 0x247c2fc8f209703) (w 0x27e44ee853d152a 0xcee0a6833b0d8a 0x1ef229ec8131fdd 0x6622fcc7410cb2)) (q (w 0x2d6446146c580aa 0x2f5e1e0840a923f 0x30c2221c2c50885 0xbaa618c74321c2) (w 0x29429d4cc38eb6 0x2a2c62e8e5c99cf 0x392e06a86ae9b7b 0xe425a4c8851691))))) (q (q (q (q (w 0xab416f4e658502 0x1f3c4ff80d49dab 0x1ef480687411f1e 0x76a06ac7a315c6) (w 0xd3c8594ef98c2e 0x3f4278ac0cf019a 0x1a0c7ac4f518bb2 0x3d962eb90069eb3)) (q (w 0x41527c0c3811f35 0x1c3c59d4f9b8ba2 0x2f163768bc49677 0x3ab27d9c5d72089) (w 0x1a3446c4ead8e06 0x3f362ea903691b3 0x3432394c6f50e51 0xe048584d0d87e2))) (q (q (w 0x3c561a38f149fa3 0x290205bc3a9016d 0x10046e54a418e0a 0x2dbc3a18b169b97) (w 0x351c72f8d331ab2 0x327419d8d478702 0x338e67190ac9fdb 0x44da7fcc44115f5)) (q (w 0x36ba7f6cc9d1fda 0x3fb26d7c4070ca2 0x1e9c73c4fed9e16 0x66a73cc7c10f86) (w 0x1ef27fdc24700c2 0x15cc39d8f790a5e 0x268c22387bb188e 0x183c1e982e7123e)))) (q (q (q (w 0x1e5450985b70f46 0x200c3748fed029a 0x17f40a68fed1542 0x3fb44b085b70b2a) (w 0x268c1e9891e85cf 0x1e545098dbd0c1e 0xcec1738693029a 0xb9e7f689f912c2)) (q (w 0x446248fc7810775 0x14bc85d4dbd8cea 0x183c38587bb04fe 0x1bac54a87351e42) (w 0x27e43d18d8d153a 0xcec550814d1006 0x31747f682e714c2 0x2a2c22480d48e17))) (q (q (w 0x2a5454e86ff1986 0x2c0430f8ca90f22 0x230c11888131872 0x113438589a302ba) (w 0x53419d88030dd2 0x284c1738a611542 0x3fb44fc89610f2a 0xb9e1fa8e0681ab)) (q (w 0x44e2224c18b0c1d 0x3547f68a13010a 0x379417d40d58676 0x2a7452082bf1a52) (w 0x16dc06a8a610dd6 0x2a840a688030dd2 0xcec7f68a130f46 0x284c892833a81ab))))))) (q (q (q (q (q (q (w 0x3fb43ca80d5152a 0x183c85c8f8c81ab 0x35487e814d85fe 0x3fe425640d59fda) (w 0x240219dc7a3083a 0x1bac54a441d9a52 0x8f40ca46ff953a 0x1eee6508e4a8e17)) (q (w 0x1eec84f867d0cc9 0x1eee5458a6121d6 0x200e122824b127d 0x2832461ca011075) (w 0x16dc6054a418f22 0x36367848d469817 0xf9c3d3832b1edd 0x2e1c2038f750f86))) (q (q (w 0x308c4a843e78ca2 0x251408e8968970f 0x3796093896c9847 0x324a725c12712f9) (w 0x36f43584f0984de 0x112472e4f6f84a6 0x3fb406a81271302 0x3972224cfed13f2)) (q (w 0x43c2248fed2116 0xbfc44a40d581aa 0x3563c680d48893 0x303244ac7850769) (w 0x262a606d0c917be 0x3764186433b8676 0x344c84dd99776 0x3fb63398ff29f1b)))) (q (q (q (w 0x2c006800708e1 0x3fe602f893a9fe7 0x3122803cf7d14ad 0xe52624c065050a) (w 0x2d3a81bc1570a3a 0x27fa5a7c1330b16 0x99466d5045886a 0x36ae6d58ae2a0ab)) (q (w 0x312c835c0270b69 0x29445675081892e 0x5140fc4a518f46 0x324110508b813a) (w 0x3daa856c67f0193 0x2e9a858c63d0c9a 0x247a859c6b70dfa 0x194c50c50b9858a))) (q (q (w 0xcfc18650bb8c82 0x190432990dea17b 0x436e193830ca19b 0x364286fc1331499) (w 0xd741704d918cae 0x2c006846aa1c3 0x1fea871c4970922 0x3412875c0570952)) (q (w 0x441a4d0584d2 0x1b160b086c4906b 0x407a875c16121d5 0x1004682501f8d26) (w 0x43b60e6800c9a0b 0x2eca87fc18b16ad 0x140434851058d1e 0x1e4891511989fa))))) (q (q (q (q (w 0x44861e98a00a237 0x1d1a844c5772111 0x1c006846f08d6 0x328448685770016) (w 0x17a43248b2b0d6a 0x143e877850ea247 0xe62892c49b0e8d 0x3d1c7624ba19742)) (q (w 0x3d1e39a848b0e1e 0x16b289cc2a30749 0x1dda8a1c6410b12 0x42ec3a98bb30a92) (w 0x2dbc7c7873d0642 0x183e222860f0f46 0x240c25687951426 0x190439e8fe6a28f))) (q (q (w 0x16dc8508ae3162e 0x3c143484fe78d26 0x45263c58a249e0b 0x451a8a5c54d0989) (w 0x46c74351478f1a 0x453e5ac819aa29b 0x453229ec53d1275 0x158c52d514d82ba)) (q (w 0xf0c55f5151926e 0x3c8452886b90816 0x1db255fc6410b12 0x184530515382c6) (w 0x381c55951559276 0x3cf28acd0a122af 0x1c0058d5f08de 0x435c3d18691001a)))) (q (q (q (w 0x4cc6dc85b28d23 0xf0c1c5840b000a 0x16245288acf0f12 0x322435c86910c82) (w 0x31fc3d18c9d1e82 0x12b455f90d68d23 0x9148a68990957f 0x34003800b1f16)) (q (w 0x3e3c32090cd0c4a 0x1a440c5900d157e 0x31fc77086930b6e 0x1e22348c3d30f46) (w 0x146dc4f3d8786 0x2dbc3ca88dc9b73 0x435c00680070016 0x2c5c3e0873d0c82))) (q (q (w 0x1e8c34985b70d22 0xc843bb469198fe 0x57462950cd8e7a 0x25244e28a031762) (w 0x1e5489f89fd1316 0xcfc3bc871b0e32 0x102c0c58c538896 0x27fc77083c1219a)) (q (w 0x1d4c5d985490cce 0xf24629513f8d22 0x1e7435c85a50f12 0x152433389ff193a) (w 0x346434887531766 0x3b843d1913f0f82 0x27fc5b78fe7228e 0x44fc58b873d0d22)))))) (q (q (q (q (q (w 0x2afa2d2d1471fce 0x19043aa87c11b22 0x1a463d190d7188e 0x1d4c5d985492199) (w 0x102c7c78641120e 0xf0463f87a3201a 0x314e3ca89e0957f 0x1cf46c88abf162d)) (q (w 0x314c3d18b6f088a 0x16dc7f385a50d22 0xc0c22545a58d26 0x11bc79e46918602) (w 0x34003800b061a 0x12b476686870d72 0x3e3c76b87a310c2 0x1e8c7908a510f82))) (q (q (w 0x424a3e0ced718fe 0x31fc2568ecd0f22 0x441255fc7c10c82 0x111c1c54d918ea6) (w 0x11bc3c48abf0882 0x1e8c003800b08e2 0x1f043208d91001a 0x16ca1c5c5a518fe)) (q (w 0x1c005846f0296 0x11063a090e3001a 0x16964c58f831405 0x46c11f851d1225) (w 0x1f06767819a8a3b 0x3b0a55fc3dd0236 0x315c26b4d918cae 0x46c5ac8e9698af)))) (q (q (q (w 0x1e948714ec387ba 0x44e2767ce0d20f6 0x376416485a90006 0x34ca2d4c3451776) (w 0x3b843ca89491b1a 0x271467185a49b1b 0xbfc3d186d31a8e 0x12842d482fa8b4b)) (q (w 0x12b419d8ab50f0a 0x1943808f0719a2 0x34cc4e28a0d1406 0x2ebc64487950b4a) (w 0xe2c6c68c7f05fe 0xcee8a38f0b228e 0x2a2a1c5cedb0731 0x19cc69445a58f1a))) (q (q (w 0x338e0328fd88b53 0x1a3c8574d4794c2 0x37668178a9c9b1b 0x39e279ec6492189) (w 0x10ec7664e799ad6 0x41ee0b18e869fcf 0x441c8648ed30619 0x1c4439a877d0f4e)) (q (w 0x1d5c21c8eb28f4f 0x327c7218aa28eaf 0x3a5415b8b6d0e3a 0xde48538d9b21de) (w 0x15dc3564aa38602 0x192474491249c87 0x38343d38ece9d2b 0x3ace07e814a8f4f))))) (q (q (q (q (w 0x3b3e2f285710d59 0x2a12103c20703ed 0x45148a34ed38562 0xa1455f433b8676) (w 0x322454150a7847a 0x1efe3df8a46a18b 0x438c2208f350e8d 0x2c23744418c92)) (q (w 0x2d3c537877f0bf2 0x192487184410e8e 0x451c643833a8883 0x17e63c78a048677) (w 0x3543a3c79114d5 0x1e345388c9d0676 0x424219dc0d50676 0x15dc7b54a478cfa))) (q (q (w 0x3cd66448a70969f 0x19cc3e1873b1ed5 0x411479590a12162 0x42465f08b6e9e57) (w 0x36367668d8d211d 0x423e4be823f12b5 0x9fc86bc06321c1 0x3bc19680b2a1c3)) (q (w 0xda61b4830c8167 0x441621d825508bd 0x16b2883c08109d5 0x3b12892c48b0bda) (w 0x16c08c51398bda 0x44fe2568a988233 0x13b275ec5ed1d79 0x2e9a8a3c7170916)))) (q (q (q (w 0x5fc238514d8e2e 0x31142158faea2b7 0x30462538c10988b 0x305a8aec13f1e9d) (w 0x10c2744c178b12 0x5fc1dd515f89e6 0x15ac2b9800682ff 0x82602e8208a2c3)) (q (w 0x242a3d3c6490f4d 0xb1c0bf51638856 0x63e15f818e82ff 0x171a710d1591c41) (w 0xc328b2c6790bb2 0x1eac2a286df17be 0x38543e6877d0f52 0x2a1a2a2c4350e9a))) (q (q (w 0x2a943e886790faa 0x29ec21a913f0e9a 0x289a89fca99141e 0x38c455251678fb6) (w 0x459c54386790fae 0x2a6453d913f144e 0x459e006846ca27f 0x2a6464e913f1541)) (q (w 0x45a60a48d42a27f 0x44fa8b5d0dd144d 0x3224548516d8f16 0x297478589d916be) (w 0x29b4091879d0bbe 0x35647b349d99b5a 0xfdc6134a6d8f36 0x5f42df88a91cd2)))))))) (q (q (q (q (q (q (q (w 0x289c21a8aad1aca 0x1e745368aa50fb2 0x2a1c4ec89f50702 0x283c8b68aa1191e) (w 0x1c45449d994f6 0x3d147c7864d0016 0x19e443087a31fea 0x2ecc430854f088a)) (q (w 0x171a454cd350cf2 0x25724fac5870ba2 0x1f6c8b549d993b2 0x289e6fb8aa1141e) (w 0x289c54385dd1151 0x2a82454ca0f02ee 0x2a1a507cc8f0f16 0x2a82513ca0f1f72))) (q (q (w 0x2a82513ca270f3a 0x2a1c51385e30faa 0x27644548aa5141e 0x35c2454ca7b227e) (w 0x243c23549d98e9e 0x289e0918194941f 0x2a4622d83d10abd 0x16b2155c2ab0a11)) (q (w 0x262284c5b522ba 0x5dc1dd4c278a46 0x10b41f5855e9ae3 0x2f42216ccbd19d6) (w 0x2f4623b8bef0dea 0x32f60938e9f1ad9 0x2bb2486c57d1219 0x1dac3cc4aed8c7a)))) (q (q (q (w 0x141c61e476b8f7a 0x3a7e5768d6d8f4a 0x34a47dcc78b14f1 0x3a7e06a87a51d3e) (w 0x2bb461e876b14fd 0x1e9428380d51d3e 0x29923b5c63d0d5a 0x18f4356890d0676)) (q (w 0x1ab42be8d6d0ed6 0x8c4490476b8c7a 0x8bc494490d848e 0xeea576c90d131a) (w 0xffc7114c3d809e 0x27ac06a89ec87ff 0x3a7e5ac81909adb 0x1e9489fc67320e9))) (q (q (w 0x324e6cc8c92a2bb 0x192434c8aa31cf1 0x29947fa90129547 0x3bfc72386490d46) (w 0xcec7a48c931b5e 0xe240be904c9927 0xaa413d8e789b5f 0x20ec0c882dd02a2)) (q (w 0x46c11d8d8b1026 0x29fc4bb827b8de6 0x1924643805f1a0a 0x27444988a771fca) (w 0x36bc4f68a6512aa 0x36be6cd8c930676 0x359a723cf4b14c9 0x161c2e88f9b0296))))) (q (q (q (q (w 0x3f9402f827a9acf 0x24c453b8a7f12ee 0x359c4f6895513a2 0x3cac3248c871a0a) (w 0x324c19d8d9b1b5e 0x1e2c6d58a7884f7 0x313c19b82e09a0b 0x110219bc28500ca)) (q (w 0x17447cd88050cee 0x3cca402ca7f0b0e 0x110433b89f51fea 0x11062c385d11f36) (w 0x11046438d051009 0x9ec795864922ba 0x1e9c13dc33b1926 0x1104551827a8883))) (q (q (w 0x11540ef800c8883 0x5f47fa83b50cee 0x42646cc8d670712 0x11042e88fcb0d32) (w 0xcec723827b22ba 0x11545b68d6a83bf 0x110623b86be84f7 0x83a3d3c54f0eed)) (q (w 0x544743420f9e96 0x27b410783d304f6 0x25dc112811d0d32 0x3d2c4aa90991b32) (w 0x453a107c1df01aa 0x25dc4f68bf10476 0x3541e9840107f6 0xecc35583bc84f7)))) (q (q (q (w 0xef62188bf308ba 0x116c84386ab1699 0x1d0c53b43bd877a 0x35ca34cc7c31b16) (w 0x3bfc4f646ab8d56 0x27443e186990e86 0x43bc0cd88130d56 0x366c498827b077a)) (q (w 0x25544e88ccf202a 0x77c06a879d041e 0x48c70589ec877b 0x159234cc0d5021e) (w 0x83c6fc83fb1e92 0x29e430f8daa8acb 0x2c0406a878b0b3a 0x364c48946ab9026))) (q (q (w 0x20166cd89308e87 0x29fc355819b00be 0x1a6410789d1077a 0xef60ef80d512aa) (w 0x297c4bb823b1009 0xef40ef80d512aa 0x1bcc39a8a768d57 0x29dc7f28742900b)) (q (w 0x201482286390e82 0x1a6410789d122ba 0x3542b289ed12aa 0x1596355872d03be) (w 0x9ec4cb8433203d 0x4054498822f0476 0x159453f8ccf1b36 0x3544aa89d1077a)))))) (q (q (q (q (q (w 0x20ea0efc20f03be 0x3d2c0ef420f9baa 0x176433b866483bf 0xef602f903284f7) (w 0x424c23580db2061 0x1764005800d000e 0x77e58481de8acb 0x199631c80d51ed5)) (q (w 0x1a660a7808b0365 0x1aae2e387830dcd 0x1a3a0c7830b8d 0x5d40b5869919e2) (w 0x19342ee826f1c1e 0x131a34cc63d0ca2 0x400a3a1c5470016 0x1abc3388ca1169e))) (q (q (w 0x4472402c26f0bba 0x32848018df70f1e 0x9bc2ee86af0ce2 0x400c65081df2112) (w 0x9bc2ee86af0ce2 0x2a8e2bb890694bf 0x171a34cc69914bd 0x34584c46d08de)) (q (w 0x15bc3508fd30016 0x1a8631e864d0bba 0x177413786790d65 0x16543508698969b) (w 0x1a62350cb4d14be 0x192485886771db2 0x1a6635085dd04de 0x1a8434c91231009)))) (q (q (q (w 0x19dc76c469984de 0x3c241fd888a8d43 0x400a34cc699203a 0x42a434c48058aee) (w 0x297e338876a8d33 0x2c23780db22c9 0x338413d8007001a 0x9bc2ee8a5f0d32)) (q (w 0x19ec12e8e828d33 0x2fc66db87bc969f 0x305a649c003030d 0x1c5c3684c178c86) (w 0x17042644ce18916 0x1d6425e86de9a0b 0x6140be846a9acf 0x2b661f28ad89b27))) (q (q (w 0x36662c0837501e5 0x366e830804f2031 0x312a6d5c3e31cc9 0x22ea6d7c29f1a56) (w 0x2dbc6ad4df98fb6 0xebc36c87cc9ab7 0xf0c67d43af8f02 0x1174190830d17ce)) (q (w 0x1b6621a851508c2 0xd74031889b05c1 0x1d1e64e87469137 0xe1c2af4cfb94ca) (w 0x383e72f84611c17 0x1d1e3a38df714c9 0x391e34090af1cbd 0x622732ccb708b9))))) (q (q (q (q (w 0x32745354e7981fa 0x2dde38d8b769d07 0x3b663448683120d 0x1784274850d141d) (w 0x3ae2507c4b7134e 0x3b6c4c24eb98e1a 0x3bfe39a8b809db7 0x172a784c6791765)) (q (w 0x161c0bb8f651c6a 0x12942684e358bae 0x2efe08b8bbe9e57 0x1d4c799c4c70b9d) (w 0x3d263e787d10efe 0x337a7a5c547098d 0x48c5af4cdf8c8e 0x3f4e0c385ce9ed7))) (q (q (w 0x33ba801c6791a21 0x171c0c38f4b04ba 0x14a435750138b92 0x407631d86aea02b) (w 0x60c7b0501f8ce2 0x9f6123827c9ec3 0x404c2a784350fa1 0x171a809c679098e)) (q (w 0x5c45bd50338bb6 0x4843f64b7b8bba 0x17542d85045822a 0x42262ef871ea10f) (w 0x118a81ac0652069 0x16b284cc45d16a6 0x8cc51350a98ba2 0x447633c9032a163)))) (q (q (q (w 0x32a28a7c3810f11 0x19c4779515d986a 0x1eac60686dea2d7 0x1d34382877d0f52) (w 0xcec5544c0d9a52 0xc0421c8410a2db 0xaf4176516f8782 0x40ee2c1903aa2e3)) (q (w 0x16c23b6c15b0ed9 0x405c6ab5173827e 0x5cc87350178702 0x5a40b988d4a1cf) (w 0x45de0a083a0a2eb 0x276265ec3e51979 0x1c345f149d9897a 0x2afe11e8abea2f3))) (q (q (w 0x3d3a835c02b20d5 0x21640cc517b8916 0x32da8bec1630722 0x45ec762517f86ca) (w 0x46068b084f2a2f7 0x161c0158027210d 0x415c1c3830ca10f 0xe540ad9038a307)) (q (w 0x153487143958236 0x161c5ed85cb0c1a 0x165e0328596a073 0x4460328111189d) (w 0x461632a8643000d 0x3c025cdc4bd1735 0x4140f74f018c8e 0x46c1cb518781fa))))))) (q (q (q (q (q (q (w 0x462630981da872f 0xaaa4cfc58b133d 0x31cc0fc518b87b2 0x33142af4c7383e2) (w 0x18161428604998b 0xbba8c6c6711e89 0x12dc818518f86f2 0x45ce2469172a063)) (q (w 0x23aa8c8c6430b5d 0x4042364aa7954e 0x1cfc3045193804e 0x13f428386608c13) (w 0x36c2588006a32b 0x3bbe2488eee81b7 0x3ac6280864f1d61 0x445a1a7c34f01ad))) (q (q (w 0xcec4fd519784da 0x36a28cccdad13da 0xd341864da980ca 0x46646478d6ca337) (w 0x31e476c519d93f6 0x3b6423e8906a33f 0x251a23ec6590c8a 0x25ac483cda91bee)) (q (w 0x2d4423e89e917fe 0x35b44f587a31f1e 0x27bc64489fb2332 0x11f678589c3233a) (w 0x403432c873b15b9 0x11146af8ed91ac6 0x35b423e83071dae 0x27ec8ac89fb2332)))) (q (q (q (w 0x2b768508d6288fb 0x35b423e88611db2 0x26126d4c9fb2332 0x6ec2ae84410636) (w 0x33f447081e10d3e 0x23244628b01104a 0x25ac85f862d1b46 0x251c374875507ea)) (q (w 0x2d446fb879b13d2 0x27ac64489f113ca 0xf4c2888667188e 0x8e44308ed91ac6) (w 0x33644c48da913c6 0x35b423e8dc713de 0x52a18dc9fb2332 0x3acc43c447d8006))) (q (q (w 0x26161328876928f 0x44724c4c56d1545 0x1b5e3bf8f190dae 0x1dec3bc832f2335) (w 0x60c68849e58782 0x31ec02080ec93e3 0xcb442983b90596 0x1e6c18685530eca)) (q (w 0xe243e787cd0f3a 0x96472f8781070e 0x4154230845b0826 0x2a8e21a8c9d06fa) (w 0x415c3c885bf13d9 0x3d5c3e6879d0f02 0x27cc65b83fd0eaa 0x331a6b6c435193a))))) (q (q (q (q (w 0x27b2663c42f0abe 0x32dc22f4d8f9b1e 0x3b66014849c9b53 0xa1e1438f9f0849) (w 0x399a212cf310d65 0x1c048cf4f318d1a 0x3e3e3a68cad1c2a 0x363c7c7879313e5)) (q (w 0x35b48634f9f93f2 0x35b621a8f8f0f02 0x397c705ce0b08b5 0x35b43e68755196e) (w 0xb447cf89e1086a 0x35b64fc8d8f1f1e 0x27e46b68f0b1385 0x9846cb91409adb))) (q (q (w 0x3e3e78589f89b2f 0x25ac6448bff120d 0x13347c789c31ada 0x323c4f78dad13d6) (w 0x2d444f4490793f2 0x241e6c789f9120e 0x9446758367196d 0x45fc1b8496b97da)) (q (w 0x1f544f749c399b6 0x27863c789e093d3 0x38624f5c78b13e5 0x35ac4454bed8ae6) (w 0x18543c4488b86ce 0x2ffe07e81010b92 0x184481c81070f11 0x161c5ff85af0b62)))) (q (q (q (w 0x1cdc83e41078d6e 0x41a6b6d0e319d7 0x3cec2634107800a 0x60c2e74d8f9bae) (w 0xd3e2ab834e9c33 0x155e02e80570fcd 0x453279dc78d13d9 0x178470f4f8f852e)) (q (w 0x41846cd84c49f3f 0x44763088d28a073 0x151c8a0cac71575 0x161c2e3454b8a96) (w 0x1ce483e514d8baa 0x96406380b2a2ff 0x36c2e640b386ca 0x38ce03d8e32a333))) (q (q (w 0x2eca7f8c37d1fe1 0x1be44ec519b8d12 0x46763e4877693b3 0x134426c8031095d) (w 0x1a548508e068063 0x467e26185ca895f 0x46861c4817d076d 0x451e03884b5228d)) (q (w 0x35d253ec37d14f9 0xdf40794d75827e 0x3f423651a384d6 0x45368a68ef71246) (w 0x38a23ec00908f9 0x1e8c89951a5892e 0x3a248a688f6a267 0x403a8d3c5870baa)))))) (q (q (q (q (q (w 0x2c045ea4b37966e 0x16f43e951a991c2 0x46ae7ee85ae8b7b 0x98c00281371d61) (w 0x942998498826f 0x1f2c3d590c88a67 0xc8485e50c98ef2 0x31d410d50bd8782)) (q (w 0x31d61c381c90776 0x46b64aa811b12ed 0x5c24051af93da 0x54c0ac87e6802f) (w 0x120625d905282a7 0xe8225dc5911751 0x2ab22c8c3810782 0x42608185910212))) (q (q (w 0xf3471680fd1559 0x1adc0848789078e 0x391418641098702 0xf3608486b7058a) (w 0x16461e683811fed 0xa6c365832f0749 0xf342c88b8d1753 0x4261c086b70212)) (q (w 0xe9418685931a9d 0x131438487390a0e 0xc14f8b650d96 0x13163ec8a74879b) (w 0xbac16383cd08d9 0xe0435b86e10dbe 0x11aa175c74d0212 0x1b3401487090902)))) (q (q (q (w 0xe0435b829b1752 0x312c23543cd8212 0x11b414f84818d9a 0x1adc37086df058e) (w 0xbae3a682eb0212 0x120414f846d1c79 0x414a240c6b70212 0x2ff438345918986)) (q (w 0xa7c3668495000e 0x4241c083cd08da 0x12f435b85910902 0x2f4a084c2eb1df6) (w 0x1be408442eb8b1a 0x43bc6098bb88213 0x12061188964879b 0x2b322c9c1731a71))) (q (q (w 0x2552365c3811852 0x2742383c95301aa 0x1b225c6c9cf01aa 0x3cec4fc4ba9a1c6) (w 0x29c406a8a7e9773 0xb1c2608ebe97a7 0x16b4321847c8983 0x2d4a625c5890b62)) (q (w 0x1f645454d39870e 0x38b6245917e9a9f 0x3e8a350c2710d41 0x1b143f34e3d8236) (w 0x145c77f41198232 0x271a28bc73520fa 0x19e475546c5981a 0x3bee26385ca9d7f))))) (q (q (q (q (w 0x3bfe31d86471431 0x3412613c31d184d 0x5dc8ba4d05809a 0x27c633d89f09e77) (w 0x3b3a7d1c25b2159 0x19447554ecf8c8e 0x36be0a48dae9fef 0x44fa58ac5e51629)) (q (w 0x16348b550538f52 0x2fb63878beca15b 0x152a818c5d92061 0x10c41e6454b8d12) (w 0x1bc63788e16879b 0x304270bc0051d61 0x42f44f24c118dde 0x36fe0b98dbe93cb))) (q (q (w 0x1eea758c6892281 0x1bbc2cb47bb95c2 0x181637686048b2f 0x3e9281bc113206d) (w 0x404c2644fa5823a 0x31060918c408993 0x3cc075834101ad 0x43bc5918f9ca027)) (q (w 0x10ae15f818f0856 0x27ea591c57d15d5 0x458a7cec9630246 0x1eb63d68cb7039e) (w 0x16a2675c48719d5 0xa548c745a98f52 0x3ebe5b78faea27f 0x1b828a0ce1515d5)))) (q (q (q (w 0x458e3be8be7067a 0x15928b5c56d0ab1 0x40c44ec8f51090e 0xc046a045658da6) (w 0x11bc17288dc9a83 0x1cfc29d42e588da 0x5f47994f51815a 0x43bc1d94f338012)) (q (w 0x14004808ca063 0x28ac3c68a1ea2eb 0x784121892ca2ff 0x87c11081b50186) (w 0x90e09e83a68187 0x463e39a8cdd1a31 0x3c0e32585e71e05 0x3bca748c63f1d21))) (q (q (w 0x4cc79451b18cf2 0x18dc5c38c389e53 0x264a5c3c95103ba 0x32745614c3984ba) (w 0x1df4783888ca367 0x1e348d98a60a36b 0x5741138b86a36f 0x2e1e0c680d514c6)) (q (w 0x33be33d901519dd 0x445a228c58308a1 0x46e6328901584ce 0x3fda8ddc651222d) (w 0x46f606a8a790cf2 0x46f453585d12371 0x46f619d8a78a373 0x1d0c81951b9a372)))))))))) (q (q (q (q (w 0x424c33b85690d5a 0x3edc3e1877f0e76 0x176c52f865103d2 0x15dc8494743a37a) (w 0x19443a186b51942 0x1d0e8de85db14be 0x7940f881051589 0x7962ed867b0d52)) (q (w 0x79478c84c72065 0x14b42b887bd0efe 0x176c52f86510a56 0x19445bc41e589fa) (w 0x3602296d1bd0bb6 0x2b1684985718cee 0x297c328852d03ca 0x7963a191bd0bb6))) (q (q (w 0x194472186792379 0x46f43288a5f158a 0x15dc87a90928a5b 0x310440947438ca2) (w 0x48c5478ffb08ee 0x1e947ba89f31c1a 0x256c3588a5b0e86 0x17642e88a6b0bba)) (q (w 0x46e449b852d237a 0x1e3c50646518ca2 0x2a743288a2503be 0x45747fd41e583ca) (w 0x48c68389f28ca3 0x41bc5478651021e 0x17744ad8269144a 0x46e449b85d114d6)))) (w 0x46f429685d914b6 0x14b433c81e48a5b 0x1e5a37a 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,11953868503918762827785),(12,8412530502476195242009),(24,6653437518339196800118881595760708),(25,15089819494550180372486),(26,8781695141208057897161),(29,124824173590529663033212935),(34,122607224676495),(51,178283314408939000453610389508),(74,9150346227178059522133),(75,9298203975272059240620),(77,127008761372873),(89,515044718680813029445344657553),(91,6752310019544418820119),(92,11474018942780788867080),(93,139102650818719),(94,15503966398),(96,9187505492032373579957),(97,212534310646563058847858897916581896497857934473273364),(100,67103020796430335752716433),(106,16979255381),(109,981902929958609095),(113,990910129817288852),(122,127558852821158),(123,1004420926617862174),(125,229253879308365),(127,837758051981418645),(131,69823915677937673894011027),(132,127008962437301),(133,116010960257179),(136,250085952787394322802864758806),(140,8052809885368284702762095335383058),(146,250091696365714678103039680517),(155,8301958157964865118341),(166,1139547057448984696),(169,14647012049144898576388),(170,257506036793998641153001570312),(179,9297875169613139968124),(182,574473699433001609407595872390),(183,123707340349593),(191,8523251546600273862791),(197,139100905988253),(199,1040435979809628329),(213,68009493665100585403318407),(222,4706083592785844875715963922743428),(223,99135754491495030974652441),(224,15973490865),(226,108312969494662),(230,9224371956933029240979),(239,139103321989303),(242,1139537164662710374),(249,66497856896837421320347796),(258,10330505466592283009044),(259,36558191927280464109599749622318907532),(260,99135754586070623149301765),(261,69519986937908557700579462),(263,163283651436564),(266,67405731727066671241920652),(268,125359158239381),(283,711654512695975969),(289,846776246755074181),(317,1013428127551529120),(318,10330469437794794242065),(321,89464348029149190027550728),(323,32644834507252272698957829),(324,11363649248705133256724),(325,881501563393400291938766487556),(341,2150098843603716459575852614696964),(345,2150190453584585897409895756611588),(346,6004321182859828938078344638955526),(348,6494042136800291659911),(352,315820256148460409418912161107197832716433),(361,414377898989232148),(362,99135754568056224505602065),(363,10921215611965601529864),(364,100065759387672),(370,65289927048272686871511094),(371,139099899273373),(373,1139534965237276850),(380,127008492732591),(381,127558852591782),(382,100617462005910),(383,16980025517),(386,972894623742074901),(388,137454054465695),(389,968378385771577497),(390,12483674284),(392,1878058225996537901),(393,10330424401798990340103),(395,31435797858550565071781896),(397,136901278269492),(411,732891939054826197901163962393),(412,1026940575633997924),(413,2072663),(421,1878058225996693540),(423,131402243891334),(428,262472305868950137102397882384),(431,9297978721614351212598),(432,106114214764697),(436,102266461061265),(437,139101174423721),(440,869298094457749649),(453,1607818055877165076),(455,227799103071321209012989624332),(458,2029380558681591226393),(459,11363757328497979400217),(469,15348127970173423058976),(471,1049465719052722343),(478,10330361345906179227665),(479,1950092727538901018),(485,68009198611779245032243301),(486,1031430430359216309),(499,76472970819332340091953300),(500,137454457438398),(504,103915996954781),(505,761165517469425716),(506,139100905914525),(511,139102986444973),(518,1135012671898681519),(519,1135012671898681500),(521,1135011022027219100),(522,4624854909797813294788254985568404),(524,14905446628856175190060),(525,14610298723676822274079),(526,1126036261183619159),(528,14942295089804420415504),(529,959372835784401053),(530,8302034751047723368608),(531,269902968788186869195566759980),(532,14905446628855839596585),(533,8560329687830309019817),(534,1013416031178457247),(539,8006751685094735937600),(544,13134568226422340100169),(545,8523220018653901873302),(548,139103724560565),(552,8301823051074750234764),(556,869295345141883030),(562,548888),(564,139104127606967),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(574,810733705035423879),(576,5829873724570430832665),(577,139101174227101),(588,954875284611965060),(589,1026932878649892996),(590,1026937276696404100),(591,1391626030229389320),(598,16980435134),(599,16980361409),(605,1017933924859789459),(608,1040455772629557383),(610,1008923972664475713),(611,1035941177416278150),(612,38219868955830725928237839825434198150),(613,1035945575865442438),(615,136899398918168),(637,2150158272886700134584116373004294),(639,112709740839044),(641,127007351972033),(642,113809252466820),(644,4706086071084070274140598082797721),(645,120406322233476),(646,972895731106242695),(647,1040437629076996246),(649,623989487689483388551901184148),(650,127006546518191),(651,9335092958719869878472),(653,138551350992993),(654,30528955852333008499712022),(656,105565331071040),(658,127007083511974),(665,116561655931021),(670,1030041071399455274237604077588),(673,16980304079),(674,127558852550839),(677,118761685917903),(683,14647043593583743614985),(687,12953534641),(690,1040457423105220809),(692,1013430876867518665),(696,1013430876934693071),(698,7969916788280344584325),(703,68010047252095123510665352),(712,8560329705974398378119),(713,1040432131183157383),(715,89464311009554755215458329),(717,240188780772708476631948460052),(722,136354475016279),(724,15503991003),(734,9224444012877531635902),(764,116560447348820),(770,3800484180133484503060),(771,7932955736241568268447),(772,1044947826982125741),(773,5030552625516973389041000359534712),(775,9335169511115428651128),(780,968389931113570457),(786,981897982156210240),(792,122058744193205),(796,981902380337037398),(815,1135030266232471708),(818,9335034403677772824780),(822,1135029716073283614),(834,9150589481488032718968),(840,864796144030818462),(842,14899749036),(843,1040453574143320232),(844,1139534415212847257),(846,139101174489269),(848,8302007728900203356305),(853,71939609662750368669941926),(860,15436906723),(862,130857119236286),(864,13134568225872583925796),(866,1040453572598693928),(869,100617461874836),(875,5091501376898048313932078122721480),(876,1049465719723843744),(882,1035941177416278159),(888,99136381775375726545518600),(893,1062977069368320165),(895,9150621013826612305993),(899,1139528367697231896),(900,70126147164364328548991125),(901,10330469431197724491796),(905,9150287688079015387221),(911,136903694819497),(913,4827787959669286061660499127902276),(914,250091696365773224897927086088),(915,1878047777884643353),(916,13134536690777708732457),(917,9335174023512558469308),(920,1116998269093740641),(921,1639378441399271468),(928,1022439175701061830),(931,136903425990740),(932,1135037413527748780),(933,19647073881740212246355976),(939,123708951240879),(945,8818611126460476784800),(949,1139534415682822360),(950,84628386289094863456772113),(954,1071984268623061157),(975,136904567357641),(979,1062963875161890992),(982,8080543201829485658269),(989,76473708396327772757753880),(991,1139538813930610871),(992,18135842811238431282331656),(995,1139536613296578748),(1008,1751936540138848260),(1009,3481897),(1010,1751958533056086060),(1011,1787965337157812228),(1012,227806659853984634505198206984),(1013,8523368657784785150088),(1014,1823994134176776196),(1015,1842008532686258180),(1016,7748447747163028619411),(1017,229254349103172),(1018,3514653),(1019,3547445),(1020,138000857333908),(1021,28412966809682178847457288),(1022,9335097462318624678057),(1025,702645111263600673),(1026,8302025743298578620569),(1027,7969952817076222886035),(1028,1013428127148458119),(1029,3481873),(1030,3514641),(1031,7969961829224622252167),(1034,18740379517029239962648584),(1036,3514649),(1037,3547417),(1039,3416349),(1041,9150553451591300604024),(1042,3547421),(1043,869299194304913553),(1046,8560104494653659848837),(1048,3252517),(1049,999917329072046230),(1050,402911604467305548626650698080924291088388),(1051,262474118076966323544475885574),(1054,3449129),(1055,2433305),(1057,3547433),(1058,14352044320389790793794),(1059,14499618272979467206722),(1060,1783483730447679532),(1061,257515709381282286892631638024),(1062,1819512527466643500),(1063,1117012568382709880),(1064,57728237199601030846922760),(1065,37056632180424777868648959363538632844),(1066,9335169515514481582200),(1067,2109610781212800197153784948989960),(1068,2531609),(1069,3449141),(1072,16980361406),(1073,3383607),(1075,3449143),(1077,3547447),(1078,14942340130748496445506),(1079,1860038329325281306),(1080,136354877866039),(1081,1035941177416278183),(1082,118209782366367),(1083,106115489857681),(1084,68916741670855888258367620),(1085,1135026966690889852),(1090,3547457),(1091,8412688192242479177875),(1092,8412530547011919970436),(1093,139103590424753),(1094,126457259556919),(1095,131405061881911),(1097,968391031363379333),(1098,124807321936022),(1099,1004420927825969182),(1101,2109551357672841624852033526038545),(1103,3449161),(1104,3481929),(1105,3514697),(1107,106114684649632),(1108,7181353014),(1109,14610298737421724516418),(1110,981897982156013608),(1111,1026900988382969956),(1112,900800198816596040),(1113,954843394345042004),(1114,959367336615452819),(1116,70125667467949770584162437),(1117,864771401797632064),(1120,180875837481028),(1121,1337624618693206057),(1123,267426484283608800525944266793),(1125,3383639),(1129,1134987379439861884),(1130,963850593599782998),(1131,1135017063770292289),(1132,139102650802335),(1134,819735405523927094),(1138,574473094970082794893887996036),(1139,3514721),(1140,1035908187637710950),(1142,3416421),(1143,3121509),(1144,309515538334565622554674102301),(1147,1121517267924459668),(1150,684627416702812184),(1152,136354877866071),(1153,16644882519),(1154,1008886589873487968),(1155,106114952658996),(1156,657604719426961424),(1157,9224227824150620070042),(1158,711647910324084761),(1159,8560262142083443769477),(1160,3416445),(1161,1387164214124421140),(1162,1873515038850056200),(1164,1139534415280119956),(1167,1130507972356915350),(1169,1121518367436087446),(1173,1040455222470844551),(1180,981897982155816976),(1182,9298059812248247607377),(1185,8302025743849005228185),(1187,37887379407770423859180202151822680196),(1190,1031445275377049801),(1191,107598382910851808959569961),(1199,5608368697541545656344),(1203,1013428126947401881),(1205,12953313437),(1208,1387164214594281513),(1215,574473094970082798742581878982),(1218,106115489833105),(1220,1013429776953016372),(1223,1491011),(1224,711649014467035166),(1231,972894630655205523),(1232,103366241173637),(1235,1040449724912705683),(1236,1031441426146336915),(1237,954875284611965093),(1238,1031448024021803144),(1239,8449581680390435315848),(1240,1139538264174731440),(1241,106115489849489),(1242,1031448023216103557),(1243,626467786025566774630070681732),(1244,1013431976445812881),(1245,1139534415213011092),(1246,127005875388591),(1247,1607906569784827977),(1248,8301958157414907936913),(1249,869295344135151761),(1253,1031442526463713481),(1260,127008962699471),(1261,17614096554156082120614521895129235460),(1264,100067638714420),(1266,127557309030589),(1267,118209782390943),(1268,1008905280967090228),(1269,126455917781044),(1272,1013428127954034847),(1274,1013431976379195590),(1275,12544348975607361216585),(1279,16980238526),(1280,1878056573977665577),(1287,574474001627545014367587459225),(1288,2150098845719447346883892655210500),(1292,1117012568181407864),(1299,10330559516384881221654),(1300,869295345208909977),(1304,9150598491985956544632),(1306,1130509071734243476),(1308,887309742174822532),(1310,9150409303414520447096),(1312,126456051720246),(1314,1071984270032773325),(1315,139103724904655),(1316,123710025072775),(1318,1116972980930379896),(1320,16980345005),(1327,1139534415481471191),(1334,139104932520117),(1335,8449599696438547423365),(1342,1071986468787331217),(1348,9150490368207477612664),(1352,9224241336049080877210),(1353,71939609680768615469858967),(1357,7933005268139210096788),(1361,76171513983565690840613009),(1363,1589817402068475933),(1365,99517413433477),(1366,104465887043734),(1367,846776247090651269),(1368,6383316631413488566420),(1369,12953575596),(1370,3579060201952221798408),(1371,12618009843414641926169),(1372,1387155418501259289),(1373,972895731106570438),(1374,12654934852911363571720),(1375,2398315440155648008200),(1376,1071984270166614182),(1377,126457259679816),(1379,15973728467),(1380,7969952816526467080339),(1381,12654610563498200170504),(1382,100617260728470),(1383,16980476124),(1384,972895731106177177),(1385,56826191963905616159858828),(1386,8449622213886123122823),(1387,7969952822025367494789),(1388,1387177408263856153),(1389,981885336094474395),(1390,16980222145),(1391,977347095474798616),(1392,977347096280104984),(1393,16980345020),(1394,8302025742199402438809),(1395,9150310206077084893214),(1396,11400380605617169367072),(1397,127558852673712),(1398,864777999537676313),(1399,139102986444981),(1400,126456722808896),(1401,977365238222061640),(1402,1135023660840157249),(1403,16779108542),(1404,139101979811997),(1405,1139548157161939118),(1406,100616455315606),(1407,100617260621974),(1408,3416405),(1409,215427258907669953401432776724),(1410,1139538264443338948),(1411,8707894651363880632489),(1412,8191327264453851922564),(1413,8523368657784919367830),(1414,2793757),(1415,106114684543129),(1416,761166618121920597),(1417,1013428127752511641),(1418,1013427028241260745),(1419,16980476092),(1420,8191327264457543041159),(1421,972895730502197383),(1422,160950945671151468505186172948),(1423,16711876809),(1424,9261116804849248575636),(1425,1044962122244104368),(1426,1607802660835196936),(1427,8117540287063462060180),(1428,126458870366295),(1429,1013430875927609497),(1430,68009641365164960433545370),(1431,139103590645948),(1432,139104060145843),(1433,262470492037476332793191841836),(1434,1139536614705930436),(1435,1126021965117055148),(1436,118760678555720),(1437,125907840344228),(1438,103366241001619),(1439,117110606307475),(1440,106115624304809),(1441,968384434159108228),(1442,7047480494406002516116),(1443,990910129817165977),(1444,15975740591099454292000),(1445,1117016417612955768),(1446,1013428127618572441),(1447,1013428127148810399),(1448,16711868617),(1449,105015844151461),(1450,3416373),(1451,139101979771037),(1452,154485410668564),(1453,1535774206540029981),(1454,3726656680787848798228),(1455,3726625148993387438100),(1456,977365239832690760),(1457,1607840598483181641),(1458,8560320698774204096645),(1459,139103120580789),(1460,139102516584605),(1461,136900472660008),(1462,855784546259771542),(1463,12819292332),(1464,3514709),(1465,9297843613625530097688),(1466,7895931627206777421888),(1467,1121502421430075528),(1468,1013430876934693072),(1469,1013428126947205273),(1470,8191327264456335212694),(1471,9335065933273479381197),(1472,129757876101284),(1473,1013428677374107801),(1474,8302007721203017785480),(1475,60449501097045837022994457),(1476,8302007725051375820960),(1477,106115624149152),(1478,1139528367697362984),(1479,7969862734086948462728),(1480,703187724824897537175839735820),(1481,1071984266475577509),(1482,1139511323186667673),(1483,905329639316308104),(1484,1139516820409262233),(1485,8523409190731657134287),(1486,7969952819276588228756),(1487,869298093920936096),(1488,1337602078234935316),(1489,1008926177124515936),(1490,15680200859556904206344),(1491,8560320698775009566884),(1492,71335183677961896652873934),(1493,8560262140434176311432),(1494,8560262144832491298952),(1495,16711852233),(1496,711652310518341665),(1497,16980492510),(1498,900803498021822473),(1499,8191327264457543311495),(1500,136353804615732),(1501,139100905971886),(1502,100617461989524),(1503,14647097636781151133702),(1504,12581147876616525348872),(1505,62871706505693199774892168),(1506,13134545706772720951337),(1507,1013431976714739913),(1508,1126024165750956215),(1509,1117015316825890936),(1510,89464348029142593159110694),(1511,100616858050710),(1512,107606942294677603507314729),(1513,1139547059529613432),(1514,1531277205324603421),(1515,7084410015749225414812),(1516,106115154313373),(1517,8523395679932774531204),(1518,8412616123095850721344),(1519,8781695134059420057773),(1520,130857454665901),(1521,136904768676053),(1522,1135034664748851407),(1523,16845750444),(1524,1071984268556165296),(1525,972895731307806868),(1526,125907840344240),(1527,1531279404817883209),(1528,76473265944738765915865238),(1529,106115489980583),(1530,76473265998790206305050800),(1531,9298230997419579277484),(1532,99135643779503741924089881),(1533,1062977069368484013),(1534,1017933926738911410),(1535,68312389455026564260602003),(1536,8412616117598292582454),(1537,16778772655),(1538,129757875667113),(1539,1026937276696404133),(1540,103366375415972),(1541,9187487471585543258199),(1542,15503966377),(1543,1387155418031357977),(1544,99135717629532080812924953),(1545,106115557138606),(1546,999917328065020051),(1547,120410818732189),(1548,1261083214357930004),(1549,1139538264443338916),(1550,851279296895164548),(1551,2924873),(1552,1071986469257322701),(1553,6198808653876867432469),(1554,2924841),(1555,1207024624592855044),(1556,99517749108884),(1557,549710667370013839713662861458),(1558,71334187369106840803901585),(1559,756683907134595081),(1560,9335097462319832858797),(1561,123709487784081),(1562,2793753),(1563,56829324605287432133439569433671221335),(1564,8301935659208449523742),(1565,154487558414356),(1566,7342659925882862485639),(1567,229261395591253),(1569,564566552341255224669725327508),(1570,8560158545545971155080),(1571,16980492478),(1572,30528070408617470642561044),(1573,66196658576715274691739783),(1574,10330505466592283009046),(1575,89464237222577360865640456),(1576,62870636653085369849487502),(1577,100067638435892),(1578,84930433299070833855250452),(1579,257515709381291294091886379016),(1580,7379409246058533036055),(1581,7674624745369370738828),(1582,139103321907359),(1583,1135024760351801409),(1584,89464237222577360865640473),(1585,1126024165952250003),(1586,569520426900938313425690534038),(1587,8523260544995784310824),(1588,37782658488106155097006109),(1589,136904768659609),(1590,136904768675993),(1591,999917878962200726),(1592,53199193175658590463164552),(1593,5111711971772587458231506138464396),(1594,4178646852091206847815849136537744),(1595,76169411045732989051043988),(1596,130857454641328),(1597,113260906135695),(1598,1337586683192967176),(1599,16980287693),(1600,89464347903039054343880729),(1601,6715317487940734992405),(1602,1265580220472336404),(1603,16711950549),(1604,2040037),(1605,4219219100147671792618166002262152),(1606,15053002578593220976646),(1607,16711950551),(1608,1062975419295621284),(1609,6715326495144419672197),(1610,12953493664),(1611,7674633752569565028488),(1612,2150128559605231334346751075393563),(1613,227806659411078104409348145160),(1614,2040039),(1615,963857191877664901),(1616,1013430876934627488),(1617,25692182563632427506515976),(1618,1013430327178879174),(1619,972895730301067411),(1620,1531279404348022804),(1621,9150553435095270719608),(1622,16711999710),(1623,869299743590973588),(1624,1126023616330735799),(1625,900799093062967305),(1626,869298644079460476),(1627,106115557081245),(1628,123709823377553),(1629,106115154485408),(1630,68725181423645),(1631,26296350424615404213313556),(1632,954862087519248519),(1633,1044962122512392367),(1634,8412584595705879208104),(1635,1013416031849660573),(1636,109413689344135),(1637,74960337616136971368841336),(1638,8560302678878136598664),(1639,16711950537),(1640,16711999704),(1641,8301827550826086908040),(1642,972869339471618183),(1643,7969808689242353901701),(1644,139102650876063),(1645,869295345208918173),(1646,1130533264211607716),(1647,8302007727800557576352),(1648,8707894644217054830756),(1649,84628017435291377369079833),(1650,983009019136208714960300400665),(1651,71334740861516989099909265),(1652,703177750965524787600768081940),(1653,127008962617545),(1654,1013431976446255264),(1655,8302007728900068868255),(1656,1013428677844263072),(1657,8302021240249377882269),(1658,1121524414547656776),(1659,69520245214845787398537369),(1660,1071983720075149383),(1661,136903560691796),(1662,3481957),(1663,972865490711134341),(1664,127008694001823),(1665,869295345343258784),(1666,1035947224730230935),(1668,1040435979809603759),(1669,127008962699465),(1670,815247201609703581),(1671,106115154460838),(1672,1013431976379195542),(1673,103366240837765),(1674,819750800968704151),(1675,105014636109975),(1676,139105000005820),(1677,8302003195060381991048),(1678,117659958829142),(1679,841874186793285181288087486549),(1680,564567155771003225575670390932),(1681,7969952822025031950489),(1682,1071983718196297894),(1683,124807187701924),(1684,16779108574),(1685,124806717800596),(1686,968391031027835033),(1687,137451705606319),(1688,1071982620496699568),(1689,1139536062332706984),(1690,1013428677844189334),(1691,99135754491495030840434705),(1692,860288146155643045),(1693,122057469034655),(1694,1040432131183337631),(1695,9224227821401236897926),(1696,1135012671898640540),(1697,1031423832416747653),(1698,131403921899695),(1699,5679688767732671858479633814249497),(1700,100617462079638),(1701,9335183005420965167254),(1702,1013428677844287638),(1703,1117015861279785025),(1704,869295345141809302),(1705,100617462055062),(1706,8301827554674377588872),(1707,106115154485398),(1708,139100905988277),(1709,130854166053036),(1710,14899576991),(1711,9335052405979909374110),(1712,99135643833552435346219033),(1713,16980222140),(1714,104465887043719),(1715,1044962122311327951),(1716,123709488111775),(1717,139101174472878),(1718,8523427206229543993549),(1719,15973466291),(1720,7932955736241568268441),(1721,139101174423712),(1722,7969952822022145908869),(1723,14899724460),(1724,100617461948569),(1725,9298185943824139460677),(1726,125355601207437),(1727,824258248953725061),(1729,123709823844559),(1730,959366238379032733),(1731,9298185943824139755625),(1732,18135842788718783878053908),(1733,1878056573507805204),(1734,13892944031),(1735,69521425968616984666554568),(1736,1139548158973976733),(1737,968382234062151812),(1738,1139540462392541341),(1739,106114684526745),(1740,7416370328337436999816),(1741,15504023687),(1742,453139858071396603970599354503),(1743,963875881762955350),(1744,53198639737299335484866695),(1745,102762421323924269040902169),(1746,1265562078530797588),(1747,27808430103891370167140360),(1748,7121298993149788815517),(1749,1387177408263987241),(1750,16711868629),(1751,1044961021927006341),(1752,999903033273082013),(1753,13134644787616005333065),(1754,10404368998033204142103),(1755,1130522268155822230),(1756,1067478469435760787),(1757,968373436358566035),(1758,9150598493085333971064),(1759,7969961814378463568007),(1760,968380035039117471),(1761,968380035039142047),(1762,74961333785352945877303326),(1763,139103322169534),(1764,1062977070912110768),(1765,8560316177031829520541),(1766,10330559504839942021139),(1767,1116998823278739486),(1768,9150589481488167305336),(1769,9335169512215812751480),(1770,229254349103124),(1771,120411020517574),(1772,6288161064909165505712281920725017),(1773,139102650900639),(1774,127008761258182),(1775,10330424396851120906248),(1776,128108607766600),(1777,1076486768202145926),(1778,6715317451105015078933),(1779,8117540287063797440669),(1780,9335169512214873211000),(1781,972895731106570441),(1782,1139528917520589001),(1783,981886983952621719),(1784,106115154288793),(1785,62871559003799854209179781),(1786,869298093987987615),(1787,16711868569),(1788,7084207323526202335329),(1789,8302007724501753921695),(1790,1035950524204638342),(1791,16711950489),(1792,7969961827575153287318),(1793,9150553421901131186296),(1794,7121258459652959666300),(1795,16980082861),(1796,574473094970082794893888102536),(1797,869299194305110195),(1798,139105000005852),(1799,69520355926838175625183392),(1800,139103120580767),(1801,7969961814378463568020),(1802,15503728817),(1803,68009641239055924328562821),(1804,8191322758108935544991),(1805,37480722203628425615786028),(1806,7969817696441138839687),(1807,8191327264458147291289),(1808,2072769),(1809,139102986404013),(1810,32038895664264827462058000),(1811,131404995559591),(1812,7969808679346279424133),(1813,7969961814377993674887),(1814,1040457422299799725),(1815,999917329072070806),(1816,16980435166),(1817,950370032562618505),(1818,69521167687169556727668870),(1819,569517707998579934010404946054),(1820,1031423831812808851),(1821,106115154387104),(1822,10330415388002196004872),(1823,1004420927289032734),(1824,9150611947249232846885),(1826,1044961022799421613),(1827,69521536518458893304922271),(1828,10330559509787811454981),(1829,8486204891529061244949),(1830,1535784654316535844),(1831,106115490046128),(1832,52896666541324006669254792),(1833,972895731307823254),(1834,74960817064825511073480744),(1835,16980123829),(1836,12618036868861838041110),(1837,1071962826938441894),(1838,136351656640599),(1839,8486358058452854882472),(1840,104465886789671),(1841,981897982156275784),(1842,869299193365397661),(1843,122058743996573),(1844,122058073063596),(1845,9150233644881338966041),(1846,106115624304815),(1847,8449622216635707965641),(1848,31435465893739874790965256),(1849,1035925232349929606),(1850,1139540463198052540),(1851,1062977070509400240),(1852,7895918115861831000198),(1853,544748932320315260028465684628),(1854,7969961830873688367239),(1855,12544240884268099248148),(1856,1013431975439237273),(1857,136903425572948),(1858,1126026915805282482),(1859,2213847997219260776468),(1860,990910679573217413),(1861,27808430103891370167156756),(1862,3579051193653321211926),(1863,8302034753247350628505),(1864,8302034752697594519705),(1865,887312492832915590),(1866,626466576952128180762808254664),(1867,10330613566177009647636),(1868,12544222866020157857817),(1869,127557242003632),(1870,16711753881),(1871,18135842793220184280825864),(1872,14899724463),(1873,1013431976714756297),(1874,136902083272768),(1875,1062977069368320145),(1876,8117540287063193264261),(1877,1013431976714281105),(1878,127008761307337),(1879,118211795476633),(1880,1071975473000079558),(1881,6641530511650326749316),(1882,15101190334),(1883,1387155418836803613),(1884,75264081897717705106325636),(1885,1139540462862344349),(1886,7859218291844371890324),(1887,1013430876867109009),(1888,1139538263033618577),(1889,3578961113414436593686),(1890,8449581680390569533588),(1891,981888633220071579),(1892,70126220946839223790018693),(1893,130856984756383),(1894,13893091487),(1895,1013431976244912329),(1896,8264573720276410548248),(1897,8486511133003174191143),(1898,89464348038147043567673352),(1899,16979976351),(1900,1026937276696404117),(1901,11400556267444791484452),(1902,972895731106570390),(1903,1535760461839237140),(1904,16711852185),(1905,1040450275608510671),(1906,9150634525732254580777),(1907,62871706577752443885592712),(1908,14899863742),(1909,569519521424225367597751271558),(1910,8302034753246813757597),(1911,8449622214436684669076),(1912,1013428677374107793),(1913,999917878962176135),(1914,8191327264457945718919),(1915,1121518367436087431),(1916,1004404982089474194),(1917,569517707998579937309006938246),(1918,136904768757975),(1919,9150598491986426708088),(1920,1013428677710028960),(1921,1121520016568869021),(1922,4827797861075714388567685699338398),(1923,16711999714),(1924,139104194666711),(1925,2039977),(1926,1139541011276013700),(1927,8191322758109539254407),(1928,1139528917520195737),(1929,8560262141533687939208),(1930,69823804974946434722029711),(1931,70126220906298579530875015),(1932,1130525566757953671),(1933,8264843959344669401113),(1934,123709488177312),(1935,1062977069368484009),(1936,16980418780),(1937,8449599694788474871961),(1938,968373436022988947),(1939,70126183859670450447646854),(1940,990910679572783251),(1941,99135754595081671299113028),(1942,1071986467646464175),(1943,1013430877135978650),(1944,118210453299357),(1945,569519521387309359252769267859),(1946,125908309442644),(1947,8302034751047790502041),(1948,16778797231),(1949,824242854582845526),(1950,1139534415078547637),(1951,16980418748),(1952,2040009),(1953,7563957791726800871560),(1954,999919528296767638),(1955,9335083944373252595860),(1956,69521425950593788385869958),(1957,1035942826683719814),(1958,15503966419),(1959,70126147096801536703266948),(1960,8117504253867792375965),(1961,959366238378950809),(1962,125907236135081),(1963,14899667116),(1964,120410953269398),(1965,106115154362518),(1966,16980385999),(1967,125909249401001),(1968,968374537145335967),(1969,74961702832839809687953528),(1970,999917329071923353),(1971,139103858819255),(1972,586853704731496090487578239174),(1973,3726625148993387438105),(1974,815248850004713617),(1975,614086269680406192556596240504),(1976,136904567349401),(1977,1031430430090764457),(1979,7969961813278951940243),(1980,591805464962424588981524570308),(1981,869287647956467848),(1982,136904768757973),(1983,1126026365982359730),(1984,1031424932129742981),(1985,31133418915280303409061913),(1986,959367338091905181),(1987,711647912471830561),(1988,8265145769249180598430),(1989,981897982155882520),(1990,65894058146376852752597022),(1991,8449626716386238996613),(1992,8302034750497363517593),(1993,99135754568056224505733137),(1994,1135013221117460604),(1995,116010624778388),(1996,1031442526463664276),(1997,1139534415213011077),(1998,9297969744653746610197),(1999,8191322758109136871577),(2000,1531292599292960788),(2001,8301967182756440096913),(2002,4612068841989846802454),(2003,70126220951341722898841734),(2004,8449599694789079015572),(2005,8560081978854747472005),(2006,123708548309145),(2007,102816619528358),(2008,136904768757961),(2009,968391028141875336),(2010,136904834859108),(2012,126458199482454),(2013,1013428127752831126),(2014,1013430876733251744),(2015,117659958976598),(2016,169880721203220),(2017,14362787961),(2018,136353804124215),(2019,16644751542),(2020,1013431975707672733),(2021,1139534415213011140),(2022,75264118773201901591314632),(2023,999917878961578119),(2024,9335052405979573805214),(2025,4503227309703474807797720865194118),(2026,1022438075987951764),(2027,10330469432297236119560),(2028,10330568530181138620424),(2029,127555160875089),(2030,977398225181523992),(2031,1121515609998917656),(2032,9150292209824074612856),(2033,8781695141205171814550),(2034,8412679160296561352741),(2035,13893116063),(2036,262470492037476332790507159556),(2037,136899398795288),(2038,1013432525396312088),(2039,10330613552982870097937),(2040,869299194304897169),(2041,124809201172684),(2042,999917878961954963),(2043,1139534415682314385),(2044,9150233644879728287753),(2045,10330505479785952739345),(2046,15637946545),(2047,711654505246302225),(2048,954848886466486293),(2049,123709488275606),(2050,8744747577974843482260),(2051,9187523500932317577288),(2052,549710667369995835210221011076),(2053,8707908163811694452869),(2054,864795044384989340),(2055,1126030763625996460),(2056,8302030241949530955840),(2057,515045321926098099812703469702),(2058,1013430876934217873),(2059,106115154485383),(2060,15504023718),(2061,89464348029142593159110664),(2062,8302034752697594978464),(2063,8302021240249378316448),(2064,968374537145335961),(2065,106115490046112),(2066,93091014645392451370721300),(2067,1010191111911895880212456988738),(2068,972865490711109768),(2069,10330316306611035054088),(2070,11437260579115939127321),(2071,93695551328666361425813529),(2072,869295345343234214),(2074,84627943648308485461057558),(2075,3209972179399069605907),(2076,1040457422366949576),(2077,1013430876934512785),(2078,31435797822528365793714184),(2079,954875284611965077),(2080,8194885793539350070424046468931616),(2081,5608458752490387791896),(2082,14942245541958624911366),(2083,76169742915970285777748092),(2084,864790092622602292),(2085,7969961814378463568008),(2086,106115154460822),(2087,8302034749398522790045),(2088,9298028307393566179382),(2089,123709756547255),(2090,869295345208893585),(2091,869295345343234198),(2092,9297974255951700525110),(2093,14610298719827592028177),(2094,11363487112520941248532),(2095,8449622206189340754073),(2096,15504023750),(2097,126454306889756),(2098,1013430875927584921),(2099,9334903781686459678748),(2100,119688268305299409180672066),(2101,990910679572848773),(2102,1139536613296603300),(2104,1387177408666705956),(2105,9335079444064575684662),(2106,137453853221047),(2107,99135754523020228232028167),(2108,1062977069368598727),(2109,26296350433634148407255060),(2110,129757876101316),(2111,8301904131263621701780),(2112,70126147164368727669645445),(2113,127008492757151),(2114,6678424000340991131676),(2115,1121514519010779269),(2116,136903627710633),(2117,66498779238544706290983045),(2118,1013431976714297489),(2119,8486204919017993150497),(2120,1071984268623208631),(2121,1035947774888738918),(2122,1139532766280851615),(2123,127006881947814),(2124,869298094659117216),(2125,1878056576125411401),(2126,896316943107244164),(2127,9335169517714511872120),(2128,16980123837),(2129,1031448023216292015),(2130,7121294493398921978023),(2131,30527775260712291088408584),(2132,8302025743299115630788),(2133,1035927981732978822),(2134,1013430327178879111),(2135,14899601567),(2136,84628386424209449347653654),(2137,1040457422299799716),(2138,12819202207),(2139,8264952076524132671509),(2140,9261305960982004490390),(2141,9335169515514951745656),(2142,12819341489),(2143,810733705034899477),(2144,864774699728445464),(2145,1008911878036856928),(2146,136904230862944),(2147,69520355926840925008314536),(2148,1071984269562871977),(2149,10330568523584068886553),(2150,1139541561568633005),(2151,1031427681043259561),(2152,105015642783903),(2153,136904567357609),(2154,137453853335751),(2155,89464347903048400192700433),(2156,1076464776828543126),(2157,103916332499109),(2158,16980123831),(2159,74961259836229473207877752),(2160,89466598545441380863647761),(2161,1031444175731146949),(2162,6678405983748827086872),(2163,824258248953766023),(2164,1071980419862626473),(2165,3468379739159299039239),(2166,75566055071188231870718099),(2167,106115691372716),(2168,1040432131384615062),(2169,15089819494548301324294),(2170,1013431976714690720),(2171,123708011634845),(2172,9150409306713055330424),(2173,9150287705672744869909),(2174,16644489303),(2175,139101979730077),(2176,68010047270111171421732997),(2177,9150598490336890814584),(2178,869298093987979417),(2179,65289669010057028514816145),(2180,1044962122311000230),(2181,1135043453593067585),(2182,9150233644879191466009),(2183,9150598490336890331256),(2184,9150598493086474805368),(2185,1265558228897800221),(2186,138550679928919),(2187,1013430876934242449),(2188,1008928926440464542),(2189,9150346253019401756792),(2190,127008492986587),(2191,5030423864941480082096185101459478),(2192,1878104955240751145),(2193,1139534415078359193),(2194,8449599694789079015577),(2195,9297920205609078169724),(2196,815247201072816281),(2197,37782510914131023553019924),(2198,126455917502516),(2199,1117024113858805880),(2200,126456051843159),(2201,16980361436),(2202,37782067949077225378332692),(2203,15436529751),(2204,8449568167941815607444),(2205,16711598167),(2206,138553901154391),(2207,8560320680630919962790),(2208,127558852673729),(2209,1139531116745236676),(2210,136904230830167),(2211,69218862422775455957721223),(2212,126456723087424),(2213,1004420378071195782),(2214,9187478466036428349572),(2215,1126024165750923445),(2216,8486403073003550941265),(2217,84628386433217748785111057),(2218,9150485859658302169097),(2219,139101174489276),(2220,16980123839),(2221,8375646055617254277252),(2222,1265567026333163540),(2223,8560262142083443753095),(2224,119860794826885),(2225,9261337509272361509036),(2226,1013428127752855750),(2227,8043708269824144621700),(2228,1031441424804364421),(2229,8781663611061588770958),(2230,136347764326487),(2231,1135012122142826652),(2232,6752301057431852613767),(2233,7969952822025367265413),(2234,900812294652584073),(2235,959370086871089305),(2236,136904567349461),(2237,4706086069875033720009534223843460),(2238,215419702752330945951726510088),(2239,136353804714048),(2240,70125741290952663082532997),(2241,869295345074798742),(2242,995412629462950021),(2243,6936696433976968110220),(2244,995397782834733202),(2245,170158797070203461017491916287379673071620),(2246,1013430327178879126),(2247,1139536612960993444),(2248,8080646798916378140820),(2249,896314743211597958),(2250,1135030266232430748),(2251,1013430876934185105),(2252,67103426741923787264565398),(2253,139104194584783),(2254,1062972121566142640),(2255,8523368657784918950023),(2256,118209782268051),(2257,7674714813513627435144),(2258,8449599695888791535749),(2259,1121518367771648213),(2260,1589824000480419869),(2261,66498779337617298539855896),(2262,7895909108658213396501),(2263,7896017197252722999317),(2264,1013428677844287623),(2265,136902620143688),(2266,1130540409090015287),(2267,13422485576),(2269,9335065929971185983633),(2270,139103657705574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756146 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db4296cf5f0619 0xe1c2964651912a 0xe1c328452d8f0a 0x1e345404651876a) (w 0x407249bc5dd0e87 0x1e5454049f38cea 0x2db678589de958b 0x1aba620c6f52035)) (q (w 0xb2c6874d078c96 0x36060b986d91a06 0x25fa562cc8f1589 0x2a5a4bfc4e90a5e) (w 0x34f454f4e439ed6 0xfc436581890f22 0xe844c180050006 0x258c087811d1112))) (q (q (w 0x34f618d83811502 0x22846088c9d153d 0x35ec69e8ca9118a 0x2db453182d1152e) (w 0x176c5408dff12c6 0x2b1450a85e714e6 0x34f4084913c9a7b 0x2a045628a150636)) (q (w 0x2d7c54b4ac58bb6 0x29cc56281231912 0x37fc4b18b6d0bce 0x2b16667879d14c6) (w 0x72e0e5863f0c39 0x2db62c4863b1cdd 0x67c8938f770e85 0x1e3c50a4743926e)))) (q (q (q (w 0x2a04737c1771a7b 0x95c0d94f5f8f1a 0x1f47d54937926e 0x3eae3c68aa89eeb) (w 0x234a7dbc3790a35 0x406e873813d025a 0xbda80ec51b1519 0x104c5f95033852e)) (q (w 0x411e03d904697e7 0xe046ab81a11b01 0x1f3a6c0c79b0f3a 0x3a2837c7a90d0e) (w 0x11c1ba80a30082 0x3eac64e913ca373 0x44f629b80ee9f57 0x132a8dfcee11551))) (q (q (w 0x1e1c66b51c18e06 0x59e0b38cd79aea 0x234a6bacfab1501 0x2b928e1c17502d6) (w 0x35d2572c5890c76 0x471e32391c5968e 0x1d2219fc33f06fd 0xcfc3bb87790d8e)) (q (w 0x1f4456386910b62 0x17a433e87531372 0x21ec0a083a90ada 0xcfe0fd8ae5238e) (w 0xe040b98c771a7d 0x28d419f8a150d96 0x2a348e2864b0282 0x24dc0b381ac867f))))) (q (q (q (q (w 0x2aa42f4814104ae 0x10920b3ca8d158a 0x19f419f826f195e 0x471c43d85e90282) (w 0x59c4d28a8d15ca 0x2c8486a8aba82cf 0x2a0433b826f1a82 0x1d0c0d9433f9f56)) (q (w 0x3bd4749833f035a 0x2a0469685870cee 0x471432581671f56 0x2b9455491c710f6) (w 0x5045468ac50bd2 0x335c8e18d7482cf 0xcfe0a081ad0366 0x411a212d16109d5))) (q (q (w 0x5040d78ebd100e 0x22c3068fce8d8f 0x34b42c380210a26 0x9847d58a81168e) (w 0xcfc0b3869304d6 0x46fa010c141035e 0x84045c1670a36 0x449c0d740218d8e)) (q (w 0x1b1c01081411592 0x183422a87ce8043 0x5d42898e930c22 0x2a045a38d2d0b0e) (w 0x5040458b8f1f56 0x840cf81670d26 0x175c6ba4021867e 0x4b484e40218042)))) (q (q (q (w 0x3822045c381027a 0x12e404282950e3a 0x2a042f0812d11a6 0x59e09e80211f56) (w 0x243c17b87690069 0x3c9a01ac71d1e4e 0x34ac38e8035096e 0x5dc0ba91c30526)) (q (w 0x3eac54085e11536 0x3edc17b4035810a 0x2145c2871d151a 0x234c25c90891552) (w 0x2a0409e85e1025a 0xd601a81671f56 0x59e8938f5f035d 0xf140f3861703ad))) (q (q (w 0x5ac3f88f770b92 0x3eac5408ad102ce 0x146a0b3cf97074e 0x115460141e79f2a) (w 0x2a340f3851b196a 0xe9c3fc81670bba 0x2d020b3cfab1502 0x1a5455986831d8e)) (q (w 0xa3428d825504c2 0x234c2c791c30fe2 0x3eac54081670526 0x17746a641e783ce) (w 0x234c2c781e7151a 0x2a040b382932386 0x426c1d541679f56 0xa5434a8a970cce)))))) (q (q (q (q (q (w 0xae470241e7851a 0x24f44c1862d03ce 0x146c135826106f2 0x6a42ee8225151a) (w 0x59c0ba806d035e 0x845398fab1502 0x31b2010c03514c6 0x8455480358e36)) (q (w 0x2a02010cfab1502 0x34f201acfab006a 0xd455480212036 0xd62c78d4c8043) (w 0x2aa20b3c5dd02d6 0x79e7d58a811bee 0x1e3c82c42b99ebe 0x353469a8ac71c4e))) (q (q (w 0x79c01086790572 0x79c80e8fab1502 0xae628d81e68043 0x3eac54085dd0041) (w 0x4142010c2b9151a 0x39bc01081e70f1e 0x860f38fab1502 0x89411e8c95143d)) (q (w 0x23cc5b88ca883cf 0x18dc0f38da68573 0x11146b288d483cf 0x25dc1f881430262) (w 0x29b40878a8103ce 0x1e4c5038bbd1812 0xa144f6827f08ee 0x19435d86d30e42)))) (q (q (q (w 0x66a0f3c2d1099a 0x10b44cb433fa2ba 0x1b0c0f3879a8757 0x16540c685ff0dea) (w 0x29e415c8477099a 0x16540c685ff193a 0x18d41ac41e7899a 0xf2c53a42b98c4e)) (q (w 0x43c35d82d10032 0x4744bb812313da 0xaa418b4359943e 0x9fc64f90d10766) (w 0x2ef436588891852 0xc5e35d82d10702 0xf2e21482ab1901 0x13dc31385671ce1))) (q (q (w 0x8c40e184f989f2 0x47403284770dea 0x1f9c40e90f3117a 0x70e1ae8121022a) (w 0x6640ad84f91b69 0x206c23b835d0386 0x207487988bd023a 0x19409081150fce)) (q (w 0x160c57541c38dea 0x24c44cb87011eda 0x91c1188a7914fe 0x320422982b10fae) (w 0x10641e583bf0386 0x27b400c8a7514f6 0xa0c44286bb1ed6 0x45437a80651086))))) (q (q (q (q (w 0x411408e89770242 0xc5c50341c3946e 0x11dc37a81c3077f 0x3dac4f68065031a) (w 0xf2c1df41c3821e 0x28dc82281c307ae 0x27b40c6847714f6 0x19442182831ed6)) (q (w 0x48408a810f0dea 0xeb42278c808387 0x281c0af8313055e 0x1bd408781c3062e) (w 0x27b4032818d08ee 0x210c40d886b1ed6 0x1acc33f863882bf 0x160c88b864f0c7e))) (q (q (w 0x8c44988977132e 0x66c13e8225047a 0x29d4032815f03ce 0x1aec7b589ed0032) (w 0x46ec4bb415f9036 0x9f4112823d1262 0x29d403281e70336 0x1aec7b589ed0032)) (q (w 0x70e0af8a811036 0x43c08e83e712ed 0xb440af8a810386 0x3dac4f6801914ea) (w 0xf9c53a415f8d76 0x4744f689770032 0x1aec168810f0246 0x9f6032833e8387)))) (q (q (q (w 0x29d40ef879d1f8d 0x79c7b589ed0032 0x79e35d8a810386 0xa0e0af88c91951) (w 0x2a040e181e7143e 0x281c0ad83aa8387 0x66c0cb82251976 0x287c65488c91036)) (q (w 0x6453a80650506 0x79e7b589ed0d76 0xdc3f3906917dd 0x23246b08bf90a7e) (w 0x4841ac815f114a 0x11dc53d8a37022a 0x36cc27d40378386 0x43cc64641218956))) (q (q (w 0x91c1ae81548507 0x36cc42388b70ace 0x14fc09082830072 0x23d46b08bf913ee) (w 0x57c00c88a51192 0x70c0f38359006e 0x28dc0328f6b13da 0x11dc37a86bb14f6)) (q (w 0x48615f8c44806f 0x1d220afce270b79 0x1f320e1c3310a72 0x16a43be89892122) (w 0x16d20f3cf070e9a 0x351472f42838926 0xc4e2398c10855f 0x79a18bc37506d1))))))) (q (q (q (q (q (q (w 0x79e629912d0e02 0x79e0f38c8f13d9 0x22e219fc005030d 0x1f6418d435980fa) (w 0x241c4f181e713de 0x453443c41e78f2e 0x141c32d431b8b0e 0x7c5d3436989fa)) (q (w 0x3a9a1d5c7831e9e 0x9747de43ad8e72 0x12f433b8f90877f 0xf9e0f38bb88797) (w 0x2f2220cc6f90a89 0x27a2227c30d17ce 0x79c4fc87d10cf2 0x13e63a684ad13f6))) (q (q (w 0x13ee2e786dd0fa5 0x41221f3c4f907cd 0x79c4fc83e7086a 0x1f5c71889fa89f3) (w 0x27bc3c689ed0cf2 0xf9c21a89e309f2 0x27e44f581e713f2 0x14cc19943e783ce)) (q (w 0x387c3c0815e89f3 0x18648268f5b0b9e 0x3ba0afc43502ee 0x14b41da4533814a) (w 0x1f4819445988b2 0x16f60ae85b88acf 0xf9c0f389e113f1 0xde43828aea83cf)))) (q (q (q (w 0x185e02082ce87cf 0x229a363c05d09b1 0x291236ec7770e7e 0x154437247019ef2) (w 0xfec4458cc48aa3 0x3c2c53f46e586f2 0x191c7f386388e87 0x1fc633e8cec8ed3)) (q (w 0x1dda403c67d21e9 0x193439d87c3217a 0x1d3452386390aee 0x1e2c53c84ad0b52) (w 0x211e64a81e6903b 0x15dc3a68e150db9 0x2a043eb8a1f1f72 0x414c7e146dd903a))) (q (q (w 0x287c36e88070c72 0x1b7640e8a810fae 0x14a431c85a91f71 0x38ec7df486b8ada) (w 0x1d5c66387d090f3 0x18fc31c867d0ea6 0x32f44bb47578c9e 0xe5450347578eae)) (q (w 0x1f442f4843512aa 0x265c33e87530d66 0x192c3b4863912ee 0x1d5c53286470c76) (w 0x1b7443c886b1fca 0x207454087d7143e 0x2a043eb8a1f108e 0x40bc4cb4395903a))))) (q (q (q (q (w 0x452a36ec4170876 0x41846cd80bd1a62 0x3ee23abc74d1c2a 0x1da63c78a070832) (w 0xe52435c7370d9d 0x2a043eb8a1f0ed2 0x304c0f34395903a 0x21e621a8fc28ed3)) (q (w 0x2a043c78d73140d 0x29d43ed87d5143e 0x12b47dc4395872a 0x79a452cfbf086a) (w 0x1c0c8a048a79cae 0x2e436e48b78afa 0x2e621a8a0700be 0x299236ecf7303cd))) (q (q (w 0x274429880370b5a 0x1dfc1f387770c72 0x1a8c353867d14aa 0x22dc3e68a770d52) (w 0x1d3470a8757017a 0x21e43c58a790b52 0x1f5453a8b7512aa 0xe5422688a51502)) (q (w 0x1f5c40e8a80872b 0xe5450f87db14ea 0xf7457483928d53 0xfec0f34757824e) (w 0x21e601b8a64903b 0x229635b86f91c89 0x29ca45ec5d1203d 0xf1c18648f58c5a)))) (q (q (q (w 0x24de3448dd0920f 0x467a141c6470505 0x28d40f3493d82ea 0x27861c08f529313) (w 0x2d824f1cf0b1b01 0x1e743cb85f72366 0x322400c89cc8bef 0x295c2fd85b71e16)) (q (w 0xd1486d49e992a2 0x27942738b9716ee 0x1c7c23084630782 0x2e21e0c71906f2) (w 0x281c53c91af02b6 0x44dc49889d1132e 0x8dc1c68c9d086a 0x160455983fd0876))) (q (q (w 0x1c64230846313ca 0x2e658f85df0782 0x139e53587931409 0xb4a38fcc9d1cbe) (w 0x35d438f862b0246 0x11741e983ef0786 0x2e41b3855f085e 0x2c7c2ef8baf0782)) (q (w 0x311c3b18b168173 0x2e2169d1592142 0x383a05cc8470bee 0x32741e1c413086a) (w 0x2f648118f0b1ae6 0x38f222ec38d07df 0x296238fcad910b2 0x199c10647639912)))))) (q (q (q (q (q (w 0x56c0748cad016a 0x264c0518a5b0466 0x105c21d8ab30f26 0x46d43e640b586fa) (w 0x2d64478051016a 0x296c42e82b11749 0x372c78389710dd2 0x1f3422f877d07a6)) (q (w 0x377a106c2850d76 0x83421d89930466 0x2d61be888f016a 0x264c52a88971ccd) (w 0x264a106c76d22a6 0x117c4d98417205a 0xf4c089811f0556 0x25c44898dab20e2))) (q (q (w 0x20a44158b5510ce 0x834496837d016a 0x2d61428a5d145e 0x37d42a48f892009) (w 0x2bac656877317c6 0x37843a68e15012e 0xf4c087879314b6 0x303c4b8891314a6)) (q (w 0x1e5c05a881316aa 0xa1435d87af0d26 0x30c6568f48816b 0x29544c988970876) (w 0x5440b1815b0fea 0x18cc56c851d10be 0x2d44b9811b07ca 0x117450189cd0ec6)))) (q (q (q (w 0x2d678588470172 0x2e405a82d314c5 0x1e5c56f8b1e816b 0x2c7c4a840b992a2) (w 0x408c2a283c28187 0x1c641c682d917b2 0x177c4aa87070782 0x254405c85950186)) (q (w 0x2d642385f7016a 0x2e246fe80431999 0x1e4c54240b98afa 0x8363ca8a748187) (w 0xb6658f85f10bbe 0xf062ed91b714a9 0x295c1e08cd11119 0x280a05ac0b505b2))) (q (q (w 0xe3405a8f4107de 0x8bc0c840b5908e 0x2734142839685b3 0xf0e1a282ce8783) (w 0x36b464e8ac314a9 0x17ec5c38c3887df 0x24b222eca5314aa 0x3fbc3c98c011546)) (q (w 0x33f440c8a5b178a 0xf0442e885f193a 0x176c6448a5714b2 0x3c2c4e6838d08ba) (w 0xfbc52981230f5e 0x204c6c58a588783 0x295c4968fef1912 0xf044b9826904ca))))) (q (q (q (q (w 0x27341f78a530246 0x17dc05a879d1e16 0x2d47108a62816b 0xf0664e8a78816b) (w 0x2d21f7ca070f26 0x48c89540b59e82 0x17dc05a8fea88bb 0x62409a8888816b)) (q (w 0xe046ab9017193e 0x1d8e7a091b28a3b 0x20a664480c10c61 0x2ce46478dad13d1) (w 0x1d8c7a0879714aa 0x2d62fb80b503ce 0x2d0a0e5c6750395 0x7363d48683039a))) (q (q (w 0x3d1233ac2691a0d 0x191c59347638d06 0x219e2f981411057 0x2faa25ac4b509d1) (w 0x2f9c1e848899d26 0x44fa446c30d1566 0x155410d488fa14a 0x3dd43a44555843e)) (q (w 0x1c7473b856706b2 0x77e2be81df06f2 0x460a1acc6791ead 0x43bc55683b917e6) (w 0x225e70590c68acf 0x243a4f4c5350e91 0x198a487c703096e 0x15a633b856913ea)))) (q (q (q (w 0x32c43e88781055d 0x243c0ef84350cf2 0x15a20efc57d0bb2 0x15a627e85070962) (w 0x18224f5c78d1f71 0x1e3435449ed86e6 0x25520efc1df13df 0x470488049f98f1a)) (q (w 0xc2f9807b199a 0x1ad24fdc48909fa 0x25da517c6b30c1a 0x1c3c73b4a358f1a) (w 0x18e63c68638946f 0x22dc523c78b11d1 0x414c75a800b001a 0x32ec0f34a5d886a))) (q (q (w 0x10401f83b894f7 0x364c23684e89537 0x2c2255dc18502fa 0x463406d4ac38cf2) (w 0x2b262ec817d194e 0x2972574c6711d45 0x6144044a5d83be 0x13fc0be80349013)) (q (w 0x13fa01ac5d91012 0x1794415480982fa 0x2c8631881e69057 0x297401a850313d5) (w 0x13244fa403583be 0x2f43c58a5a83bf 0x1e3452a84350cf2 0x1f545314035806a)))))))) (q (q (q (q (q (q (q (w 0x1b6636c85448993 0x79a52ec43508c1 0x2bec0f344238846 0x2c9e64b8d6a95f7) (w 0xf3c2d98db9040d 0x7de0fb877f0c36 0xd9c2af8cb703e5 0x437426441f384a2)) (q (w 0x433a1e7c03514ae 0x844b144c9911e 0x223e14c82428c37 0x2ce6315863312e9) (w 0x116c5a08e151ce5 0x1dc0be8904968f 0x70c3a480ed2232 0x16043bc87770e1e))) (q (q (w 0x2dde3c68a7496eb 0xd1c5ba827502ee 0xfdc60984570eaa 0x343c1098b4707f2) (w 0x32543188d57202e 0x825bac381086a 0x1dc4044b858faa 0x70c3a480ed2232)) (q (w 0x16043bc87770e1e 0x355c1098b8504ea 0xfdc1fc8c950c62 0xd1c16183eb0abe) (w 0x343c5ba8c130692 0x2d1c68746318702 0x18c421a90171013 0x79c1c083cf006a)))) (q (q (q (w 0xfec3728e4e879f 0x29d21e7c1e7079e 0x47c4ed43fb8676 0x1b961ea8ab88c63) (w 0x113a25dc4bb0019 0x48c7d049db9986 0x2b165628a8c96eb 0x2e163ac84bd1d61)) (q (w 0x1c1c5328f6b14a9 0x286a383cb8d14ee 0x2e1e5118a1d1ed6 0x47608e823d1b4d) (w 0x43cc8134b898c6e 0x34225c6d07717f2 0x3dac4bd44318862 0x640f3497b92e6))) (q (q (w 0x2e3e8c481ee8033 0x8525c3cb871295 0x1c7e4864f0156 0x1a055c1cb04a6) (w 0x2fda5cbc64f0c7e 0x1f6421b4b939726 0x2e962ef87a0886f 0x2c2a5dccbaf14b1)) (q (w 0x133405a4abb9576 0xe1409a83a49617 0x161c2ea85ac97e7 0x303e1ef839297ef) (w 0x1a0c17583c910c1 0x222644481e68793 0xea44c783e32315 0x30e684d889c9827))))) (q (q (q (q (w 0x7e2622c1711c01 0x16248c84207840e 0xe861d081e698a7 0x32364e68477139d) (w 0x325652a8b5f14c9 0x1f2a64bc00708dd 0x21e453b4cad8d1e 0x32d60ad8fd690f3)) (q (w 0x277a65dc7592335 0x2c64b4cc38fb2 0x298a25dc4bb192f 0x244a662cd750bbe) (w 0x47c02d8cc7893e 0x335e05a8a1a99a3 0x304a663c065198d 0x8cc66381110226))) (q (q (w 0x18ac7454c1382b6 0x341e4e78c8d0246 0x31344098c131401 0x304e0ad823319a2) (w 0x334608d849f15b1 0x176c3e786d70fa1 0x98c33146d78cf2 0x141c27e86ad0d66)) (q (w 0x163c0bd85c89a13 0x1236246816c82f7 0x261a695c3252015 0x79c74b88d902b6) (w 0xf4c8508ab9138e 0x9642304d2d962e 0x34c60ad89870876 0x8cc4b48f31130d)))) (q (q (q (w 0x3ff46988e8b1d1a 0x34b44ef87d9138e 0xb5435f89250e5a 0x206c3fb88a119fa) (w 0x1ba42d188c9118a 0x273438689d508ee 0x3a344e94d2d8e32 0x1b5c4e78c8d12d2)) (q (w 0x3f9c21d8fcd1cce 0x275438c8c9d0d1a 0x30bc42b4d318e1a 0xff44c28857924a) (w 0x2d4746823312d2 0x249464789d2924b 0x275405a86e908ee 0x1a5469889870e1a))) (q (q (w 0xc6c77b833e9a7f 0x34fc4e785d51246 0x1c64386818d0752 0x1e444e8431b9a62) (w 0x32744eb879d0baa 0x48c6178da6867f 0x79c55189d30c56 0x20a464789cf191a)) (q (w 0x8945b589d11b5a 0x10d4710846113be 0x1c344ea80b50e32 0xfe40f348299ffa) (w 0x34b40918c231247 0x1b5c22d89d30c56 0x2d4266818d1ffa 0x36b44e78e2113be)))))) (q (q (q (q (q (w 0x1a0c45646d78f36 0x150c85084af1ac6 0x2acc1fc8ff0895f 0x249442b81e712d2) (w 0x273c6468d071d1a 0x27544e2815b067e 0x1e6c374870d1052 0x13346fb89450466)) (q (w 0x274c25789df016a 0xcfe34689870cf2 0x1b5a1fccb6b13a1 0xc6c0ad89870876) (w 0x1e6c4a28829138a 0xc6e1fc8df7067e 0xe7a19fd0e30b59 0x144a1cfc29b07ee))) (q (q (w 0x2772257c77f0f52 0x1c8236bc31b0f1e 0x12f45ef87770e72 0xdf477347218a8e) (w 0x428444b482984ca 0x27743ea89df095a 0x215e4e284350636 0x322492c9a103cd)) (q (w 0x1dfc2d840c98d1e 0x1b5e36b8856928b 0x2f442bc78b13ad 0x19e43c789c5086a) (w 0xc6c4ee878d13a2 0x311236bc6d713a6 0x10c7a544b18962 0x15440518c5101d2)))) (q (q (q (w 0x27162bd80f29343 0x14262f6848b0a11 0x79a551c7031645 0x323c1fc4147828e) (w 0x2c8e2bb8b7e87f3 0x215a36bc6d7138d 0xfe44ee8f090e9a 0x2dae3eb86d690af)) (q (w 0x277c19d885713a1 0xfe61fc89dd16d6 0xfe44e987db0dad 0x1d5479687cc8daf) (w 0x1f348668bd690af 0x2d6c73f49df8f46 0x27943868b6b93aa 0x49c30f8b51139a))) (q (q (w 0x14a442b8bbb03ce 0x358c19d89d10f46 0x19644b48c7f139e 0xc6c4e3873b159e) (w 0x386a5ebc6d713ba 0xa240f084410376 0x23143fb882519fa 0x49c1228e7f1192)) (q (w 0x157464489d50dd6 0x336433389870d3e 0x79c5538bd710c2 0x25a412288571776) (w 0xf4c30f86590a52 0x1cec6b189cf159e 0x275c4e4851118fe 0x27343d187af193a))))) (q (q (q (q (w 0x274c18d89c716a2 0x274436b89dd07f2 0x2dac4e642898676 0x3f344e781270c3e) (w 0x25a464e8b510a86 0x271c34191330c8a 0x277419d89d10636 0x2eec0f38c890dae)) (q (w 0x1a0c5d98861069a 0xcec4e88543115a 0xc3232cc6d713ba 0x1cac70386b90792) (w 0x2ecc7e6834d0cb2 0x3274456868310c2 0x1b5c4ee8b510a86 0x330c144833b13a2))) (q (q (w 0x1b5c4ee831b138e 0x3572144c3f913a6 0x4e40f3431b8d1a 0xd3655681e68273) (w 0xf2628386831b1d 0xa0a1c2c38503cd 0x41ba141c5e9027e 0x152c5a643f9888e)) (q (w 0x100e20181e68cb3 0x79a14cc29903cd 0xe8c0f3428d851a 0x1b5e55581e68747) (w 0x79a1f5c3eb03cd 0x5040f343f787ee 0xe961d281e68283 0x79a1d3c3a703cd)))) (q (q (q (w 0x2abc0f3472b95a6 0x52e1c6814a915b 0x53a0a1c14303cd 0x4c40f3414f871a) (w 0x4b609681e68263 0x79a09ac13503cd 0x5240f3413d827a 0xa4e14981e68293)) (q (w 0x102a1c0c38103cd 0xe6c0f3440b871a 0xe761ce81e68737 0x79a1c1c38303cd) (w 0xa6c0f34295852a 0xa7e14f81e68537 0xa92150c38d0541 0xe3415342a5871a))) (q (q (w 0x103e1c6840e854f 0x79a203c40703cd 0x30240f34405880a 0xfc61f881e692d3) (w 0x79a4c3cbbd03cd 0x344c0f349c79aae 0x27366bc81e69393 0x79a4e7cd2303cd)) (q (w 0x31dc0f349d39852 0x275e5dd81e693ab 0x79a553cd1f03cd 0x332c0f34aab9ab2) (w 0x2abe6a981e6955b 0x79a569cd4903cd 0x349c0f34b6b9a86 0x104e1c684129777))))))) (q (q (q (q (q (q (w 0x79a5decdc503cd 0x2d9c0f34bd79b76 0xbfe17f81e696cf 0x79a46cc8d903cd) (w 0x370c0f34887910e 0x30606081e69813 0x79a56bcad703cd 0x36c40f34aef95de)) (q (w 0x30a66c281e69847 0x79a617ccaf03cd 0x34cc0f34c459aca 0x323669081e698ef) (w 0x79a20ac41503cd 0x279c0f3469d8d3a 0x32be79181e693cf 0x79a661cf2503cd))) (q (q (w 0x3d4c0f3482d905a 0x10361c6840c9997 0x79a66cc38d1e9d 0x38e40f348939126) (w 0x344e7c281e69a0f 0x79a68fce2903cd 0xe346604b6996d2 0x34867c081e69983)) (q (w 0x79a691c38d2019 0x2e540f34d279a96 0x34b683f81e6972b 0x42da17ec2fd03cd) (w 0x3f440f34d31871a 0x34fe84a81e69a67 0x79a6a1c38d217d 0x43c40f34d45a1ca)))) (q (q (q (w 0x343668681e69a93 0x79a6a5d0cf03cd 0x2d140f34d539cf6 0x355e84281e6968b) (w 0x79a6acd12903cd 0x5340f34b3d967a 0x26de1c689b6829b 0x79a5b2cb6503cd)) (q (w 0x45dc0f34d5d9e7a 0x112622481e69ac3 0x79a0c7c18f03cd 0x10b40f34d659b5e) (w 0x29b653681e6885b 0x3aca6bcc38d1d71 0xe346394d81871a 0x36168a781e698e7))) (q (q (w 0x79a60ec38d1839 0x267c0f34d8fa1ce 0x2cfe59f81e6933f 0x79a4a3c38d128d) (w 0x4240f34d93a02e 0xf361e681e68213 0x79a6d7c38d1f39 0x10ac0f346cb8d96)) (q (w 0x36c672281e68857 0x11f2625c38d1895 0x45a40f3447d871a 0x2b9657281e69b67) (w 0x79a010c02103cd 0xe341d547f98ff2 0x36d67cb81e68757 0x79a121c24303cd))))) (q (q (q (q (w 0x22c0f34d7f9afe 0x27864f081e68117 0x79a264c4c903cd 0x2fcc0f3461b8c36) (w 0x223e44781e697e7 0x79a6dcc38d22f5 0x278c0f3486790ce 0x147628e81e693c7)) (q (w 0x79a452c8a503cd 0xe7c0f34dbb9bce 0xe7e1c6850883cf 0x29fa1c6c38d13bd) (w 0x3a0c53845098d52 0x370e2ee83c893bf 0xe626a8cd511cc9 0x18471e42818502))) (q (q (w 0x1dec29386d080c3 0x37fc53f45278e6e 0x1b8463c8ff29b8b 0x2c0038f8c8dc3) (w 0x1eac1c187889ba3 0x63e5a2818e9bbf 0x99c19e834701e1 0x6dc3f0433d87e2)) (q (w 0x9a44c04de7905e 0x380630981d69beb 0x28c46798f630d69 0xcfa702c27b0bb2) (w 0x1da219fc5d10b0e 0x115c1a840b38166 0xc1e183841122de 0x13a2102c20514c1)))) (q (q (q (w 0x115e5308de1109e 0x2862704c81d1455 0x437a705c60d0a52 0x18fc7554e0f9d52) (w 0x23bc3dc4e1f8ce6 0x174c6f548ef8d7e 0xcec8854e278b0e 0x38c633c8bc69c53)) (q (w 0x191c31d8e270019 0x11b48b24e399c62 0x38e4713800b000e 0x161c718863b0c8e) (w 0x38e61298fc89c63 0x211a472c4b911c9 0x1a0c3e54e3d84d6 0x1e4c4ef4e458f52))) (q (q (w 0x40fc1d249df940a 0x1f1c8c7852f0f02 0x346640e8b2f1a32 0x39d47cd8f0d1f95) (w 0x3547d54e4f9c62 0xc5c5cb82729caf 0x15dc3bb86ad0d66 0x170425e86250e7e)) (q (w 0x345c181877d0dce 0x30341ac8d290fa2 0x60c33c874d0b52 0x17060be81851176) (w 0x1892606c1090031 0x1b2a68bc6470c76 0x28d44c04e6582ee 0x1ba42a28a9c946b)))))) (q (q (q (q (q (w 0x39be3c88aa1012a 0x116a738c4191539 0x10d428a8c690ed2 0xdf454e90551302) (w 0x23144508f931276 0x11dc72b862b17de 0x2a5473789dd0dea 0x2a2a28ac7911ce2)) (q (w 0x1b6454e4e6fa1ee 0x1454545826f0f22 0x39ee1378a7a9ceb 0x328e87b8ca31301) (w 0x254374812100a2 0x3dac3c889dd153a 0x14545458aa108ee 0x48673a896102ba))) (q (q (w 0x48454a87911ce1 0x132421586fe8243 0x25655080950dd2 0x2a2c0ae84771945) (w 0x2544ee80650a2a 0x25673a89610242 0x25454a81091201 0x2563c68a130242)) (q (w 0x2934090c3892099 0x3754470442b82ee 0x8940af86670d3e 0x49c135893b0ac6) (w 0x2a2c13089810c5a 0xaf47ad415f84de 0x3d6a0afc17702be 0x7740a781a90082)))) (q (q (q (w 0x2602264c0090b2a 0x10ac0af84c917b2 0x2e3c0fc415f82ee 0x132618183fd0857) (w 0x6c26490ef1aa1 0x140fd8fe10352 0x35cc209401b8006 0x43bc8c183b9173e)) (q (w 0x408c1908a5c8993 0x57c0bb801b0992 0x10d41b9845a8037 0x2c0473f8a948993) (w 0x1a7c16588e108b2 0x41d43e686670e9a 0x11541da83b90f02 0x89400183010992))) (q (q (w 0x49c135893b0ac6 0x2a2c13089810c5a 0xd246b7445584de 0x43bc8c190570772) (w 0x5dc0af801b08aa 0x6e04a8a1314fe 0x13f428386631941 0x2d342948e8e812b)) (q (w 0x1c3c364415f8cf2 0x271a22ac4870e6e 0x39b418644599e76 0x1c3c8c044c99566) (w 0x1bfe6678a548a2b 0x29fc52a8b61163d 0x2e7e3ce8a7e971f 0x228c12f8f931261))))) (q (q (q (q (w 0x1ca409388f312ee 0x11dc1f78a6d192a 0x3f7c7ee8c8914ee 0x371453a818d173e) (w 0x2a045c786ef099a 0x327453c874313a2 0x30e469b43ef94fe 0x1bbc5cfc56308ee)) (q (w 0x29e464480b514ee 0x24c45328b39193a 0x29d4130826b1dc2 0x29fc3a189d11b8a) (w 0xfbc6e28a751b3e 0x25dc0c58f6687df 0x322453b8b5f024e 0x42f43b94c398f36))) (q (q (w 0x30e47ef4c95988e 0x2e3c3c98a070f3a 0x29fc64e8a79031a 0x29d462f874313a2) (w 0x31dc68e4b8f9b8a 0x327453c8a811912 0x1f6453f8b8f0e86 0x211a5c7cdc514ea)) (q (w 0x30e65c78a1f07de 0x29fc0c68fdf0f39 0x29dc7f288f098bf 0x27441698c891502) (w 0x1d0c61c8c5f016a 0x29fc5c78a1f07de 0x29e46f88d1c85a7 0x29fc5c78a1f193a)))) (q (q (q (w 0x1aa4169c2d312ee 0x1d0e1c283a087df 0x1f4244bcb41112d 0x46b462448f19566) (w 0x25543aa8769196e 0x44428e4b8f93a2 0xed415481510426 0x1f343e887811a1e)) (q (w 0x116c2308225171e 0x1e6c7fe8a77086a 0x322478589d110f2 0x2d453c8d1d12aa) (w 0xfbc3548a7f193a 0x974216451d943e 0x274609d9138885b 0xa7436783310059))) (q (q (w 0x38cc2f689ae805b 0x14a433043319352 0xe7e387839e935f 0x2e3e294856b192d) (w 0xe7c4d485890662 0x14ac2a38c96873f 0x122c38b8b0709de 0x38cc2c487830bda)) (q (w 0xe7e1cf83311352 0xcc41cf8b8f195d 0x3c5a198c9a90b12 0x1bc236439f8dfa) (w 0x35e237ec4f309d2 0x293423884ef010a 0x122c4e789a908da 0x1c3c2f6833122e6))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c2f687988e2f 0x2c1c48182d2960f 0x1bc1cf84ef0972 0x122c2f6870f0e2e) (w 0x13bc25c89ea8e2f 0x1c5c387806f073e 0x26da1cfc48b0bda 0x11c42778661010a)) (q (w 0x15f41cf846d0a16 0x45cc38786fd0a52 0xcc44e789d1224a 0xcc624589a90bda) (w 0x19847f987351751 0x1bf63b087ca873f 0x284c11f83e522f9 0xedc4b08aa91302))) (q (q (w 0x338413f82e30f3e 0xb8e02883310dfa 0x2a2a37ec79914fd 0x1c3c37e82e3163e) (w 0x1c7c4ab42e38afa 0x1c5e54689791266 0x122c7aa86950a35 0x4042e682e30e2e)) (q (w 0x740a580871b02 0x183432086111d8a 0x16042b5839f0b12 0x13a402885290afa) (w 0x1c3c198848b09de 0x3b148c98e848203 0x1984171c5890c22 0x465426590b319d6)))) (q (q (q (w 0x4042db833b0e2f 0x450c1cf49a98d26 0x272c387848b1bda 0x9c1bc82a0936f) (w 0x1c3c59d8bed13da 0x360439c900a9397 0x198430687630d2a 0x3e644db851b1396)) (q (w 0x1a4c38783310916 0xfea4d4c9a90d52 0x1c5c08049d18c92 0x459a38bc9a913a2) (w 0x1adc8598ead003e 0x27462be90c89353 0x39e35980e70ef1 0x37f419889d1010e))) (q (q (w 0x122c387857d1ef2 0x26b45b686471352 0x3b124d4c1010e2e 0x122c03e801d0756) (w 0x1c5c4d689a913a3 0xba415047178e1e 0x198459d8bed063e 0x27446c08c6f0c1a)) (q (w 0xcc44db8f990e1e 0x31ba4d4c7171c62 0x3912583cf9901fa 0x9c5c7c6d10ec2) (w 0x26bc3068b070a16 0x38c44db89a909e6 0x1c3c24587171f32 0x14545c784f28e2f))))) (q (q (q (q (w 0x1c3c245801d004e 0x36042e444f39f32 0x161c7cc833109e6 0x2c7c4e5873089e7) (w 0x26dc30686611f32 0x1e7c5548a8b1c62 0x1c5c71889b709e6 0x13f467584ca89e7)) (q (w 0xa8417490e88e63 0x27448ca854f0eea 0x122c0b684cb09c6 0xba627981010e1e) (w 0x12cc77f82e3073d 0x404398870f05d2 0x29fc19d84f30e2e 0x21a171c4f30e2e))) (q (q (w 0x46542a780e72192 0x37f426584e313a2 0xb8c859906d02da 0x40438783310916) (w 0x1982043cbaf09e6 0x1e0c0388455135a 0x312c7628f471b72 0x122c043800308fa)) (q (w 0x52a043c70f0662 0x16d43c1858b2102 0xcc424580870b5a 0x3c4c00540878e1e) (w 0x3364237845500e2 0x29bc79487830b12 0x21c387848b0b5a 0x11bc2b5914681cf)))) (q (q (q (w 0x122c2c58c9719b2 0x15ac25a41018e1e 0x146c526416d8016 0x1b243b78baf08c6) (w 0x11b4238890509d2 0x3b1409981ed03d6 0x5b432b864b0202 0x21c07386550c86)) (q (w 0x1452099c48b0e1e 0x39c321813313a2 0x21e387848b010e 0x325c0b68b650a09) (w 0x2e747628c530f06 0x21c4cf870f028e 0x15f41cf40e78916 0x141423784e90b5a))) (q (q (w 0x267c387846d09fe 0x4ce073848b010e 0x5b60b6857322bd 0x7ae5b2878315ad) (w 0x7ac245816d0265 0x2852099c70f010e 0x42747e3416d8faa 0x7ac2858ef30f0a)) (q (w 0x16b4306899f0e1e 0x4cc2c4848b010e 0x24ca0f6c70f0f32 0x89410e8fff046e) (w 0x146c8618a8c843b 0x1d84368829b0d2a 0x373c51542378f96 0x1a7c3ec866b0f9e)))))) (q (q (q (q (q (w 0x8747f7881b11d6 0x25845548a8b1276 0xf411b86fd1caa 0x1e640f684ef007e) (w 0x2db407383311de6 0x187c762810f2286 0x16b430886130c1a 0x457c2c0855b0b12)) (q (w 0x267c0f581330a16 0x39e245870f010e 0x2a2c3ec88f11455 0xe743c441eb9552) (w 0x16b430880e7174e 0x21c09985891d8a 0x27aa043c70f0916 0x1aa2073c0870ba6))) (q (q (w 0x418407341338676 0x2d02073c08709c2 0x19041cf41ed9566 0x162464b421d8cae) (w 0x190c4bc42378b16 0x255c087811b1f52 0x2dc74342e38662 0x1b7483d8a090a5a)) (q (w 0x2662174ca21061a 0x8ec11389330582 0x255c1f282e9044a 0xf9c2e98a750662) (w 0x1de43aa830d0dba 0x122c7aa870f06f2 0xb0604385e51442 0x1eb4174c78f1411)))) (q (q (q (w 0x1b7417182c112f2 0xde43bc8755061a 0x39c38787d71442 0x17942e983fb151a) (w 0xb062458f55010e 0x1f5c51083791d35 0x174c1fd8a8d0e1e 0x2882171c0870bca)) (q (w 0x1d4c3eb8e9b0382 0x174c1fd8a8d0e1e 0x2fb21cfc0870bca 0x3c7c51044b386f2) (w 0xb8c5d187370fae 0x2a34073870f0582 0x21c2f285d307f6 0x3e3c08082948583))) (q (q (w 0x1e0c2c48ba708aa 0x2822160c70f0582 0x15342a78795201e 0x115464b802d09da) (w 0x16242d38cd90756 0x122c3bf87830b16 0x174c53a80e70e1e 0xb604385e50582)) (q (w 0x15343ca8f571411 0x1ce4150801f09da 0xb04073870f0916 0x21c2f285d314ea) (w 0x7c83c84ec85c7 0xa821d5c70f0916 0x1c3c17183ab17f6 0xb043eb8a2101ce))))) (q (q (q (q (w 0x17942e983fb151a 0x1e2c54242e3810e 0x21c2f28ceb0757 0x21c2f283aa896b) (w 0x3ea4306911c89c7 0x138c71682a1004e 0xb0417184b51746 0xb601680870bca)) (q (w 0x179401690b30755 0xfc1dd402d810e 0x1f32160c4ed0082 0x11545d142e396de) (w 0x30f225ac77d0f52 0xe143c444e3809a 0x41845b2823708da 0xeac35b8ceb1b36))) (q (q (w 0x1794387839f096a 0x1b42016c02d010e 0x3f521cfc7390536 0x154c10e44b5828e) (w 0x31fc59a8f210ee2 0x1794387848b0e6a 0x1e54354421d810e 0x402279c0870ba6)) (q (w 0x103c48541018b12 0x18343098695166e 0x14565b787a90c86 0x3a6c3ea8a1510f6) (w 0x13cc016870f0966 0x1ff41bc848b1eaa 0x4ca296c0e70e1e 0x4ce28d80870ba6)))) (q (q (q (w 0x3fca296c02d0a5a 0x2dbc28a87cd0ea6 0x1b4439c816d0efa 0x122c59d906d174e) (w 0x154e279802d0e1e 0x1454003854d1ead 0xc00f84ed0e62 0x174c387848b0542)) (q (w 0x14b42a9808701ce 0x14b439c86fa8a5b 0x8742a980e70e1e 0xcec0b6452d81ce) (w 0xb42e9852d140e 0x146a296c08709e6 0x14b401684cd079e 0x5b2296c0e7043a))) (q (q (w 0x14b40b6c0e7043a 0xb2296c02d09e6 0xb20b6c4f302da 0x41bc43d44f38faa) (w 0x39c10e84f31d9a 0x2cda10ec16d088e 0x1ea4343861d03a2 0x225407e915a83a3)) (q (w 0x5b4223821d08aa 0x37f43a986bc843b 0x2e9c276800709e7 0x9c00e90b31676) (w 0x122c0e8821d0006 0x14b407385d30e1e 0x5b422380870b4e 0x1ce437d86d083a3))))))) (q (q (q (q (q (q (w 0x876073870f0916 0x138c16041d183a2 0xd4402484ec8583 0x1d541b182b700e2) (w 0xe1c5d3830d0542 0x1c3c24582c10f0a 0x5b410e8b6f01ce 0x2dbc32882a08093)) (q (w 0x12473c816d043a 0xcc404385d303a2 0x13ce27984ca8aa7 0x39e42a98895174d) (w 0x174c38783310092 0x8745b781d1010e 0x13cc276404982da 0xc013801d174e))) (q (q (w 0x174c387848b0092 0x8745b780e7010e 0x1adc4ed404982da 0x5b4387821d0092) (w 0x403a024c0870b4e 0x7c2768dfd0a9e 0x40439c8ead0006 0x1b2422a877f046e)) (q (w 0x1247ea8fa9174e 0x21c2e9870f0916 0x1260b6852d01ce 0x5b402483cf0265) (w 0xb02016c4cd005a 0x1e14245839f16de 0x28aa024c70f174e 0x179454587d91566)))) (q (q (q (w 0x17ac245870f073e 0x3f12073c087005a 0x21c2f58a130ba6 0x10da024c049005a) (w 0xb45458595099a 0x4ce04385e50bd6 0x5b63c281350745 0x1240b68d651499)) (q (w 0x2e9c04385eb005a 0x39c3e640498e1e 0x12436887610efa 0x126245870f174e) (w 0x28aa073c6430969 0x2f2c7148275108e 0x2a2c19880e71eae 0x122c387839f0bca))) (q (q (w 0x15cc2c085d314fe 0x21c2f5802d109e 0x7ac30a8d8481cf 0x39c36487610f5e) (w 0x15cc2b5884f046e 0x21c2f5802d0bca 0x39e245870f073e 0x17942f5802d1a9d)) (q (w 0x7043bc416d810e 0x5b451583cd055e 0xe0402482950e1e 0x21c2f5802d0212) (w 0x406454e404981ce 0x3972073c2a90562 0xb42e98a7f0092 0x29fc8b680870bd6))))) (q (q (q (q (w 0x21c2e985eb005a 0x5b619d8a7e8093 0x21c2e985eb005a 0x1f34306912e83a3) (w 0x1f645158ab30d2a 0x2e9c368877d0e72 0x2a2c387848b1676 0xb40e88aa90bca)) (q (w 0x39720f5c0870bd6 0x3a6c3be8e0b20ea 0x1ce418f86c90ef6 0x174c53f81eb0916) (w 0x1c3c04385eb005a 0xf9408d907a843b 0x260450982c1847e 0xe7e55486430a2a))) (q (q (w 0x27741be8ff90f81 0xf9408d84b317da 0x2a2c4c08661047e 0x70474d43cf9552) (w 0xf3c32a8a190ea6 0x2b7c387821d073e 0x17945458595099a 0x74402485d314fe)) (q (w 0x9fc04385eb005a 0x744554843703d6 0x17945458595099a 0x70604385eb005a) (w 0x3ea47ea8455046d 0x45b20e8c1c10916 0x17ac0168a7f0266 0x2f3a099c0870ba6)))) (q (q (q (w 0x116c23081e91b02 0x4047d48e5d21de 0x174c53f833117da 0x21c2f5802d0382) (w 0xa5c2458f550092 0x284a080c13306f2 0x87621a81eb8f26 0x87418f8c1d08b5)) (q (w 0x4041508e2d153a 0x17ac01680490266 0x37f434a4049810e 0x7442b58ead09da) (w 0x9c14e801f1faa 0x122c09980490006 0x70404385d30e1e 0x29fc8598902804f))) (q (q (w 0x21c2f5802d0ba6 0x31c89e4027804e 0x9643b480b306ca 0x12614c83a4805b) (w 0xa6c1d240878806 0x4060918ffa8167 0x4ce04e814303f1 0x48c36484730b3d)) (q (w 0x329485684c68383 0x74664e85070bb6 0x1cec5ab885707e9 0x1d4c758421d8ae6) (w 0xb9c18d429781b6 0x1edc2d142999dae 0xcc64008c2685cf 0x377c5fe864d0975)))))) (q (q (q (q (q (w 0x1d346af91330d72 0x3c245b388d91a66 0x2c221b2c6791eba 0x2dfc006800b000e) (w 0x297c2be86790a86 0x14649439f8bb2 0x298472c8a7e879f 0x286464e9092886f)) (q (w 0x12ce8918bd28917 0x254a25ac6711431 0xe9a25dd0011a86 0x28e436544ed8526) (w 0x27840a0906b0b6a 0x11dc3758e4c89e7 0x2d8458c45159cfe 0x14b60ba85b714c2))) (q (q (w 0x154e1c08b450765 0x43022b5cd4b0511 0xcbc0f74589886a 0xd3c0ed801d0eee) (w 0x3cc01e9175011a 0x387c2c180a318a2 0x2ec41158957127e 0x76e18b81fb044a)) (q (w 0x2812220c6eb0881 0x23d44c1435f86be 0x19e4362458b9672 0x321c43c459f9442) (w 0x1e6c386871914aa 0xb4c4aa8f0b0512 0x62c4bb45a78f2e 0x29540328a77214e)))) (q (q (q (w 0x255438680190e32 0x169c53a879705a6 0x429c4bb865715c6 0x1943c98a070e0e) (w 0x64168871914aa 0x1c3453b85a714ea 0x29e43cb82d312aa 0x16c3e045a7993a)) (q (w 0x169c3cd405b823e 0x19463e85968b4f 0x16d678582888b2f 0x3a1a2d3c51d0b4e) (w 0xe426a45eb8246 0x2caa306c05909ab 0xe54169461584da 0x6bc0218e52872b))) (q (q (w 0x19462eb814102ea 0x2a2a330cdf71515 0x1af65048df70f1e 0x1b1609e81af02ee) (w 0x172a36ec2f70511 0xd0c2638461033e 0x2acc3e6875d0eb6 0x36d43fc83f70ed2)) (q (w 0x1b1400f89c900f6 0xd341744343827a 0x2a2c362c8470342 0x1bee1fb8ab30bc6) (w 0x1bec4478ab30d89 0xe541a185e31516 0x19e461787ce8687 0x17740d9801f0ff2))))) (q (q (q (q (w 0xe5409e834304de 0x1b1613788468687 0xd0c362845905d1 0xd0e1ca86c50cc2) (w 0x13ae298852b09d5 0x1af2298ce6d1119 0xe541a1800308b2 0x19863fc87cc88b3)) (q (w 0xa2235ec7850741 0xa5414446fb86f2 0x6c433c8fce8dfb 0x116413785dd02ea) (w 0xe821a1c3950686 0x98442344598f0e 0x1c5e3ea83428e0f 0x1cc609683850745))) (q (q (w 0x271a3aec3f7111d 0x694423476f82ee 0x90e14f82428eeb 0x5042eb86511111) (w 0x1e7e45380208ca3 0x1f5401047178e2e 0x1c4488d82f68f5b 0x1d0a14acd07052a)) (q (w 0x347c49d4743825a 0x2d845a185ca8f6f 0x1ff6526817514c2 0x20060b581751499) (w 0xf42444c6f5173d 0xfdc34a43d18706 0x10c18381b0911f 0x36dc2868b430aa2)))) (q (q (q (w 0x13fc3aa87cd0efe 0x2acc40e87691002 0x330c6fb893707ee 0xfac491868d03ae) (w 0x3bea478c88f0d06 0x6bc00f807b1b6a 0x211a03dc13d0006 0x1fe460148f5833e)) (q (w 0x1e243e283069217 0xa7c1cd82cd0d72 0x9ac069890b0526 0x1ec2e188f50366) (w 0x1a244788003027a 0x1da43b7888f0d1a 0xfdc5598923103a 0x2a54444845680f7))) (q (q (w 0x2dac538802b0512 0x1e0425787f90576 0x9ac49d87cd1a4a 0xfdc55986930366) (w 0x8449189810c66 0x1da403d875b103a 0x23d409e8df70d06 0x7c33040d38b8a)) (q (w 0x2acc09e80d3035e 0x1da403d875b07ee 0x467c3bf87cc81a7 0x330c069880109fe) (w 0x1a34341893703ae 0xfdc55983eb1246 0x37dc3b4807b0eb6 0x21ba03dc3f70d2a)))))))) (q (q (q (q (q (q (w 0xd6c25284271932 0xac403182db09ae 0xa546cd8289153a 0x426c44f87b9152a) (w 0x237c47188431222 0x9fc34f88eb11c2 0x24ec37487f90ac6 0x211c71e8c79034a)) (q (w 0x63423287c50abe 0x144433386331542 0x34e19a8c03045a 0xa5654a88890511) (w 0x1e043fc8b6b0526 0x4f471e8c031276 0x75c66180d3149a 0x1a3434189371346))) (q (q (w 0x175c5b08a71111e 0x2604559863300f6 0xfdc1f587690042 0xd0c1e9881d1246) (w 0xe546fb876f1426 0x13b414a407b8e2e 0x377c26440d38486 0x238484d8a950536)) (q (w 0x89433385bb0d3e 0x18ac1d385630d7a 0x38f449d88a70042 0x19445388847034a) (w 0xa6c14a41d79bee 0xe9c0eb8695051a 0x840d2893b0c56 0x29c445388471c7a)))) (q (q (q (w 0x1ec5b08df70ca2 0x6961ca83430e2e 0x187c3158aef0041 0x23845808aa68043) (w 0x37dc3a18a4c83af 0x1a0c2e284248487 0x34c34a81af14c2 0x90c3ae89c90056)) (q (w 0x19445388021074e 0x34e6fb8e3d1276 0x34c09e812d1499 0x3ff48ce40d39bee) (w 0x24dc2788a9109d6 0x14b45a1884f0efe 0xc0048a610ffa 0x1a7a121c1750ec6))) (q (q (w 0x75e2e6866703ae 0x2a5414d8ab30a61 0x75c2618a9d0a2a 0x9fc1ce82430ac6) (w 0x38f449d82250f3e 0x1c1c0ba876303aa 0x840d280d30012 0xd0c03d865114e2)) (q (w 0x211c0d1810f04aa 0xa5638b83951bee 0x11cc23b886b1529 0x3dec14480630fd2) (w 0x128425f804f1432 0x43c0ba856303ae 0x1ff43c3824283af 0x68c14a8bbb03ae))))) (q (q (q (q (w 0x38f449d82250f3e 0x5d43b181d50006 0x69406980090e0e 0x1ec3288a710042) (w 0x37dc42382550686 0x172a010c717072a 0x840d7804308b2 0x1ec0d280d302ea)) (q (w 0x861ca83430e2e 0xe82021c9371765 0x34bc22d407b8f02 0x82069cab3061a) (w 0xe841c081a5a1fa 0x44642a4858483af 0x2222121c7cb0eee 0x2e8c19c89390b16))) (q (q (w 0x1d4c3b2861d0a76 0xa240e982430f92 0x33ec32f832b0652 0x301c8828d9708b6) (w 0x3c2c64488a71c7a 0x1c647fe85ef01a6 0x75c3cd879d016a 0xe843c38383070a)) (q (w 0x34b403d80210b6e 0x30c50440d3874e 0x90e869828883af 0x3c1212ac3670ed1) (w 0x300c88c87a90e92 0x2c3c6448ea10eaa 0x207401085b704aa 0x69455987690d8a)))) (q (q (q (w 0x2ca20d2c0d307ee 0x34c01087690862 0x69212ac1a50702 0x10c4010890113c6) (w 0x6941c080d30ed2 0x34c40e87ac852b 0x69473d8255052a 0x6963ba879c81a7)) (q (w 0x2412036c06d0511 0x364c72e42558faa 0x1e34096813d149a 0x34c0d2802101a6) (w 0x38ec13591508043 0x19ac1168a0d0b36 0xde4587899d0f2a 0x2a3c23b8c690512))) (q (q (w 0x18dc2668c9d1912 0xa22069c021024e 0x37fc54241a58e36 0x44c2069cc9d01a6) (w 0x34c4be826117b2 0x34e3c885f7193a 0x34c14acdf705a5 0x193c40240d38f2e)) (q (w 0x34c72b8294859b 0x2822069c7470f2e 0x2e8462042958f26 0x3b8406942db850a) (w 0x1f5463f8a1481a7 0x2c7ad8a131412 0x34c3b1850d1dba 0x1dda183c2e502ea)))))) (q (q (q (q (q (w 0x9bc18343398e72 0x3ecc17281750362 0x34c3c7887082eb 0xa220bac93d02ea) (w 0x190400542f385e6 0x2e2c14443078ca6 0x40e470a8be88687 0xd6e37c90610e9a)) (q (w 0x34a21b3c5290eed 0xde63448d670efa 0xf9c382852b1746 0x1d347228e15180a) (w 0x173c68a86e6870b 0x2b1c21c84350efa 0x1a2425e80bd1a52 0x10d417443958e9a))) (q (q (w 0x327454580bd0737 0x32741748a8a873b 0xed40bb827487cf 0x15ec22d83fd08c2) (w 0xeea212c73f0eee 0x109422782c51526 0xf9c3be877f0f02 0xe545d18e150f9a)) (q (w 0x1a343a68e45070a 0x3274545839b073a 0x29d464e85a4870b 0x2ddc5454385870a) (w 0x26c25b8740872b 0xe760c283b88737 0xcca1f3cb5f0511 0x177432c433386e6)))) (q (q (q (w 0x1e4c1e08fc6884b 0xadc1f844278752 0x267222bc3810766 0x3a222cc95b139a) (w 0xd1c4c8809d00e6 0x33dc1d9817302d2 0x1b2c1f88b6f08ae 0x248409c83a113a6)) (q (w 0xe041d489cd1aae 0x27400f8e5081d3 0x261c4e988fd1a1a 0xd341d98d4502f2) (w 0x12be2238381188a 0x85634791850429 0x2ec448e84af1005 0x91411c824d01d2))) (q (q (w 0x1f5c4b040e9844a 0x1ba458882ae895f 0x1e344b0879b1d96 0xabe223895d0702) (w 0xabc4a98c87095d 0x317430d818312aa 0x111c1a680e912ae 0x12be2bc8532855f)) (q (w 0x1f44339867d1f16 0x39cc1658349068e 0x82a25fc3810776 0x24fc1c084bf088a) (w 0x25a418f8d9c8417 0xe045b784030146 0x160c5e1800a897f 0xc341e881cf1d6a))))) (q (q (q (q (w 0xb0c1f891b917ce 0x12fc1dd8041008e 0x73e49f83810416 0x333c5b7843f03b5) (w 0x25543c68961188a 0x8d448e81cf030a 0x255c15789410456 0x10aa0edc22501d2)) (q (w 0xc0c20180a3230e 0x39a4352833c8417 0xe043ce83b30742 0x160c07542c396de) (w 0xb0c3c68960867b 0x27447e817d12aa 0x2b843ce42c3867a 0x5f426689f912c2))) (q (q (w 0xfc219ec8fd011a 0x27400f83a508a2 0x255c1c082c3067a 0x32c7c5401f8416) (w 0x403c065c7a917ce 0xb0e64f8e170cf2 0x27040658fed201d 0xd3c16188fd020a)) (q (w 0x76c6a2820b003e 0x3a44ab8225039e 0x8d448e822b127e 0xf4200fc2af1282) (w 0x1ec18688fd020a 0x115c15b820b115a 0x35145a28553069a 0xa348b840cb927e)))) (q (q (q (w 0x1a41d98b6f06da 0x247400f80cb057a 0xabc4a0822b046a 0x346a00fc2250702) (w 0xfcc4bb80cb82ee 0x265a0e7c97512f2 0x26644ca83f30196 0x356437481cf0456)) (q (w 0xdb414682f71996 0x1fc11283810602 0x73e3c889968197 0x14141bd8c7b19a5) (w 0x35fa0edc07f120a 0x5a40ed82af827a 0x32c5b78aaf0766 0x363c4e680e90702))) (q (q (w 0x8d44c840cb803e 0x4b436541db9212 0x273415781db02d2 0x32e00f80cb1b1e) (w 0x265c0edc78d1345 0x33544b385f5055f 0x2b4c17e82cb009e 0x17d40ed42c3939a)) (q (w 0x5a44cb89911a3e 0x2484161817702e6 0x894120822b1332 0x32c00f89cd01d2) (w 0x3b7 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,11953868503918762827785),(12,8412152194057900466201),(13,5030515472806618623608389731000351),(15,69519986820755036219645976),(16,12953264180),(19,15369674953),(22,547232368628052522425602154548),(24,6653437518339196800118881595760708),(25,15089819494550180372486),(26,1013416031312355400),(27,64681257979041852273532953),(29,124824173590529663033212935),(33,9335169524860934783096),(34,122607224676495),(36,6936777507566152359988),(45,18135842833758628912242693),(48,10330505473189151449105),(51,178283314408939000453610389508),(54,84121834545192),(61,138001326964788),(67,6567820099297731452980),(69,896316941429547060),(74,76170628643448888942133404),(75,9298203975272059240620),(77,127008761372873),(85,5071159537406802331595579984085125),(89,8449455560357066211380),(90,16711688264),(91,6752310019544418820119),(92,4706088548475564387357162179453088),(93,139102650818719),(94,15503966398),(96,9187505492032373579828),(97,126458870366263),(100,7637807818416556523665),(101,69519986897316229884944408),(105,16711688345),(106,16979255381),(109,981902929958609095),(113,990910129817288852),(115,9150616450848994435111),(116,69519986573057056714268696),(122,127558852821158),(123,1004420926617862174),(125,229253879308365),(127,837758051981418645),(128,84627943648315083336130577),(131,69823915677937673894011027),(132,127008962437172),(133,116010960257179),(136,250085952787394322802864758806),(140,8052809885368284702762095335383058),(142,27808430103909512377475080),(144,106115154231443),(146,250091696365714678103039680517),(150,84122639949876),(152,86321663205428),(153,66497856775238581174181940),(154,117107988783156),(155,8301958157964865118341),(156,86321931657268),(158,84122639835188),(160,117108257234996),(161,86321663090740),(163,117108525670452),(164,117107988668468),(165,5756068780064155664437),(166,1139547057448484916),(167,7822122130718134927413),(169,14647012049144898576388),(170,257506036793998641153001570312),(175,8302007728900069138585),(179,123709487784083),(182,139104865665144),(183,123707340349593),(186,4381532852988701921359624315920516),(189,999917878961758355),(191,8523251546600273862791),(197,139100905988253),(199,8523220013704891498548),(210,16712015912),(213,68009493665100585403318407),(222,4706083592785844875715963922743428),(223,99135754491495030974652441),(224,841870561897736548819130556441),(225,138554371768461),(226,108312969494662),(229,9224385467181551575197),(230,66499000721093323551645828),(231,117658348216350),(232,1121520016971981000),(235,126458871070816),(237,69519986428934720537731096),(239,2564891988851708921778128813534802900371521670),(242,1139537164662710374),(243,1031430429486719028),(245,136351656640615),(246,106115489956009),(249,8117436684477735870612),(251,2799066147986894791331911815439690567355891852),(258,693321382779867144933582512148),(259,4462669912998103529001676059066508),(260,99135754586070623149301765),(261,428375616455404435738861903924),(262,123159664394295),(263,163283651436564),(266,552185638687945845212758245509),(268,125359158239381),(270,1139548158437171357),(283,117112150016204),(289,136904567357480),(298,8264798944243613671545),(317,1013428127551529120),(318,30528513220547232219209748),(320,11363464594522804396052),(321,1013427027905290373),(323,32644834507252272698957829),(324,1376296),(325,881501563393400291938766487556),(326,95119098552372),(329,92919806599220),(330,123157516968032),(331,8043753311868269723849),(332,139102650622109),(333,125905692565556),(335,125905155432500),(336,774711505958502453),(338,1026913085091250229),(339,1026915284114505781),(341,2150098843603716459575852614696964),(343,136353804435486),(345,2150190453584585897409895756611588),(346,6004321182859828938078344638955526),(348,2535563672762438451610998977085456),(352,37782510923150869070585881),(353,4665511337172117692669686639394846),(358,8302003219802078027929),(361,117658012811350),(362,99135754568056224505602065),(363,10921215611965601529864),(364,84625951183758698876117000),(365,250085953045702788528489005064),(369,137454926880940),(370,65289927048272686871511094),(371,102763306844201000429395988),(372,123157517115488),(373,1139534965237276850),(377,1044926384022028328),(380,127008492732591),(381,127558852591782),(382,100616455241780),(383,16979959860),(386,972894623742074901),(387,1139532216055480455),(388,137454054465695),(389,968378385771577497),(390,12483674284),(392,1878058225996537901),(393,99139185689483229163495449),(395,12483698833),(397,14429814943),(408,1783485376896278532),(409,8707732500884695056524),(411,732891939054826197901163962393),(412,1071982619355644077),(413,2072663),(415,69219305198682468769243342),(417,106115624075304),(421,1878058225996693540),(422,104465886789684),(423,131402243891334),(428,123709488029868),(429,1040457422366900417),(431,9298113876332685008950),(432,106114214764697),(434,9335079445721561694260),(435,1071986468518994096),(436,1135030266232471759),(437,139101174423721),(440,869298094457749649),(444,127558852731087),(448,12282388532),(449,12550823988),(450,127008626974816),(453,1607818055877165076),(454,76473339677658669340917813),(455,227799103071321209012989624332),(458,136354475982944),(459,11363757328497979400217),(461,1040453574210543817),(462,968378385771577479),(463,139103322169545),(465,97867541938228),(466,846774597487591476),(467,103365100077108),(469,126458870571104),(470,1044961021591396497),(471,1049465719052722343),(478,10330361345906179227665),(479,8302025742198798557343),(480,136903559790678),(481,1035932929870848134),(484,1035948325315731656),(485,8523409190181364228249),(486,1031430430359216180),(487,819742003801809029),(499,6198560919062917324820),(500,137454457438398),(501,106115557187636),(503,14362550358),(504,103915527053364),(506,139100905914525),(507,106115557072948),(508,14698340511),(509,139103255052384),(511,139102986444973),(513,103915459944500),(514,139100905906228),(515,139100905775156),(517,7084401006900166230069),(518,1135012671898640437),(519,1135012671898484789),(521,1135011021691519029),(522,4624854908890749959165362425724980),(524,127008962519223),(525,14610298723676822274079),(526,1126036261183619159),(528,14942295089804420415504),(529,959372835784204340),(530,1013428127551463577),(531,14362001463),(532,14905446628855839596585),(534,123708011438132),(536,1040437629077045423),(539,846825948168123464490605592598),(544,13134568225872584286281),(545,8523220018653901873302),(548,139103724560436),(551,1017928976788996268),(554,125909249663177),(555,7010614028955859263540),(556,8486326488716785467416),(558,37782510914142568894898198),(562,548888),(564,139104127606967),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(574,702645114753835061),(576,5829873724570430832665),(577,139101174227101),(581,981897982155620454),(582,4706088545755149238312969694134405),(588,954875284611965060),(589,1026932878649892996),(590,1026937276696404100),(591,1391626030229389320),(598,16980435134),(599,68009641311114617878093966),(600,7969961827575354613913),(601,76473708689113429878972536),(602,74961702855361106359713912),(605,954848893110493205),(608,1040455772629557383),(610,1008923972664475713),(611,1035941177416278150),(613,1035945575865442438),(615,136899398918168),(618,99135754459967082723344391),(625,896320791733747847),(627,126458065764436),(633,8117540287061985271860),(636,584371778990724007074964283556),(637,619039843300095640392799936662),(639,112709740839044),(641,127007351972033),(642,113809252466820),(644,16644751446),(645,120406322233476),(647,1040437629076996246),(649,623989487689483388551901184148),(650,31133566511757490439618580),(651,9335092958719869878472),(653,138551350992993),(654,14362001472),(656,105565331071040),(658,127007083511974),(659,1044961021390094500),(670,1030041071399455274237604077588),(673,16980304079),(674,127558852550839),(677,118761685917903),(680,126457260597391),(682,7637807818416556556438),(683,14647043593583743614985),(687,12953534641),(690,1040457423105220809),(691,9298028308494554464406),(692,9298172441277165543580),(693,1031427681042202664),(696,1013430876934693071),(698,7969916788280344584325),(703,68010047252095123510665352),(708,7047480478460130828312),(709,1135023664799686749),(712,8560329705974398378119),(713,1040432131183157383),(715,255037713018322819097787834388),(719,8523364141533256745000),(722,136354475016279),(723,139104932773974),(724,15503991003),(730,2039848),(734,12617996332615759814681),(736,571996308160163753333550669888),(757,3136216737647471829014),(764,116560447348820),(770,3800484180133484503060),(771,7932955736241568268447),(772,1044947826982125741),(773,5030552625516973389041000359534712),(774,99135754459967082857816071),(775,9335169511115428651128),(778,1013430875927552145),(779,1035927981531652233),(780,968389931113570457),(781,138546787024920),(786,981897982156210240),(792,2150158270771006118239077379776518),(796,981902380337037433),(818,9335034403677772824780),(822,1135029716073283614),(826,8302034751048126046365),(834,9150589481488032718968),(840,864796144030818462),(842,14899749036),(843,1040453574143320232),(844,1139534415212847257),(846,139101174489140),(848,8302007728900203356305),(852,14362288214),(853,71939609662750368669941926),(860,15436906723),(864,13134568225872583925796),(867,99135754491495030840303621),(869,100615381483572),(875,95118292983860),(876,127006546518176),(878,1044931881580167208),(880,71939646596772011642847398),(882,11363577191111498047513),(888,99136381775375726545518600),(893,12953460776),(894,125905154768936),(895,1121520016635379784),(896,38552277399015948238422725936553730244),(900,70126147164364328548991125),(901,10330469431197724491796),(905,9150287688079015387221),(911,4611924725152235003912),(912,41210895622624905686661880343103381672),(913,4827787959669286061660499127902276),(914,250091696365773224897927086088),(915,1878047777884643353),(916,13134536690777708732457),(917,56825417196149820548546612),(920,90170222338100),(921,1639378441399271468),(931,136903425990740),(932,1135037413527748780),(933,19647073881740212246355976),(939,25692072022792769380810781),(945,120411020517526),(948,106115557081140),(949,1139534415682822360),(950,84628386289094863456772113),(979,1062963875161890992),(987,614083547383455033781020688400),(989,76473708396327772757753880),(991,1139538813930610871),(992,18135842811238431282331656),(995,1139536613296578748),(1008,1751936540138848260),(1009,3481897),(1010,1751958533056086060),(1011,1787965337157812228),(1013,8523368657784785150088),(1014,1823994134176776196),(1015,1842008532686258180),(1016,123709555335328),(1017,229254349103172),(1018,3514653),(1019,3547445),(1021,28412966809682178847457288),(1024,9150553418602596302968),(1025,702645111263600673),(1027,123709823770784),(1028,7121298999747462709382),(1029,3481873),(1030,3514641),(1031,7969961829224622252167),(1034,18740379517029239962648584),(1036,3514649),(1037,3547417),(1039,3416349),(1041,9150553451591300604024),(1042,3547421),(1043,869299194304913553),(1044,7674768878700193783944),(1045,1013427027905683604),(1046,8560050449807722979380),(1048,3252517),(1049,999917329072046230),(1050,402911604467305548626650698080924291088388),(1051,262474118076966323544475885574),(1054,3449129),(1055,2433305),(1058,14352044320389790793794),(1059,12953321524),(1060,1783483730447679532),(1061,257515709381282286892631638024),(1062,1819512527466643500),(1063,1117012568382709880),(1064,57728237199601030846922760),(1065,37056632180424777868648959363538632844),(1066,9335169515514481582200),(1067,137454792868015),(1068,2531609),(1069,3449141),(1072,16980361406),(1073,3383607),(1075,8301994212603360124980),(1078,14942340130748496445506),(1080,136354877866039),(1081,1035941177416278183),(1082,118209782366367),(1083,106115489857681),(1084,68916667879307815548166169),(1085,1135026966690889852),(1090,3547457),(1091,8412688192242478899252),(1092,30528956027997586175893521),(1093,139103590424753),(1094,7121289987050045800602),(1097,968391031362986036),(1098,124807321936022),(1099,1035934029919518903),(1101,2109551357672841624852033526038545),(1104,3481929),(1105,3514697),(1106,127008962355252),(1108,7181353014),(1109,14610298737421724516418),(1111,1026900988382969956),(1112,900800198816596040),(1113,954843394345042004),(1114,959367336615452819),(1115,127008694149313),(1116,70125667467949770584162437),(1117,864771401797632064),(1118,1013430327111753888),(1120,180875837481028),(1121,1337624618693206057),(1123,267426484283608800525944266793),(1125,3383639),(1129,1134987379439861884),(1130,963850593599782998),(1131,1135017063770292289),(1132,139102650622004),(1134,819735405523927094),(1138,4706083593995028985776417889378436),(1139,3514721),(1140,1035908187637710950),(1142,3416421),(1143,37782916828106975731023932),(1147,1121517267924459668),(1150,684627416702812184),(1152,136354877866071),(1153,16644882519),(1154,1008886589873487968),(1155,138001394286764),(1158,711647910324084761),(1159,8523368657784785150085),(1161,1387164214124421140),(1162,1873515038850056200),(1164,1139534415280119956),(1167,1130507972356915350),(1169,106115556941876),(1170,103366039478324),(1173,1040455222470844551),(1179,1117015317564457080),(1182,8523368657784918974599),(1185,8302025743849005228185),(1186,1130522268021588116),(1187,37887379407770423859072113561675268149),(1190,1031445275377049801),(1191,107598382910851808959569961),(1199,5608368697541545656344),(1203,1013428126947401881),(1204,103366375276596),(1205,12953313437),(1208,1387164214594281513),(1213,564561109960881122918252380185),(1215,574473095154568256077478568134),(1218,106115489833105),(1219,100616321007668),(1220,1130509070056456244),(1223,1491011),(1224,711649014467035166),(1232,569512871704852527901645709457),(1235,1040449724912705683),(1237,954875284611965093),(1240,1139538264174731440),(1241,106115489849489),(1242,1031448023216103557),(1244,1013431976445812881),(1245,1139534415213011092),(1246,127005875388591),(1247,1607906569784827977),(1248,8301958157414907936913),(1249,869295344135151761),(1250,7563957791725995524232),(1251,106115154231348),(1252,103363288014900),(1254,100615985504308),(1255,7969952822025031721012),(1257,97868145918004),(1258,76169411045731338307141684),(1259,139100905914420),(1260,127008962699471),(1263,116560447340628),(1266,127557309030589),(1267,118209782210612),(1268,1135037413527888044),(1269,15436791929),(1270,1044947826982265005),(1271,1753209),(1272,1013428127954034847),(1273,8302021240249243664543),(1274,1013431976379195590),(1275,12544348975607361216585),(1277,8301998716202987495557),(1279,16980238526),(1280,1878056573977665577),(1287,574474001627545014367587459225),(1288,2150098845719447346883892655210500),(1292,1117012568181407864),(1299,10330559516384881221654),(1300,869295345208909977),(1303,1013430327178821792),(1304,9150598491985956544632),(1306,136353804419100),(1307,1062975421241958576),(1310,9150409303414520447096),(1312,126456051720246),(1314,1071984270032773325),(1315,1035908187637710969),(1316,123710025072775),(1318,1116972980930379896),(1320,16980345005),(1326,106115154444448),(1327,1139534415481471191),(1334,139104932519988),(1341,106115154313268),(1342,1071986468787331217),(1348,9150490368207477612664),(1352,9224241336049080877210),(1357,104465886683271),(1361,127008694149296),(1365,139100905988148),(1366,74960337616120477553459252),(1367,100616857894964),(1368,6383316631413488566420),(1369,12953575596),(1370,3579060201952221798408),(1371,12618009843414641926169),(1372,1387155418501259289),(1373,4706091021635264689054720682549380),(1374,12654934852911363571720),(1375,2398315440155648008200),(1376,1071984270166614182),(1377,8302007728896109232260),(1378,138555176222816),(1379,15973728467),(1380,8302003219252859297939),(1381,12654610563498200170504),(1382,100617260728470),(1383,16980476124),(1384,972895731106177177),(1385,100617059221556),(1386,8449622213886123122823),(1388,1387177408263856153),(1389,981885336094474395),(1390,16980222145),(1391,977347095474798616),(1393,16980345020),(1394,1013430326977044532),(1395,9150310206077084893214),(1396,1013430877136019657),(1397,127558852673712),(1398,864777999537676313),(1400,126456722808896),(1401,977365238222061640),(1402,1135023660840157249),(1403,16779108542),(1404,139101979811997),(1405,1139548157161881652),(1406,100616455315606),(1407,100617260621974),(1408,3416405),(1409,215427258907669953401432776724),(1410,1139538264443338948),(1413,16711753921),(1414,2793757),(1415,106114684543129),(1417,1013428127752511641),(1418,1013427028241260745),(1419,16980476092),(1421,972895730502197383),(1422,160950945671151468505186172948),(1423,16711876809),(1424,122058744193076),(1425,1139534415682797773),(1426,1607802660835196936),(1427,626460531142316860569103245448),(1428,126458870366295),(1429,1013430875927609497),(1430,68009641365164960433545370),(1431,139103590645948),(1432,139104060145843),(1433,262470492037476332793191841836),(1437,125907840344228),(1438,103364630306868),(1439,117110606028852),(1441,968384434159108228),(1442,7047480487808127369268),(1443,869299194304979078),(1444,15975740591099454292000),(1445,1117016417612955768),(1446,1013428127618572441),(1447,1013428127148810399),(1448,16711868617),(1449,105015844151461),(1450,3416373),(1451,139101979771037),(1452,154485410668564),(1453,1535774206540029981),(1454,3726656680787848798228),(1455,3726625148993387438100),(1456,977365239832690760),(1457,1607840598483181641),(1460,139102516387892),(1461,1031422181135917108),(1463,12819292332),(1464,3514709),(1465,9297843613625530097688),(1466,12544348973407935045657),(1468,1013430876934693072),(1469,1013428126947205273),(1470,8191327264456335212694),(1472,129757876101284),(1473,1013428677374107801),(1474,127008090284239),(1475,564564738362135384879714967593),(1476,37782068115730203068801032),(1478,245448422574926069058695310666755232196014489836134421),(1480,703187724824897537175839735820),(1481,9298230997419579277477),(1482,1139511321576022068),(1483,1013431426018943109),(1484,1139516820409262233),(1485,8523409190731657134287),(1486,7969952819276588228756),(1489,1008926177124515936),(1490,136904768676041),(1492,71335183677961896652873934),(1493,8560262140434176311432),(1494,8560262144832491298952),(1495,16711852233),(1496,711652310518341665),(1498,900803498021822473),(1499,8191327264457543311495),(1500,1121521665835827272),(1501,124807187562548),(1502,74961333785319406343454750),(1503,14647097636781151133702),(1504,12581147876616525348872),(1506,13134545706772720951337),(1507,1013431976714739913),(1508,1126024165750956215),(1510,89464348029142593159110694),(1512,107606942294677603507314729),(1513,1139547059529613432),(1514,1531277205324603421),(1515,968361341596360756),(1516,106115154313373),(1517,8523395679932774531204),(1518,8412616123095850721344),(1519,8781695134059420057773),(1520,130857454665901),(1521,136904768676053),(1522,1135034664748851407),(1523,16845750444),(1525,972895731307806868),(1526,125907840344240),(1527,1531279404817883209),(1528,76473265944738765915865238),(1529,959370085729984564),(1530,76473265998790206305050800),(1531,1121517267924459716),(1532,99135643779503741924089881),(1534,1017933926738911410),(1535,68312389455026564260602003),(1536,8412616117598292582454),(1540,968380035038961716),(1541,9187487471585543258199),(1542,69822218027972258880102425),(1543,1387177409069359124),(1544,99135717629532080812924953),(1545,20771337619650504671431755893536186393),(1546,999917328065020051),(1547,120410818732189),(1548,1261083214357930004),(1549,1139538264443338916),(1551,2924873),(1552,1071986469257322701),(1553,999903031796670516),(1554,2924841),(1556,959364588843016244),(1557,549710667370013839713662861458),(1558,71334187369106840803901585),(1560,9335097462319832858797),(1561,123709487784081),(1562,2793753),(1563,56829324605287432133439569433671221335),(1565,154487558414356),(1567,229261395591253),(1568,89464237222577361335427080),(1569,564566552341255224669725327508),(1570,104465886666804),(1571,16980492478),(1572,30528070408617470642561044),(1574,10330505466592283009046),(1575,89464237222577360865640456),(1576,62870636653085369849487502),(1578,84930433299070833855250452),(1579,257515709381291294091886379016),(1580,7379409246058533036055),(1581,7674624745369370738828),(1584,89464237222577360865640473),(1585,1126024165952250003),(1586,569520426900938313425690534038),(1587,8523260544995784310824),(1588,37782658488106155097006109),(1589,136904768659609),(1590,136904768675993),(1592,53199193175658590463164552),(1593,5111711971772292256281481385705525),(1594,4178646852091206847815849136537744),(1596,130857454641328),(1597,113260906135695),(1599,16980287693),(1600,89464347903039054343880729),(1601,6715317487940734992405),(1602,1265580220472336404),(1603,16711950549),(1604,2040037),(1605,4219219100147671792618166002262152),(1606,564567155770944674382266662964),(1607,16711950551),(1608,1062975419295621284),(1610,1139541563448033469),(1611,981900731069595794),(1613,227806659411078104409348145160),(1614,2040039),(1615,963857191877664901),(1619,972895730301067411),(1620,1531279404348022804),(1621,9150553435095270719608),(1622,137454927077535),(1624,1126023616330735799),(1625,900799093062967305),(1626,10330469445491778330632),(1627,106115557081245),(1628,123709823377553),(1629,139103724822735),(1630,68725181423645),(1631,26296350424615404213313556),(1632,954848892909838389),(1634,1135044009858662472),(1635,30528070408617470172774420),(1636,109413689344135),(1638,8560302678878136598664),(1639,16711950537),(1640,4611924725152235044872),(1642,972869339471618183),(1643,136902620020800),(1645,869295345208918173),(1646,1130533264211607716),(1647,8302007727800557576352),(1649,84628017435291377369079833),(1650,983009019136208714960300400665),(1651,71334740861516989099909265),(1652,703177750965524787600768081940),(1654,1013431976446255264),(1655,8302007728900068868255),(1656,1013428677844263072),(1657,8302021240249377882269),(1658,1121524414547656776),(1659,69520245214845787398537369),(1660,1071983720075149383),(1661,136903560691796),(1662,3481957),(1663,972865490711134341),(1664,127008694001823),(1665,869295345343258784),(1666,1035947224730230935),(1668,623989790068512244248981659801),(1669,127008962699465),(1670,783720903834050612),(1671,106115154460838),(1672,1013431976379195542),(1673,959367336950997044),(1675,8302030245798761463872),(1676,9335083942172886859828),(1679,7969714099905276977204),(1680,1031424930250530868),(1681,864795044049289269),(1682,1071983718196297894),(1683,9335183005420361007156),(1684,16779108574),(1685,8560320682279919001733),(1688,8264825944947502260245),(1689,9335052405979439415348),(1690,1013428677844189334),(1692,860288146155643045),(1693,122057469034655),(1694,138550679928953),(1695,1139532766280671284),(1696,1135012671898640540),(1697,702645110458195989),(1698,5608481308422950846488),(1699,5679688767732671858479633814249497),(1700,1040432130579152948),(1702,1013428677844287638),(1703,1117015861279785025),(1705,544748932025144832452728094772),(1706,8301827554674377588872),(1708,783716505653289012),(1709,130854166053036),(1710,1139534415078547508),(1712,959370086669557812),(1713,16980222140),(1715,1044962122311327951),(1716,123709488111775),(1717,139101174472878),(1718,8523427206229543993549),(1719,15973466291),(1720,7932955736241568268441),(1722,16913186940),(1723,14899724460),(1724,75264081897717704300724277),(1725,9298185943824139460677),(1726,125355601207437),(1727,824251650474549300),(1728,5756068781163868618805),(1729,123709823844559),(1731,9298185943824139755625),(1732,18135842788718783878053908),(1733,1878056573507805204),(1734,13892944031),(1736,1139548158973976733),(1737,106115154108468),(1738,1139540462392541341),(1739,106114684526745),(1740,7416370328337436999816),(1741,15504023687),(1744,53198639737299335484866695),(1745,102762421323924269040902169),(1746,1265562078530797588),(1747,27808430103891370167140360),(1748,7121298993149788815517),(1749,1387177408263987241),(1750,16711868629),(1751,9297843628468399939605),(1752,1044961022799355956),(1753,1031441424602669108),(1757,8117540287063797243956),(1758,9150598493085333971064),(1759,7969961814378463568007),(1760,968380035039117471),(1761,8486515704233505390745),(1763,139103322169534),(1764,1062977070912110768),(1765,8560316177031829520541),(1766,10330559504839942021139),(1768,981897982155931678),(1769,9335169512215812751480),(1770,229254349103124),(1771,120411020517574),(1772,6288161064909165505712281920725017),(1773,139102650900639),(1774,127008761258182),(1775,124258908332084),(1776,128108607766600),(1777,1076486768202145926),(1778,6715317451105015078933),(1779,88556251396616849887117316),(1780,9335169512214873211000),(1781,972895731106570441),(1783,981886983952621719),(1785,62871559003799854209179781),(1786,9150598476589773553692),(1787,16711868569),(1788,7084207323526202335329),(1789,8302007724501753921695),(1791,16711950489),(1792,995397782834741403),(1793,9150553421901131186296),(1794,74961702819324609671962744),(1795,16980082861),(1796,9335169497916523413556),(1797,9150589484786903531640),(1798,139105000005852),(1799,5030582340612753309935096401281144),(1800,139103120580767),(1801,7969961814378463568020),(1802,15503728817),(1804,8191322758108935544991),(1805,37480722203628425615786028),(1806,7969817696441138839687),(1807,123709756252305),(1808,2072769),(1809,139102986404013),(1810,32038895664264827462058000),(1811,118211795869897),(1812,1116958684795822145),(1813,7969961814377993674887),(1815,999917329072070806),(1816,123709488275657),(1818,69521167687169556727668870),(1819,569517707998579934010404946054),(1820,1013431975707664541),(1823,1004420927289032734),(1824,9150611947249232846885),(1825,623990693146725068796143673369),(1826,15973703895),(1827,69521536518458893304922271),(1828,10330559509787811454981),(1829,8486204891529061244949),(1831,1139534415213011132),(1833,972895731307823254),(1835,8322211925),(1837,1071962826938441894),(1838,136351656640599),(1839,8486358058452854882472),(1840,104465886789671),(1841,981897982156275784),(1842,968374535467466804),(1843,122058743996573),(1844,122058073063596),(1845,9150233644881338966041),(1846,106115624304815),(1847,9150454355903871123552),(1849,1035925232349929606),(1851,1062977070509400240),(1852,7895918115861831000198),(1854,7969961830873688367239),(1855,12544240884268099248148),(1856,1013431975439237273),(1859,2213847997219260776468),(1860,990910679573217413),(1861,27808430103891370167156756),(1864,8302034752697594519705),(1866,626466576952128180762808254664),(1868,12544222866020157857817),(1869,127557242003632),(1870,16711753881),(1871,18135842793220184280825864),(1872,14899724463),(1873,1013431976714756297),(1874,136902083272768),(1876,8117540287063193264261),(1877,1013431976714281105),(1879,118211795476633),(1882,15101190334),(1883,1387155418836803613),(1885,1139540462862344349),(1887,1013430876867109009),(1888,1139538263033618577),(1889,3578961113414436593686),(1892,70126220946839223790018693),(1894,13893091487),(1895,1013431976244912329),(1896,8264573720276410548248),(1897,8486511133003174191143),(1898,89464348038147043567673352),(1900,1026937276696404117),(1901,11400556267444791484452),(1902,972895731106570390),(1903,1535760461839237140),(1904,16711852185),(1905,1040450275608510671),(1906,9150634525732254580777),(1908,14899863742),(1909,569519521424225367597751271558),(1910,8302034753246813757597),(1911,8449622214436684669076),(1912,1013428677374107793),(1914,8191327264457945718919),(1916,1004404982089474194),(1918,136904768757975),(1919,9150598491986426708088),(1920,1013428677710028960),(1921,1121520016568869021),(1925,2039977),(1927,8191322758109539254407),(1928,1139528917520195737),(1930,69823804974946434722029711),(1932,1130525566757953671),(1933,8264843959344669401113),(1934,123709488177312),(1936,16980418780),(1941,99135754595081671299113028),(1943,1013430877135978650),(1944,118210453299357),(1945,569519521387309359252769267859),(1946,125908309442644),(1947,8302034751047790502041),(1948,16778797231),(1951,16980418748),(1953,7563957791726800871560),(1956,69521425950593788385869958),(1957,1035942826683719814),(1958,15503966419),(1960,8117504253867792375965),(1963,14899667116),(1964,120410953269398),(1966,16980385999),(1968,968374537145335967),(1970,999917329071923353),(1972,586853704731496090487578239174),(1973,3726625148993387438105),(1975,614086269680406192556596240504),(1976,136904567349401),(1982,136904768757973),(1983,1126026365982359730),(1985,31133418915280303409061913),(1987,711647912471830561),(1988,8265145769249180598430),(1989,981897982155882520),(1993,99135754568056224505733137),(1999,8191322758109136871577),(2001,8301967182756440096913),(2002,4612068841989846802454),(2003,70126220951341722898841734),(2006,123708548309145),(2007,102816619528358),(2008,136904768757961),(2010,136904834859108),(2013,1013428127752831126),(2016,169880721203220),(2017,14362787961),(2018,136353804124215),(2019,16644751542),(2020,1013431975707672733),(2021,1139534415213011140),(2022,75264118773201901591314632),(2025,4503227309703474807797720865194118),(2028,10330568530181138620424),(2029,127555160875089),(2030,977398225181523992),(2031,1121515609998917656),(2032,9150292209824074612856),(2033,8781695141205171814550),(2035,13893116063),(2036,262470492037476332790507159556),(2039,10330613552982870097937),(2040,869299194304897169),(2042,999917878961954963),(2043,1139534415682314385),(2045,10330505479785952739345),(2046,15637946545),(2048,954848886466486293),(2049,123709488275606),(2051,9187523500932317577288),(2052,549710667369995835210221011076),(2055,1126030763625996460),(2056,8302030241949530955840),(2057,515045321926098099812703469702),(2058,1013430876934217873),(2060,15504023718),(2064,968374537145335961),(2066,93091014645392451370721300),(2068,972865490711109768),(2069,10330316306611035054088),(2071,93695551328666361425813529),(2072,869295345343234214),(2074,84627943648308485461057558),(2075,3209972179399069605907),(2076,1040457422366949576),(2077,1013430876934512785),(2078,31435797822528365793714184),(2080,8194885793539350070424046468931616),(2081,5608458752490387791896),(2085,7969961814378463568008),(2086,106115154460822),(2087,8302034749398522790045),(2089,123709756547255),(2091,869295345343234198),(2093,14610298719827592028177),(2094,11363487112520941248532),(2095,8449622206189340754073),(2096,15504023750),(2097,126454306889756),(2098,1013430875927584921),(2099,9334903781686459678748),(2100,119688268305299409180672066),(2103,14698397855),(2104,1387177408666705956),(2105,9335079444064575684662),(2106,137453853221047),(2109,26296350433634148407255060),(2110,129757876101316),(2113,127008492757151),(2115,1121514519010779269),(2117,66498779238544706290983045),(2118,1013431976714297489),(2119,8486204919017993150497),(2120,1071984268623208631),(2121,1035947774888738918),(2123,127006881947814),(2124,869298094659117216),(2125,1878056576125411401),(2126,896316943107244164),(2127,9335169517714511872120),(2128,16980123837),(2129,1031448023216292015),(2131,30527775260712291088408584),(2132,8302025743299115630788),(2133,1035927981732978822),(2135,14899601567),(2136,84628386424209449347653654),(2138,12819202207),(2140,9261305960982004490390),(2141,9335169515514951745656),(2142,12819341489),(2146,136904230862944),(2149,10330568523584068886553),(2155,89464347903048400192700433),(2156,1076464776828543126),(2160,89466598545441380863647761),(2161,1031444175731146949),(2165,3468379739159299039239),(2166,75566055071188231870718099),(2167,106115691372716),(2171,123708011634845),(2172,9150409306713055330424),(2173,9150287705672744869909),(2175,139101979730077),(2177,9150598490336890814584),(2179,65289669010057028514816145),(2180,1044962122311000230),(2181,1135043453593067585),(2182,9150233644879191466009),(2183,9150598490336890331256),(2184,9150598493086474805368),(2185,1265558228897800221),(2186,138550679928919),(2191,5030423864941480082096185101459478),(2192,1878104955240751145),(2201,16980361436),(2202,37782067949077225378332692),(2205,16711598167),(2210,136904230830167),(2212,126456723087424),(2218,9150485859658302169097),(2219,139101174489276),(2225,9261337509272361509036),(2229,8781663611061588770958),(2230,136347764326487),(2236,136904567349461),(2239,136353804714048),(2242,995412629462950021),(2244,995397782834733202),(2246,1013430327178879126),(2250,1135030266232430748),(2251,1013430876934185105),(2252,67103426741923787264565398),(2256,118209782268051),(2257,7674714813513627435144),(2258,8449599695888791535749),(2259,1121518367771648213),(2260,1589824000480419869),(2261,66498779337617298539855896),(2264,1013428677844287623),(2265,136902620143688),(2270,139103657705574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756146 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11641618177039d 0x2932161c9cd1332 0x347c46a42f78f6e 0x1e7417b878d1262) (w 0xbde0b4817302ee 0xcf600f817707dd 0xcf4480817713d5 0xb0c11a82f70bea)) (q (w 0x7c11280e90196 0xecc6388e5e85ef 0x82c0398b6f19ee 0x24cc4828139013a) (w 0x5cc0b482f712f2 0xb0c11a89cd0702 0x3a400f80cb03b6 0x17d451a4073844a))) (q (q (w 0x6a409c897912ce 0xb2c020804f19aa 0x76c0398ad305fa 0x894074801f0196) (w 0x1ce223834c803f 0x7c11e823112ca 0x19f42578dd08197 0xd1c1a487d10ce6)) (q (w 0x31941658e73088a 0x243411283b70702 0x8c41c080cb18ca 0x31462d40e9803e) (w 0x18fc327800b0ade 0x3be475540c58146 0x100c05180c503ea 0xe046328b6f087e)))) (q (q (q (w 0x2434074834d0012 0x7c112838118ca 0x4c44c840c58196 0x2abc5a282bd0dae) (w 0x3141a68aff076e 0x7c11883810196 0x3140398998818b 0x1ce00f82310496)) (q (w 0x26640c18b2914e9 0x34341468968818b 0xe0422b83b3056e 0xe0472340cb888e) (w 0x2952065c0cb088e 0x32c0624037806e 0x7c125823100e6 0x3a60e7899c8197))) (q (q (w 0x2dbc75f8eb5172d 0x6144c881430416 0x32c48680e902fa 0x92c1188073018a) (w 0x25da062c225003e 0x3144b2818320c6 0x7c118823d00e6 0xb8a039cd01003f)) (q (w 0x7bc03d8def0606 0x26f46ac83f11afa 0x31608483810272 0x100c6f78b2d1491) (w 0x1df45b7843f0f96 0x12c02686e71a4a 0x1d342d480c50312 0x316039801f044a))))) (q (q (q (q (w 0x1c1484e882d1afd 0x31415f8381212e 0x2ac41d340c5803e 0x32e2228b6f07e2) (w 0x270457690431281 0x1f44339867d001a 0x32c20a83f10eb6 0x3f40b48105031e)) (q (w 0x8942268381018a 0x316039801f0212 0x32e11e822b1281 0x3a60658481127d) (w 0x7c64e822b1469 0x1e344cb40c5818a 0x327406282ae81fb 0x1f4a062c073003e))) (q (q (w 0x2e5c8c487590f56 0x41604e813303de 0x41608282f907e1 0x257c6a2891d0b12) (w 0x8c411a896111fa 0x1a4c00f8c9d044a 0x32c0c2817d0cf2 0x1cc062817701d2)) (q (w 0x82c5b781048197 0x25044c8890d0286 0x5f40c280e90196 0x1cc06281770cf2) (w 0x255a039c01f044a 0x3165d889990462 0xe52065c1770306 0x1cc0658c9d0496)))) (q (q (q (w 0x1f6c7684105803e 0x3140fd810512c2 0x1cc00f8c9d0752 0xfa421f9188820b) (w 0xda46be8f8903de 0x30a46ac807b191a 0x4e44de818f07e2 0x4144e68169172a)) (q (w 0x7c08482250702 0x2592065c0730196 0x25e2082c2450472 0x4ce0828ed10456) (w 0x1cc1d4818d139a 0x3c6c4ab418f8196 0x32c0c781a99006 0x34040d4407380e6))) (q (q (w 0x3742065c01f01d2 0x3f241ba8fbb0e42 0x19e41ac8697158e 0x3f42d4874d193a) (w 0x3274118890d1346 0x7c0398d011a92 0x19e405e40e9844a 0x257c2c4878d12aa)) (q (w 0x327434980e912c2 0x3a606581dd003e 0x28c395804911f9 0x255c6a2824d123a) (w 0x314686822503ba 0x50c02440fd87e2 0x24cc051872b120a 0xfc407e82470496)))))) (q (q (q (q (q (w 0x111c0bf84431a1a 0xe0406580e9018a 0x12600f8073044a 0x3e1c49982351da1) (w 0x31ec32d852918a2 0x2d4c55883690c26 0x4e46148d591aa6 0xe041d48133172a)) (q (w 0x27340c68d49044a 0xc0c1a682fd15a6 0x7c0398049155e 0x3a609c86ca8197) (w 0x177451a822b055d 0x3a44e68c9d035a 0x7c03980490196 0x8ac4c840cb844a))) (q (q (w 0x32c09e812d001e 0x1244e6859301d2 0x3e1c0801f00e6 0x904498878d1275) (w 0x24741258932803f 0x91c12689568093 0x268c118896080e7 0x260411e89608197)) (q (w 0x2c5c195896881d3 0x3f66e38b6f1556 0x644cb8c8f1331 0x3c2c64482890676) (w 0xcec07e8996825b 0x1f6c4cc40fd934a 0x269409689a301fa 0x4b63888b0481fb)))) (q (q (q (w 0x1e2c8498469159d 0x142c282878f11ba 0x11dc36189bf09fe 0xcec46a85e11162) (w 0xa2445782850de6 0x5fe3c782e48267 0x4ce19d88d50266 0x4cc45985d702fd)) (q (w 0x441a099c33b11aa 0x1c347be417f8b02 0x6a619d88d4831f 0xa220d6ce2111a5) (w 0x1f6c52641cf8032 0x3f2c4828df703b7 0x6b445d88d308d6 0x234a0d4c8d30352))) (q (q (w 0x195c0a541ef8676 0x1c6c0e785b10b5a 0x76c5f185d50e1a 0x241423781a911fa) (w 0x11ac0d688bb1f96 0x6a60f788d511a6 0x291a0d6c71d0511 0x398c5a88a4d0136)) (q (w 0x234c285866508e2 0x73e0d4850509fe 0x3cfc1b583e7115d 0x376c2e590a1030e) (w 0x11bc23687db1176 0x13fc469850b0cca 0x180c45981230a0a 0x73c26681a9031a))))) (q (q (q (q (w 0xffa0c3c7970d26 0x4cc1b081ed0cba 0x1f6c45d90a11e7e 0x6a434981871f16) (w 0x141427f88d30a16 0x19e46948a468267 0x13fc28586650f46 0x4cc48281a90a0a)) (q (w 0x4b46bc413391a6 0x23f47b585b4825b 0x286409688af1bee 0x11ac23881cf0266) (w 0x142c0d486651166 0x4b628284ff11a6 0x4ce64780191209 0x37dc47e88b31cae))) (q (q (w 0x6a43328f0b0512 0x4b428284ff0a16 0x1e54213418791a6 0x76e0068c96839f) (w 0x12c20f6c33b0b4d 0x152470541ef8bc2 0x126039804883eb 0x395a039cc9d1f99)) (q (w 0x13f46b6420b96ea 0x9362f28cde8473 0x57a157c57b1051 0x10e4736415f8bba) (w 0xb9637a83368587 0x40c217bc2651385 0x163c79942f98702 0x40e0818bfe866f)))) (q (q (q (w 0x852016c9230059 0x3e9472b4215828a 0xd8621e8c74867b 0x7e215cc62b0571) (w 0x241c03d41f783ee 0xa2203dc78113a6 0xdbc144436986da 0xa3e147828886d7)) (q (w 0xa22146c28d0511 0x1c54144436d86ee 0xdde388828886df 0xa221cac7050511) (w 0xd8c144437b86f6 0x1fe03f828886c7 0xa22041c0830511 0x1e41444085810a))) (q (q (w 0x1d603a828880f3 0xa22034c0690511 0xa4c144407180e2 0xade15b82888527) (w 0xa2215dc2bb0511 0xa4414442bf857e 0x1f603e82888523 0xa2215ec2bd0511)) (q (w 0xbb414442ef85de 0xbd617a828885db 0xb22144c2f10511 0xb4416542c985a2) (w 0xa8e16882a28597 0xa92150c2d10541 0xb441bf42a585a2 0x236168808c85e3))))))) (q (q (q (q (q (q (w 0x377c57d8f391bf1 0x11bc09684710f46 0x61e0c38a4d11a6 0x61c4828e2106c9) (w 0x14142858665025a 0x4b60d488d309fe 0x1c34526907d148d 0x11c423587350d92)) (q (w 0x1f54096c12d11a6 0x6a61e6834c830f 0x1c34168ca471499 0x1f5c096434d8df2) (w 0x1bf43664365949a 0xe863c58a4c86ff 0x11b4830879b05a1 0x1bec17a42d1869a))) (q (q (w 0xf466448a4c869b 0x13ba1f3c2bf0dc5 0x225a1f4c085035a 0x10d472d43f3886a) (w 0x109e6b783b2882b 0xfa2215c6fb1b2d 0xd1416443e98bda 0x114602c8a10887b)) (q (w 0xdfa22bc3811ac1 0x1774561437f86ee 0x14140c389050c72 0x235222cc4ff0a16) (w 0x327447485e30f22 0x29343ce8459149a 0x1e44474445988b2 0x11be526846d993a)))) (q (q (q (w 0x1f64240cefd1209 0x4b405a87191176 0x23f47b583a11162 0xb4445743a188b2) (w 0x22c21d0c3a1095f 0x23a42388f6b0136 0x12bc22c88fd0742 0xafc1ca80f48137)) (q (w 0x1e3c3c588dd11d2 0x1c9a07ac09b08e2 0x48c23b844105ce 0x1362173c8ed1602) (w 0x33f402884411fb6 0x227413f88c50dba 0x11dc17385151cfe 0x22ec37d80b50dd6))) (q (q (w 0x48c09687d90c56 0x23a40d2845911fa 0xb444578481193a 0x3d4526809b034a) (w 0x26c6d688b28137 0xb4615f83b881eb 0x61e07a81871499 0x25121b2c0f506c9)) (q (w 0x353469486751b02 0x161c22c846b0cf2 0x22ec04d88b30ba2 0xe860c3890506ca) (w 0x38c42c3867903bd 0xd9445d83a10ba2 0x26c4598187120a 0x11b446a409b88b2))))) (q (q (q (q (w 0x1e3446a41878136 0x61c526409b8136 0x6943d0409b8136 0x6261098188830f) (w 0x23520efc5b51499 0x26c22c88fd0266 0x29341e881df08de 0x35320efc78f0267)) (q (w 0x2c8445d43658bb2 0x26c09686790fae 0x77e0ef88dd0266 0x4b6096813304aa) (w 0x4b446a878d0265 0xdec1338d54825b 0xe862f2857e84ab 0xf4628d83591519))) (q (q (w 0xdb6132836d19b5 0x271222cc2bd0259 0xb241ca446b86f6 0x1d343be86df0dce) (w 0x50c043446d9a52 0x13742e440878f02 0x1b4424386850b9e 0x11be368848f1c06)) (q (w 0x11c64c090fb19d1 0x1fdc1e98ab9080d 0x1a7c100866e880f 0x3a6446d8b0111c2) (w 0x146428f80f90002 0x18a40f181e10026 0xbc06a83d309ee 0x268c55c88d88003)))) (q (q (q (w 0xf4c3fb859517a6 0x627a800081ab 0x3746b584531455 0xf4c4268099066a) (w 0x382204cc0131542 0xc5418c84530732 0x7fc0dc80010132 0x1f843f687ff01aa)) (q (w 0x78c0f0801301f2 0x66c0ca802f0c5a 0x2094203898121f6 0x634442881b0fee) (w 0x21c4509400187a6 0x1e8c7088d290133 0x268c2ca8bd30d1a 0x54009838e81ab))) (q (q (w 0x2a8464e8a98802b 0x256c0698a2481bb 0xdac36e40d3993a 0xdac1b1830c862b) (w 0xcd623487c28633 0x1bd462784511799 0xf4c30f8334871f 0xaac50983df1552)) (q (w 0x20ec1c782b3153a 0x2a8408b83d507b6 0x253a19acb5f0252 0x16644628cfd0e66) (w 0xf7c37a8477066a 0x2d7c5df88ff07b6 0x13d42b08030866b 0x11dc0198899066a)))))) (q (q (q (q (q (w 0xe3c159889d0dea 0x45c1ea83db1076 0x18345af81291542 0x11dc55083d5071e) (w 0x2d7c09481170dea 0xb72018c89d1076 0x227441d805909aa 0x217467e87288067)) (q (w 0x119401882850722 0x2d848cc4031831a 0x141c27e85b714c2 0xc2f6848c80b3) (w 0x2140d684f085bb 0x18dc23b88ee866b 0x29fc25385bc871f 0x19dc25a43d594c2))) (q (q (w 0x124c0a285b287b7 0xafc68744078b0e 0x11a60c6911e88a3 0x1b42240c5db0ae1) (w 0x42a2246c7370922 0x140411c44938b0e 0x24ec1bd877a895f 0x1bec1bb877a8963)) (q (w 0x29fa25ac5770e6e 0x124424984bf9206 0x3ba249c5e70c8e 0x124a079c0f3007a) (w 0x51487c4493895e 0xca401182a0895f 0x1cdc194c6cf0a76 0x5cc09644c98aee)))) (q (q (q (w 0x4b20b9d0290362 0x25420b9c1731536 0x4ac09641b198b2 0x4ae7098cff1b7e) (w 0xe7226ac06d02e9 0x4bc096439d857a 0x13ae8c28ea889bb 0x13ac6eb86430399)) (q (w 0x111416541cd9c4e 0x31b2275d1a1076a 0x2d4454544ed86de 0x2e8c34485cc89df) (w 0x2a2a06dc76301b6 0x67428944f58f3a 0x1dfc3c087a9209a 0x350416583b289ef))) (q (q (w 0xe0422b8e1d13aa 0x1f0a22bc1410042 0x15ec07644ff8a52 0x9e41b480a70a0b) (w 0x9e671b8e52814f 0x2faa1b4ce891b01 0x38ac0ba4497892e 0x13520bac5870006)) (q (w 0xc6226ac0030b0e 0x142e81082f5070e 0x1436243870f1755 0x1ca228fc54d10e5) (w 0x4ca295c2850716 0x261a296d09d1cfa 0x9e2298c149210e 0x5f427542798b0e))))) (q (q (q (q (w 0x69463544eb8712 0x1b7485582f28a67 0xdbe1b7879a8a93 0xee41db8d3905e9) (w 0xee415b830c8a9b 0x154e5668b6f070e 0x2a0c1c886eb1db5 0x9fc146829107be)) (q (w 0x158637e89868723 0x15be15f839505e9 0x68627b81a12099 0x16921ecc3d90725) (w 0x1bec58744f7a28a 0x15fe0938ede8af3 0x3682090c1690241 0x1534179406980d2))) (q (q (w 0xecc85e82ee8b13 0x127e24f83988b27 0x1cec3b88c9509fd 0x34a43a686831746) (w 0x171a27fccbb0f46 0x1b443bd84db09ca 0x1a0c34a82910e72 0x1ce434a44db8b1a)) (q (w 0x151e2a387a689cb 0xeaa2cdc6fb1731 0x364c4044385870a 0xbe22d2c4350702) (w 0xbe61fb8769056e 0x1e2c542844905d1 0x14a442b4449951a 0x1cec6b187bd13ae)))) (q (q (q (w 0x34a41d545b18f46 0x16ce3d183fb0d06 0x1c0c5418b5f14ad 0x1e2c54284ff0df2) (w 0x2e8c63f8a67024e 0x16ee1fd85430b66 0x16ec4bc90ff05d1 0x150c22485b31746)) (q (w 0x13fa174ca8d07f6 0x19148994449872a 0x11241d544ff8d06 0x1f5c54683fb05d2) (w 0x4522174c3851442 0xe163d186831a52 0x45221d5cf3f2142 0xeac312852f20fa))) (q (q (w 0x42842a18f210e6a 0x5ac7ac43ab9e7e 0xfee1e484c70c06 0x3914312873b1841) (w 0x1e2c512874d072a 0x32543e144498a86 0xe5472286250e76 0x11248a485430e9a)) (q (w 0x49c3168b5c8893 0x43fc3c790668b67 0x28742d9896f16ae 0xe143128c7f0b62) (w 0xeac2a18a230892 0x282a224cadd070b 0x139c3c7896d0b66 0x1d8c2708f5889cf)))))))) (q (q (q (q (q (q (q (w 0x5ac13a909889c3 0x1604058833309c2 0xfec27381ad0ef6 0xdcc39e86450c82) (w 0x41d434e842f07fe 0x1a0c4308d290d2a 0x376c8508449001a 0x1e8c3cb812d070a)) (q (w 0x1a52058c3ab0a86 0x2b7400386831c0e 0x150c3c789fd2142 0x1f6c19d86a90162) (w 0x131c7ac416b85d2 0x1a0c2c68f9f02ee 0xfee85083f2870b 0xba43ed816b2292))) (q (q (w 0x319c18c86e082d7 0x43fc4b785b3072a 0x12b43a683a9087e 0x148463f8a1d0b62) (w 0x1d3472285431446 0x38541b387c2885f 0xd9e39d842f2142 0x5ac3a68e45000e)) (q (w 0x1aa41d585430162 0x2c617487db0676 0x1d3472283670015 0x1454501416b8a86) (w 0xd9e3c78a0d1bca 0x17e41b3878f20e5 0xfcc0d68a910f92 0x9fc15287770ef6)))) (q (q (q (w 0x14dc446833306e6 0x2cc40ea861f0a52 0x1cec2d88af90f86 0x376c1d5850118fe) (w 0x75685087a31e72 0x1e3c1b3c78b1419 0x1e8c83a816b085f 0x150c0ea800b0d06)) (q (w 0x2c40b580030012 0x1f6c19d86a90756 0x5ac8a441d585d2 0x1a0c005416b8756) (w 0x150c63f83072266 0x2c40ea816a860f 0xba43ed833b0d52 0x5ae3c58a9e8163))) (q (q (w 0x5aa0eac4351fe1 0xb1c69243ab8faa 0x130c3c78a15086a 0x35d428d83ab0e9a) (w 0xb1e17480b10faa 0x1a5401f87390379 0x2d0c00586831eb2 0x1d843af80090006)) (q (w 0xeae21a839c837b 0x1c40d682bd0699 0x130e3c6851c8893 0x1386871865501c5) (w 0x130e17487db0985 0x1d342818e4510f5 0x29cc5318e2702d6 0x1a0c2df851289cf))))) (q (q (q (q (w 0x1f343c0904c8a07 0x442290c74d086a 0x303411985b38552 0x5dc2e289631a4a) (w 0x2a5c336852102a2 0x16dc21a8419017a 0x139c0b58d3d0e9a 0x2c428d87d50986)) (q (w 0x1d3416544c385d2 0x41343c08f390f9a 0xc2e21a830b02ee 0x139e6ba89631a7a) (w 0x1512290c41902d5 0x16ee3c58a9f0e06 0x14867b58521152d 0x298c2908c0d02d5))) (q (q (w 0x1e3c50a8e570b76 0x146c3ea84c309ce 0xb1e16382e90162 0x130e3a9854b0ef1) (w 0x109a273c28d05dd 0x5aa213c755056e 0x5aa290c7d5072a 0xb1c2908d3d0a8a)) (q (w 0xba43ea80b10a36 0xb0e20982c28163 0x145a163c7950a39 0x1cd45fa8b2f0f8e) (w 0x329c28f8ff485d3 0x222c37c82e88a37 0x9601281f685d3 0x7de1ca82bb2211)))) (q (q (q (w 0x1c005800d03bd 0x44cc0efc64d0c7a 0x2c428fc5430cf2 0x26aa290c33b0d52) (w 0xc643648c1b1362 0x2cbc70683c70efa 0x39921e3c3770e6a 0xd8c391408b8116)) (q (w 0xaee1ca82bb0ea2 0x2dec355834701a1 0x45ac2ee89b91dea 0x3d5a068c677097a) (w 0xac15043639c46 0x438c63f8e948057 0x38c432485870ae2 0x152e2e88a5f1f96))) (q (q (w 0xddc39c836b0ef5 0x14843eb816a8b77 0x15b4684416ba292 0x19e48d88eea8b7b) (w 0x26d456a812c8b87 0x198c1c285488b97 0x2d0c66681c50912 0x6b419a80850972)) (q (w 0x98c0b3857d0bb2 0x2bc26485ba866b 0x16b429d81410f06 0x465c8718eef0e6e) (w 0x3c0413185770506 0xd0417840af8bd2 0x2764522887a8507 0x2f7c5f343418df2)))))) (q (q (q (q (q (w 0xe5415d83190dbe 0x12263d5877d0e9a 0x260c43d82631f91 0x36bc09385dd0b7a) (w 0x29cc5af8d7514e6 0x14ec76c83a48a93 0x2d4c191c3230642 0x28541e8873f0eee)) (q (w 0x1eac3c087d10f1e 0x35ec6c384890a92 0x1d341a08a971a52 0x298c5398d750cf2) (w 0x15dc3eb816b0b52 0x260a1e8c5210162 0xf4430f864f023a 0x12242a4861b00ca))) (q (q (w 0xd046bd8a971b0e 0x35d433c8d290e9a 0x16a43eb8a6314e6 0x476290816b0162) (w 0xd141d882170895 0x12f4373916b0b9e 0x1df43d5811d10f6 0x19e46948ac70fa2)) (q (w 0x1d3405885a91aea 0x4763eb852102d6 0x15dc35685d113dd 0x16a443d8647042f) (w 0x2c40b587d7023a 0x17445c243418a42 0xd04225c9ef07a3 0x476058816b023a)))) (q (q (q (w 0x4741a0c67913dd 0x19e46ba411d8162 0x2a8c5f091630f96 0x1f5c08e857d0e06) (w 0x14840b5874d0162 0x122637c8a44823b 0x1cfc3bb831f0645 0x2e1c3c789fd1eae)) (q (w 0x1a4c2cf86ad0bba 0x45fc33c8d290f02 0x1d342448577023a 0xc8e058879702d6) (w 0x22841548cf90de1 0x168c10788c505be 0xe94494810f00c6 0xd4c85e8b53062e))) (q (q (w 0x14d44b7877718d2 0x288c191861f2022 0x18942bb848917ba 0x1f4450e8a2d0b52) (w 0x1a4c2cf86f70e9a 0x1eac3c0877d1436 0x4748bf86791a52 0x14843cb816b0162)) (q (w 0x11c2e0846c841f 0x1b9c8b585cf068a 0x1df410784bd01a2 0x19e46948ac70fa2) (w 0x1e5c3a680b122fe 0x1892068c11d02d6 0x3442d48d17042e 0x83e08e80b102d6))))) (q (q (q (q (w 0x2bac10bcbe122c5 0x112c10743238e9a 0xd04068816b0162 0x19e48bf40d18162) (w 0x15f438183230f96 0x5ac3a6811d01a2 0x222068c0b10f2e 0x390c4b1401d803a)) (q (w 0x125466e408994e6 0x170a08ec745053a 0x17444fa87d10a9e 0x118a0b5c6790b0e) (w 0x2c04d420f84de 0x256a14ec007001a 0x370c14e43458f16 0x3b920afc15f084a))) (q (q (w 0x15b43a987790672 0xce61348da8853b 0x109631d86730d61 0x3400580070259) (w 0x31e4005c56d000f 0x16a41ca86fb15d6 0x19e47e3400d8e9a 0x2c42178797017a)) (q (w 0x1b9c0258fba8897 0x1df43a68ac708da 0x1dda236c6791a52 0x1c24ac5770e7e) (w 0x3f0c236c46d097a 0x112c559843906e6 0x1d3405885a901a2 0x17a479b442f885e)))) (q (q (q (w 0x15dc5a689ea8873 0x414c21a8eb5000e 0x112e05880d1085e 0x5441a290011d0d) (w 0x112c33c83ab1e92 0x344058842f086a 0xce44f7822507a6 0x10d4213845b08c2)) (q (w 0xd1606880b1085e 0x26c0c284e31f75 0x1cfc3bd8ee5023a 0xcdc3bf878106b2) (w 0x1c2bb86791962 0x112e82984351d6a 0x10bc3cb834513d6 0x27aa1a2c0b101a2))) (q (q (w 0x10bc1a2837306b2 0x3b921a2c0b101a2 0x1d5463c87770e6e 0xfac17c87690abe) (w 0x124426443eb8b4a 0x27aa264c77d0c8e 0x1e5c1f5834502d6 0x10d475a80070aee)) (q (w 0x2c4068842f20a6 0xd141a080bc868b 0x344058842f086a 0xd1678080068683) (w 0x1abc2b6863b000d 0x17a413784391e02 0x27cc6788006885f 0x9762e8825d19de))))))) (q (q (q (q (q (q (w 0x174467888bd0689 0x27cc33f8006868b 0x33cc16680068873 0x2e02166c26f19e2) (w 0x51405545218e72 0x1e143c1809b0776 0x3c5406780cd0efa 0xce43a882c506a2)) (q (w 0x1a055c433116a 0x15f421286b30cfa 0x1a066c5e5049a 0x9ec51786b50a6a) (w 0xb3c17740cf8bb2 0x1a544f6832b037a 0x3a6c73b88b70cf2 0x15f437d87790eaa))) (q (q (w 0x22dc1b341bd835a 0xd0426680b1006a 0x26a01ac78f01a2 0x1b72036c06d00f2) (w 0x116203cc3250656 0x25a204dc54d051e 0x61417e40b1851a 0x101405840d1857a)) (q (w 0x93627b8a748163 0x1dfc78c8de30b8d 0x3f4a13dc7cf0fa2 0x1ea42c684c721da) (w 0x1a192c5070a02 0x3d740ef43399646 0xd0639d800683bf 0x3ad41b3d06f000d)))) (q (q (q (w 0x11663a98776880b 0x72e3d4858d0395 0x26e2a9809b0db9 0x10d41f98427196d) (w 0x13fc10e8006884f 0x1a10ec7a30a86 0x17840f781710ec6 0x1a0c322836283df)) (q (w 0x150c87f818b000e 0x1acc684833486c7 0x3a8c0ef85d90afa 0xa3418a41df8cf2) (w 0x22e0458966862b 0x193c31f8297000d 0xa5e33c8ea30bb2 0xbb61d890bd05d9))) (q (q (w 0x1a19ac683000d 0x1bec74d8bed09b6 0x56c85843b1835a 0x41bc304800689b7) (w 0x13de74d843b0636 0x21409081770135 0x3b40e1877a8137 0x35c13a85810106)) (q (w 0x1bec74d84f70762 0x5dc5be41c3835a 0x145c79044f78bba 0x1b418c856e8a03) (w 0x3f8c1d98169087e 0x1d341ca82bf1582 0x359c2bb800682d3 0x19e4694877d0646))))) (q (q (q (q (w 0x1e141f345078b52 0x1347d343e788a2 0xafc21a83b907ce 0x1a1f3c4510f0a) (w 0xde63a68e4506f2 0x150c2d88e45000d 0xc341c183a28a2f 0x229437e81f70e12)) (q (w 0x114229ac3950d6e 0x31e41bc44518702 0x14ee37d874d072a 0x139a27bc67909ed) (w 0xecc21f8b6f0632 0x139e1ca8381057e 0xc0422290d9201d 0xeec1a482ca8a93))) (q (q (w 0xb2a1a4c4e30fa6 0x1e1c1a4454d868e 0x2bf43c384fa8a9f 0x13ee43a81830f02) (w 0x15be71f82331295 0x1dfc3d48b9b000d 0x2ce20180b28b1b 0xd221c1c38317f9)) (q (w 0x19e46a68d350efe 0x3e7c2a785cc8693 0x11c2a6454f82ee 0x27f40108948808f) (w 0x3dc733896c8a9b 0xcd207bc9fd1316 0xcd643085430b62 0x2bdc5518703042d)))) (q (q (q (w 0x10f210bc57d0e9a 0xce221ed0191b36 0xce633c8f5d0ed6 0x3ad43e787a9000d) (w 0x59c2e5459f8cf2 0x145c3aa89d682cf 0x16a423645a59e7e 0x28da236c3010e9a)) (q (w 0x11b434a45c18e72 0x19e43a687d1086a 0x3f2414e800688db 0xdd414b82671c3e) (w 0x16a424480068b8f 0xdcc22544898e9a 0x1c2bb83eb06b2 0xfae82984351d6a))) (q (q (w 0x10d41858619101d 0x6060c08f0e8897 0x44cc2e5c641000d 0x173a2e6cc7f0a86) (w 0x7622ebc8730096 0x341426382230012 0x5148d241d98aa2 0x83c1e789468447)) (q (w 0xddc4f4832f0d22 0x1eac18c84c30a8e 0x360c10887cb0c96 0x161c2e1816b0ea6) (w 0x17448018e310b9a 0x141a107c34513ea 0x1d407643cf872a 0x9cc4a3809f0987)))))) (q (q (q (q (q (w 0x10d47b283190b76 0x83c21f8b6f088e 0x15440b583452006 0x192c4fa91b11e96) (w 0x161c1e785c31b06 0x7620b5c5d11c62 0x1a541818e191e62 0x2f413d90750f52)) (q (w 0x76621a87d10ea6 0x13c2a484fb0595 0x386443a8afd0f02 0x38a107c4470306) (w 0xe546e444c7a1c6 0x1526125856e89f7 0xf745468f1112f1 0x2145d6456f87be))) (q (q (w 0x8b44c645cd835a 0xbea082c10512de 0x10cc1ce45ef857e 0x142c8d0806c873b) (w 0x3fc22fbc395057e 0xadc6b545f98802 0x24747b589348c1b 0xfd415d88708c4b)) (q (w 0x2864530847716ae 0x87427f8a13152a 0x16d41b18f210a86 0x1d4454e42bb8c3e) (w 0x2d5c37583f5192a 0x2a5450c8a610e76 0x3c842a1821d09fe 0x16d415d861f0dd2)))) (q (q (q (w 0x44cc63f89368577 0x29c431cc61f07eb 0x29c215dc5b50576 0x24f4099463d87ea) (w 0x18f231fc587025e 0xaec30f89810c5a 0x44cc34183408577 0xaea1a0c543159e)) (q (w 0x1ae408142bb8b6a 0xaec8854103800e 0x383c5ce8a188577 0x174c4118deb039a) (w 0x1294455463d8b0e 0x66c26885570c83 0x155e409889d1b9a 0x1ce414884f90da1))) (q (q (w 0x1e4c1af44f986d6 0xaee2da82ba8c87 0x2862107c68d041d 0x2f1211cc9d90472) (w 0x247a1c5c2850716 0x1f3c7a4877f0bae 0x327422381831d9a 0x1f6431c8aa88c8b)) (q (w 0x1be439a81c08c9b 0x204c54a8b010d6e 0x92c53082051ed6 0xaec54e821d0246) (w 0x18b44c087d91552 0x7aa0e0c64d14e2 0x26040e0865186c6 0x2aa43268a710c5a))))) (q (q (q (q (w 0xc1c09641c18fb2 0x3f748d58e89025e 0x187c2db8a710b0e 0x7044b087d91552) (w 0xc48908b56825f 0x87454a804314c2 0x16dc54e8f210e9a 0x1f6455482bb0c3e)) (q (w 0x18b44c081c112c2 0x18b44c08651025e 0x4be3ec8aa9025e 0x2a7a095c5e30255) (w 0x32743ec861f0682 0x5dc09541c1825e 0x36b41a08a728257 0xac36443078c3e))) (q (q (w 0xae706877d1836 0xc1e3ec8307025d 0xae38687350055 0x1912326c61f0681) (w 0x10a476a46458d1a 0x135c252886d1666 0x2284372905d0d36 0x204c40b8b550fc6)) (q (w 0x331437780650336 0x258c386824b0f32 0x293c5528daf152e 0x10a631486210c9a) (w 0x2245318cc5163d 0x165421486bb0c9a 0x190232ccf710853 0xcc34d84d1177e)))) (q (q (q (w 0x181447988ed1146 0x11946bd8a63178a 0x1bb41428aa5031a 0x3a743108629152e) (w 0xc1c214864d0cb2 0xaec3ec812f0382 0xd140f48e4e825f 0x79454241c19376)) (q (w 0x74657481d083cb 0x744003857716f1 0x7a62ed81d18902 0x187c6d682bb94ce) (w 0x3dac5414307825e 0x2427544298056 0x3dac8624481993a 0x255c3ce85df14ae))) (q (q (w 0x6945d2864489a3 0x3d40a88c1489d7 0xa240288075032e 0x2a1452b89a10722) (w 0x217c40c8957193a 0x366207acd31181e 0x1a416780f50106 0x69464e824f0146)) (q (w 0x182406d406986d6 0x3a1c52b81510bbe 0x1a449980490202 0x13ac607885f1032) (w 0x1a3418d90af06d6 0x6944ab8d3107be 0x162415486d48093 0x14fc02881510a82))))))))) (q (q (q (q (q (q (q (q (w 0x66c0ca8ffb0572 0x11dc40988f90aae 0x177c52b82e70dd6 0x282464487a11506) (w 0x1244cc80c50f26 0x18d431384d1034a 0x2a1451d8a87158a 0x19344ab8d31193a)) (q (w 0x435a024c12f060e 0xa143768729184a 0x3dc42778a8314ae 0x2a14095825f1266) (w 0x32745428295193a 0x1a42f1818680d3 0x126183812f0092 0x1242ed861f03a1))) (q (q (w 0x253424281028093 0x36040a582791dba 0x175447b8e8908fa 0xaec64e858717ee) (w 0x1c343be8c3080d3 0x3dac39e8a830f7a 0x16d45a88a570852 0x25e44ab8637158a)) (q (w 0x1a430f81e90c3e 0x1a6024812f0c3e 0x2a141c591791505 0x14cc239856f193a) (w 0x299c5fb88f7021e 0x2d7c541408383d2 0x2d443cc8a570e1a 0x25e40c381270bc6)))) (q (q (q (w 0x20c30f81e90bc6 0x4bc30f804900d2 0x15dc2c68d288093 0x1a66c18b790b86) (w 0x38c42c3861f0cf2 0x1245458a710ba2 0x19e40b54083825e 0x3d0c0658c1881b7)) (q (w 0x99c1bd867b07b6 0x48c080893b1fee 0x38e400340f592c2 0x2a52081c253100e) (w 0xf7c393412b9ed6 0x2a54790814b9552 0x24ec08088131ed6 0xa5c53086791d56))) (q (q (w 0x284c1b1814a830f 0x61c1e78a9d0f26 0x298449d81011026 0x19e44b082971d56) (w 0x4bc545861f0106 0x17744a140838092 0x4bc54580830297 0x812041c0490c3e)) (q (w 0x17442ec8a712226 0x46c074812f1516 0x124041898112c2 0x297c2b88006830f) (w 0x38c403441d19646 0x2aa431b8a710b0e 0x19e44c0818703a2 0x1240978a8b0106))))) (q (q (q (q (w 0x5ac53840698c3e 0x26040e88aa90c6e 0x4bc54580830cf2 0x1a6034861f0092) (w 0x268c0a9891b0fb9 0x66c49d805d211a 0x1c9c409870b0202 0x17645388a610c6e)) (q (w 0xf7452580690ba2 0x26044b0811b01d2 0x4bc54580830cf2 0x16ba034c61f0092) (w 0xd4c3ab408386d2 0x1c2d483c8830f 0x2de46c1857d0aee 0x2a2c03485dd049f))) (q (q (w 0x12630f812f0092 0x2874510862b1459 0x66c173881280d3 0x2a7c3158a6a825f) (w 0x9e65b9895284bf 0x2c92140c3e30501 0x286c2da8bc500ca 0x438c0038a23090a)) (q (w 0x1a0c3448473021e 0x469c5fb88f70a92 0x327430f8a2500d2 0x1e742df8acc80d3) (w 0xff46bb8f390f02 0x32741f98435196e 0x327412f86430b16 0x1294255863084bf)))) (q (q (q (w 0x1a46d6825e8513 0x1a46d6827880d3 0x13d2034c0490c9a 0x4bc541425f8baa) (w 0x2ed4644822514ae 0x2a1417b8bd91616 0xa544ab8123193a 0xfca097cc9d150a)) (q (w 0x32740d286fb1b96 0x25e4097829506de 0x2b1412f8a670c6e 0x1a45108a850682) (w 0x1a6024861f193a 0x18e2097cc4914c1 0x24dc34a41a580d2 0x18b44c083ff15f2))) (q (q (w 0x187c0d28a7104f3 0x1a40248a2b1516 0xfb477c81f0834b 0x14132908b013a) (w 0x1ed43e0409d828a 0xfcc192820683e3 0x1a5418183fd0152 0xc002853b1e62)) (q (w 0x142038936800b 0x18cc4c0863d028a 0x694554862b14e2 0x124515861f1516) (w 0xfcc0f5400580d2 0x2a629d8a9d07fa 0x284c0a2ccab0aa5 0x260400280a90f26)))))) (q (q (q (q (q (w 0x2a2c0d28aa90c66 0x124515853b153a 0x10f454e400580d2 0x2a6509879308b6) (w 0x20cc3c084e31e91 0x10d465590750832 0xff431e82230152 0xcca054c69506e6)) (q (w 0x2b439f8407054a 0x1f443d487531432 0x304c509843520ea 0x1a541fe80a9152a) (w 0x18f453089611542 0x2d62054cf311346 0x131c087819b0f6a 0x29c431e8a6100ca))) (q (q (w 0x268c119861f0c56 0x26040248a2b1e62 0x1f8c41a40ad8c66 0x315c40b80390512) (w 0xa140328c4d0222 0x20d2088c113023e 0x81e1428a4b1186 0xa243608c1f037d)) (q (w 0x1ed40888159040e 0x7c408f81130f62 0x2b454a82851826 0x188c3178a4b1542) (w 0x29c431e8a6100ca 0x268c119861f0c56 0x26040248a2b1e62 0xf404640ad8c66)))) (q (q (q (w 0x27415780a501de 0x158c49d826506fa 0x1a0c34480ad0ab6 0x28ac79880a9126e) (w 0x1431e8a610092 0x29c4319898112c2 0x2a2c0d28aa90c56 0x31e201ec0690c3e)) (q (w 0x2363a683791c2a 0xf437486ef153a 0x2604002863d14c2 0x2aa4315863314e2) (w 0x1a45458a2b034a 0xcfa002c0490c3e 0x1b1a01ec6710cee 0x339c49d406988f2))) (q (q (w 0x20c23e9008813b 0x15c42c38e890b5e 0x260431b8a710ba2 0x147108aa90c3e) (w 0x7aa041c0491456 0x340418a9d21ee 0x28ac00284cd0cf2 0x18dc6fa40838092)) (q (w 0x17642be8a710d6a 0x3884554861f1c62 0x29c42e8824e8153 0x2aa430f89810c6e) (w 0x140248a2b1c42 0xd5c0a98154815b 0x12948348b33055a 0xa041ec806909ae))))) (q (q (q (q (w 0x204c40b8b551142 0x25ac4d1822f040a 0x3bb4755855b1276 0x1945258aa10c3e) (w 0x18d431389610246 0x2b4134834514e2 0x20c3778e211552 0x12451580a914c2)) (q (w 0x1454e8679000a 0x2a544ec848880d3 0x9a41a28a711ed6 0x2b40348a6112c2) (w 0x28ac0548a610106 0x140f480050092 0x135426e40058c3e 0x161c7ee91ab1d12))) (q (q (w 0x1c4c0c685b714e2 0x3b72034c61f0b36 0x3a242d690e31002 0x26043168a711fba) (w 0x3834200877f0f4a 0x63430f85b7165e 0x181454e40839456 0x16b4087863f08e6)) (q (w 0x161c7ee91ab1d12 0x63430f85b714e2 0x20c54a8279000a 0x1430f8aa900d2) (w 0x1a654580491456 0x26042c3813b2355 0x1a4315863314e2 0x63430f85b71516)))) (q (q (q (w 0xd145384069800a 0x1a64554826f0c6e 0x1a40248a2b000a 0x26042ee82cc8107) (w 0x12451580690106 0x160028df7000a 0x116a024c07d0db9 0x762034c3b90c1a)) (q (w 0x6b402440838d1a 0x4cc186828f0106 0x1e1c1c48387056e 0xe742198dc10772) (w 0x130a024c6fb0306 0x1a24099857b01ae 0x3d241c4832d126e 0x3b2041c3b50aa6))) (q (q (w 0x24dc022857b0142 0xd3c2828a18808b 0x1f443d4832d0ea6 0x1d402290750d2a) (w 0x70c13a80831956 0xfcc1d584350586 0xfec37d804914ba 0x14ec54e87931426)) (q (w 0x1e4c29d8a9c808b 0x73432a800680eb 0x20e2e9863d1c4e 0x1d4509853b084d) (w 0x42ec1fa4045808a 0x1f6455480a18a86 0x352056ca2b0153 0x1f642348aa902b6))))))) (q (q (q (q (q (q (w 0x28ac00280ad14e2 0x15445f8411192c2 0x11ac27d80f10a6e 0x9dc50c873b0af6) (w 0xdec05d85430ec6 0x66c49d815100a2 0x2aa44098061144e 0x29c430187d91baa)) (q (w 0x46c0888a13015a 0x28ac12580051302 0x29845458961008a 0x3c632b83f4815b) (w 0x2a5400088c91cfd 0x29c47908b570246 0x3c427f88551432 0x143ec8aa90a86))) (q (q (w 0x2a2c515824b1496 0x1144b080ad14c2 0x2b626d80d48003 0x784410885b0725) (w 0x35608d83dd0402 0x37c2ce8b0d03c5 0x373403380d50d3e 0x2b450980bb1346)) (q (w 0x289c0cd802f002a 0x29c48d48dd51026 0x46c3ec8aa90142 0x92c525800507ba) (w 0x2aa200ac4cd1456 0x2604017c7d9043a 0x2a2c4b08001002a 0x126a000c0451456)))) (q (q (q (w 0x3aec0718d91004a 0x2be432b8401165e 0x284c0ea893a802b 0x9609184db1fde) (w 0x140508dd514e1 0x8fc032819b1026 0x2b6455440458236 0x66c4098b55008a)) (q (w 0x46c11f8a6100ca 0x37542c0853c808b 0x1c3c39a888b0ef6 0x26cc12c8b2680cf) (w 0x339448d87de81ab 0x1442c080d51346 0x204c7f7819b1276 0x29c40338a951b16))) (q (q (w 0x292c00287af0142 0x28ac022811b047e 0x258454580011302 0x2f14288801681ab) (w 0x1fbc54e89371122 0x54407c87eb1c5e 0x24ec0ca81e10b02 0x15467e88190fea)) (q (w 0x217442f805100be 0xa141cb87c100b6 0x165401385d3152a 0x133408d8a4b000a) (w 0x24dc272401787ca 0x37e3878bed0ef6 0x2a541428fc1072d 0x24ec2c0837d01be))))) (q (q (q (q (w 0x29c46ea88131fde 0x11406a8aa9002e 0x8fc00080051456 0x25844c0811b1516) (w 0x102c1c38acc802f 0x16043878f3f1d82 0x6e40ff9040808b 0x409442f87f503c2)) (q (w 0x37343f68045152a 0x15450980bb1346 0x66c05681511276 0x8147248a271fde) (w 0x29c46ea887f1026 0xf743ec8aa90142 0x2a840028017089a 0x2a2c11f80011496))) (q (q (w 0x5e4b089810236 0x54c0fe905b01c9 0x6e402f80910322 0x2a54119812e808b) (w 0x195c59789a3021e 0x25842008483002a 0x28ac00b80011516 0x105c21e8dd8802b)) (q (w 0x2b64b08a1308b6 0x1c3b286550651 0x1ea43a990e31752 0x10d483a87d10efa) (w 0xff41b98739015a 0x3cc44d180010d2a 0x158c04e40ad802e 0x195439b84910ab6)))) (q (q (q (w 0x2b433389370d3e 0x268c1198a61000a 0x2a2c4b080171e62 0x206c475881110c6) (w 0x2744898a94813b 0x1940cd881316aa 0x268c119800114c2 0x2a2c4b080171e62)) (q (w 0x3563448ee8815b 0x20cc83a8873123d 0x1a0c27040e3886a 0x106406a80e3126e) (w 0x5440ad8a13086a 0x2984000809d189a 0x5c79889a30466 0x135a04eca8b12c2))) (q (q (w 0x21242b187e70072 0x310463083111c4a 0x1f8c450907105ca 0x194409881716aa) (w 0x1a7a01cc6f5050a 0x203447380e50406 0x3562b18c411082 0x1a7c23a86690511)) (q (w 0x239c41a82d509ae 0x217442f87e31142 0x158c06a905b20e2 0xa14089823300ca) (w 0x54c0ac8c130dea 0x42e477240d5823e 0x3fc465b8dcb1e72 0x54406a893b06fa)))))) (q (q (q (q (q (w 0x284c21a8039189a 0x44c04e8a951826 0x8cc056810f023e 0x545548f311346) (w 0x45258aa1000a 0x25845458a61002e 0x30ec10240159456 0x3cc44d18233013b)) (q (w 0x28ac00a8a710246 0x45458017000a 0x3c84095401592c2 0x150c050885514e2) (w 0x298400a87d91552 0x5c0008a8b12c2 0x99464585f8802b 0x144509858106fa))) (q (q (w 0x3fbc0cd84db1276 0x2a541198d8b1026 0x1424180671346 0x20c53881231456) (w 0x2a2c0008017002a 0x146ea406792c2 0xdf406f40ad8246 0x204c7f7893b0b02)) (q (w 0x3a82056c123015a 0x32dc21a82af126e 0x94509893b00a2 0x204c0ad8fef0336) (w 0x2b454a8d8b08ba 0x2aa479889a30466 0x20c538812300ce 0x454589611456)))) (q (q (q (w 0x540178015002e 0x1ad2000ca8b002e 0x1a8445e8eff221e 0x3a7a00ac2710ba2) (w 0x40aa00bc3e50236 0x30ea012c93b22aa 0x1b6c303402f8246 0x11c1dd40679c32)) (q (w 0x11e2a88e190f0e 0x284c0ad8c3b2069 0xb62041c9610246 0x56c00b40ad80be) (w 0x65c028825481c7 0x268c012815b0146 0x5ac7e08a70804b 0x1408d8ad90cf2))) (q (q (w 0x45158e211552 0x9434a40e592c2 0x48c33c8f31005e 0x2604134834514e2) (w 0x28ac4b0800501ca 0xd3c53e40258002 0xcb419780f301de 0xdc4230843321de)) (q (w 0x368a017c58304e2 0x54454a8193186a 0x167c7a48a71096a 0xf3c1d5843502d6) (w 0x24ec8aa823b0cf2 0x43dc4c0811b005e 0x1453080251426 0x28ac37d800112c2))))) (q (q (q (q (w 0x9471881bc804b 0x3332017c0011456 0x4b403e86dd038a 0x27b42b340e5835a) (w 0x11240728ac902fa 0x39dc0678269005e 0x942ec857d035a 0x45158e210df6)) (q (w 0x9a40718980804b 0x9741a289a3044a 0x28ac7108aa912c2 0x35a44d1402f8002) (w 0x284c0178a710106 0x1940008a2b000a 0x112017c961004a 0x1fd40f081e301c2))) (q (q (w 0x217442f880b1032 0x19414282db072e 0xfaa022c3e50236 0x26040228a950832) (w 0x268c11282691276 0x1412e8345002a 0x2aa44b08a4b1542 0x940008a2b1c42)) (q (w 0x149a00aca61005e 0xc340038067064e 0x184c56d810b008e 0x87c1108413078a) (w 0x10cc4d986b11f46 0x268c2c1837d0cf6 0x54411282271276 0x204c81a820500c2)))) (q (q (q (w 0x388400281dd1baa 0x48c01780011456 0x545388f6b152a 0x56012896114c2) (w 0xba022c96b1301 0x544c08a6121ee 0x37a00ac0011456 0x1e4c509835906e6)) (q (w 0x542be8565153a 0x2a72017ca2b0002 0x38c3c980510fd6 0x5440564047844e) (w 0x9c43bf893b0b92 0x284c33c8f1d1962 0xe5c42f8819008e 0x26040178a95050a))) (q (q (w 0x17640128e211552 0x28ac5a789a30afa 0x547188a710246 0x3812012c9610002) (w 0x28ac00a802504d2 0xf40e840158002 0x12c2012c5d10c92 0x427c409856d0202)) (q (w 0x9453883c70e4e 0x258400a80010e6a 0x2012c37714c2 0xd6404c402f81b6) (w 0x103c01784f9079e 0x11340008377004a 0x9600a898107ba 0x25845308b5b1b45)))))))) (q (q (q (q (q (q (w 0x11c0178a70808f 0x144c08025152a 0x192c1274025802a 0x11e000802f8ba2) (w 0xdec3bc87531461 0x19e449d85831d56 0x48c6ea88130202 0x141bb804714e2)) (q (w 0x29844b080150002 0x369407a4067804a 0x704538812308ee 0x540008961000a) (w 0x28c439684588107 0x3aac1bd86eb11de 0xf3c49d8a9d0b06 0x1c9c40981010cf2))) (q (q (w 0xf7c0238a7108ee 0x19c54a80831552 0x540008005004a 0x29c2012ca6112c2) (w 0x152c0004067813a 0x400c0a880168107 0x46c03380831552 0x4002898101d2)) (q (w 0x29840128065002a 0x27642e3401792c2 0x42bc69d893b000e 0x91c33c8fc90396) (w 0x19c54a82250196 0x11c53881231ed6 0x145308025002e 0x5e4b080150002)))) (q (q (q (w 0x7aa012c001073e 0x159454e85bb06b2 0x11e00b80010afa 0x262033c36b01c9) (w 0x19a041c001079e 0x12e404183591fea 0x11c33c824f12fe 0x38c42ec857d035a)) (q (w 0x21c2023c001002e 0x19e00b80010aca 0x1704096848f1a55 0x284c1ac8bb71fea) (w 0x5c2ec870f00ce 0x3b2033c0010cf2 0x35c028808386ea 0x5440c1819104e6))) (q (q (w 0xc04165808f16fa 0x1fd41ac8bb703c6 0x1e4c42f8a131032 0xe6c54a8a9d204a) (w 0x19e478e856900ce 0x3a41ee857d004a 0x48c2ec80051302 0x400b8e3114e2)) (q (w 0x54226804712c2 0x60008017052e 0x125a00ac1070265 0x1a2402c4017827e) (w 0x2b443bf854e804b 0x11e2f0868d088e 0x29c202cc53b1455 0x2d7c54a40678142))))) (q (q (q (q (w 0x165409382e9011f 0x28ac530898100ce 0x8e400b801480cf 0x16dc0c68fdd127a) (w 0x24415540158b0e 0x5e0318c4f0126 0x118c3bb832f1565 0x24ec135857b08c2)) (q (w 0x7840db81b9002e 0x1f8c5258aa11722 0x25c442f87f510ba 0x144a00bc22d07ca) (w 0x268c0038017021e 0x38547578ee31c8a 0x3f7400a8a950e9a 0x63400285b70b0e))) (q (q (w 0x2aa454589810002 0x2a5437c808c802b 0x2aa400a8a7118d2 0x284c04c805900ce) (w 0x565158a611302 0x16dc7ee81751c69 0x1244d14017831a 0x83c00083a90036)) (q (w 0x6c4d184330c32 0xea4530801714e2 0x5d418540178002 0x17dc0c685b71fba) (w 0x268a024c001002e 0x124538801b1452 0x5dc00b850f06e6 0x298400080150752)))) (q (q (q (w 0x40af80159456 0x6c4d140179456 0x31a42448a948093 0xd1453880170a76) (w 0x1a641378aa919e2 0x451580150bba 0xce200aca611302 0x29c2a940178bba)) (q (w 0x5202cc1772096 0x1612033ca8b0152 0xa4436e852900fe 0xdac1bb8f210b76) (w 0x386c2ae8f2a80ff 0x78c35f81bb0a46 0x20944508cfd03c2 0x11dc37588c9118a))) (q (q (w 0x268c03f8a951cfe 0x292c3d785430176 0x154c1878a8b14c2 0x2a741ee910b02ee) (w 0x19c5388127048a 0x544388a131516 0x1fe00280011302 0xa8407687670da1)) (q (w 0xb2c49d80030082 0x1a7c6b8856318f6 0x7d41c3852f0a6e 0xb8c1868dd30cce) (w 0x40028b6f1eae 0x1cd405d85430f46 0x1264648408d9e42 0xe147ac80031992)))))) (q (q (w 0xb2a048c1771432 0x22541db87c90bae 0x1b3c1c687850f06 0xc9c048852f0a52) (w 0x3c8479f8d23011a 0x91422685430e6a 0x44388a1302ee 0x1fc2958a952352)) (w 0x541ee8a8b14c2 0x26040338a71024e 0x19e00a8a8b2216 0xbc001002e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117010915289399349),(2,118205553811509),(3,14631420108),(5,123709689569484),(6,127008694083624),(7,100609676443681),(10,74961333816864399373631541),(11,626472621765689183895699783733),(12,8412152194057900466201),(13,5030515472806618623608389731000351),(14,7379382258550462029958),(15,9150548910049394434077),(16,12953264180),(18,74961333848387949511508040),(19,15369674953),(21,76473745600619275146928169),(22,66800826248541567678816308),(23,123709488275613),(24,4638892586826274743027346898052912275341615145),(25,125732122491488924701327367),(26,121),(27,64684910501922991736430617),(28,25669016446495397710397744677923147409663969083396),(29,124824173590529663033212935),(30,8449622218285445210325),(33,9335169524860934783096),(34,1116998821131255836),(35,69521167633117013739773993),(36,5030515474318993540868126332600373),(44,2497977501927610238797084750631329270217113640),(45,18135842833758628912242693),(48,10330505473189151449105),(51,614087780985286186430907744309),(52,76471679389622293513814056),(54,689131016530862120),(56,110510113611816),(57,9187478466036428816584),(58,9150553440590747852840),(60,1067480666646577192),(61,138000387440692),(62,110510113595432),(65,7674624737122832187528),(66,110511187370024),(67,1130498624762978356),(68,623990696393653794982947364905),(69,1013428125940523060),(71,614087172684868074007274266644),(74,76170628643448888942133404),(75,9298203975272059240620),(76,136354878374008),(77,574469165407681146847782707240),(80,1139547059596730488),(84,9150553451585864474689),(85,314458295913291669090688847761753140076597),(87,567044548187606783057660059801),(88,1139511322648936488),(89,8449410521610939695156),(90,16711688264),(91,6752310019544418820119),(92,4706088548475564387357162179453088),(94,15503966398),(96,9187505492032373579828),(97,126458870366263),(98,1008893188150665249),(100,7637807818416556523665),(101,9150296712871999447073),(102,123709353959584),(104,968374534258720808),(105,136896043286552),(106,93545788363844781368633452328940496636869529309454353),(110,8053940326),(111,614087478421758364801689845880),(115,9150616450848994435111),(116,9150287705672744706081),(121,7674638256168252833927),(123,7932919642015284838428),(125,229253879308365),(126,55314185976978668372869145),(127,837758051981418645),(129,8302034753247484567709),(130,864778000343506977),(132,127008962437172),(140,8052809885368284702762095335383058),(142,1130529414310109317),(144,106115154256019),(146,250091696365714678103039680517),(150,9798992004),(152,86321663205428),(154,117107988783156),(155,8301958157964865118341),(156,86321931657268),(158,84122639835188),(160,117108257234996),(161,86321663090740),(162,74961333740312002607120424),(163,117108525670452),(164,117107988668468),(165,1013430876867109017),(166,1139547057448484916),(167,7822122130718134927413),(170,257506036793998641153001570312),(179,1031448024156020889),(180,1040432129504616488),(182,139104865665144),(183,123707340349593),(185,65289004846184688071622788),(189,999917878961758355),(191,7969898772232433508497),(192,8191322758109539328135),(195,53498103757207935801098269),(196,67405510375142237202956422),(197,139100905988253),(199,136904567431381),(208,41875773306696886586758644368300802201),(212,1031430429822074932),(213,68009493665100585403318407),(214,15638011944),(216,7379409281793667956759),(229,1013430327111311517),(231,1753143),(235,126458871070816),(237,119860929085644),(239,69521536631064828451168296),(242,1139537160098857056),(243,1031430429486719028),(245,136351656640615),(246,16980582614),(247,968386083560874137),(249,8117436684477735870612),(251,127008761045032),(258,693321382779867144933582512148),(260,99135754586070623149301765),(261,12544222867120810532889),(262,123159664394295),(266,67405473472649639308132485),(267,127008694149310),(268,125359158239381),(283,117112150016204),(284,74961924243313238510051448),(289,136904567357480),(294,15034138720),(295,123709823844567),(303,9187487473235682852960),(317,8486502191785355837630),(318,30528513220547232219209748),(321,7084346956006177234985),(323,32644834507252272698957829),(325,881501563393400291938766487556),(326,95118829191208),(329,90718635196456),(331,123709488177309),(332,139102650622109),(333,125905692565556),(334,614087781022143645782650495017),(335,125905155432500),(337,1026915284114505769),(339,1026915284114505781),(345,2150190453584585897409895756611588),(346,6004321182859828938078344638955526),(347,100617059360808),(350,100616522227752),(351,127005875298344),(352,37782510923150869070585881),(353,1135013220714774581),(355,14361821239),(356,819750800901324841),(357,1035923583015108649),(360,1040435979809374248),(361,117658012811350),(363,10921215611965601529864),(366,574473699359210129510244614277),(370,89464237222577361268318233),(372,1139537714687410369),(373,1139534965237276850),(374,57733181580107307199561768),(375,1044931881714614312),(376,7084346957107567919145),(377,1044926384022028328),(378,1044931881714384936),(379,106115154288785),(380,869298644212678696),(381,127558852591782),(382,100616455241780),(383,16979959860),(386,972894623742074901),(388,137454054465695),(390,12483674284),(393,99139185689483229163495449),(394,1044930230432989224),(395,12483698833),(396,12483698728),(397,14429814943),(401,138004280434896),(408,1783485376896278532),(410,139102650875956),(411,69521425950597087592112275),(412,139103322177751),(413,2072663),(414,3210116292387920879638),(417,106115624075304),(418,123709488275616),(420,4665511347147489833557789403955241),(421,1878058225996693540),(422,1044941227563221032),(428,123709488029868),(429,1040457422366900417),(431,9298113876332685008950),(432,510087820219872651512143593616),(433,139102650818717),(434,1013428127752855702),(435,113263389425823),(437,11879686184),(438,869295343933726760),(439,16711983144),(443,15638241320),(445,11879456808),(447,1031448572635545640),(448,12282388532),(449,1017933926738911284),(453,31133566403657354145243156),(455,309517654655852341340592898077),(458,15638257704),(459,11363757328497979400217),(461,1040453574210543817),(464,68009936571630681253355656),(465,97867541938228),(466,846774597487591476),(467,103365100077108),(470,1044961021591396497),(471,1049465719052722343),(472,1031442525658292264),(478,10330361345906179227665),(479,8302025742198798557343),(480,136903559790678),(481,1035932929870848134),(485,8523409190181364228249),(486,1031430430359216180),(487,127008694263848),(488,1040455223410860239),(490,6937198167393267421107041014636569),(493,9150598493086072537208),(499,70126220897290830319378472),(500,7859218307790176198696),(503,14362550358),(504,103915527053364),(505,126456790745271),(507,106115557072948),(508,14698340511),(513,103915459944500),(514,123708749889695),(518,1135012671898640437),(521,1135011021691519029),(522,130854837215398),(525,14610298723676822274079),(526,1126036261183619159),(528,14942295089804420415504),(529,959372835784204340),(530,1013430326977495200),(533,106113409425448),(534,123708011438132),(535,1013431976244813977),(536,1040437629077045423),(539,846825948168123464490605592598),(540,68010305574074396729147551),(542,1040457420823248937),(544,13134568225872584286281),(545,8523220018653901873302),(548,905329640255578152),(549,65289927264471310797053993),(551,1017928976788996268),(552,1040437629076013096),(554,125909249663177),(555,5111736737828145618171040608190505),(562,548888),(566,1040455223410696368),(567,41210855092472251018873273622220497016),(568,386601978054487695099226113023435073650719),(576,1121514516997365801),(580,127008962781390),(581,981897982155620454),(582,1044961021927202980),(585,8449622214986440482936),(586,1071980420131061933),(587,8449581681490282053765),(588,954875284611965060),(590,1026937276696404100),(591,18135842811234582790307848),(598,16980435134),(599,614082641537667584993763958904),(601,76473708689113429878972536),(605,954848893110493205),(607,136354878636152),(608,1040455772629557383),(610,1008923972664475713),(612,75868544803030767591923753),(613,1035945575865442438),(615,136899398918168),(627,127005874356264),(630,1121522215726293032),(633,8117540287061985271860),(635,1013428125940629657),(640,1139537714687410376),(641,5111721884663368300047313549844628),(643,127558852813015),(644,16644751446),(645,70125630461850188782829608),(646,1031443075682607240),(650,31133566511757490439618580),(651,139104194584628),(653,69521204589664903401627795),(654,14362001472),(655,16980386007),(656,127008962355364),(658,127007083511974),(659,1044961021390094500),(662,534855084593225797072973758584),(664,9187446939737511731252),(666,8523427202930135433256),(673,16980304079),(674,127558852550839),(675,129756265242800),(678,819690320177823768),(681,100616857894952),(682,7637807818416556556438),(687,12953534641),(688,1031424929914322984),(690,1040457423105220809),(692,9298172441277165543580),(693,1031427681042202664),(698,7969916788280344584325),(700,106113543643176),(703,12581062297227146592285),(712,8560329705974398378119),(713,70124671231164953828556840),(715,255037713018322819097787834388),(719,123709488201918),(722,139103590604852),(723,139104932773974),(724,15503991003),(728,16980222004),(729,413502501191725629286950051862),(730,2039848),(733,125908041441320),(734,76170628670472686065541273),(739,5030607102133954216126028211953705),(741,1139532216055480524),(742,7969952819276588195880),(757,3136216737647471829014),(759,1044962120432017448),(773,5030552625516973389041000359534712),(775,9335169511115428651128),(778,1013430875927552145),(779,1035927981531652233),(781,138546787024920),(786,564546602408323900595048357904),(802,1121514518138511519),(808,9335169512212658061415),(840,864796144030818462),(842,14899749036),(853,71939609662750368669941926),(860,15436906723),(864,13134568225872583925796),(869,100615381483572),(875,95118292983860),(876,127006546518176),(878,1044931881580167208),(893,12953460776),(894,125905154768936),(895,1121520016635379784),(896,38552277399015948238422725936553730244),(900,70126147164364328548991125),(911,4611924725152235003912),(914,250091696365773224897927086088),(916,13134536690777708732457),(920,90170222338100),(921,1639378441399271468),(931,136903425990740),(932,1135037413527748780),(933,19647073881740212246355976),(945,120411020517526),(948,106115557081140),(950,84628386289094863456772113),(989,76473708396327772757753880),(991,1139538813930610871),(992,18135842811238431282331656),(1008,1751936540138848260),(1009,3481897),(1010,1751958533056086060),(1011,1787965337157812228),(1016,123709555335328),(1017,229254349103172),(1018,3514653),(1019,3547445),(1021,28412966809682178847457288),(1024,9150553418602596302968),(1027,123709823770784),(1034,18740379517029239962648584),(1036,3514649),(1037,3547417),(1039,3416349),(1041,9150553451591300604024),(1042,3547421),(1043,869299194304913553),(1045,1013427027905683604),(1048,3252517),(1050,402911604467305548626650698080924291088388),(1051,262474118076966323544475885574),(1054,3449129),(1055,2433305),(1058,14352044320389790793794),(1059,12953321524),(1060,1783483730447679532),(1061,257515709381282286892631638024),(1063,1117012568382709880),(1064,57728237199601030846922760),(1065,37056632180424777868648959363538632844),(1067,137454792868015),(1068,2531609),(1073,3383607),(1075,8301994212603360124980),(1080,136354877866039),(1081,1035941177416278183),(1083,106115489857681),(1084,68916667879307815548166169),(1090,3547457),(1091,8412688192242478899252),(1092,30528956027997586175893521),(1097,968391031362986036),(1101,2109551357672841624852033526038545),(1104,3481929),(1106,127008962355252),(1108,7181353014),(1114,959367336615452819),(1115,127008694149313),(1116,70125667467949770584162437),(1120,180875837481028),(1121,1337624618693206057),(1123,267426484283608800525944266793),(1125,3383639),(1131,1135017063770292289),(1132,139102650622004),(1138,4706083593995028985776417889378436),(1142,3416421),(1152,136354877866071),(1153,16644882519),(1159,8523368657784785150085),(1162,1873515038850056200),(1164,1139534415280119956),(1169,106115556941876),(1170,103366039478324),(1173,1040455222470844551),(1179,1117015317564457080),(1186,1130522268021588116),(1203,1013428126947401881),(1204,103366375276596),(1205,12953313437),(1213,564561109960881122918252380185),(1218,106115489833105),(1220,1130509070056456244),(1223,1491011),(1235,1040449724912705683),(1241,106115489849489),(1244,1013431976445812881),(1246,127005875388591),(1251,106115154231348),(1252,103363288014900),(1255,7969952822025031721012),(1257,97868145918004),(1258,76169411045731338307141684),(1259,139100905914420),(1260,127008962699471),(1263,116560447340628),(1266,127557309030589),(1267,118209782210612),(1270,1044947826982265005),(1272,1013428127954034847),(1273,8302021240249243664543),(1274,1013431976379195590),(1275,12544348975607361216585),(1277,8301998716202987495557),(1279,16980238526),(1280,1878056573977665577),(1287,574474001627545014367587459225),(1288,2150098845719447346883892655210500),(1292,1117012568181407864),(1304,9150598491985956544632),(1306,136353804419100),(1310,9150409303414520447096),(1312,126456051720246),(1318,1116972980930379896),(1320,16980345005),(1334,139104932519988),(1341,106115154313268),(1348,9150490368207477612664),(1357,104465886683271),(1366,74960337616120477553459252),(1367,100616857894964),(1369,12953575596),(1370,3579060201952221798408),(1371,12618009843414641926169),(1373,4706091021635264689054720682549380),(1374,12654934852911363571720),(1375,2398315440155648008200),(1378,138555176222816),(1379,15973728467),(1381,12654610563498200170504),(1382,100617260728470),(1391,977347095474798616),(1393,16980345020),(1394,1013430326977044532),(1395,9150310206077084893214),(1400,126456722808896),(1401,977365238222061640),(1402,1135023660840157249),(1403,16779108542),(1407,100617260621974),(1408,3416405),(1409,215427258907669953401432776724),(1413,16711753921),(1415,106114684543129),(1417,1013428127752511641),(1418,1013427028241260745),(1421,972895730502197383),(1422,160950945671151468505186172948),(1423,16711876809),(1424,122058744193076),(1428,126458870366295),(1429,1013430875927609497),(1431,139103590645948),(1437,125907840344228),(1438,103364630306868),(1439,117110606028852),(1443,869299194304979078),(1444,15975740591099454292000),(1445,1117016417612955768),(1446,1013428127618572441),(1448,16711868617),(1449,105015844151461),(1450,3416373),(1451,139101979771037),(1454,3726656680787848798228),(1455,3726625148993387438100),(1457,1607840598483181641),(1460,139102516387892),(1461,1031422181135917108),(1463,12819292332),(1464,3514709),(1472,129757876101284),(1473,1013428677374107801),(1475,564564738362135384879714967593),(1476,37782068115730203068801032),(1478,245448422574926069058695310666755232196014489836134421),(1480,703187724824897537175839735820),(1481,9298230997419579277477),(1495,16711852233),(1499,8191327264457543311495),(1500,1121521665835827272),(1501,124807187562548),(1502,74961333785319406343454750),(1504,12581147876616525348872),(1507,1013431976714739913),(1508,1126024165750956215),(1510,89464348029142593159110694),(1512,107606942294677603507314729),(1513,1139547059529613432),(1514,1531277205324603421),(1515,968361341596360756),(1516,106115154313373),(1517,8523395679932774531204),(1519,8781695134059420057773),(1520,130857454665901),(1522,1135034664748851407),(1526,125907840344240),(1527,1531279404817883209),(1529,959370085729984564),(1532,99135643779503741924089881),(1536,8412616117598292582454),(1540,968380035038961716),(1541,9187487471585543258199),(1544,99135717629532080812924953),(1547,120410818732189),(1553,999903031796670516),(1556,959364588843016244),(1557,549710667370013839713662861458),(1558,71334187369106840803901585),(1561,123709487784081),(1563,56829324605287432133439569433671221335),(1567,229261395591253),(1568,89464237222577361335427080),(1569,564566552341255224669725327508),(1570,104465886666804),(1571,16980492478),(1572,30528070408617470642561044),(1574,10330505466592283009046),(1575,89464237222577360865640456),(1576,62870636653085369849487502),(1578,84930433299070833855250452),(1585,1126024165952250003),(1588,37782658488106155097006109),(1593,5111711971772292256281481385705525),(1596,130857454641328),(1597,113260906135695),(1599,16980287693),(1600,89464347903039054343880729),(1601,6715317487940734992405),(1602,1265580220472336404),(1603,16711950549),(1604,2040037),(1607,16711950551),(1613,227806659411078104409348145160),(1614,2040039),(1615,963857191877664901),(1619,972895730301067411),(1620,1531279404348022804),(1621,9150553435095270719608),(1622,137454927077535),(1625,900799093062967305),(1626,10330469445491778330632),(1627,106115557081245),(1628,123709823377553),(1630,68725181423645),(1631,26296350424615404213313556),(1632,954848892909838389),(1635,30528070408617470172774420),(1636,109413689344135),(1638,8560302678878136598664),(1639,16711950537),(1640,4611924725152235044872),(1643,136902620020800),(1645,869295345208918173),(1646,1130533264211607716),(1649,84628017435291377369079833),(1654,1013431976446255264),(1656,1013428677844263072),(1658,1121524414547656776),(1660,1071983720075149383),(1661,136903560691796),(1662,3481957),(1664,127008694001823),(1665,869295345343258784),(1669,127008962699465),(1670,783720903834050612),(1671,106115154460838),(1672,1013431976379195542),(1673,959367336950997044),(1676,9335083942172886859828),(1680,1031424930250530868),(1682,1071983718196297894),(1683,9335183005420361007156),(1684,16779108574),(1689,9335052405979439415348),(1693,122057469034655),(1695,1139532766280671284),(1696,1135012671898640540),(1697,702645110458195989),(1699,5679688767732671858479633814249497),(1703,1117015861279785025),(1709,130854166053036),(1710,1139534415078547508),(1717,139101174472878),(1722,16913186940),(1729,123709823844559),(1732,18135842788718783878053908),(1734,13892944031),(1737,106115154108468),(1738,1139540462392541341),(1739,106114684526745),(1745,102762421323924269040902169),(1747,27808430103891370167140360),(1748,7121298993149788815517),(1749,1387177408263987241),(1750,16711868629),(1752,1044961022799355956),(1753,1031441424602669108),(1757,8117540287063797243956),(1758,9150598493085333971064),(1770,229254349103124),(1771,120411020517574),(1774,127008761258182),(1776,128108607766600),(1779,88556251396616849887117316),(1780,9335169512214873211000),(1785,62871559003799854209179781),(1787,16711868569),(1789,8302007724501753921695),(1791,16711950489),(1792,995397782834741403),(1802,15503728817),(1807,123709756252305),(1808,2072769),(1812,1116958684795822145),(1816,123709488275657),(1820,1013431975707664541),(1824,9150611947249232846885),(1829,8486204891529061244949),(1835,8322211925),(1838,136351656640599),(1840,104465886789671),(1844,122058073063596),(1845,9150233644881338966041),(1847,9150454355903871123552),(1851,1062977070509400240),(1852,7895918115861831000198),(1855,12544240884268099248148),(1856,1013431975439237273),(1859,2213847997219260776468),(1861,27808430103891370167156756),(1864,8302034752697594519705),(1869,127557242003632),(1870,16711753881),(1872,14899724463),(1873,1013431976714756297),(1874,136902083272768),(1877,1013431976714281105),(1882,15101190334),(1883,1387155418836803613),(1889,3578961113414436593686),(1892,70126220946839223790018693),(1894,13893091487),(1895,1013431976244912329),(1897,8486511133003174191143),(1904,16711852185),(1906,9150634525732254580777),(1912,1013428677374107793),(1914,8191327264457945718919),(1919,9150598491986426708088),(1920,1013428677710028960),(1921,1121520016568869021),(1928,1139528917520195737),(1930,69823804974946434722029711),(1934,123709488177312),(1936,16980418780),(1943,1013430877135978650),(1944,118210453299357),(1946,125908309442644),(1948,16778797231),(1951,16980418748),(1953,7563957791726800871560),(1957,1035942826683719814),(1958,15503966419),(1960,8117504253867792375965),(1963,14899667116),(1964,120410953269398),(1968,968374537145335967),(1972,586853704731496090487578239174),(1973,3726625148993387438105),(1975,614086269680406192556596240504),(1982,136904768757973),(1983,1126026365982359730),(1985,31133418915280303409061913),(1993,99135754568056224505733137),(1999,8191322758109136871577),(2001,8301967182756440096913),(2006,123708548309145),(2007,102816619528358),(2008,136904768757961),(2010,136904834859108),(2013,1013428127752831126),(2018,136353804124215),(2019,16644751542),(2028,10330568530181138620424),(2030,977398225181523992),(2031,1121515609998917656),(2032,9150292209824074612856),(2035,13893116063),(2036,262470492037476332790507159556),(2039,10330613552982870097937),(2040,869299194304897169),(2042,999917878961954963),(2046,15637946545),(2048,954848886466486293),(2049,123709488275606),(2051,9187523500932317577288),(2057,515045321926098099812703469702),(2058,1013430876934217873),(2066,93091014645392451370721300),(2071,93695551328666361425813529),(2074,84627943648308485461057558),(2075,3209972179399069605907),(2076,1040457422366949576),(2077,1013430876934512785),(2078,31435797822528365793714184),(2086,106115154460822),(2087,8302034749398522790045),(2091,869295345343234198),(2095,8449622206189340754073),(2096,15504023750),(2098,1013430875927584921),(2103,14698397855),(2104,1387177408666705956),(2109,26296350433634148407255060),(2113,127008492757151),(2118,1013431976714297489),(2119,8486204919017993150497),(2120,1071984268623208631),(2125,1878056576125411401),(2128,16980123837),(2129,1031448023216292015),(2131,30527775260712291088408584),(2135,14899601567),(2138,12819202207),(2141,9335169515514951745656),(2142,12819341489),(2149,10330568523584068886553),(2160,89466598545441380863647761),(2161,1031444175731146949),(2165,3468379739159299039239),(2171,123708011634845),(2172,9150409306713055330424),(2173,9150287705672744869909),(2177,9150598490336890814584),(2181,1135043453593067585),(2182,9150233644879191466009),(2184,9150598493086474805368),(2186,138550679928919),(2192,1878104955240751145),(2202,37782067949077225378332692),(2205,16711598167),(2218,9150485859658302169097),(2219,139101174489276),(2229,8781663611061588770958),(2230,136347764326487),(2236,136904567349461),(2246,1013430327178879126),(2250,1135030266232430748),(2251,1013430876934185105),(2256,118209782268051),(2257,7674714813513627435144),(2259,1121518367771648213),(2264,1013428677844287623),(2265,136902620143688),(2270,139103657705574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756146 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe00081772005 0x259c27b85bd10e5 0x284c00b807f0cf2 0x403385dd10e2) (w 0x105c0c38c78802f 0x1d342568a710086 0x2a2c12280670142 0x5488580151302)) (q (w 0x1fe03383951516 0x29c42808127011d 0x19c53089810142 0x54545910b00fe) (w 0x19c1e7801680cf 0xd7481e8a9480ff 0x24ec37486f900c6 0x1fc00b8c330a0e))) (q (q (w 0x298400a83dd00ce 0x116a00ac9810002 0x239200bd0a122ae 0xb0c16780031046) (w 0xbd41d8809b002e 0x17840d686fb010a 0xe5158001002a 0x28ac001844b03d5)) (q (w 0x2a7400080150bc2 0x15cc45c8a4c8007 0x1a3458d81ef02f6 0x5e04281ad0bc2) (w 0x1d8c63d80591431 0x284c0bb850b004a 0x6b404280170f26 0x400a85e1099a)))) (q (q (q (w 0x5e001844d153a 0x2fb4040832705e1 0x1662868b3b1e7e 0xacc3f283551799) (w 0x1ccc0dc81b711f6 0x1b040f081e3063a 0x11fc3f18cfd0fea 0x40941c5885d10be)) (q (w 0x16454a82850dda 0x1ebc3d1873b10ae 0xf742268aa11496 0x29c488581270a22) (w 0x268c4278a190152 0x5dc02380250ec6 0x91400b87931426 0x26040028a9d0006))) (q (q (w 0x400a85e1099a 0x213c50740039516 0x37742928dd70f06 0xc38184b7002f) (w 0xe00080150bc2 0x3e7c20b87870691 0xa145098b1d02ee 0xf7c112835d0f26)) (q (w 0x3c7449d8a2b152a 0x77c5a681671552 0x2a7419c86791866 0x49c2be80010bc2) (w 0x540018e3114e2 0x243c52640259302 0x15f401289a71256 0x400a85e10006))))) (q (q (q (q (w 0x560248a708007 0x28ac001842b0001 0x9845ec81ea804b 0x2a7400180011456) (w 0x1f643288aa8808f 0x2a2c0238a9d0006 0x52c6788a30808f 0xc02382630bba)) (q (w 0x42f463c40478002 0x1d34256804316ae 0x941ca80032216 0xc2012c0471516) (w 0x400285b72136 0x965458a61004a 0xc0238e151b2d 0x442a018ca2b0002))) (q (q (w 0x2a2c00180011e22 0x140455440438062 0x29c40128a950fb2 0xc454580470086) (w 0x941e78046804b 0x1aac1a382c88063 0x12f433b8ef522d6 0x52c51883cb0e9e)) (q (w 0x401285dd0062 0x5a001c0470006 0xc38184b70bc2 0x168a000c001008e) (w 0x191c00340039782 0x245200bc677007a 0x96091823d1baa 0xc617786170db9)))) (q (q (q (w 0x312201ec5b50001 0x10e847897d0236 0x11e5478f6b14d5 0x2024cc9d01a6) (w 0x3dac53340599b5a 0x3dac50540679506 0x2366d68b8680ff 0x282a047c2331891)) (q (w 0x191407b8a0518d2 0x1fc502409183f6 0x29a4047899480ff 0x204c119819a811f) (w 0x23c7b58dd51336 0x354626409b80ca 0xe417b8233125e 0x44c5198a69132a))) (q (q (w 0x26c091811f2002 0x1e4c454809100fe 0x16dc64480490112 0x252201cce21016a) (w 0x1e4c1be826519b6 0x222428a86251a86 0x254c6448959050a 0x1402c803912b6)) (q (w 0x405a803d193a 0x255c6d680668073 0x2d401c8c89191e 0x23201cc03d0002) (w 0x401e80391912 0x794853897c8073 0x1f6454f403d951e 0x3adc14c897c8093)))))) (q (q (q (q (q (w 0x23240ad87f7133a 0x48c23b8e7f1d16 0x296c5478a0d14d6 0x1fc50140598496) (w 0x36b464e80590f26 0x1401c8c890b6a 0x23c52940598002 0x1945ae8a5880ff)) (q (w 0x12ec03f897b004a 0x36b402c864506c6 0x401c8c890b6a 0x1f640444059800a) (w 0x16d4644805911ae 0xe600080391b5a 0x16d4647806714ad 0x46d680391912))) (q (q (w 0x25645b187288073 0x254c4a885b51912 0x400280391b5a 0x46fb800116a2) (w 0x1608d8d888003 0x43ac0cc883f1069 0x45b453f403980ca 0x3a1a033c00100b3)) (q (w 0x453f815d07be 0x13f42b68f6e80ff 0x23687b89808113 0x112047c001097d) (w 0x2aa44b08a130582 0x2460008a7f0676 0x1dfc621810f198d 0x41bc3e68a95072a)))) (q (q (q (w 0xd6c7f3874d0a8a 0x1a4c30080910866 0x25840008a611456 0x3344022409b811e) (w 0x344b08a6100ca 0x453f833b1552 0x2242578360813b 0x192c1be855f03e6)) (q (w 0x2a2a044c0010156 0x28ac047809b013a 0x2760008fc68137 0x206c2a290350729) (w 0x82c3c888c9153a 0x29e0008a7f12c2 0x2a63c88d011539 0x29c404e80a71516))) (q (q (w 0x29845158a7f0136 0x1bec034409b8002 0x29e1288da880d3 0xa14055c35b1529) (w 0xf9411f87c1015b 0x29fc19d8aa90236 0x258453080650002 0xd443c28f148177)) (q (w 0x32dc3a882c50886 0x33e128843308be 0x157c0e4855506c1 0x33c128843306fa) (w 0x23c16880bb1302 0x58c509843302a2 0x453f89610136 0x315403040bb9456))))) (q (q (q (q (w 0x24ec0da861f0476 0x19fc7d185550d62 0x1864b0811b0ada 0x33e4b0871f1275) (w 0x20e426c84a30841 0x20d415a847b0412 0xe5c42e87e31142 0x124c54a82850dea)) (q (w 0x423481d8dbd0a22 0x18477f80cf01b2 0x1b4c044898107ca 0x2aa41a18065011e) (w 0x2ec5458ae71c42 0x54453081fb1496 0x284c219815702c2 0x29fc4b0809b02c6))) (q (q (w 0x2aa030ca2b0002 0x29c404782d11ed6 0x58c509843300c2 0x29fc530809b02a2) (w 0x18651589610002 0x3345388cbd0089 0x2aa40488a8b15ce 0x28ac0008a7f0676)) (q (w 0xd32044c06103f6 0x43e4048c2b700fa 0x28ac21980691ad6 0x5e44294069835a) (w 0x14e42a98d3b09d2 0x28643bd89ed090a 0x3f9c83784cb109e 0xd0c22d80690826)))) (q (q (q (w 0x1bec0d684330002 0x2240308a2b0892 0x29c048812c80d3 0x6b42198069116a) (w 0x18451584490df6 0x2fb47b440698112 0x132c4278a190ef6 0x42198fe720de)) (q (w 0x1bec22480690bfa 0x2240308001035a 0x2e42034c6931456 0x17c36081190662) (w 0x16c67e88190fea 0xf9442e885f0f82 0x8fc81b811b072e 0x29fc5258067050a))) (q (q (w 0x1a454e89610002 0x28ac0138a95008a 0x32f472b404580c2 0x31c65b89b280b7) (w 0x182c87c81c70436 0x96402d89811be6 0x3fbc49d858106fa 0x48c10588c91036)) (q (w 0x184034804514e2 0x258451580890866 0x1512022c00114fe 0x133451580451bc2) (w 0x3bfa022c08900c2 0x16e1df85e51bf6 0x2347108cbd1551 0x2a2c573805b14e2))))))) (q (q (q (q (q (q (w 0x7ec0308089008a 0x15747f440459456 0x1a7c0dd81b70a32 0xf9431981e103c6) (w 0x15c02e833b1552 0x2a84525811b0326 0x19ac4b0823302ba 0x453f80451346)) (q (w 0x1760008fc480b7 0x64c34f830509a5 0x298449d91550ac6 0x1741b68a1280c3) (w 0x3e0c515805b1302 0x237c1058a7100c2 0x206c4128b011142 0x234446688cf1196))) (q (q (w 0x57454e84a707aa 0x268c33589610466 0x18045308a7f008a 0x27202dc0010d26) (w 0x16c515839507ce 0x16cc54a40618002 0xd6c3a684351a4a 0x2ad425087951426)) (q (w 0x298402d806100ca 0x2584119815d1456 0x453f80451346 0x37842a2809c80b7) (w 0x16c030c4cd011e 0xf94002405b9456 0x2a2c006808e800b 0x127a006ca2b00b6)))) (q (q (q (w 0x57408d83e5015a 0x453f80451346 0x1945158e211552 0x23c4b08a61001a) (w 0x28ac02d8e6e801b 0x360068981013a 0xb942548dab106d 0x1f8c83885b9189e)) (q (w 0x204440b8b551196 0x11614280651026 0x23a002c15d0009 0x16c545800d116e) (w 0x40b6400d9456 0x16202dc00d2216 0x40068a8b0fb2 0x1a60c58ae280b3))) (q (q (w 0x40a03fc07f1345 0x17ac538864b182e 0x453f8a1302c6 0x19c1ef805912c2) (w 0x38e42024089801a 0x413c2ff408d888e 0x160c1298ef10123 0x16a45ef82fa8137)) (q (w 0x2a741ca82bf0e9a 0x284c7ab836b0f22 0x1640008a7f0f2a 0x24604886b2814f) (w 0x3372053c667014d 0x228439c8a9d0626 0x205c7ab8d010612 0x66c54a827f1426))))) (q (q (q (q (w 0x46c8538abf20f6 0x453f898101d2 0x199c006806707be 0x258453080a700ca) (w 0x39ac04440ab80b2 0x2ac044c08d0136 0x16400689610002 0x148454e409b8cce)) (q (w 0x2afc3c88a9504fe 0x284c7ab8065214e 0x199c53080a70f2a 0x453f800d12c2) (w 0x32c03f89608157 0x1fe033800d0136 0x1f3c26487a91431 0x310420b8a951d6a))) (q (q (w 0x3aac49d835d08a6 0x1fc0918a710c96 0x1f8c44180ab1302 0x32c67188171032) (w 0x29c032809b1346 0x45308a7f0cce 0x19c1ef805912c2 0x2a4509407f801a)) (q (w 0x46c002907b1346 0x453f898101d2 0x19c1ef805912c2 0x1a04044409b801a) (w 0x16400689610002 0x17bc50940898136 0x129c54e8795072a 0x32c0ae87fb0942)))) (q (q (q (w 0x298453f80891346 0x1fc00689610002 0x1148308a94814f 0x1fec25084a7153a) (w 0x32c0ae8ce30f2a 0x2a8405380891346 0x4530800d14fe 0x11603f806712c2)) (q (w 0x111c0648eff0bfd 0x54412d8cb91de2 0x41ec74389a31426 0x2604074811b000a) (w 0x19c1ef800114fe 0x1148aa8583001a 0x242002c05912c2 0x141338f431696))) (q (q (w 0x4554032858306f6 0x298402c804500a2 0x39da002c9610002 0x3d5c0d6836b00f2) (w 0x1663258bc6808b 0x1fe340808d1f8d 0x1fc4d180cb197d 0x26c4b0800114fe)) (q (w 0x2a2c006806707be 0x2d2c02c400d80b6 0x29c402d8a8b1056 0x26c006810f0246) (w 0x15e4002c961000a 0xd6c5c986dc801b 0x16637d83950e9a 0x468c230832d1565)))))) (q (q (q (q (q (w 0x158c49d826b10ee 0x232c46f869f0ab6 0x1bec02c8a9d086e 0x4847e3405994c2) (w 0x18cc116805900da 0x268c33587af000a 0x360008a7f001a 0x14006842b1301)) (q (w 0x25c03c8772801b 0x187202cc6fb0e9a 0x74c0d783e90b56 0xb3c004804b009e) (w 0x1dcc22d84350f92 0xa9c1818079064e 0x8dc3d4805905ba 0x17b401385cd1432))) (q (q (w 0x21436e82f50002 0xb0c0d686fb1d36 0x2f52004c0050856 0x26040048a710afe) (w 0x1b7413f8b0f0856 0x1bec0068085035a 0x19c3d78a2b000a 0x240433390828013)) (q (w 0x10da006c00114fe 0x158c25386ef157a 0x385449d8a9d00c6 0x140068b0f06fa) (w 0x360008a7f14c2 0x12e000879114fd 0x29c457b83af0341 0x10d436c8545082a)))) (q (q (q (w 0x365c02e8a130036 0x12c54e874d1c2a 0x1ebc002800d1346 0x24030869314c2) (w 0x2402004ca2b00ce 0x5944d18b0f1c2a 0x360008a7f000a 0x10d43c08af71201)) (q (w 0x29fc0068a13209a 0x240a88a2b0002 0x9845ec8fc68013 0x403383e51302) (w 0x260048a2b000a 0x294435c8bc90619 0x42ec11b87551e42 0x1e8c25689ff188e))) (q (q (w 0x195c034400d98fe 0x36307800c8037 0x453f8e290011 0x3c044f991028013) (w 0x12e12b85e91706 0x1404e81691201 0x10ba027c00114fe 0x17a41378f011696)) (q (w 0x1be44638a9480b3 0x1ddc3bc872d0dd2 0x16e14e804f0e9e 0x28c62880f301ad) (w 0x7e4639840d0642 0x1640b7801480bb 0x2741d48a61000a 0x310200ac0091516))))) (q (q (q (q (w 0x19cc05740599186 0x3fc35740619696 0x286411b8f2f0b5e 0x1ab47ab85770606) (w 0x12c02c8a9500c2 0x26041ee809d000a 0x13c1ae8a6100c6 0x2a2c6c180151456)) (q (w 0x345e9404b8012 0x3c045a589b8801b 0x12a030c26d0bd2 0x140048a8b0bd2) (w 0x1be4720889a8097 0x34a420b83230dd2 0x13c33e856d1d6a 0x268c11583dd14c2))) (q (q (w 0x2a2c04e808f1a02 0x260400a8a2b0012 0x29c477f804a802b 0x542448a9518d2) (w 0x29840048a8b009e 0x2740068aa91302 0x29c200ac08f0002 0x5449d8061197a)) (q (w 0x44c0800d1552 0x2740048a8b000a 0x12e340808c802b 0x16454a90391201) (w 0x13c53f806306ba 0x12cc55483df14c2 0x27487b8a2b0002 0x2a2c00a8263100e)))) (q (q (q (w 0x3eba033c0050012 0x3ac1ba831718f6 0x1747f081a701e6 0x387c8cb8a19014a) (w 0x201c033893b0b06 0x1413184b321ee 0x27400a804b0002 0x337202ec0091516)) (q (w 0x21fc13f8739187e 0x164229889b152a 0x13c031835d046a 0x98c2598aa907be) (w 0x268c00290f71456 0x192c538861f0096 0x3ad420b800114c2 0x1d4c5f086e90f96))) (q (q (w 0x2743278b4b1eae 0x5402e8a310ada 0x16a02cc0091516 0x3d5c02c893b06ea) (w 0x28c45388b4b0ada 0x17430f864b0c9e 0x2a2c530809d002a 0x28aa00ac04f0012)) (q (w 0x132a02ccaa91c42 0x16f466084f10912 0x15f42f980270e1e 0x1f8c7308bcc80b7) (w 0x2c7442e86e9082e 0x8641429025199a 0x43c0ce805b152a 0x9bc51583dd009e)))))))) (q (q (q (q (q (q (q (w 0x1ab4000800d1302 0x1400a85f30afa 0x232202dc0091516 0x18442d087cf1692) (w 0x3334331812708e6 0x9c387850d14e2 0x1ab430f898107ba 0x1400a85f30afa)) (q (w 0xd2a02ec0091516 0x114c4a2887f08e6 0x2f9420b87cb0dd2 0x1ab477f8eb50ea6) (w 0x240a033ca950afa 0x49c58e8417042e 0xa14033806994e2 0x29fc02d805d152a))) (q (q (w 0x27400683dd0452 0x13c1378a2b06ba 0x44c08fad1346 0x2a2c00280150be6) (w 0x3d34165400d8012 0x68c1c483b7021a 0x340378a89033e 0x1ab418083031c02)) (q (w 0x2742be85f31eae 0x1400a8fad009e 0x53a006c0091516 0xed43c38389162a) (w 0x16e0878b1d082e 0xa1402d882b00d1 0x28f41ee822914fe 0x40068b4b13f6)))) (q (q (q (w 0x9bc515835d013a 0x547d689a3009e 0x144c080091516 0x121c244870080b7) (w 0x19f402d8a950e1e 0x17cc000800d1696 0x2a2c00a857d000a 0x2e482f400d8012)) (q (w 0x19f42f9870f0912 0x10d40b9405b9d02 0x1bb4170405d8242 0x1f9c10b8053153a) (w 0xd74229841b082e 0x24c0db805d1456 0x1fd443f81e303c2 0x217442f8b550fc6))) (q (q (w 0x2a5414281250732 0x14bc093809d00b6 0x187c53883e513f6 0x2cac0668aa91696) (w 0x8a400687bb1d02 0x6340008aa11496 0x268c2f984cd009e 0x2a2c00280151f5a)) (q (w 0x6aa006c9810012 0x404c0bf8cc1009a 0x2545a585370a5e 0x18430a89b90f76) (w 0x3449d808104da 0x15f42f984cd031a 0x2a2c00280151f5a 0x4444740400d8012))))) (q (q (q (q (w 0x54006826320ca 0x1600280091516 0x2a02004c2d312a9 0x1e74002400d8b4e) (w 0x1363a38952802b 0x52027c0010a39 0x1f6402740158bce 0x14e0008005001a)) (q (w 0x2994029801514e9 0xc200ac001000a 0x16d400240538602 0x16c644887880b7) (w 0x400280150b2a 0x3402784c50dfe 0x2a7a00ac0050002 0x1464e8001237a))) (q (q (w 0x1400081ec809f 0x286c5d78a1c80bb 0x44ec0024061816a 0x2c0c4ce4067802a) (w 0x33b400340698246 0x179c78089f30872 0x13e3ec804e80db 0x10a037c7d92229)) (q (w 0x6340ae899d12d6 0x3224547805b002a 0xaa021c005193a 0x1432b8d950812) (w 0x1c34803402b8e6a 0x11a03ccbb9004e 0x16c0028c9d1912 0x199c1fe8694808f)))) (q (q (q (w 0x46c089803912fa 0x118424f8225023e 0xf4c3748ffd050a 0x10c1f9879b151e) (w 0x327451284351912 0x1403383a9002a 0x543c8805b00ca 0xfcc8908a3e8073)) (q (w 0x285c6088c89113a 0x5464e84671486 0x10e002806700b6 0x1e4464e8c871509) (w 0x33ec021803900ff 0x18400280150002 0x1e440234039800a 0xe601c80150b2a))) (q (q (w 0x327401c80b515e1 0x12201cc015000a 0x3b341fc800718fe 0x327401c8067088e) (w 0xac0244043800a 0x26740ae8ec312fa 0x16c00a8a8f0086 0xae0028c9d0072)) (q (w 0x429c4be801b0091 0x1464e8a6b0056 0xe402d806500ce 0x338a00dc0150f22) (w 0x12c4ce8a011026 0x2b1485383df12fa 0x2a140c7803d151e 0x19c00a8c9d14d6)))))) (q (q (q (q (q (w 0x16c0328039000a 0x6e00a87910036 0x1a2012c6370049 0x3274542897d0096) (w 0x1f641ef8067000a 0x6c00a8e57004a 0x1e4402d803900ca 0x1f646ba401b802a)) (q (w 0x9601c800100ba 0x96c4b98cb3214d 0xe402d806d1e06 0xae0028baf0036) (w 0x46c86588592049 0xef480a892c807b 0x25cc3258a011026 0xac4c981b1007a))) (q (q (w 0x3df43df8ac507be 0x1e45d78a570bce 0xe402d8015031a 0x9400280670036) (w 0x294c7d88a668057 0x14012802b19ea 0x46cc00240258036 0x2ca200dc0150036)) (q (w 0x327400d87191f62 0xe400a8e570fb2 0x34a00ac005004a 0x400a80090f22) (w 0x96027801b800a 0x400a87910011 0x22012c0250057 0xe600080150f2a)))) (q (q (q (w 0x40128c870499 0x54002804d000a 0x3274015895a807b 0x20d2021c015000a) (w 0x98c41d81b300a2 0x4a47258a010066 0x11dc142810f022e 0x1e843748fb516be)) (q (w 0xf7c02d8465193a 0x2401e8e570036 0x1402185f50072 0x400a8025049a) (w 0x400a80090f22 0x563ec824c8003 0x464e8e9d14b5 0x60158043000a))) (q (q (w 0xeca002c68b0301 0xd4000401b856e 0x2e2bb800a8003 0x415a012c5910259) (w 0x172a015c17d0712 0x3ad400340338ca6 0x1a041fc84471d9e 0x19f41918d288073)) (q (w 0x1a01ec4890ada 0x1a021cf010fe2 0x11e3f88f01084a 0x1262f4826d0b06) (w 0xe0a027c0010b49 0x438c18680518002 0x22944ec81f706fe 0x2aa202dc0010d6e))))) (q (q (q (q (w 0x14b202ec03522f2 0x52424b40618902 0x5b4027805c80cf 0x17664480351552) (w 0x2582034c3ef12a9 0xd4515406d806a 0x19e000806680f3 0x1a52040c7d900b9)) (q (w 0x20451586fb00a6 0xddc246805b126e 0xd454586fd0752 0x27945f940538002) (w 0x46c44fa8a4d1e96 0x123402d83db0b3e 0x161c01386fd06ee 0x29fc02985d100ce))) (q (q (w 0x9e3ca8001006a 0x1744688918d002d 0x1ea434187d2802f 0x2a7411c874d087a) (w 0x29fc01383a90f26 0x2a6a013c795006a 0xaf417782f3217a 0x614096405386ee)) (q (w 0x174400b806702fa 0x9c5098a7f1a9e 0x32aa00bc05d006a 0x28ac0f390571b66) (w 0x284c1c08a7f002e 0x1e440008027006a 0x9c5098109153a 0x36ea00bc001006a)))) (q (q (q (w 0x5a013c0010c96 0x175403040179912 0x16e00083810f2e 0x1a402787d90c35) (w 0x84515405d8002 0x174030c03512c2 0x18401a8e290002 0x2724096405d8002)) (q (w 0x1860008923167a 0x1b7403080710e11 0x248c37d83a71776 0x41bb86fd002e) (w 0x2aa42d28a7e80c3 0x1c63ec80679cae 0x5c53880611456 0x1c453840618002))) (q (q (w 0x1c60008035002e 0x187c3158b2f1551 0x268a040c01714e2 0x924119893b1366) (w 0x2cec3f182d6810b 0x17c3b68937102e 0xdf41b9893b0d2a 0x1f3a044c0e706a6)) (q (w 0x24ec3d4805f10a2 0x2fb42c0884f126e 0x268c0ad808901be 0x248c04280e71e62) (w 0x9ea02fcfc50002 0x158c34f8667017a 0x105c4758ff11276 0x56c62688151036))))))) (q (q (q (q (q (q (w 0x248c0428f311346 0x3f140008a6100ca 0x204073805f0c06 0x1840388a2b1246) (w 0x5c02e818d0d26 0x17e00080351426 0x29c2030c78308dd 0x19e000801700ce)) (q (w 0x165c54e40718fb2 0x3464174827f0dfa 0xcf2040c001002e 0x29fa042ca7f02c6) (w 0xf0c3c88ea1126e 0x10429a8a9d0062 0x1bec29386dd05de 0x400b86fd06ee))) (q (q (w 0x21468588708063 0x260400b8a71047e 0xd402e8a1300be 0x21664282048083) (w 0x29840408aa90062 0x8fc0388a2b0082 0x63402f898121f6 0x284c00b8a7100ba)) (q (w 0x36341b34031806a 0x422a8db1216a 0xc664480308083 0x3202ec7531959) (w 0x1dc096400d9cae 0xd4538405f80d6 0x1de000840280e3 0x1b5a040c0010745)))) (q (q (q (w 0x41fb40898002 0x23e00083a4811b 0x51a048c001074d 0x409a40938002) (w 0x25e000813c812b 0xe0204dc0010291 0x414d409d8002 0x296000829e8147)) (q (w 0xfc2053c00112d1 0x43b440a98002 0x2b600089c68157 0x29ea057c001139d) (w 0x44e940b98002 0x2f600089d48177 0x2ab2063c00113ad 0x45b540c98002))) (q (q (w 0x3560008bba819f 0x2f5a06cc0011779 0x44c440db8002 0x38600082fe81bf) (w 0x221a071c00111b1 0x406040e58002 0x3ae0008b208183 0x62076c0011845)) (q (w 0x461440198002 0x3c60008c4481df 0x2492079c001108d 0x44f340f58002) (w 0x3e6000889281ef 0x2da207fc0011a25 0x469041018002 0x41e0008d268207))))) (q (q (q (q (w 0x34ca085c00105f9 0x469f410d8002 0x44e0008d0c8223 0x357208bc0010299) (w 0x453641198002 0x47e0008b3e8237 0xf32090c0011b25 0x436541238002)) (q (w 0x49e000828a824b 0x186a084c0010211 0x443341298002 0x4be00088a48257) (w 0x2b92099c0010845 0x409841358002 0x4ee00081e68263 0x4e209ec0011811))) (q (q (w 0x40a041398002 0x5060008922827f 0x10b20a1c0010285 0x401641478002) (w 0x52600086fc805b 0x6a2010c0010041 0x407e414b8002 0x1ee000807a81fb)) (q (w 0x3a0a6c0010525 0x4279400f8002 0x54e0008aae829f 0x1cc20abc0010519) (w 0x42d8415f8002 0x58e000856a82c3 0x2c20b2c0010ac1 0x418a40b18002)))) (q (q (q (w 0x5a6000845682cf 0xbe2068c00101a1 0x4298416b8002 0x21e000808682db) (w 0x11420b7c0010669 0x428b41738002 0x5de000854c82eb 0x22a059c0010165)) (q (w 0x4273408b8002 0x5e601a8a8a8003 0x1e4c0188a85193a 0x2a7437c803c82f7) (w 0xd40bd8dff0f26 0x256c64e806c807b 0x2a2a01ec793007a 0xc601880351912))) (q (q (w 0x6344cc80c50e95 0x1cdc028848a818b 0x27640fb8b81061a 0x52454e86b7025e) (w 0xc46478793006a 0x50e0a1812c80a3 0x19e647803500cd 0x104051873900c1)) (q (w 0x2842020c70f0636 0x4c0dc81b700aa 0x78c0f0819108a6 0x218c40f881910fa) (w 0x107c817886510d2 0xf8402089a302b6 0x260487d80e90c3e 0x159414b8ea3153a)))))) (q (q (q (q (q (w 0x2a8400b8a71031a 0x1b3a009c679191e 0x1ce4044849901aa 0xc6c0768e390146) (w 0x1d2a02ac679002e 0x1860c689a30196 0x260487d80e90109 0x2984032806100aa)) (q (w 0xd453880e70026 0x5c647805100ce 0xf4018818d131e 0xf685781128027) (w 0x16ec18c90a30619 0x4c0e740518afa 0x209c016908c8027 0x4bc438402d8b06))) (q (q (w 0xd451586790d2a 0xc60098031191e 0x4e0188013058d 0x284a018c5db0485) (w 0x4e00980351912 0x1564a88dff14c1 0x2f4a030cac51551 0x29fa033cd75001a)) (q (w 0x13b44ab40898782 0x43ec89a40318062 0x28e033818d146a 0xddc06382b70b25) (w 0x58c0a4809d1552 0x32e01a836f0026 0x524081815f0259 0x34403680d58026)))) (q (q (q (w 0x1f6401840e78026 0x1a2018c0cb01ce 0x14c06a40698f1a 0x4c0b1814912c2) (w 0xc601880691912 0x1e6c01a8d4f0195 0x160c00e405386ee 0xc0c2dd816700a2)) (q (w 0x344029837706b2 0xc40c6801302ca 0x4c08484be803b 0x761b78035003a) (w 0x1bec05582b705dd 0x5240b1837700f2 0x76644801d0026 0x5e00b80351e69))) (q (q (w 0xc601a804f1551 0x9ca027c0351a9e 0x1c3c2be8f1d075a 0x4c1ac808b052e) (w 0x43ec042898080a3 0x3c1ae893b0b8e 0x5c1ac86790062 0xd4027808b12c2)) (q (w 0x14e00e80130212 0x27408780b321f5 0x1ed42ce40698026 0x2064580888308a6) (w 0x3c02982051026 0x1a44b0801d0062 0x4c027808b06b2 0x142018c017006a))))) (q (q (q (q (w 0x32ac1dd40418082 0x1f3c640811d0552 0x205c20b87e30b3e 0x14c10280310dde) (w 0x2584034804114c2 0x13c045867906b2 0x3c226801d013a 0x4c0848a9d002e)) (q (w 0x142200bcc89006a 0x5c00981091206 0x350416540179912 0x106010806c8063) (w 0x3ce449b873719b9 0x7408482cb01d6 0xa405281230766 0x52c0c2812d019e))) (q (q (w 0x4c04e813b0056 0x5c2848079006a 0x322400981091206 0x47c07a812c8027) (w 0x25404d812c802f 0x26c0a68080803b 0xae09881428053 0x1604380050259)) (q (w 0x13e8d3919500e5 0xa8a028c7d90251 0x3b844a840538176 0x1ce0878aca80d3) (w 0x30aa042c0351529 0x256009858701ca 0x468408382bf1efd 0x3d4096858f02fa)))) (q (q (q (w 0x4c04e80d10162 0x329c3c180248137 0x1c0c76484b71576 0x2fba012c57d0bb2) (w 0x156c58086b10c3e 0x1940cc884b1026 0x18dc39240a588ee 0x26040c68a7121f6)) (q (w 0x2ce4008bda8163 0x43ec31b84771935 0x32e4c0818d14e2 0x14e00980530101) (w 0x206515802112c1 0x3c41d98031002d 0x21200bc09d193a 0x28400440318026))) (q (q (w 0x4a419d8035010b 0x1c08682ea8143 0x5bc2a181610f92 0x1a1c08840cf82ea) (w 0x3846c68033000e 0x38c067403398fe 0x35601a81ea819f 0x9c4158d83046d)) (q (w 0x9e2f2864b0126 0x1d4c02e8ac70009 0x72c71c803d000e 0x5e2002c9a301b6) (w 0x37c631403d8fb2 0x111400d405d825a 0x7402e401b813a 0x55c17680a680bb))))))))) (q (q (q (q (q (q (q (w 0xedc1d9803f16de 0xa4077805d057a 0x26a014c01b013a 0x22c01e403f818e) (w 0x6c01f8aa912c2 0x51202ec03501aa 0x24204dc157029a 0x5e2015c02b0152)) (q (w 0xcda048c7d906ca 0x19e47dd836b0a8e 0x1bac1c786030e5a 0x163c0488a610a36) (w 0x32ac096810b02a6 0xf8402e818d152a 0x34404d802b1302 0x6c284803f1552))) (q (q (w 0x35401a802900e2 0x4c22686d30d72 0x5e433c80448123 0xfc554807d0fb2) (w 0xd4048801b0a12 0x15c01d404581aa 0x1f8405f84a502b2 0x20bc4188849108a)) (q (w 0x78409381b70372 0x1cbc4128cfd08e2 0xe3c46488bf118a 0x298437584771b46) (w 0x54c154830f008a 0x292c550800f0216 0x43ec07b89a3152a 0x18dc1f0805d031a)))) (q (q (q (w 0x34404d802b1302 0x6c284803f1552 0x35401a802900e2 0x4422686d30d72) (w 0x49a01dc0130122 0x209467e81e11bce 0x32c46488c500ae 0x298437584771b46)) (q (w 0x4401d8151008a 0x43ec1f086370122 0x63404d802b1302 0x268c01f8aa900ba) (w 0x3c28480f701a2 0xa4038801b1496 0x113436986b901aa 0x1e440098035152a))) (q (q (w 0x5e40ba910a8023 0x4454e83cf0e9a 0xd472e803514fe 0xd40008a9c8037) (w 0x62da80110036 0xd400080751455 0x467e380351426 0x440b9816b07e5)) (q (w 0x16d400080351456 0x2845d780688003 0x254c74e8a528023 0xf403c401b80e2) (w 0x46020801b0022 0x443cb8adf0f39 0x4d413180428023 0x1ddc14185588053))))) (q (q (q (q (w 0x1a44057874909be 0x3ad43a98be5158e 0x15f401080491f5a 0x4d409580070cfa) (w 0x4fc48c80130002 0xac38181688057 0x4ac003891917ca 0x4d4014803500aa)) (q (w 0x44349813f15e6 0x1b2014c0130002 0xa44a885e5163e 0x62008c01b0022) (w 0x73a00dc0010026 0x284c008801b0b6e 0x2a2a014c035175e 0xd4014802b975e))) (q (q (w 0x2ebc08b8aa88053 0xee01480350fb2 0x84c02980f9193d 0x48407580f3003a) (w 0x2745d78a2b015a 0xec015403d8002 0x6340148035007a 0xcec00c40298022)) (q (w 0x235c015c0130002 0x298452b801119ae 0x327a014c029006a 0x11147508023042a) (w 0x24c0778053024a 0x8e000809d01fe 0xa47188baf1f8d 0xcac197808e8077)))) (q (q (q (w 0x3bfc1ba87530eee 0x20ac5a58bc71eae 0xfe2be8c87013a 0x121410c8b4b178d) (w 0x33241d040418026 0xfc00e806b0082 0x9c01c8273006a 0x274008818d019a)) (q (w 0x1134014803b190e 0x9c01a803c804f 0x46008818d0076 0x44643803514c1) (w 0x7b457a40118052 0x28742f88a6700e2 0x294c05a8b1f16a2 0x142008c01100e2))) (q (q (w 0x3b840bc8e29010a 0x240678050804f 0x327435c895b0f22 0x1134013895712c2) (w 0x1a3402740278026 0x9e01a80268053 0x4c0008e290031 0xee03780188073)) (q (w 0x3b4a01ec0010026 0x282454580c5193a 0x44032803d007f 0x40401d40418002) (w 0x29d201dc0130002 0x2824545879504be 0xee01380350076 0x194020802b007d)))))) (q (q (q (q (q (w 0x40138011006a 0x2a2c014820c8057 0xac019803d1412 0x4426680350076) (w 0x3e0c54f4029804e 0xe464e87d901fa 0xae00980010032 0x29d2019c11b022d)) (q (w 0x32745428dad0f22 0xae019802b1516 0xe401dc023002d 0x63422680190b6e) (w 0x401584470066 0x191401d40398026 0xac22380391516 0x63401480350066))) (q (q (w 0x44266844d004e 0x1e447ef40278002 0xd404080d30f3a 0x44ec72e4029804e) (w 0xb1a00dc0350036 0x2824545879d0baa 0x9c01480350036 0x3ac00e85028037)) (q (w 0x161c09980ad0242 0x40b6805a8057 0xae019802b1456 0x3ac05c80e50311) (w 0x28ac30080ad0242 0x2ada01cc0130056 0x41425380bd00e6 0x2744c68a25002e)))) (q (q (q (w 0xee0008c9d00ca 0x48464f801d00a5 0x2dc0c6803b015a 0x3ca01dc001013a) (w 0x2bfc00b80eb0426 0x5e000809d088e 0x8c00b803b00fd 0xcc015851d0072)) (q (w 0x6c014818d006a 0x5e00884cd004e 0x13467d85b70031 0x4c00b807114ce) (w 0x1e7477240178002 0x18ec00383d117ca 0x3f7428f824f0c8e 0x4c00080350012))) (q (q (w 0x1c46ff89528037 0x16dc6ff8fc68047 0x9c2678960804f 0x1334011801b006a) (w 0x11a00dc0170022 0x2c0a78f570d46 0x4fc09a85e90176 0x8c643806d013a)) (q (w 0x167a00dc0170036 0xd1404a86470422 0x400c2e88679049e 0x281c3c980888047) (w 0x8e266818d0046 0x8c3ca8c871425 0xd44ef4023806a 0x5c00d80110046))))) (q (q (q (q (w 0x9e1a984948047 0x3bfc1ba83d10539 0x27c4127834504e6 0x321c01783590ba2) (w 0x321c48040298002 0x554013844e8057 0x1dfc61b82a9058a 0x2bdc00386670efa)) (q (w 0x1d3404e8eb50fa2 0x24ea013c0010b52 0x1dc755808f21c2 0x2a5437a80930c96) (w 0x23a017c0130002 0xcac19784c1003a 0xd4c24a8777000e 0xbc4c083e108a6))) (q (q (w 0x3c04e8d290efa 0x1a4c08c8061190e 0xbe2d4800b0e9a 0x12545a990bd014d) (w 0x10fc5b7802f1696 0x1f8c4418027082e 0x204440b88191196 0x34044d1815d1fb2)) (q (w 0xa453f802b0e9a 0x321c01a8a950dea 0x6c032818d099a 0x3c00b844d0022) (w 0x4600980010046 0x9e0388c8f19f5 0x14a008c0170022 0x51c00e8679193e)))) (q (q (q (w 0x28ac056812101d6 0x2740c68c87006a 0x4401180270002 0x5e2008c0170036) (w 0x5e00080130032 0x1ae200dc5950021 0x4a406781750e9a 0x28ac53f80170fb2)) (q (w 0x38a400980351516 0x7601a8a8b1456 0x35c04f805f0105 0x3c741658f6104e6) (w 0xa5c1ac85690602 0xd42be8117004a 0x3fd4096808b013a 0x742ec8679176e))) (q (q (w 0x1c0c84840238002 0x962be82170e9a 0x44284815d0145 0x2c35940278036) (w 0xa62ee82631d22 0xae01a851f1551 0x21c24e864f1ea1 0x19e42cf87cf0aee)) (q (w 0x1072017c0130036 0xd47ab830100f6 0x3d4456640338272 0x4dc327849d147a) (w 0xd40198b4b0aee 0x6c025809d099a 0xe6c04c40338026 0x742ec86790046))))))) (q (q (q (q (q (q (w 0x10440474023806a 0x1e043d580970d22 0x1d3469480b30fa2 0x20f416f82b1153a) (w 0x114c44d888104fe 0x2a5437a81fb083e 0x18c2ee8a130f5e 0x9041ae802314c2)) (q (w 0x26041f08c331276 0xd451586790052 0x4c000801d0056 0x46342bb81da8053) (w 0x268c0b88b131706 0xd42ee85bd0052 0x7401587af0cf2 0x1df467c40298036))) (q (q (w 0x22843a68d2917f2 0xaa41588817153a 0x11dc118874b196a 0x40328035152a) (w 0x260400280130022 0xa44b080651712 0x11dc33c8a2b1426 0xd454a802314c2)) (q (w 0x4008801d0056 0xacc64040058026 0x1fcc14381151076 0x1ed41eb87b31b4e) (w 0x403286f508ee 0x23b45e840298022 0xa4229887f1602 0x2a742e3893b06ba)))) (q (q (q (w 0xc3c33c8a4b1542 0xd454a80650162 0x6c00080110056 0x3d4400340298026) (w 0x32ac2e784bd1462 0x2c5638087093a 0xa42d4874d1a52 0x194058802f082e)) (q (w 0x3c0458f5712c2 0x2a54515802b000a 0x8c530801d0cf2 0x4009801b006a) (w 0xc5c00f8452800b 0x1ee4396877706a6 0x2c3e887ab082e 0x1d346948885122e))) (q (q (w 0x2a744648b710b52 0xf8431b87910b32 0xd454a847700ce 0x4c008801b0a12) (w 0x7e0028fc68017 0x298428480251205 0xd400f8005003a 0xc7c19080a68047)) (q (w 0x1d344de8d5b092a 0x2c3c88b4b153a 0x27401a8033146a 0x27dc5c6400b8a12) (w 0x3ec58088a11952 0x964258813102e 0x12c4d1815d1a8e 0x2c4b080650162))))) (q (q (q (q (w 0x8c26684770dea 0x1424033801f001e 0x2a54525801d000a 0x4c01a8a2b1542) (w 0x1600880010036 0x75a005c05112ad 0x37dc64e800b0032 0x7600980010b6e)) (q (w 0x64541827d14ad 0x2ec087800f0016 0x4c0008011013a 0x37dc00e80c11eae) (w 0x327435c8b51019e 0x2e00985b7000a 0x16dc00c8df71295 0x4c0058a21000a))) (q (q (w 0x2e0028c8f0002 0x1400580150019 0x3a9400240158022 0x54005801d943e) (w 0x29dc6678036802b 0x1400587970012 0x4c0088001002a 0x2200fc7950013)) (q (w 0x9467140238f22 0x25f4025899d02ba 0x296c23b80651712 0x256c3cd8ccf0dd2) (w 0x2a3c5068dff001e 0x7c0118a4301ba 0x343cb8c9d0012 0x4400a80050016)))) (q (q (q (w 0x2c00e80130002 0x12004c44d000b 0x1e5400b400b8042 0x1e4c01a8a9d116e) (w 0x1426680b500da 0x2d8c220400d8016 0x1e4c069400f8022 0x56004800b00da)) (q (w 0x541d48e5d002d 0x32740614017806a 0x1e742fd85b70032 0x4c00a800d002e) (w 0x5e005801b0002 0x11b405285c72219 0x1a544d1837302b6 0x298437a80151e62))) (q (q (w 0x19e4018800d006a 0x44000801704d2 0x10ec0164019800a 0x8ec113893b1346) (w 0x19e400c89810162 0x54032801700b2 0xc4006803514c2 0x24000801b000a)) (q (w 0x343ca8508801b 0x3464781ce801b 0x39e4029400d802e 0x39a42df8213193e) (w 0x343c16583011a06 0x27405681210f3a 0x40368177193a 0x2400680050016)))))) (q (q (q (q (w 0x2aa48508de8802b 0x1401a8a13086a 0x4845a34017801a 0x284c04e8d0f086a) (w 0x660068005006a 0x7e002801d8282 0x16fc2e2857504e9 0x4f407580f3126e)) (q (w 0xd450980ad1956 0x34002800b003e 0x32a00fc03514fe 0x7c5308065003a) (w 0x29fc06c8233002e 0x284c05681510062 0x6c00280351516 0x5e0068001002a))) (q (q (w 0x2a7421880ab0031 0x284c04e80170f22 0x5e0068005006a 0x19e4734808d0191) (w 0x284c09080ad013a 0x340028017006a 0x3cc0138ae68033 0x1a4c01a8a1321ee)) (q (w 0x540048019002e 0x327400bc00d000a 0xd7c4608f928033 0xfcc4938a091802) (w 0x1ba42668141130a 0x40088e210f36 0x14009800d0036 0x3aa00ec0170032)))) (q (q (q (w 0x1400b80130182 0x1c6168ab2803f 0x12840558f5908b6 0x2fe43aa875302a2) (w 0x22843bb89270326 0x9fc2ad85631036 0xc46488c50e5a 0x320c6d1800f0a2a)) (q (w 0x282c600835f12da 0x7400f8a0d1412 0x3ff40798e21044a 0x1334032879b0dd2) (w 0x5400280b50a3a 0x2c008800d0002 0x6400480130036 0x5c0058c0b002e))) (q (q (w 0x1400b8b0b0036 0x464780168003 0x1a9c0758a408007 0xc28e879d01e6) (w 0x40028019001a 0x9002e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h81 h92 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756146 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z737,Z4052,Z737,Z737⟩,Z1542,Z2274⟩,⟨⟨Z185,Z3616,Z185,Z185⟩,⟨Z894,Z4131,Z894,Z894⟩,Z1734,(R u127 Z2418 127)⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R u120 Z2678 120)⟩,⟨⟨Z556,Z3958,Z556,Z556⟩,(R u121 Z1265 121),(R u120 Z2056 120),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z775,Z4070,Z775,Z775⟩,Z1561,Z2330⟩,⟨⟨Z286,Z3656,Z286,Z286⟩,⟨(R Z930 u81 81),Z4156,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1765,Z2463⟩,⟨⟨Z474,Z3897,Z474,Z474⟩,(R u85 Z1104 85),(R u37 Z1913 37),Z2697⟩,⟨⟨Z598,Z3976,Z598,Z598⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2142 u41 41) u58 58),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z791,Z4088,Z791,Z791⟩,(R u127 Z1595 127),Z2361⟩,⟨⟨(R Z323 u5 5),Z3708,(R Z323 u5 5),(R Z323 u5 5)⟩,Z972,Z1810,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z501,Z3919,Z501,Z501⟩,(R u85 Z1158 85),(R u37 Z1961 37),Z2796⟩,⟨⟨Z634,Z4013,Z634,Z634⟩,(R u85 Z1475 85),Z2205,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z159,Z3570,Z159,Z159⟩,⟨Z815,Z4111,Z815,Z815⟩,(R (R Z1657 u92 92) u128 128),Z2379⟩,⟨⟨Z369,Z3759,Z369,Z369⟩,(R Z1015 u28 28),Z1849,(R Z2642 u123 123)⟩,⟨⟨Z521,Z3937,Z521,Z521⟩,Z1213,Z2022,(R u120 Z2888 120)⟩,⟨⟨Z694,Z4034,Z694,Z694⟩,Z1516,Z2258,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z747,Z4056,Z747,Z747⟩,Z1546,(R u37 Z2291 37)⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z901,Z4136,Z901,Z901⟩,Z1751,(R u127 Z2425 127)⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1068 85),(R u101 Z1896 101),Z2682⟩,⟨⟨Z560,Z3964,Z560,Z560⟩,(R u121 Z1277 121),(R u121 Z2096 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z779,Z4074,Z779,Z779⟩,(R Z1578 u63 63),Z2340⟩,⟨⟨Z290,Z3663,Z290,Z290⟩,⟨Z936,Z4165,Z936,Z936⟩,Z1774,Z2470⟩,⟨⟨Z479,Z3903,Z479,Z479⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z612 u92 92),Z3983,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1341,Z2156,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z795,Z4093,Z795,Z795⟩,(R u127 Z1599 127),Z2367⟩,⟨⟨Z335,Z3715,Z335,Z335⟩,(R Z983 u81 81),Z1815,(R Z2588 u122 122)⟩,⟨⟨Z505,Z3924,Z505,Z505⟩,(R u85 Z1168 85),(R u101 Z1986 101),Z2804⟩,⟨⟨Z647,Z4020,Z647,Z647⟩,(R u85 Z1484 85),(R Z2219 u123 123),(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z173,Z3578,Z173,Z173⟩,⟨Z819,Z4116,Z819,Z819⟩,(R u37 (R u1 Z1672 1) 37),Z2386⟩,⟨⟨Z400,Z3763,Z400,Z400⟩,Z1027,Z1865,Z2647⟩,⟨⟨Z541,Z3943,Z541,Z541⟩,(R u120 Z1218 120),Z2042,(R u120 Z2895 120)⟩,⟨⟨Z709,Z4038,Z709,Z709⟩,Z1526,Z2262,Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨Z756,Z4060,Z756,Z756⟩,Z1550,(R u101 Z2310 101)⟩,⟨⟨Z258,Z3641,Z258,Z258⟩,⟨Z922,Z4142,Z922,Z922⟩,Z1755,Z2430⟩,⟨⟨Z460,Z3874,Z460,Z460⟩,(R u21 Z1077 21),Z1905,(R u120 Z2686 120)⟩,⟨⟨(R Z586 u28 28),Z3968,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z2109 121),(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z783,Z4080,Z783,Z783⟩,Z1584,Z2344⟩,⟨⟨(R Z295 u69 69),Z3670,(R Z295 u69 69),(R Z295 u69 69)⟩,Z945,Z1796,(R Z2485 u128 128)⟩,⟨⟨Z491,Z3908,Z491,Z491⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R Z2776 u56 56)⟩,⟨⟨(R Z616 u92 92),Z3993,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1384,(R Z2167 u122 122),(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,⟨Z806,Z4100,Z806,Z806⟩,(R u64 Z1615 64),Z2371⟩,⟨⟨(R Z347 u69 69),Z3724,(R Z347 u69 69),(R Z347 u69 69)⟩,Z989,(R Z1839 u44 44),(R Z2593 u122 122)⟩,⟨⟨Z512,Z3928,Z512,Z512⟩,Z1180,(R u101 Z1997 101),(R u120 Z2839 120)⟩,⟨⟨Z660,Z4024,Z660,Z660⟩,Z1496,Z2250,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨Z177,Z3601,Z177,Z177⟩,⟨Z823,Z4121,Z823,Z823⟩,(R u101 (R u65 Z1704 65) 101),Z2409⟩,⟨⟨Z404,Z3780,Z404,Z404⟩,Z1038,Z1869,Z2661⟩,⟨⟨Z545,Z3948,Z545,Z545⟩,Z1222,Z2048,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z719,Z4042,Z719,Z719⟩,Z1532,Z2266,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3437,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z768,Z4066,Z768,Z768⟩,Z1554,(R u101 Z2320 101)⟩,⟨⟨(R Z270 u5 5),Z3651,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z926,Z4148,Z926,Z926⟩,Z1760,(R u64 Z2445 64)⟩,⟨⟨Z470,Z3881,Z470,Z470⟩,(R u21 Z1082 21),(R u37 Z1909 37),(R u120 Z2690 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3972,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z787,Z4084,Z787,Z787⟩,(R u127 Z1588 127),Z2354⟩,⟨⟨Z309,Z3691,Z309,Z309⟩,Z968,Z1800,(R Z2537 u81 81)⟩,⟨⟨Z497,Z3913,Z497,Z497⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u120 Z2792 120)⟩,⟨⟨Z621,Z4001,Z621,Z621⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2192 u41 41) u44 44),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z151,Z3564,Z151,Z151⟩,⟨Z811,Z4106,Z811,Z811⟩,(R Z1653 u92 92),Z2375⟩,⟨⟨Z353,Z3746,Z353,Z353⟩,(R Z1011 u28 28),(R Z1844 u44 44),Z2627⟩,⟨⟨Z517,Z3932,Z517,Z517⟩,Z1193,Z2009,(R u127 Z2849 127)⟩,⟨⟨(R Z669 u69 69),Z4028,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1507,Z2254,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z181,Z3610,Z181,Z181⟩,⟨Z827,Z4126,Z827,Z827⟩,Z1727,(R u127 Z2414 127)⟩,⟨⟨(R u1 Z417 1),Z3786,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1044 21),(R u37 Z1879 37),(R u120 Z2674 120)⟩,⟨⟨Z550,Z3952,Z550,Z550⟩,(R u120 Z1226 120),Z2052,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z723,Z4047,Z723,Z723⟩,Z1538,Z2270,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z742,Z4053,Z742,Z742⟩,Z1543,Z2275⟩,⟨⟨Z186,Z3618,Z186,Z186⟩,⟨Z896,Z4133,Z896,Z896⟩,Z1735,(R u127 Z2420 127)⟩,⟨⟨(R u65 Z441 65),Z3817,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R u120 Z2679 120)⟩,⟨⟨Z557,Z3959,Z557,Z557⟩,(R u121 Z1268 121),(R u120 Z2057 120),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z776,Z4071,Z776,Z776⟩,Z1565,Z2332⟩,⟨⟨Z287,Z3658,Z287,Z287⟩,⟨(R Z932 u81 81),Z4157,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1770,Z2465⟩,⟨⟨Z475,Z3898,Z475,Z475⟩,(R u85 Z1105 85),(R u37 Z1915 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z602,Z3978,Z602,Z602⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2143 u44 44) u58 58),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z792,Z4089,Z792,Z792⟩,Z1596,Z2362⟩,⟨⟨Z331,Z3710,Z331,Z331⟩,Z979,Z1811,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z502,Z3920,Z502,Z502⟩,(R u85 Z1159 85),(R u37 Z1962 37),Z2797⟩,⟨⟨(R Z640 u5 5),Z4017,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1478 85),Z2209,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z160,Z3572,Z160,Z160⟩,⟨Z816,Z4112,Z816,Z816⟩,(R (R Z1658 u92 92) u128 128),Z2380⟩,⟨⟨Z375,Z3760,Z375,Z375⟩,Z1018,Z1851,(R Z2644 u123 123)⟩,⟨⟨Z522,Z3938,Z522,Z522⟩,(R u120 Z1215 120),Z2029,(R u120 Z2889 120)⟩,⟨⟨Z697,Z4035,Z697,Z697⟩,Z1518,Z2259,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z748,Z4057,Z748,Z748⟩,Z1547,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z190,Z3633,Z190,Z190⟩,⟨Z904,Z4138,Z904,Z904⟩,Z1752,Z2426⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1073 85),(R u101 Z1898 101),Z2683⟩,⟨⟨Z561,Z3965,Z561,Z561⟩,(R Z1282 u81 81),(R u121 Z2100 121),(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z780,Z4076,Z780,Z780⟩,Z1580,Z2341⟩,⟨⟨Z291,Z3665,Z291,Z291⟩,Z941,Z1775,Z2474⟩,⟨⟨Z486,Z3905,Z486,Z486⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z613,Z3985,Z613,Z613⟩,Z1358,Z2161,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3522,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z796,Z4097,Z796,Z796⟩,Z1600,Z2368⟩,⟨⟨Z336,Z3716,Z336,Z336⟩,(R Z985 u81 81),Z1817,(R Z2589 u122 122)⟩,⟨⟨Z506,Z3925,Z506,Z506⟩,(R u85 Z1169 85),(R u101 Z1987 101),Z2806⟩,⟨⟨Z648,Z4021,Z648,Z648⟩,(R u85 Z1487 85),(R Z2220 u123 123),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨Z174,Z3579,Z174,Z174⟩,⟨Z820,Z4117,Z820,Z820⟩,(R u101 (R u65 Z1692 65) 101),Z2389⟩,⟨⟨Z401,Z3764,Z401,Z401⟩,Z1028,Z1866,Z2650⟩,⟨⟨Z542,Z3944,Z542,Z542⟩,Z1219,(R u120 Z2043 120),(R u120 Z2897 120)⟩,⟨⟨Z710,Z4039,Z710,Z710⟩,Z1527,Z2263,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3433,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z757,Z4062,Z757,Z757⟩,Z1551,(R u101 Z2311 101)⟩,⟨⟨Z261,Z3644,Z261,Z261⟩,⟨Z923,Z4143,Z923,Z923⟩,Z1756,Z2435⟩,⟨⟨Z462,Z3875,Z462,Z462⟩,(R u21 Z1078 21),(R u37 Z1906 37),Z2687⟩,⟨⟨(R Z587 u44 44),Z3969,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2112,(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z784,Z4081,Z784,Z784⟩,Z1585,Z2345⟩,⟨⟨(R Z298 u69 69),Z3675,(R Z298 u69 69),(R Z298 u69 69)⟩,Z946,Z1797,(R Z2486 u128 128)⟩,⟨⟨Z492,Z3909,Z492,Z492⟩,Z1128,(R u101 Z1938 101),(R Z2777 u56 56)⟩,⟨⟨(R Z617 u92 92),Z3995,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1389 u92 92) u123 123),(R Z2168 u122 122),(R u64 Z3173 64)⟩⟩,⟨⟨⟨Z147,Z3546,Z147,Z147⟩,⟨Z807,Z4103,Z807,Z807⟩,(R Z1627 u28 28),Z2372⟩,⟨⟨(R Z348 u69 69),Z3733,(R Z348 u69 69),(R Z348 u69 69)⟩,Z990,(R Z1840 u44 44),Z2594⟩,⟨⟨Z513,Z3929,Z513,Z513⟩,Z1182,(R u101 Z1998 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z665 u69 69),Z4025,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1500,Z2251,(R u127 (R Z3263 u123 123) 127)⟩⟩,⟨⟨⟨Z178,Z3604,Z178,Z178⟩,⟨Z824,Z4122,Z824,Z824⟩,Z1712,(R u127 Z2411 127)⟩,⟨⟨Z405,Z3782,Z405,Z405⟩,(R Z1039 u92 92),Z1870,Z2662⟩,⟨⟨Z546,Z3949,Z546,Z546⟩,(R u120 Z1223 120),(R u120 Z2049 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z720,Z4043,Z720,Z720⟩,Z1533,Z2267,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3439,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z771,Z4067,Z771,Z771⟩,Z1556,(R u101 Z2322 101)⟩,⟨⟨(R Z272 u5 5),Z3652,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z927,Z4149,Z927,Z927⟩,Z1761,(R u64 Z2449 64)⟩,⟨⟨Z471,Z3889,Z471,Z471⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R u120 Z2691 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3973,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1319,(R (R Z2139 u41 41) u44 44),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z113,Z3509,Z113,Z113⟩,⟨Z788,Z4085,Z788,Z788⟩,(R u127 Z1589 127),Z2356⟩,⟨⟨Z317,Z3694,Z317,Z317⟩,Z969,Z1801,Z2541⟩,⟨⟨Z498,Z3915,Z498,Z498⟩,(R u21 Z1132 21),Z1957,(R u120 Z2793 120)⟩,⟨⟨Z622,Z4003,Z622,Z622⟩,(R Z1393 u123 123),Z2197,Z3204⟩⟩,⟨⟨⟨Z155,Z3566,Z155,Z155⟩,⟨Z812,Z4107,Z812,Z812⟩,(R (R Z1654 u92 92) u128 128),Z2376⟩,⟨⟨Z363,Z3752,Z363,Z363⟩,Z1012,Z1845,Z2630⟩,⟨⟨Z518,Z3933,Z518,Z518⟩,Z1194,Z2011,(R u127 Z2850 127)⟩,⟨⟨(R Z670 u69 69),Z4029,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1511,Z2255,(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z182,Z3613,Z182,Z182⟩,⟨(R u21 (R u1 Z836 1) 21),Z4127,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1728,Z2415⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3810,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),Z2675⟩,⟨⟨Z551,Z3953,Z551,Z551⟩,(R u120 Z1227 120),(R u120 Z2053 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z724,Z4048,Z724,Z724⟩,Z1539,Z2271,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z743,Z4054,Z743,Z743⟩,Z1544,Z2276⟩,⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z898,Z4134,Z898,Z898⟩,Z1749,Z2421⟩,⟨⟨(R u65 Z443 65),Z3823,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R u120 Z2680 120)⟩,⟨⟨Z558,Z3961,Z558,Z558⟩,(R u121 Z1271 121),Z2059,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z777,Z4072,Z777,Z777⟩,(R Z1575 u63 63),Z2333⟩,⟨⟨Z288,Z3660,Z288,Z288⟩,⟨(R Z933 u81 81),Z4158,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1771,Z2466⟩,⟨⟨Z477,Z3900,Z477,Z477⟩,(R u85 Z1106 85),Z1931,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z604,Z3979,Z604,Z604⟩,(R Z1339 u122 122),Z2144,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z793,Z4090,Z793,Z793⟩,(R u127 Z1597 127),Z2365⟩,⟨⟨Z333,Z3712,Z333,Z333⟩,Z980,Z1813,(R Z2567 u58 58)⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,(R u85 Z1166 85),(R u37 Z1971 37),Z2798⟩,⟨⟨(R Z643 u5 5),Z4018,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1481 85),Z2214,(R u127 Z3251 127)⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨Z817,Z4114,Z817,Z817⟩,Z1659,Z2381⟩,⟨⟨Z378,Z3761,Z378,Z378⟩,Z1019,Z1855,(R Z2645 u123 123)⟩,⟨⟨Z531,Z3940,Z531,Z531⟩,Z1216,(R Z2034 u56 56),(R u120 Z2891 120)⟩,⟨⟨Z698,Z4036,Z698,Z698⟩,Z1519,Z2260,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3397,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z749,Z4058,Z749,Z749⟩,Z1548,(R u101 Z2304 101)⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨Z920,Z4139,Z920,Z920⟩,Z1753,(R u127 Z2427 127)⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1901 101),(R u120 Z2684 120)⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,Z1288,(R u121 Z2102 121),(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨Z87,Z3467,Z87,Z87⟩,⟨Z781,Z4077,Z781,Z781⟩,Z1582,Z2342⟩,⟨⟨Z293,Z3666,Z293,Z293⟩,Z943,Z1786,(R Z2482 u128 128)⟩,⟨⟨Z488,Z3906,Z488,Z488⟩,(R u85 Z1110 85),(R u101 Z1935 101),Z2753⟩,⟨⟨(R Z614 u92 92),Z3987,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1362 u25 25) u28 28),(R Z2164 u122 122),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z797,Z4098,Z797,Z797⟩,Z1606,Z2369⟩,⟨⟨Z343,Z3718,Z343,Z343⟩,(R Z986 u81 81),Z1818,(R Z2591 u122 122)⟩,⟨⟨Z507,Z3926,Z507,Z507⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z651,Z4022,Z651,Z651⟩,(R u85 Z1488 85),(R Z2221 u123 123),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨Z175,Z3595,Z175,Z175⟩,⟨Z821,Z4118,Z821,Z821⟩,(R u101 (R u65 Z1698 65) 101),Z2391⟩,⟨⟨Z402,Z3776,Z402,Z402⟩,(R Z1036 u92 92),Z1867,Z2651⟩,⟨⟨Z543,Z3945,Z543,Z543⟩,Z1220,(R u120 Z2045 120),(R u120 Z2898 120)⟩,⟨⟨Z716,Z4040,Z716,Z716⟩,Z1529,Z2264,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z763,Z4063,Z763,Z763⟩,Z1552,(R u101 Z2316 101)⟩,⟨⟨Z262,Z3645,Z262,Z262⟩,⟨Z924,Z4145,Z924,Z924⟩,Z1757,(R u64 Z2438 64)⟩,⟨⟨Z463,Z3876,Z463,Z463⟩,(R u21 Z1079 21),(R u37 Z1907 37),Z2688⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3970,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2117,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z785,Z4082,Z785,Z785⟩,(R u127 Z1586 127),Z2346⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,Z962,Z1798,(R Z2487 u128 128)⟩,⟨⟨Z495,Z3910,Z495,Z495⟩,Z1129,(R u101 Z1939 101),(R u120 Z2790 120)⟩,⟨⟨Z618,Z3997,Z618,Z618⟩,(R (R Z1390 u92 92) u123 123),(R Z2169 u122 122),(R u64 Z3174 64)⟩⟩,⟨⟨⟨Z149,Z3547,Z149,Z149⟩,⟨Z809,Z4104,Z809,Z809⟩,Z1635,Z2373⟩,⟨⟨(R Z349 u69 69),Z3741,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1001,(R Z1842 u44 44),(R Z2617 u49 49)⟩,⟨⟨Z515,Z3930,Z515,Z515⟩,Z1187,(R u101 Z1999 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R Z666 u69 69),Z4026,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1501,Z2252,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z179,Z3606,Z179,Z179⟩,⟨Z825,Z4124,Z825,Z825⟩,Z1724,Z2412⟩,⟨⟨(R u1 Z408 1),Z3783,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1040 u92 92),(R u37 Z1873 37),Z2663⟩,⟨⟨Z547,Z3950,Z547,Z547⟩,(R u120 Z1224 120),Z2050,(R u120 Z2908 120)⟩,⟨⟨Z721,Z4044,Z721,Z721⟩,Z1536,Z2268,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3445,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z772,Z4068,Z772,Z772⟩,Z1558,Z2325⟩,⟨⟨Z284,Z3653,Z284,Z284⟩,⟨Z928,Z4151,Z928,Z928⟩,Z1762,(R u64 Z2451 64)⟩,⟨⟨Z472,Z3895,Z472,Z472⟩,(R u21 Z1086 21),(R u37 Z1911 37),(R u120 Z2692 120)⟩,⟨⟨Z592,Z3974,Z592,Z592⟩,Z1322,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z789,Z4086,Z789,Z789⟩,Z1591,Z2358⟩,⟨⟨Z318,Z3696,Z318,Z318⟩,Z970,Z1808,Z2560⟩,⟨⟨Z499,Z3916,Z499,Z499⟩,(R u85 Z1156 85),Z1958,(R u120 Z2794 120)⟩,⟨⟨Z625,Z4006,Z625,Z625⟩,(R u21 Z1461 21),Z2201,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z156,Z3568,Z156,Z156⟩,⟨Z813,Z4108,Z813,Z813⟩,(R (R Z1655 u92 92) u128 128),Z2377⟩,⟨⟨Z365,Z3756,Z365,Z365⟩,(R Z1013 u28 28),Z1846,Z2639⟩,⟨⟨Z519,Z3934,Z519,Z519⟩,Z1199,Z2016,(R u127 Z2852 127)⟩,⟨⟨Z671,Z4031,Z671,Z671⟩,Z1512,Z2256,(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨Z183,Z3614,Z183,Z183⟩,⟨(R u21 (R u1 Z842 1) 21),Z4128,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1729,(R u127 Z2416 127)⟩,⟨⟨(R u65 Z434 65),Z3811,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1050 21),(R u101 Z1889 101),Z2676⟩,⟨⟨Z554,Z3954,Z554,Z554⟩,(R u120 Z1228 120),(R u120 Z2054 120),(R u121 Z2939 121)⟩,⟨⟨Z735,Z4050,Z735,Z735⟩,Z1540,Z2272,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z746,Z4055,Z746,Z746⟩,Z1545,(R u37 Z2285 37)⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z899,Z4135,Z899,Z899⟩,Z1750,(R u127 Z2424 127)⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1066 85),(R u101 Z1895 101),Z2681⟩,⟨⟨Z559,Z3963,Z559,Z559⟩,(R u121 Z1274 121),(R u121 Z2093 121),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z778,Z4073,Z778,Z778⟩,(R Z1576 u63 63),Z2335⟩,⟨⟨Z289,Z3661,Z289,Z289⟩,⟨(R Z934 u81 81),Z4159,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1773,Z2468⟩,⟨⟨Z478,Z3902,Z478,Z478⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z606,Z3981,Z606,Z606⟩,(R (R Z1340 u92 92) u122 122),Z2147,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z794,Z4092,Z794,Z794⟩,(R u127 Z1598 127),Z2366⟩,⟨⟨Z334,Z3713,Z334,Z334⟩,Z982,Z1814,Z2579⟩,⟨⟨Z504,Z3923,Z504,Z504⟩,(R u85 Z1167 85),(R u101 Z1985 101),Z2799⟩,⟨⟨Z645,Z4019,Z645,Z645⟩,(R u85 Z1482 85),(R Z2217 u123 123),(R u127 Z3253 127)⟩⟩,⟨⟨⟨Z164,Z3575,Z164,Z164⟩,⟨Z818,Z4115,Z818,Z818⟩,(R u37 (R u1 Z1666 1) 37),Z2382⟩,⟨⟨Z396,Z3762,Z396,Z396⟩,Z1022,Z1862,(R Z2646 u123 123)⟩,⟨⟨Z539,Z3941,Z539,Z539⟩,(R u120 Z1217 120),(R Z2035 u56 56),(R u120 Z2892 120)⟩,⟨⟨Z700,Z4037,Z700,Z700⟩,Z1522,Z2261,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3403,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z751,Z4059,Z751,Z751⟩,Z1549,(R u101 Z2307 101)⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨Z921,Z4141,Z921,Z921⟩,Z1754,(R u127 Z2428 127)⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u120 Z2685 120)⟩,⟨⟨Z567,Z3967,Z567,Z567⟩,(R (R Z1309 u25 25) u28 28),(R u121 Z2106 121),(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z782,Z4079,Z782,Z782⟩,(R u127 Z1583 127),Z2343⟩,⟨⟨(R Z294 u69 69),Z3668,(R Z294 u69 69),(R Z294 u69 69)⟩,Z944,Z1791,(R Z2484 u128 128)⟩,⟨⟨Z489,Z3907,Z489,Z489⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2770⟩,⟨⟨(R Z615 u92 92),Z3990,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1378,(R Z2166 u122 122),Z3158⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z805,Z4099,Z805,Z805⟩,Z1614,Z2370⟩,⟨⟨Z346,Z3721,Z346,Z346⟩,(R Z988 u81 81),Z1825,(R Z2592 u122 122)⟩,⟨⟨Z510,Z3927,Z510,Z510⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u120 Z2838 120)⟩,⟨⟨Z654,Z4023,Z654,Z654⟩,(R u85 Z1493 85),(R Z2222 u123 123),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨Z176,Z3596,Z176,Z176⟩,⟨Z822,Z4119,Z822,Z822⟩,(R u101 (R u65 Z1703 65) 101),(R Z2408 u63 63)⟩,⟨⟨Z403,Z3778,Z403,Z403⟩,(R Z1037 u92 92),Z1868,Z2657⟩,⟨⟨Z544,Z3946,Z544,Z544⟩,(R u120 Z1221 120),Z2046,(R u120 Z2901 120)⟩,⟨⟨Z718,Z4041,Z718,Z718⟩,Z1530,Z2265,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z767,Z4065,Z767,Z767⟩,Z1553,(R u101 Z2317 101)⟩,⟨⟨(R Z268 u5 5),Z3649,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z925,Z4146,Z925,Z925⟩,Z1758,(R u64 Z2443 64)⟩,⟨⟨Z469,Z3878,Z469,Z469⟩,(R u21 Z1080 21),(R u37 Z1908 37),Z2689⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3971,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1313 u25 25) u58 58),Z2135,Z3052⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3501,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z786,Z4083,Z786,Z786⟩,Z1587,Z2348⟩,⟨⟨Z305,Z3690,Z305,Z305⟩,Z967,Z1799,(R u121 Z2516 121)⟩,⟨⟨Z496,Z3911,Z496,Z496⟩,(R u21 Z1130 21),(R u101 Z1940 101),(R u120 Z2791 120)⟩,⟨⟨Z619,Z3999,Z619,Z619⟩,(R (R Z1391 u92 92) u123 123),Z2170,Z3178⟩⟩,⟨⟨⟨Z150,Z3550,Z150,Z150⟩,⟨Z810,Z4105,Z810,Z810⟩,Z1646,Z2374⟩,⟨⟨(R Z352 u69 69),Z3745,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1010 u28 28),(R Z1843 u44 44),Z2626⟩,⟨⟨Z516,Z3931,Z516,Z516⟩,Z1188,(R u101 Z2000 101),(R u120 Z2842 120)⟩,⟨⟨(R Z668 u69 69),Z4027,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1504,Z2253,(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z180,Z3609,Z180,Z180⟩,⟨Z826,Z4125,Z826,Z826⟩,Z1726,Z2413⟩,⟨⟨(R u1 Z411 1),Z3784,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1041 u92 92),(R u37 Z1875 37),Z2667⟩,⟨⟨Z548,Z3951,Z548,Z548⟩,Z1225,(R u120 Z2051 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z722,Z4045,Z722,Z722⟩,Z1537,Z2269,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z773,Z4069,Z773,Z773⟩,Z1559,Z2329⟩,⟨⟨Z285,Z3654,Z285,Z285⟩,⟨Z929,Z4152,Z929,Z929⟩,Z1763,(R Z2457 u44 44)⟩,⟨⟨Z473,Z3896,Z473,Z473⟩,(R u85 Z1103 85),(R u37 Z1912 37),Z2693⟩,⟨⟨Z596,Z3975,Z596,Z596⟩,(R (R Z1336 u92 92) u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z790,Z4087,Z790,Z790⟩,(R u127 Z1592 127),Z2359⟩,⟨⟨Z320,Z3707,Z320,Z320⟩,Z971,Z1809,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z500,Z3918,Z500,Z500⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R u120 Z2795 120)⟩,⟨⟨Z630,Z4011,Z630,Z630⟩,(R (R Z1470 u25 25) u61 61),Z2203,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z158,Z3569,Z158,Z158⟩,⟨Z814,Z4109,Z814,Z814⟩,(R Z1656 u128 128),Z2378⟩,⟨⟨Z366,Z3758,Z366,Z366⟩,(R Z1014 u28 28),Z1847,(R Z2641 u123 123)⟩,⟨⟨Z520,Z3935,Z520,Z520⟩,(R Z1206 u56 56),Z2020,(R u120 Z2886 120)⟩,⟨⟨Z693,Z4032,Z693,Z693⟩,Z1513,Z2257,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨Z184,Z3615,Z184,Z184⟩,⟨Z883,Z4130,Z883,Z883⟩,Z1732,Z2417⟩,⟨⟨(R u65 Z437 65),Z3813,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2677⟩,⟨⟨Z555,Z3956,Z555,Z555⟩,Z1229,Z2055,(R u121 Z2940 121)⟩,⟨⟨Z736,Z4051,Z736,Z736⟩,Z1541,Z2273,Z3372⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
