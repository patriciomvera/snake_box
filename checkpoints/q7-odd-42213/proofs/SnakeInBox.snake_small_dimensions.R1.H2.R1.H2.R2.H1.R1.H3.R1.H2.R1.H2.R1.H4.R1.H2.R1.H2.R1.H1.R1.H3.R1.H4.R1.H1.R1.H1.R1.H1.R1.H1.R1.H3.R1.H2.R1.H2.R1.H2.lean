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
private def s2755665 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 125906229502117) (lf 123709085573321) (lf 3424553)) (node (lf 7379454313395251101828) (lf 12819226767) (lf 68725718605909) (lf 98965710602256)) (node (lf 47830836387863) (lf 139101174472861) (lf 131407277777063) (lf 12214255651)) (node (lf 86441664369572614550798358) (lf 118211393167559) (lf 2072805) (lf 14227767363))) (node (node (lf 13221568645) (lf 127005875314855) (lf 186923151433796) (lf 3440961)) (node (lf 43433863667727) (lf 97318390276241) (lf 123709890928797) (lf 10200834072)) (node (lf 7895918115861830975622) (lf 12953575607) (lf 15638257865) (lf 117659019165736)) (node (lf 53328528793625) (lf 12101532530700077023240) (lf 8389501021) (lf 117661166649416))) (node (node (lf 13355835527) (lf 1044931881915957384) (lf 999917878962077846) (lf 3391829)) (node (lf 10134659219) (lf 103366241058964) (lf 15101321431) (lf 138548666662936)) (node (lf 972865490711134356) (lf 106115624304816) (lf 68726792429645) (lf 126455917625396)) (node (lf 123705863954589) (lf 1794255) (lf 211114555015264) (lf 123159664394326))) (node (node (lf 84122371432583) (lf 12685025453) (lf 119311307448473) (lf 3408231)) (node (lf 86321931657363) (lf 68723570860085) (lf 123710025179297) (lf 92369580261406)) (node (lf 981886983952621714) (lf 117111747322053) (lf 16040911023) (lf 136351656640566)) (node (lf 7084274890716363292816) (lf 8707854109071898083468) (lf 3490065) (lf 136354743648356)))) (node (node (node (lf 1204359) (lf 1026919682362613892) (lf 14027448465) (lf 3244331)) (node (lf 24740957921293) (lf 26941189333009) (lf 68725987057741) (lf 13087408144)) (node (lf 100615985504407) (lf 9298023808194401697948) (lf 130857454854310) (lf 14362001443)) (node (lf 105014031999119) (lf 127007083520135) (lf 1876149) (lf 15033172035))) (node (node (lf 13221798021) (lf 819750800968704134) (lf 1531274456545656852) (lf 3342661)) (node (lf 113810124972175) (lf 11879686289) (lf 121510330736797) (lf 105563317338136)) (node (lf 1261025489527685140) (lf 105015911309471) (lf 16712016101) (lf 15771959336)) (node (lf 18143888220177) (lf 119311039013001) (lf 1711436585126035516) (lf 13422649416))) (node (node (lf 1122313) (lf 1532077) (lf 136903762043093) (lf 3539285)) (node (lf 1220629) (lf 12752183462) (lf 14967070935) (lf 100066027552796)) (node (lf 1269787) (lf 106115489988768) (lf 15906676909) (lf 138550545711156)) (node (lf 123705863954577) (lf 1053962173398220994) (lf 3195139) (lf 15772336214))) (node (node (lf 110511187370119) (lf 15906218149) (lf 136904298930329) (lf 3252619)) (node (lf 86321931657349) (lf 68723839311901) (lf 1013431976446263456) (lf 10603749406)) (node (lf 103914654638235) (lf 125907571875973) (lf 16040927441) (lf 109964048269376)) (node (lf 303139) (lf 14966989007) (lf 3473689) (lf 136354877866086)))) (node (node (node (lf 1089541) (lf 56628003282983) (lf 15101206733) (lf 3391797)) (node (lf 95118293082253) (lf 11215908654132681342992) (lf 123709890978005) (lf 123154966773776)) (node (lf 118209782161559) (lf 35738356244511) (lf 1908841) (lf 16643981347)) (node (lf 8191210140627843072142) (lf 8486430125394151096454) (lf 991287) (lf 15435874371))) (node (node (lf 4765048839) (lf 10920940892388331929636) (lf 1761367) (lf 3457353)) (node (lf 82209907429036952849072136) (lf 7084346957107568115856) (lf 9298154428528259072156) (lf 116558433779736)) (node (lf 88520954929289) (lf 12819292335) (lf 16712016041) (lf 105565196386356)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 1949886) (lf 117661971955796))) (node (node (lf 40134925950983) (lf 1925307) (lf 123709622509721) (lf 3440993)) (node (lf 29139004497941) (lf 104465886920854) (lf 122609976598687) (lf 109961632350236)) (node (lf 87421711769747) (lf 1614019) (lf 139104127590605) (lf 109963377180726)) (node (lf 123705863938201) (lf 7315496973) (lf 3326211) (lf 126458870415456))) (node (node (lf 110510650499205) (lf 3288719399) (lf 9150593986187708924056) (lf 3416479)) (node (lf 117108257235077) (lf 106115557187741) (lf 1603340847951945764) (lf 117658348077086)) (node (lf 8117414157133615939724) (lf 8412670172895966150788) (lf 1071986469257216176) (lf 125357211287616)) (node (lf 55528894308389) (lf 13893165199) (lf 3490077) (lf 16912449643)))) (node (node (node (lf 4630585349) (lf 88859811120685952352403462) (lf 14027399313) (lf 3522869)) (node (lf 112710479093893) (lf 106114751783057) (lf 121510733455517) (lf 136349106503696)) (node (lf 118208171532423) (lf 106115691405471) (lf 66527500738601) (lf 105564391079976)) (node (lf 35736342749213) (lf 12101532530700077023300) (lf 2039929) (lf 16644595832))) (node (node (lf 11208302727) (lf 128104984289447) (lf 122609976533143) (lf 3293515)) (node (lf 7674638256168252850316) (lf 169328817643540) (lf 123710025195735) (lf 126454038577176)) (node (lf 119307280490633) (lf 1581121) (lf 893035) (lf 116560312827956)) (node (lf 53330676293657) (lf 1695949) (lf 8389599329) (lf 14227955796))) (node (node (lf 40133852274697) (lf 7315267629) (lf 123709622493385) (lf 3424613)) (node (lf 46732801155093) (lf 104466222637210) (lf 1843297) (lf 125354795368476)) (node (lf 120409073885339) (lf 55531042054213) (lf 16040911023) (lf 125356540198966)) (node (lf 106113677861009) (lf 14832738501) (lf 3547567) (lf 138553498501216))) (node (node (lf 92919001391241) (lf 16040468655) (lf 122060556427418) (lf 83572547584016)) (node (lf 1237015) (lf 106115557138605) (lf 1062977070777794724) (lf 136350046027806)) (node (lf 34636696870935) (lf 56630687899719) (lf 2072825) (lf 136352327729216)) (node (lf 95119098552453) (lf 53331750412361) (lf 3227941) (lf 95119098552453))))) (node (node (node (node (lf 1106053) (lf 125905692565637) (lf 14027448521) (lf 3457321)) (node (lf 7379454317793297612932) (lf 16040583343) (lf 53332555767885) (lf 100065222246416)) (node (lf 47832447000599) (lf 103915996946589) (lf 128108608413863) (lf 12885426211)) (node (lf 88521357615255) (lf 127007486189767) (lf 2072789) (lf 14228676692))) (node (node (lf 11074117765) (lf 100617059360903) (lf 1531274456545656852) (lf 3506497)) (node (lf 87420906365063) (lf 11879686313) (lf 139103322218701) (lf 92369177608216)) (node (lf 1253401) (lf 106115691307167) (lf 15638257833) (lf 123156577386536)) (node (lf 35736342749201) (lf 12101532530700077006856) (lf 8389500989) (lf 123158724870216))) (node (node (lf 11208417415) (lf 1044931881915941000) (lf 122060220711062) (lf 3424597)) (node (lf 10403094675) (lf 1499191) (lf 123710025162911) (lf 86871887822876)) (node (lf 972861642219094152) (lf 106115624304800) (lf 13429788191944845393964) (lf 12080472116)) (node (lf 106113677910169) (lf 1925327) (lf 211114555015232) (lf 125358687682646))) (node (node (lf 92918464454791) (lf 15906250925) (lf 136903762026649) (lf 3178861)) (node (lf 99516071190675) (lf 35738221977645) (lf 1013431976714764496) (lf 98966650126366)) (node (lf 1286173) (lf 125907840344261) (lf 16040714415) (lf 138550679928886)) (node (lf 8264866511433774596240) (lf 5436465223) (lf 3375385) (lf 138553766936676)))) (node (node (node (lf 1597575) (lf 1026919682631049348) (lf 123709085556937) (lf 3309867)) (node (lf 86321394720901) (lf 35737416605737) (lf 68725987057693) (lf 109960827043856)) (node (lf 118208171548823) (lf 9298010295745849426076) (lf 127558852591782) (lf 15033172003)) (node (lf 122606218043535) (lf 127008023109831) (lf 1745077) (lf 15033983072))) (node (node (lf 7231862348606289805445) (lf 1035923583082487942) (lf 1531274456545656852) (lf 3342663)) (node (lf 927837191354310790) (lf 12953460905) (lf 139103053652125) (lf 10201096216)) (node (lf 1261021641035644936) (lf 12819325111) (lf 15638241481) (lf 136350717116456)) (node (lf 35736342732825) (lf 8560262142083443769540) (lf 139104060407996) (lf 15772221512))) (node (node (lf 22541129293831) (lf 1925293) (lf 119311441764505) (lf 3359063)) (node (lf 29138736029715) (lf 12752183446) (lf 122610245099679) (lf 105563585773596)) (node (lf 17044376608787) (lf 1597507) (lf 16980484301) (lf 105565330604086)) (node (lf 123708011454623) (lf 1679437) (lf 3227907) (lf 136353804124246))) (node (node (lf 110512261111943) (lf 12684992653) (lf 136903761928345) (lf 3449251)) (node (lf 99516339658901) (lf 68723570810925) (lf 1013430876934635680) (lf 13087522846)) (node (lf 6936696433977169445004) (lf 7822338331541218279556) (lf 16040927409) (lf 116561118134336)) (node (lf 319523) (lf 14027448463) (lf 3490073) (lf 138553901154406)))) (node (node (node (lf 872488965) (lf 30239321546759) (lf 123709085556881) (lf 3424565)) (node (lf 112710479126669) (lf 106114751783081) (lf 139103322218715) (lf 125353990062096)) (node (lf 118208171532435) (lf 35738356211743) (lf 57731273498697) (lf 16912449571)) (node (lf 1318945) (lf 8486466154191170060422) (lf 843863) (lf 15436636262))) (node (node (lf 79187223900077411688054791) (lf 10920940888539839889416) (lf 1540282755446259734) (lf 3490121)) (node (lf 6493974569610265067656) (lf 1482805) (lf 1826911) (lf 117657945423896)) (node (lf 119307817394327) (lf 12819292319) (lf 15638012073) (lf 12080144436)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 1818814) (lf 123159530176596))) (node (node (lf 22541666164741) (lf 128655344124076) (lf 136903762043081) (lf 3490145)) (node (lf 46731190542357) (lf 12819341499) (lf 14967038111) (lf 116558702215196)) (node (lf 102815008792731) (lf 1630403) (lf 9298226494919463764140) (lf 116560447045686)) (node (lf 106113677893777) (lf 14027432133) (lf 3350935) (lf 15033262176))) (node (node (lf 92919001325701) (lf 11879702695) (lf 14967087323) (lf 3441021)) (node (lf 99516339626117) (lf 139101174472891) (lf 1603338648727093284) (lf 123155906297886)) (node (lf 8117414155484147122316) (lf 1630279) (lf 130857723101360) (lf 126456722931776)) (node (lf 55528088969221) (lf 16040845519) (lf 3522845) (lf 16913358972)))) (node (node (node (lf 9463472261) (lf 100617059377319) (lf 15101206673) (lf 3359031)) (node (lf 112711552966797) (lf 12953460911) (lf 139103053766813) (lf 138548129792016)) (node (lf 118209782210711) (lf 12953575611) (lf 57731139051561) (lf 11274838056)) (node (lf 53328528793629) (lf 12101424440460528091144) (lf 16712016089) (lf 16912449603))) (node (node (lf 13355786375) (lf 792726454291169416) (lf 122060287959238) (lf 3342667)) (node (lf 7674638256168252850312) (lf 169328347742228) (lf 15101321435) (lf 10201423896)) (node (lf 119307817394313) (lf 11806208975238779502624) (lf 1941739) (lf 117659824472116)) (node (lf 53330676293649) (lf 1679555) (lf 8389599297) (lf 15772319828))) (node (node (lf 40134926016521) (lf 7315234853) (lf 136904298930389) (lf 3457381)) (node (lf 46731190509573) (lf 1548349) (lf 6510321745) (lf 126454307012636)) (node (lf 837756402579759250) (lf 46734143692805) (lf 1958095) (lf 126456051843126)) (node (lf 123705863905425) (lf 15906480325) (lf 3358983) (lf 126459138850916))) (node (node (lf 110511187435657) (lf 12819226791) (lf 1810525) (lf 85771570872336)) (node (lf 17044108140563) (lf 106115557138589) (lf 1892455) (lf 138549069316126)) (node (lf 52228882915351) (lf 47833655336967) (lf 2040037) (lf 138551351017536)) (node (lf 125905692598437) (lf 53331750395977) (lf 3211559) (lf 125905692598437))))) (node (node (node (node (lf 1204357) (lf 125906229436549) (lf 15101206735) (lf 3506473)) (node (lf 1155085) (lf 1450033) (lf 68725987057749) (lf 105562780467216)) (node (lf 100615582834835) (lf 139100905906333) (lf 131407143297191) (lf 13422362659)) (node (lf 122606352326807) (lf 127008023060679) (lf 2072757) (lf 14362001475))) (node (node (lf 13221601413) (lf 127005875364007) (lf 186923151433748) (lf 3522881)) (node (lf 113809185431687) (lf 106114751766673) (lf 123709890863261) (lf 98966247473176)) (node (lf 10330320810210796666888) (lf 12953575599) (lf 136904835915977) (lf 125355600674856)) (node (lf 53328528793617) (lf 119311039013063) (lf 8389369917) (lf 125357748158536))) (node (node (lf 13355901063) (lf 10994736881380318609442) (lf 123709622509781) (lf 3473749)) (node (lf 10403111059) (lf 1396149973036613654) (lf 15101321423) (lf 92369446043676)) (node (lf 972865490711134344) (lf 869299194305052832) (lf 16980484325) (lf 15772057652)) (node (lf 123705863954585) (lf 1794243) (lf 3162371) (lf 126458199326806))) (node (node (lf 110510650499207) (lf 12684992677) (lf 136904298930377) (lf 3244397)) (node (lf 99516339626131) (lf 35738221977629) (lf 1013431976714764448) (lf 100066161770526)) (node (lf 85837127663781805736280084) (lf 112713432342661) (lf 16040960233) (lf 12885450816)) (node (lf 8265006124671624773784) (lf 7449747535) (lf 3408153) (lf 15435915366)))) (node (node (node (lf 1597587) (lf 1368103) (lf 14027432137) (lf 3178801)) (node (lf 95117487743109) (lf 26941055115281) (lf 68725718556749) (lf 116557896908816)) (node (lf 100615582834823) (lf 9298023808193998979228) (lf 1071984270166769830) (lf 15301640227)) (node (lf 122608365592719) (lf 127008023044231) (lf 991335) (lf 15301640259))) (node (node (lf 1543577607) (lf 1035927981531652230) (lf 121510330671253) (lf 3408201)) (node (lf 44531361898505) (lf 11879653521) (lf 9298167940976811344076) (lf 13087473688)) (node (lf 1261025489527685128) (lf 12819325087) (lf 15638241449) (lf 138549740404776)) (node (lf 53328528777241) (lf 7969930299079227113608) (lf 16040845503) (lf 136352864600136))) (node (node (lf 22541666164743) (lf 1532079) (lf 123709622509769) (lf 3318163)) (node (lf 46730922074131) (lf 12282282134) (lf 14967070879) (lf 10469531676)) (node (lf 32437673631771) (lf 565315) (lf 16980484269) (lf 12214362166)) (node (lf 88521223381137) (lf 5436448837) (lf 3252619) (lf 138552827412566))) (node (node (lf 84122371432581) (lf 15906349229) (lf 8265118743802991411352) (lf 3187075)) (node (lf 117108525703317) (lf 68723570810909) (lf 1876069) (lf 109961766567966)) (node (lf 8117288054694580748428) (lf 8412634141899923931268) (lf 130857723298000) (lf 117660629778496)) (node (lf 1351717) (lf 14966972615) (lf 3522841) (lf 16643981419)))) (node (node (node (lf 1409359877) (lf 56628540153895) (lf 14027432081) (lf 3473717)) (node (lf 112711552868493) (lf 97318524493969) (lf 123709890977949) (lf 126453501706256)) (node (lf 118209782145171) (lf 35738356146207) (lf 57731273498665) (lf 98967321215016)) (node (lf 18144022470681) (lf 8486466157489704943750) (lf 843831) (lf 1925187))) (node (node (lf 9597689991) (lf 10920940892388331929608) (lf 122610110881991) (lf 3162443)) (node (lf 7674566190327676371080) (lf 1387141674136010772) (lf 53332690034719) (lf 123155503644696)) (node (lf 88520954912905) (lf 12819226783) (lf 136904835670185) (lf 13087703092)) (node (lf 35736342700049) (lf 647245) (lf 15973728446) (lf 125358553464916))) (node (node (lf 40133852209157) (lf 1417261) (lf 119311441666201) (lf 3514795)) (node (lf 29138736029701) (lf 12685107355) (lf 14966972575) (lf 117658213859356)) (node (lf 120407194837147) (lf 1613893) (lf 1958119) (lf 117659958689846)) (node (lf 123705863938193) (lf 14832771277) (lf 3416479) (lf 15772418144))) (node (node (lf 110511187370117) (lf 12819243183) (lf 14832853147) (lf 3383707)) (node (lf 117108525670533) (lf 103916399665309) (lf 1603340847750348836) (lf 125354929586206)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 130857454665904) (lf 12885778496)) (node (lf 88253503491431971867082756) (lf 14966972559) (lf 3522847) (lf 138555109113976)))) (node (node (node (lf 10000343173) (lf 127005338443943) (lf 8265082710607389065360) (lf 3506487)) (node (lf 918820095555379332) (lf 11879702673) (lf 123709890928845) (lf 85772107743256)) (node (lf 118209782145159) (lf 106115691372719) (lf 15638257893) (lf 109962437656616)) (node (lf 18144022437905) (lf 99135754491495030974873608) (lf 16712007896) (lf 16913031292))) (node (node (lf 10134610055) (lf 1044931881915957412) (lf 122060287959190) (lf 3178833)) (node (lf 7674638256168252833928) (lf 1387141674136010772) (lf 123710025195679) (lf 15771828248)) (node (lf 720660063086346376) (lf 106115691421857) (lf 1958123) (lf 123157382692916)) (node (lf 88521357631633) (lf 1794253) (lf 8389402689) (lf 136353669906516))) (node (node (lf 40134926082057) (lf 7315234829) (lf 123709622493337) (lf 3506533)) (node (lf 46732801187861) (lf 35738222026805) (lf 12986944728738600452128) (lf 136349911810076)) (node (lf 981871590655615122) (lf 55531042021381) (lf 1958063) (lf 12214689846)) (node (lf 123708011454617) (lf 13758931085) (lf 3383707) (lf 15301697636))) (node (node (lf 110512261177481) (lf 11745419407) (lf 53332555817045) (lf 86871082516496)) (node (lf 17044108140551) (lf 106115557073053) (lf 13208364209916567142438) (lf 11274616867)) (node (lf 52228882882575) (lf 56629748359175) (lf 2040021) (lf 13422362691)) (node (lf 99517145063557) (lf 53331750363153) (lf 3227943) (lf 99517145063557))))) (node (node (node (node (lf 1597573) (lf 1026915284316102788) (lf 123709085573265) (lf 3162411)) (node (lf 15944059559941) (lf 35737416622121) (lf 53332555767837) (lf 9664225296)) (node (lf 118207768879251) (lf 9298023808194401697964) (lf 130857454854342) (lf 14227767331)) (node (lf 105014032031895) (lf 118210990497927) (lf 1876181) (lf 14362894422))) (node (node (lf 13221666949) (lf 127005875298439) (lf 186922681532436) (lf 3547567)) (node (lf 96217938927759) (lf 12953460909) (lf 139103322218653) (lf 100065759117336)) (node (lf 10330320810210796666888) (lf 12953575583) (lf 136904835915945) (lf 126455112319016)) (node (lf 53330676293663) (lf 128106595147913) (lf 68726792364093) (lf 126457259802696))) (node (node (lf 13356032135) (lf 1433773) (lf 119311441764553) (lf 3490133)) (node (lf 84672462880915) (lf 105015642742935) (lf 15101321375) (lf 98966515908636)) (node (lf 972865490711117960) (lf 106115624206496) (lf 15906676941) (lf 136351522422836)) (node (lf 106113677910161) (lf 1925339) (lf 3187075) (lf 14362173526))) (node (node (lf 92919001325703) (lf 11611185293) (lf 123709622395033) (lf 3482023)) (node (lf 117108525670547) (lf 68723839311925) (lf 1013431976714698912) (lf 105563719991326)) (node (lf 85837127663781805736230924) (lf 117111478853765) (lf 16040960209) (lf 13087801408)) (node (lf 8265006124671624773776) (lf 14027448519) (lf 3424537) (lf 15772467302)))) (node (node (node (lf 106662426886276) (lf 30239724216359) (lf 114912724066449) (lf 3375413)) (node (lf 112709673787525) (lf 35737416572945) (lf 68725718556701) (lf 117657408552976)) (node (lf 118207768879239) (lf 1564735) (lf 130857387475110) (lf 15435874339)) (node (lf 8191210140627843104918) (lf 7896134315035445444742) (lf 991319) (lf 15302418532))) (node (node (lf 4764803079) (lf 1384489) (lf 990910679573102740) (lf 3424585)) (node (lf 44531361882121) (lf 12953460881) (lf 8265136760400524181660) (lf 109961363914776)) (node (lf 1261025489527668744) (lf 105015642808479) (lf 16712016073) (lf 100067638165556)) (node (lf 35736342732817) (lf 8560226109437932765320) (lf 1949918) (lf 138551887888456))) (node (node (lf 40133852209159) (lf 1925295) (lf 136904298930391) (lf 3408225)) (node (lf 46732801122323) (lf 104465886920854) (lf 14967038159) (lf 13087506460)) (node (lf 50029859676187) (lf 581699) (lf 15906480301) (lf 13087719478)) (node (lf 106113677893785) (lf 6241787981) (lf 3293443) (lf 125359358771296))) (node (node (lf 92918464454789) (lf 8707709976289488437388) (lf 9150562459341049888920) (lf 3219847)) (node (lf 99516071190661) (lf 106115557187765) (lf 1603340847951945796) (lf 116558836432926)) (node (lf 8117414157133615939732) (lf 8412670170696942895236) (lf 130857723297968) (lf 123158187999296)) (node (lf 29140078370853) (lf 16040714439) (lf 3440925) (lf 16644923512)))) (node (node (node (lf 2483101701) (lf 56627600613383) (lf 15101206729) (lf 3506485)) (node (lf 95118293049477) (lf 11879702697) (lf 139103053766869) (lf 15771762704)) (node (lf 100615985488007) (lf 106115691405495) (lf 57731273269289) (lf 100066832859176)) (node (lf 18144022470673) (lf 1646665) (lf 712759) (lf 16643981379))) (node (node (lf 10134560903) (lf 10920940892388331913224) (lf 122610110881943) (lf 3244363)) (node (lf 7674638247921714299016) (lf 169328817643556) (lf 53332690001951) (lf 125354526933016)) (node (lf 119307817394325) (lf 7084410014100092207262) (lf 9150634525732254580904) (lf 109963242962996)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 15973728446) (lf 126458065109076))) (node (node (lf 22541666230281) (lf 3288703013) (lf 136903762043033) (lf 3391845)) (node (lf 46730922074117) (lf 12819325083) (lf 8265145767599913156766) (lf 123155772080156)) (node (lf 120407060603027) (lf 55530505183301) (lf 16040911055) (lf 123157516910646)) (node (lf 123708011454621) (lf 15906513101) (lf 3514795) (lf 136354475212896))) (node (node (lf 110512261111941) (lf 11879702671) (lf 14967070875) (lf 3244417)) (node (lf 7822230220957683957892) (lf 139100906021021) (lf 13134568226422339960868) (lf 126454441230366)) (node (lf 1302559) (lf 56630151028807) (lf 129757943038128) (lf 15772155968)) (node (lf 99517413531813) (lf 1712209) (lf 3178789) (lf 99517413531813)))) (node (node (node (lf 11074084997) (lf 100616656707719) (lf 1744981) (lf 3408193)) (node (lf 918828892453707908) (lf 106114751766697) (lf 139103322218709) (lf 86871619387416)) (node (lf 6715326495144419672198) (lf 106115691372703) (lf 16712016103) (lf 116559507521576)) (node (lf 35736342749209) (lf 12101532526851584983048) (lf 2072701) (lf 116561655005256))) (node (node (lf 11208351879) (lf 8560081976655523119240) (lf 118761685827734) (lf 3375445)) (node (lf 1812127763) (lf 1387141674136010772) (lf 123710025162959) (lf 136349643374616)) (node (lf 7969714099905612644488) (lf 869299194305052832) (lf 1941613) (lf 125356405981236)) (node (lf 106113677910173) (lf 1695939) (lf 8120967233) (lf 138552693194836))) (node (node (lf 79791760605864921497911300) (lf 11879686309) (lf 136903762026697) (lf 3539301)) (node (lf 46732801122309) (lf 68723839311931) (lf 123710025212113) (lf 138548935098396)) (node (lf 981886983952629915) (lf 97926090784102505085681668) (lf 16040911055) (lf 15772074038)) (node (lf 123708011454609) (lf 14832738445) (lf 3178761) (lf 15772450916))) (node (node (lf 110512261243017) (lf 16040452263) (lf 68725987057755) (lf 92368640737296)) (node (lf 30238650343447) (lf 139101174472877) (lf 131407277777095) (lf 12080021539)) (node (lf 86441664234464075638292494) (lf 98531217821735768159698950) (lf 2039989) (lf 13423370312)) (node (lf 99517413499013) (lf 12396644407632502292496) (lf 3408169) (lf 99517413499013))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3cc0ff83030581 0x3cc0fe82c08fef 0x994133816a8ff3 0xc6c19282528ff7) (w 0x195e33886568ffb 0x178c2ee864b0865 0x12dc21947ff825a 0x200e06c82b89003)) (q (w 0x192a402c4cf0875 0x19d430d48078cea 0x9fc16848098bc6 0x94c405c3310b62) (w 0x20362d582f7060a 0x5b40ba82d502c1 0x2046085843c901f 0x5460a880e502d5))) (q (q (w 0x2002409c0d10571 0x15e43a448018202 0x15fc2c287f48e93 0xc641918252902b) (w 0x118c235879e8633 0x1eb423087bc8647 0x117c35843238646 0xc8e19186bf0d5e)) (q (w 0x205e23584690f45 0x205c3eb84670f59 0x1abc23286b4902f 0x1de240bc8170d7e) (w 0x20663eb86f90396 0x59c309866b0bdd 0x19c430f42b5856a 0x207620b84e29037)))) (q (q (q (w 0x16ca309c66b0c25 0x16c240fc4d3064e 0x208e19088218aaa 0xb2a412c5350b39) (w 0x19c432048278666 0x1374211864f1053 0x194e32a86528847 0x206e19d881b0c21)) (q (w 0x10fa415c8270e95 0x19ac321482d870a 0x59c21486438bde 0x20c6261843c905f) (w 0x20ce26983870881 0xcec3108613057d 0x20de297859c906b 0x1ff241cc29f04a5))) (q (q (w 0xd84217483b8f76 0x20fe1558348907b 0x1d22420c41709d5 0x175c2f848438afe) (w 0x21162c187bc8be3 0x193431c48478af2 0x18e612283b70c16 0xd02424c21f0599)) (q (w 0xe1c007484b8556 0x213e0fb82c0909b 0x21460e18327068d 0x94a408c4d31021) (w 0x19c4308485384be 0x1e663cc800e90ab 0x12ae255854b0b55 0x191c42bc6550c2d))))) (q (q (q (q (w 0x109c42dc2bb10b3 0x115423587ca90bb 0x1eb422b87a090bf 0x199c322485f90be) (w 0x86c16748618cb6 0x2196195825290c7 0x191a433c59d0d7d 0xd4c42648698caa)) (q (w 0x1f040ee876c909b 0x21b6155824290d7 0x912437c4a309c5 0x131c274460b8c16) (w 0xf641e44871838a 0x13a427583ed08e6 0x55e0ab847890e7 0x3a43ac2ab068d))) (q (q (w 0x122c0b346eb8dd6 0x90c134856e90ef 0xaac12048798a66 0x19ac339487b8a66) (w 0x21f6254883c8ce7 0x188243fc0e9028d 0x1a7a440c6010cd6 0x19ac3174883834e)) (q (w 0x221602d86788c5f 0x430486690b95 0x18063358600910f 0x222632086710c59) (w 0x222e0aa849b08f1 0x94a446c0930169 0x13ca17bc2f7060a 0x174c2e8488f83e2)))) (q (q (q (w 0x175432084208ba3 0x17560f882308ba7 0x190624380dd0849 0x22460f8851b09e5) (w 0xe3a449c3170685 0x15d44338435074a 0x16f435487fd054e 0xfb435e804706a6)) (q (w 0x140c2cc85af0b62 0x219e2bc86c10a0a 0x167244ac5970e75 0x1cbc44a8897886a) (w 0x1da244ac5030afe 0x1d2a44cc77106b2 0x140c44b489b8b7a 0x1db419386f0912f))) (q (q (w 0xb142cb82e701fe 0x177430d830f1006 0x191c2eb86170c7e 0x1b94193889a8baf) (w 0x192c2eb87551002 0xdcc212863f0bba 0x225444b80d9090a 0x219c28285b1041a)) (q (w 0xf9c2a783c88baf 0x186e1a985750ade 0x175e28285d70b5d 0x15b2323c54f0ad9) (w 0x94c44ac57504c6 0x135c1d283c7112f 0x10d4195833308da 0x16742d785b107da)))))) (q (q (q (q (q (w 0x136420f85d7044a 0x16ba2ebc5050a06 0x154a44dc59d086a 0xe9444ec56d112a) (w 0xef41e3859d0af6 0x16bc1f684d7071e 0xf221e3c04706a6 0xe943dd82530c8e)) (q (w 0x13341c7859d0afa 0xf1c19685af07da 0x11c26c835304f6 0x140c2d884310b3e) (w 0x1ec21e3c5d70a0a 0xf1c44d86478afa 0xf1e28285030bae 0x17b22ebc6550c65))) (q (q (w 0xbf418c45ed8bb2 0x18ce0df8349068e 0x1b1a44fc3590841 0x172c00048a181a6) (w 0x22241cd45cb8b9a 0x9cc1a045cd8856 0xf5c2a948a384f6 0xe7a452c56f0aea)) (q (w 0x15c09648a78a36 0x229e02e88a69153 0x22ae39b83590e7d 0x22b63ac83590ea1) (w 0x1862457c0d90575 0x221c12245d98bb2 0x182630482448c33 0x94a31bc637076d)))) (q (q (q (w 0xbd4129488785de 0x55423c42f58606 0x12409748b1899a 0x1414281889a9167) (w 0x184433885e4916b 0x19c632b862c8c23 0x1b4245bc3d50ad9 0x195c2ff48b981a6)) (q (w 0x18c633386309177 0x36445048bd8bd2 0x17402c867e9143 0x2026404812c8cff) (w 0x245fc8290bc9 0x1f8a2e2c5c70b8a 0x171e2bd884303e2 0x17a4301c6670c05))) (q (q (w 0x1bec19985b09183 0x165c3b185051002 0xc7c1a1480186e6 0x6e40d0877b0df6) (w 0xccc37d48c38326 0x4a407c81010596 0x183c15f82db1186 0x36432585dd0bc6)) (q (w 0x183e19085b08bbb 0x1cb42e385dd1001 0x210c2cb87630442 0x177645a88670f9a) (w 0x192e21288bf0251 0x22ba400c8bf0849 0xf1c2ee486783d2 0xcfe0e3833e8bbb))))) (q (q (q (q (w 0x1b922f3c66b0bcd 0x15e42ee466b8202 0x4bc30882ba8bbb 0x230e02e812c916b) (w 0x8ca1e3c3c70f7d 0xf1a462c1f10a36 0x2e21e3c5790bba 0x215c15c45dd8122)) (q (w 0x22f409648578bd6 0x231e15480b8917b 0x1c62464c05d1189 0xf1a465c74b0442) (w 0xfb42d743c78afa 0xd4c2ce8457071e 0xf1c2828503008e 0xf1c235859c919b))) (q (q (w 0x16721e3c8cd0a06 0x9f405948cd88ae 0x234616a8306919f 0xc32443c2f9110d) (w 0x1672184c3090492 0xcac44b430d88d2 0x1d5a44bc7d504f6 0x11943e088970b2e)) (q (w 0x16bc1f6838f074a 0xd4c2ce889b0b62 0xf1c2828503008e 0x15d41eb856e8a07) (w 0x141613e80aa87af 0x81a44bc05d0469 0x123c212489b84be 0x235614d834691a7)))) (q (q (q (w 0x49a46bc0a70175 0xc0904127917e 0x22241d148d9800a 0x196633986589113) (w 0x10fa339c4b90875 0xd6421348db822a 0x237e08a879891bb 0x97e1a4825f0581)) (q (w 0xc84470c4c10b65 0x17402b868a91c7 0xbc417e825291cb 0x23a626385b291cf) (w 0xd22475c2a704a5 0x20ac37348ed854e 0xb32415c0f90202 0xeca477c045008e))) (q (q (w 0x119441b48f1882e 0x23d628f859c91e7 0x51247bc27b0455 0x23bc47b48f98072) (w 0x44421f82cd0596 0x23ee17682bc91ef 0xc7447348fd81ba 0x224a47fc3470692)) (q (w 0xa9c14d825311ce 0xa6c443489391fe 0x23b617c88ec9203 0x128c481c40b09d5) (w 0x1eae29787aa920b 0x592483c86109dd 0xa9c18c4909829e 0x13a2485c3430692))))))) (q (q (q (q (q (q (w 0x12fc274490d8986 0x1254272490f880a 0x43411549118972 0x244e16482cb04e6) (w 0xb2243fc07510fd 0x140619085b10a02 0x10a247ec61511f9 0x199c32d491590b2)) (q (w 0x51400e8140922f 0x246e23488f49233 0xb2a48ec273068d 0xc74475491f81f2) (w 0x23ae1a18349062e 0x23f4333865b1121 0x7c4333c3590cb7 0x248e18b82529243))) (q (q (w 0xb220a9c15305b1 0x111421e49258642 0x7400f82c0924f 0x24ae22881449253) (w 0x1b72429c27510a5 0x24b606480eb11a6 0x16ba46ac7fd11a9 0x1744000492f8aaa)) (q (w 0x24c602d83a28ba3 0x247618e891d0591 0x221a499c2270599 0x24d61a48347063a) (w 0xb242ae85550455 0xcc443249378b62 0x24e613f82c890cb 0x189249dc4c10879)))) (q (q (q (w 0x219416546258c4e 0x24fe20d80bc927b 0xec24a0c3210595 0x10aa4a1c4170a42) (w 0xc641a34127824e 0xbcc12949458396 0x374469494785fe 0x91c126830a9293)) (q (w 0x252e14d89468617 0x250a2fac6270be9 0x42441349438712 0x24d448088ea929b) (w 0x94c19685b291d7 0x1ebc1ac87e29203 0x8c1338206926b 0x99e01f85048047))) (q (q (w 0xe421cac3530729 0xd4c1c7439186a6 0xdc61a88370871f 0xdb21b5c35106d5) (w 0xd441b7436d86a2 0xe4e1a9839286df 0x171a282c53b0aa5 0x14e42a145538af2)) (q (w 0x8660f582188a87 0x7d21bfc34f06fd 0xd341af41f583d2 0x46608c883286bf) (w 0x21ca2e3c2a310f1 0x92c30d483386a2 0x20ae081882a8c37 0x22e7c5cf0001))))) (q (q (q (q (w 0x176c01940018b92 0x91630382448067 0xeda2e4c635076d 0x19d401943b78c76) (w 0x176e32a85e08067 0x17ca2f0c6550bd5 0x19b412245eb8c4e 0x172633685c8848b)) (q (w 0x17e2000c66f0001 0x19a42fe45f38cd2 0x173e32685ce8bf3 0x3a1dfc3bf001d) (w 0xd2c007435186a2 0xd4e1a9800e8697 0x3a1ddc3bb001d 0x1e3c00743c5878a))) (q (q (w 0x181e3bf800e8bfb 0x3a313c783001d 0x1e7400746358ece 0x19363c3800e8c77) (w 0x3a32ac74f001d 0x1ab400746698f26 0x19be3c5800e8cdb 0x3a33ac735001d)) (q (w 0x1b3c00746898d12 0x3600683c8801f 0xf22003c0070791 0x7c415d400b8016) (w 0x13de0f884f68793 0x250a356c1f1056d 0xb9c36f46cf80d2 0x2154356473585ca)))) (q (q (q (w 0x2c00687988e9f 0x13c23b3c7ef000e 0x4143cc477f8cae 0x8842854783821a) (w 0x151c208856c8f0f 0x16cc14183368f17 0x1014271478f8b5e 0x20ba3cec4c50f27)) (q (w 0x1422417c35d010e 0x21e62aa88738442 0x250e30a891709e1 0x252c4a7c325068d) (w 0xa94491494b928e 0x248e1a483430532 0xa644a8c31d068d 0xd0a4a9c923128e))) (q (q (w 0x8c0ba494b9296 0x34c21549558582 0x256645f842a92af 0x121c069895b825e) (w 0x257e42a82b892bb 0x85e10882170c31 0x94a118c20d0461 0x222a152c2a50532)) (q (w 0xc7c16546198996 0x1be4445c11b063f 0x11f421049618ec2 0x259626985b292c7) (w 0x259e19083270dc9 0x25a606680fb0251 0x10924b5c4c90ecd 0x3fc325496d9052)))))) (q (q (q (q (q (w 0x25c61c0880492df 0x1c005800d0c69 0x1741ac83a292e7 0x25de193834492eb) (w 0x25e602680fd0259 0xdb61ee802506d9 0x237a4bdc4d10881 0xd3421048df823a)) (q (w 0x25fe19985b292fb 0x150a4c0c1bf12ed 0x260e29c85c90cc6 0x18324c2c3190689) (w 0x18f2148c291048a 0x111c21e460d8b92 0x261e19085b28c7b 0x7ae0f581e90465))) (q (q (w 0x4ba4bbc1c712ed 0x1c4a4c4c05301ae 0xc841a0498b8b0a 0x25961998964931b) (w 0x1d8a4c7c5550ae9 0x15542da49918b0a 0x259e4b382ca9327 0x155429083850a0d)) (q (w 0x265e26986e4932b 0xd424ccc05d0741 0x174097499b8052 0x267e1fe83a2933b) (w 0x1c006800b0bf9 0x7cc02982369343 0x2696223882c9347 0x8da4d3c5e10251)))) (q (q (q (w 0x14324d4c12f1182 0x195c27949ab8aaa 0x6fc0b049ad8bfe 0x26c614d8252935f) (w 0x25ca4d9c11b05a1 0xf342e949738eee 0x16fc2dc877a879b 0x1faa4dbc585136b)) (q (w 0x16442c689911046 0x26464db85b90b0a 0x133c4dbc55b0b5d 0x26ee2c8874a9373) (w 0x14224dec00d06a5 0xa2c30549bf8aaa 0x894284428b850e 0x2c326460b8ab2))) (q (q (w 0x27063e4800d000e 0x1f324e1c7fd0b65 0xabc4c049c58b0a 0x1554283498185f6) (w 0x26442de8778938f 0x10341b083ac9393 0x10fc26480370ece 0xd861c389710876)) (q (w 0x20524e5c8650b65 0x24da4e4c9911392 0x27361908941023a 0x273e1d180ff1179) (w 0x15544e8c5950fd1 0x1d8425985af13a7 0x27243e5822f139a 0x18c41d149d59322))))) (q (q (q (q (w 0x162c3de49d78bd2 0x95c27849d9890a 0x16c212bc65704b2 0x276e15382598ffa) (w 0x133c3b3854f04b1 0xfdc2b985af0992 0x276c2f3865109ba 0x16d212cc7ef13a6)) (q (w 0x3fc37c84d3064e 0x274c4ec8259025a 0x27343b087ad00ba 0x1f2c4ea8815045e) (w 0x8ca12cc9c91322 0x179e10a84f31176 0xb124e9c99513a1 0xabc19f48099012))) (q (q (w 0x274e4e98760867f 0x26443e5822f139a 0xec212cc2591392 0x1a624e4c521070a) (w 0x1b743bc86f91302 0x6b40dc81a1036e 0x1e9a12cc99104b2 0x16f43d749818b2a)) (q (w 0x27362de87be9323 0x25e44b489890b95 0x9662bf825892f3 0x16ca4eac3350b65) (w 0x20a421349d9861e 0x2206440833a93bb 0x7ae0f489ad03d5 0x1dca404c0ff1011)))) (q (q (q (w 0x15f43b549ad8b2a 0x2026189880893bf 0x4924f0c4d30dd1 0x4b230ec61d0bc2) (w 0x278e11a88c19182 0x26c24f2c22b0599 0x14f42d749b1854e 0x27a62ca875093cf)) (q (w 0x16d24f5c5950f6d 0x12143b149ed8ac2 0x27c6157834893df 0x26f61c083871379) (w 0x103c4f9c3650765 0x841d549f580e2 0xdc41d540218762 0xd9420783ac8763))) (q (q (w 0x47422049f780e2 0x24c0ba49f9870e 0x27f62ae85b093f7 0x2e24ffc5bd0f99) (w 0x1db2500c29d014e 0x28c0594a038b7a 0x281e2ca8754940b 0xb224cfc059133d)) (q (w 0x15542b84a098662 0x282e264843a8ae3 0x21e20fac25b03e9 0x140c284425b8a46) (w 0xfbc1c848798a0e 0x58227fc4ff141b 0x6c04f4a0f818a 0x13a200dc0b90176)))))))) (q (q (q (q (q (q (q (w 0xf4055409f8802 0xfb41ca403d87ea 0x1ff417c825e87eb 0x3dc004808084bf) (w 0x284648c8141028a 0x5024a5c3211295 0x15544ed4a138222 0x285e01d8390942b)) (q (w 0x20c6228810b1061 0x50a2a3c5470aed 0x10f250cc2cd0072 0x15342d54a1b8222) (w 0x287e0368146943b 0xd0a510c111087d 0x51a511c8ed0ffa 0x2f2512c141006e))) (q (q (w 0xf1c2844a278122 0x245c2794a298a0e 0x24e2516c6451457 0xd644ab49398506) (w 0x28be021822a92af 0x183c49282cb1272 0x10dc1654a318642 0x11b2519c3210b66)) (q (w 0x239a51ac59d0afa 0xc9c1a185b504f2 0xd0251bc633037e 0x9cc1154a398536) (w 0x28ee20b857684e7 0x10aa0efc1df12a5 0x1004271495386b2 0x105c2744401897e)))) (q (q (q (w 0x214a51fc44d147b 0x29061a4834305ae 0xae44d3c9a70c2d 0x291627287889487) (w 0x18c4453857b0f19 0x3fc0d0812d0bd2 0xd341a781550dd2 0x17422787890e9a)) (q (w 0x115c35584530efa 0x25760d6895c948f 0x1e0402e8a470d9a 0x11243be87890d56) (w 0xd34229844f08ae 0x29264ac8128948f 0x292e06981ad090e 0x60c0aa86cd148a))) (q (q (w 0x3e41a68123023e 0x10f4062857d0f02 0x1392522c47508ee 0xb5c2d94a4d83ba) (w 0x29460e884e4949f 0x16742d7852f09fd 0x291e23b8a470876 0x47c52581550d99)) (q (w 0x1aac1a680f9018a 0x14d429383909497 0xf0422b843b0b3a 0x14d6523871b08ee) (w 0x291629a8a450d55 0xf04523c92f0721 0x294e522845308ee 0x1e045298a4b0885))))) (q (q (q (q (w 0x291422784490f12 0x25f229ac4770a6a 0x344094497d890a 0x292e2cb8784948b) (w 0xae229ac74d0a6a 0x15742da4a5390b2 0x295e2c8879694ab 0x138a29ac74d0a6a)) (q (w 0x1d3252cc417089a 0x29763cb8a5b8b22 0x297e07a8367085d 0x141a530c41b09cd) (w 0x20421c1c55f0706 0x2644074a638896 0x203e26285b48133 0x1c1a54a658ab6))) (q (q (w 0xae2533c405001a 0x29041604915922a 0x29a606e82b89483 0x1392535c3010b55) (w 0x10445334a6d8982 0xe1420b802094cf 0xec601083b094df 0x292a538c34d111d)) (q (w 0x101c2744a7388ae 0x29de2ec865e94eb 0x29e652d85790f2d 0x29ee21e83ed087d) (w 0x245253ec4490879 0x278253fc34d01ba 0x15f43cb4a8182ee 0x2a161c588049507)))) (q (q (q (w 0x29f2541ca5b1505 0x16543c84a7d899e 0x502544c92f150f 0x64c0d086ab08ae) (w 0x73c0a04a8b8186 0x1a1c056812c951b 0x5fc187834703a6 0x2b60a480ff0302)) (q (w 0x2b435584571519 0x13742de87651362 0x57c50780c31516 0x17b4242879502c2) (w 0x20a432786490bea 0x2a1a056c6e912fa 0x2b416b85b10aaa 0x2a04259879b0f12))) (q (q (w 0x1d343c287811512 0x2a0c52d87970a6a 0x2b63a6859714f2 0x57a061c79514cd) (w 0x13a443881d1149e 0x292a0a4c4690186 0x1d340a4817f8982 0x2b452d87970a6a)) (q (w 0x6060eb84e68293 0x3142d98187023d 0x1d34525893b0982 0x292a0a4c0ad0292) (w 0x14c438d4187889e 0x1d340c3814885af 0x2b652d8797015a 0x10f20a4c1c909d1)))))) (q (q (q (q (q (w 0x200a29ac43b008a 0x15fc39945f585ce 0x147c1c689c68dd3 0x2b43a685950f22) (w 0x25f620884ea815b 0x293e1a680d9084d 0x21e628f855510f1 0x2b63a680ad1495)) (q (w 0x295a525c4c1147d 0x30a056c74d015a 0x38c06340c38016 0x13042714a57820e) (w 0x8f413d834694cf 0x1e540614a79852e 0x9d42b940c3880a 0x2a0e25c84789503))) (q (q (w 0x30a545ca53084d 0xbb453f4a8d8976 0x12943cd8a7f8d9a 0x1672547c47b0946) (w 0x5fc3a64a918a62 0x1274547878082ff 0x2a3c0bf84e2951f 0x2a3e28f8a8682ff)) (q (w 0x296c3cb817f0dd1 0x11ec24a8a7e82ff 0x526263814894ff 0x15e42bd85551139) (w 0x1d3454387950a3e 0x5fe0bf8a5b0f2e 0x11e43998a7f0f01 0x2b4061857f0afa)))) (q (q (q (w 0x2b60bf8a5b0f2e 0x1e5c05685790f35 0x10440bf8a8d14b6 0x61c3a640ad82fe) (w 0x2b652d8797015a 0x1d32061c453106d 0x30c3c2817f8b2e 0x1d34547859c830f)) (q (w 0x2f244ec74d14e6 0x29ce20a8a5b8126 0x36452788bf0255 0x1e240bf8258917f) (w 0x29fe44e86ab015a 0x22fc07f89e11511 0x15f43c08a7f0e66 0x1df402e817f0f0a))) (q (q (w 0x1d3444e86ab030e 0x1d3652786e882ff 0x64c0dc83490ec9 0x200c06c82db025e) (w 0xab432485d90bda 0x18c41cd83fd0d0e 0x15f43c0874d0c8a 0xd3c1a6889d0d56)) (q (w 0x2b43c481870efa 0x2b6374817f0e36 0x1ccc45781ed0485 0x16434382ad0afe) (w 0x19242ec80ad0092 0x14c42be87810e9a 0x2274355817f0e36 0x2b652e81870efa))))) (q (q (q (q (w 0x15d20bfc55b0b61 0x8bc29b41878806 0x4fe034813e8737 0x1e6a343c32513f9) (w 0x1e242dc86e98b02 0x285415589128e37 0x2b43ca8321068e 0x1d942dd86e88e9b)) (q (w 0x1ba23a6c74d0dd3 0x1ba638d874d03ba 0x1ba6374857b0f2d 0x1e4238dc10d1431) (w 0x163c3cb859310f2 0x16fc19087648e9b 0x2b408882cb015a 0xb2a3b2c74d0f0a))) (q (q (w 0x8aa3c8c0ad0222 0x23bc1e38391104a 0x44421e843f07da 0x1e4413d80ad08ae) (w 0x1d343c287650f2e 0x1e140568111059a 0xd3421343c78e9a 0x1e3453882d68e9b)) (q (w 0x74436642d78a22 0x1d3406480dd0282 0xe7c3be474d88d2 0x7440a3887f0092) (w 0x10a21a7c34d069e 0xd361a680dd091e 0xd3436680e9069d 0x1d3408681050696)))) (q (q (q (w 0xb5c32e85d710d2 0x15e43cd84690a22 0x1ba405683c70f12 0x15f43c0857f0e66) (w 0xf1c3c484690b3a 0xd2e228893a85af 0x163c3c2834d8222 0x1e5c1e38789015a)) (q (w 0x88416642d785ae 0xf1e01d8a20869f 0x26da292c5250b39 0x17e410c46cd898a) (w 0x1ba619982d08bf3 0x2c003800d0c4d 0xcb40a947338f76 0x1294049816c82a7))) (q (q (w 0x1d361498838865b 0xecc1f7803b0729 0x10b41b847658756 0x69c33e4027804e) (w 0x6e4441442d8376 0x33c06f85d08efb 0x2c006866c8f0b 0x2a0a3c6c6bd000e)) (q (w 0x21942d847918926 0x20e60ca8a448f2b 0x21fe08884510881 0x936123824d060d) (w 0x4a42f2882911a5 0x21fe260887e860f 0x7a4441c35909e5 0x22be2c6870e913b))))))) (q (q (q (q (q (q (w 0x1c4a45fc5010455 0x15fc38885850b76 0x87c062812093c3 0x28261128a089433) (w 0x291620d81db0175 0x293e2bf858f0e21 0x1c2a52ec057025d 0x15fc38885b911c6)) (q (w 0x27843818a4f0e12 0xf1e1e3814493c3 0xd0a4c5c9e11315 0x1dfc2ff49e18386) (w 0x293e24284248eff 0x1c042bf85910e21 0x70c4c2498b9316 0x29c60d4812e930b))) (q (q (w 0x288c47688d5110d 0x21d6190887491ab 0x288e28483ef071d 0x21c20c3c55b030d) (w 0x1c0a438c467082e 0x2102381c5bf1046 0x218444f484188ce 0x29fe2ae894690c3)) (q (w 0x1c3a1f4c3e909d5 0x163c388859310f2 0x2a1e42c84249507 0x2272544c44f0b39) (w 0x15f4383489d8a36 0xaf42d184f4951b 0x192432285d9122e 0x12141ac80d912a6)))) (q (q (q (w 0x1c3438586a10e0a 0x113c22b84530e26 0x16742bc87070af6 0x1bfc0f485310afa) (w 0x7a654187091316 0xd6428d805d03d5 0x114c38686a10e0a 0x1c242ce857b08ae)) (q (w 0x7ae0f486fd1506 0xaf64c588670dfd 0xaf4350845711ed 0x197c2ec85950e02) (w 0x1c34382870f113a 0x7ac294852f0a3e 0x7a437e8a830e12 0x74453641e9951a))) (q (q (w 0xaf6083882c83d7 0x163438087030e1d 0x1c2c0f487110b22 0x16bc2aa88ae89eb) (w 0x1c240f487110982 0x13a20f4c4f51506 0x12aa27ac1db0836 0x161c1b6465f8602)) (q (w 0x291a1b6c175085e 0x1aaa350ca0b0a6a 0x62c01e42d785ae 0x9e1ec8026807b) (w 0x1b3a0c5c4550579 0xabc4bb42bd88ce 0xcb60ea832c8d57 0x25d2200c44d0801))))) (q (q (q (q (w 0x111c1b046cf8a36 0x1bf60e7889286c3 0x179a06dc0db105d 0xf3c1e645e78a2a) (w 0x11f424183b6879b 0x239444286ae879f 0x157c26285ae8dff 0x109c3c283ce8e03)) (q (w 0x13ca1e7c1e9113e 0x1fa215dc2bb14ee 0x1c0e2c784278b26 0x138a382c7df1341) (w 0x13d2383c41708b2 0x3da384c4c108a2 0x287a385c0090006 0xaac11d470d81de))) (q (q (w 0x163c2c887548e1f 0x1d842cb87ca8e23 0x6c436147138e22 0x69433d41b18cfa) (w 0x13920d2c1b10336 0x130422141b187d2 0x104425284e687d3 0xdc01d8440905f)) (q (w 0x22161c2867290cf 0x22762098407000d 0x22be080819f0259 0x171210bc1e9042d) (w 0x7a400045c583d2 0x17460f485d08003 0x173a2e5c1e90b95 0x7a430445cf83d2)))) (q (q (q (w 0x9160f482448c13 0xa2a31cc1e90c71 0x7a4148428b83d2 0x23960f489788523) (w 0x135a0f4c1e90f09 0xfdc2bb478588e6 0x1afc22587ca92eb 0x112423186b292ef)) (q (w 0x115c358444992ee 0x3a43cc44638f62 0x1124231497781c2 0x7c439044638b32) (w 0x17142ef49798f86 0x2c337405f80be 0x177e3ea800d000e 0x262e2a5840d0ad9))) (q (q (w 0xe624d0c5d1076d 0xd1250fc3f906ea 0x45421e434583a6 0x191448b888e948f) (w 0x16c2536c95306b2 0x7c11e4a7f94fe 0x344369401f8482 0x11442754a8381b2)) (q (w 0x2340594a8d83ba 0x13e2152c06d054a 0xb9453442038406 0x3c4230842e94d3) (w 0xc843af436786ce 0x28a2547c59708c3 0x1f22549c53d0a3e 0x2a4c3ea844f151e)))))) (q (q (q (q (q (w 0x16442304a8f91ea 0x1f22230ca8f0fde 0x14742844a8f8b1e 0x2a560f882369527) (w 0x1f5454bc4c113cd 0x2a6e08882cc9533 0x51a54ec5930f91 0x1d7a54fc1450182)) (q (w 0x11843f383210b2a 0x2a860ce812e88c3 0xb1610a80ff0589 0x16c2551c0d90255) (w 0xb2a230c4610a7a 0x23e2517c2c9145e 0x106c2b648f98086 0x14f451487d5154b))) (q (q (w 0x4440a24a298a76 0x14ec29e8aa4954f 0x1184127824b0562 0x2aa62df87d4954b) (w 0x1ddc51487ef154a 0x93c230824b0562 0x11842df87768497 0x147c3f782b19532)) (q (w 0x147c3f78a8f0496 0x131c3ea424b8496 0x12842734337866e 0x2a66291824a9453) (w 0x1fba439c53d10e5 0x2a642844aa58b7e 0x1fba555c53d008e 0x10d454c82b10b3a)))) (q (q (q (w 0xf0c555838f13ce 0x14f454c850c8563 0xf0c11c85068787 0x16c211cc24b0a7a) (w 0x140c3f785bf066e 0x1ddc128824f0a7a 0x148443989e708c2 0x142412582390562)) (q (w 0x14f411c82b10a42 0x11842de87768473 0x1fca125c5790fe6 0xd64447424f8af2) (w 0x93e242824e84a3 0x11843bb824b1549 0xac619988e88497 0x2a3a19bca971539))) (q (q (w 0xcdc3ea43c3952e 0x8e611c87e70496 0x15ba125c0470721 0xcde11c853b0a7a) (w 0x23dc3af44358a3e 0x1f2406c86bd0b2a 0x14c4394859314da 0x1f9c19b85110f56)) (q (w 0x1d143dd824f086a 0xcdc2bf857d0b36 0x1af451087c8849f 0x1b3c1b983790ebe) (w 0x16c2eb839d0bce 0x223c0f886970cba 0xd6439483f70836 0x14f43d585310ae6))))) (q (q (q (q (w 0xcdc28882390a76 0x166c3a284350fce 0x1f542be87bb0afe 0x1f7a11cc337049e) (w 0x8e619b82390a52 0xe62127c0d912bd 0xe4219bc4ef0ce2 0xd644ad40418082)) (q (w 0x10d6190891e873b 0x13ba230c4610eed 0x26820fac4f303ea 0x120421045038196) (w 0x173c145450d86b2 0xffe30683fe8a77 0x2aa411c83c30fdd 0x8e611c87ef08c2))) (q (q (w 0x84e30482130b95 0x264a1e1c4a714d5 0x37c2e5446189a6 0xfc13e822a8a7b) (w 0x70437483330322 0x131c530460d898e 0xccc2da46978392 0x86235ec555098e)) (q (w 0x866119823704e2 0x5aa367c0431249 0xb0401181d71482 0x1ca611c84ed05f6) (w 0x1d160df81d70de5 0xafa3afc3210685 0xeda3bbc1f105ca 0xc041a1437586ea)))) (q (q (q (w 0x1b023d5c327037e 0x1bca3ddc6a50b0a 0x24f23e4c757129a 0x105c1d547d58472) (w 0xa2c19d47df8a42 0x1f9e18189548517 0x1cc22fcc5f90c11 0x25043b147ef8b7e)) (q (w 0xc5c18e82528fe7 0x862439c2390596 0xa2430442198bf6 0x105c29583aa8bf7) (w 0x14744e348e988ce 0x24f60e88840923f 0x257e36483010e95 0x21923cac2390f29))) (q (q (w 0x120431b48658472 0x219416849a1891a 0xa3614685fa938f 0x18222fdc2e1056d) (w 0x28f2188c311062a 0x261c3b8431588ce 0x155454949e78eb2 0xdec028839e9483)) (q (w 0x1f263e486b494d7 0x8e40ee825f0685 0x1ff611c87fc94db 0x2032129c23904a5) (w 0x8e4419480d8472 0xc6611c83189067 0x2292319c2390c65 0x8e417b48a58472))))))))) (q (q (q (q (q (q (q (q (w 0xbd611c82f485ef 0x239a443c239110d 0x8e447f48e78472 0x242e11c890a91ff) (w 0x214a475c23911d5 0x8e44a248538472 0x251e11c8946928b 0x1a480c2391201)) (q (w 0x8e449140078472 0x2e11c800a9247 0x276a006c2390019 0x8e44e149db8472) (w 0x97e11c825e9387 0x23524d8c2391361 0x8e450a48d58472 0x252e11c894a942b))) (q (q (w 0x26f2449c2391125 0x8e44e549bd8472 0x28de11c8a369397 0x1bf20efc23903bd) (w 0x8e43a646fd8472 0x227611c889c8e9b 0xa924c2c2391309 0x8e453f42a58472)) (q (w 0x19d600386748473 0x29fe003800d0ca9 0x18ea547c1c914c1 0x2c3344a93801a) (w 0x240254bc007001a 0x239a19ac5b3066a 0xc841a383430526 0x227a54ec1d71533)))) (q (q (q (w 0x165c38b4aa59052 0xd2417e87fc9553 0x1b0a555c2ab068e 0x1d163a286d70396) (w 0x19d6006800b0ce9 0xd1a556c0670459 0xbfc17987fd0e9a 0x1d32557c1dd107e)) (q (w 0x2ac61a48343062e 0xbcc4a3874d12a1 0x60c50c474d9562 0xb2c12982d90592) (w 0xae045802a92a3 0x2866003800b1525 0x2a4e35a80d90e79 0x1a92558c5930e4d))) (q (q (w 0x2286450869d01ba 0x1f9a559c5bb0d51 0xbd442747e78b12 0x19e2427c33110ca) (w 0x72c3724ab58346 0xcbc1948252956f 0xa4c14f89508653 0xd0214fc3210682)) (q (w 0x254619082ab0472 0x3a55cc3ef0b5d 0x2aee003800d0016 0x1a7407280f30cd9) (w 0x3e44b3882a957b 0x7744a5482b8202 0x259e0058a7e9297 0x1d5a53fc31704a5))))) (q (q (q (q (w 0xc7453f4ab7956e 0x4fe233813e863b 0x35e06680d70ba1 0x8f253fc40509cd) (w 0x224a55fc01f0416 0x73c54c4ac183ae 0x4240e281409533 0x149c511850a8213)) (q (w 0x1b7406986be838b 0x288e06282d88a17 0x2192561c4651049 0x2b16164823b04c2) (w 0x43408285790c75 0x102c1b283ac958f 0x164c43c87409593 0x2b3624a87669597))) (q (q (w 0x1d9a0a9c15304a5 0x2b3e26284bb094a 0x192a568c41b09d5 0x2b4e36e850b0356) (w 0xb0256ac4691521 0x192a56bc0eb05ea 0x12940064ad9890a 0x275c0964adb892a)) (q (w 0x29860ea8a6093af 0x1c0a56ec28305ed 0x15fc2c7876104b6 0x11ec4304adf8b2e) (w 0x2b362528acc90c3 0x2b8625d84c50ecd 0x1d1a571c5a109dd 0x15744524ae59596)))) (q (q (q (w 0x2b92452c8e705fa 0x1d8256fc58f15be 0x6d434c4ae78b2e 0x102e205876695d3) (w 0x29a20e2c2210389 0x16f43fa485990b2 0x2bae208876694d3 0x1792197c32f05a1)) (q (w 0x1a62576c129049e 0x6543254aef833a 0x10342bb4af1891e 0x2bd625d876695e7) (w 0x28f257bc5970d4d 0x164c35c4a3d88ca 0x4a257dc87915f3 0x164c3d34afd833e))) (q (q (w 0x2c062c9877295ff 0x2bb6080819f15d9 0x290a581c30f0675 0x165c3b14b058202) (w 0x2c26293859c960f 0x164c585c5970eb5 0x1faa587c879161b 0x75c5554b118b26)) (q (w 0x2c4e473883e9557 0x2c560e788e70691 0x2c4a4bac53f12e9 0xa4c1a34b13839e) (w 0x1f42149cb13064a 0x2c5e43c8b138b26 0x20fe0e788a5107d 0x1d9a149c1cf0525)))))) (q (q (q (q (q (w 0x1c0a58cc4930946 0x205c4824b1b925e 0x20e258ec7d70f5a 0x2084381483990ae) (w 0x2c862c087e0963f 0x1d32591c2b10ec1 0x11a4274429f853e 0x2bf60808afc964b)) (q (w 0x2172593c46b106d 0x109242ec1f106b2 0x1f6a42dc1f110b6 0x276a594c51f0a52) (w 0x6dc454456b8ad6 0x6de0db8a5c9153 0x228e16488a3145d 0xbdc182855d0f29))) (q (q (w 0xdc61b883ae860b 0x276e410854d10c9 0x29763ab84650ea1 0x1e62595c6110255) (w 0x289c18e4b2d80d2 0x2cbe42a83c8944f 0x34003800b0c0d 0x40c0808ab69663)) (q (w 0x2afe10d8abe956f 0x2c82308c611057d 0x2cd606c8b3390ba 0x1e5259bca530849) (w 0x1e543894b398a9a 0x147c29087ac9677 0x1534130856e967b 0x2cee21885551676)))) (q (q (q (w 0x2cb214ec29d11ad 0x2ce42d548d780ea 0x1d9c13d84730452 0x141c4c585090712) (w 0x15544108b3b0706 0x56423c4383925e 0x15e41c187ac8713 0x14542784383967a)) (q (w 0x13c62b2879488e7 0xe0e1c185790e05 0x1caa4c5c1ab0dad 0x15342784b2d8af2) (w 0x2ce62c986da89e3 0xfdc29f8373066d 0xcde2ba856f1356 0xf3a59dc3290321))) (q (q (w 0x175c4348a1f14d6 0x22421e7c3590a36 0x1e5c1e783590cba 0xfb428343cf8fda) (w 0x5643b3855714fe 0x5bc2a6860b04a6 0x129c18284ab0b56 0x37418286dc8aaf)) (q (w 0x13c42d5460b90ba 0x129c06485570c16 0x1b741e787d703a2 0x217406c86bf01ba) (w 0x1cac590870315ce 0xe0e1c185790e8e 0xf3e02b81b51351 0x1392112c225065d))))) (q (q (q (q (w 0x1894581432f95ea 0x155e0f782b689e3 0x2212305c47702c1 0x13242214885889a) (w 0x223e28a888e9123 0x54a128c51b04a1 0xb0c415415385ea 0xa960ec82a49057)) (q (w 0x4ba452c3011149 0x1d824d4c1b500b2 0x1c0c2bc859704b6 0xe0e2c285790706) (w 0x63a50fc1ab0251 0x9c1d6418f82aa 0x6c41974027828e 0x2c64262809e865f))) (q (q (w 0x1f5c3d68b1d065e 0x6cc0dc869c865f 0x2c0e3a785fe95eb 0x1b2245cc8b90d5d) (w 0x37436d4b1d81ba 0x2cfe2c78382967b 0x1c2a5a0c00d0dd5 0x7c445a4b4383a2)) (q (w 0xc840bf48b580ba 0x2d160e988fe82ff 0x2d1e04580f502e9 0x1cca0c8c0a90321) (w 0x1e1a5a4c4930946 0x71629381c5008a 0x8f400f82690415 0x9d613a8252803f)))) (q (q (q (w 0x1e62293c26504a5 0xa3c11b40e781ce 0x600082188f0f 0x12aa10cc1570019) (w 0x40c3354b4b860a 0x2d3626a85ae8cd7 0x135e1dc83bd09ad 0x1d3a051c0a30169)) (q (w 0x10444b34b4f85b6 0xbfc3fe823892cf 0x2d462c687728473 0x2d4e34a83fd0f4d) (w 0x2d5634c80590f59 0xf225a6c55b1699 0x184409749a7934e 0x2d6617280d116af))) (q (q (w 0x209245ec8bd0741 0x29dc15f445f88be 0x2d762c787d696b7 0x22ba5afc4bb125d) (w 0x2d863d688af80ba 0x5ca5b1c1031485 0x7c45ac4173935e 0x15ec3e749af8356)) (q (w 0x2d962c8875296b3 0x1ef25b3c5930f6d 0x2cfc2c1858f0af2 0x2dae208873296d3) (w 0x1e1a44ac89510c9 0x9ac00d478780b6 0x1ec1d6401b8172 0x2dbe41087e496db))))))) (q (q (q (q (q (q (w 0x1a08bc11705a1 0xeda201c403081a 0x89c08b4b718796 0x89e11082c8822f) (w 0x2b5c14a88cf0475 0x1e40e6808b03fa 0x1304226843a852b 0x1d741908b6e96e7)) (q (w 0x2dd62df877496df 0x1f4c5bbc4c1125d 0x1f943e38b6f16ea 0x1f963f288790fda) (w 0x14c45174b6f8b1a 0xc84307859d1272 0x15e43f885bd0eea 0xd6448389529273))) (q (q (w 0x14e4242857b0fba 0x15e43f8453981b2 0x15ec3ee45398a72 0x114c29c87a88fbb) (w 0x1d742be87b91272 0x144c3ee453989f6 0x13ec49c84530f52 0x13fa29cc75d0a72)) (q (w 0x16bc21d853511e6 0x1ea622784c10b3a 0x1f4c29c857f0e85 0x1f1c5b787ed0f52) (w 0x111421d45398fca 0x14e629c86ba8e87 0x4442df89410ee9 0x1ee62bc87ed0eba)))) (q (q (q (w 0x4443dc834b0fa5 0x16343f6434b8eba 0x16f43ba47b98f52 0x1f4c3f881111282) (w 0x1f9429c834b0f72 0x4a21a5c7c70eba 0xb644d8453981b2 0x83c109475d8682)) (q (w 0x251417789b0841f 0x2b8a109c8ed1216 0xbbe1ac889f0a36 0x1dd606e8a531291) (w 0x31416a816902b5 0x124c40e41698306 0xb5629a83908307 0x60c3dcc3c10d41))) (q (q (w 0x1f762c687c48f8f 0x1f1e59f87c7125e 0x1a843f2c5790f95 0xf0459f87c70306) (w 0x160c5b487b08307 0x138c20b87b90306 0x16343db41838926 0x6d40cf867c8d43)) (q (w 0x1b9c0ce86848f73 0xbfc50e46e78f72 0x1f2c1c1884685ff 0x1f1e42b81248707) (w 0x1ec240ec4bb130d 0x215e5b4858311c6 0x1744628271046d 0x218c4a3427183e2))))) (q (q (q (q (w 0xd64277433d867a 0x23b61f7857290c7 0x290a14fc8e3053d 0xa7c16d833d01f2) (w 0x64c06985850e76 0x1acc54e874d0daa 0xa7e42b8b3f11c6 0x2cfc06c85850e75)) (q (w 0xf242c087c2867b 0x1c842f28855167e 0xf223a6cb3f0e76 0x77c34749079286) (w 0x1d34097805703bf 0x1acc19e829f0e42 0x1d3642b8b3f0b0a 0xf0c36a81a903bd))) (q (q (w 0x1d3442b8b3f0d66 0x14642a287c283bf 0x1f0c4bc89068787 0xf0c0bf89c10aa2) (w 0xcf414f8721103a 0x2cfc2c2873b0d66 0x1f940ef853f10ae 0x5fe4718857167e)) (q (w 0x27e22684bf013d 0x2a5c1a889bd0fbd 0x1134005800d000e 0x5fe4a5817e83bf) (w 0xa7e4e08b3f0e65 0x20607b8081028d 0x41c040890f000d 0x11440ee8a11021e)))) (q (q (q (w 0x20624984a70946 0x12e40d88b6b1519 0x3de0ee845109ca 0x2a342bc859115d5) (w 0x114427284b90362 0x6c40bf896703ba 0x114427284b9151a 0x206040833d83ba)) (q (w 0x341e1c3530875 0x101c26f889d0016 0x137e24984a308a2 0x11440ee84c109d1) (w 0x107c26f80808a8b 0x20219ec545067a 0x127c5a484bf14ea 0x20619e845103ba))) (q (q (w 0xcf4040858301ed 0x104454640818b0a 0x206557808081ef 0x2dca19ec4b90305) (w 0x241404f8007137a 0x774228833d0102 0x130c0e58a3e8103 0x137e24c88b0893f)) (q (w 0x141e2af838b0a0d 0xd4608e811506a1 0x2f22a8c2ed1025 0x2902399c4190552) (w 0x155a3a6c91f008e 0x220411b455785d6 0x2d9a409c28f00b6 0x215e3d8881d90f2)))))) (q (q (q (q (q (w 0x8ac38d8b4311f1 0x2b5416582cd04f6 0x21e447b471b88d2 0x48c40e84630f62) (w 0x48c40e84631522 0x22062278a90903b 0x19d2436c53110d9 0x220a44ec4cf0992)) (q (w 0x13042d748b194ee 0x241e1bb8398920b 0x110a29ec0cf0a79 0xf9c1c849398722) (w 0x240e24e89029287 0x110a4a2c0d910b9 0x13044934949823e 0x250c0e5890c9297))) (q (q (w 0x259e21e843b023e 0x1392508c3d509c9 0x294e25c8a3f8922 0x16d2374c11b0dd1) (w 0xe444b383ef0642 0x17455143ef8982 0xd0c429834892cf 0x29de0d0853894eb)) (q (w 0x2a3640f8987023d 0x1fd254ec4b90a69 0x87c11d4aa396d2 0x1b3e36789408477) (w 0x2abe07180ef0c99 0x1932424c10d1091 0x1932571c105021a 0x28a030c06d00c2)))) (q (q (q (w 0xbb43ba40a380ca 0x2bae14c88e68eeb 0x2312265c4cb0879 0x1a460c05d1182) (w 0x25f25a1c4a90932 0x3140b5497d893a 0x34447d4b498182 0x2d9e23a816091f7)) (q (w 0x5d25b5c2e1041d 0xaea468c16d11a2 0x12e421e42bb83e2 0x1f7e1c287de96df) (w 0x2bca590c5791641 0xe040034af38a9e 0x129404c49bd937a 0x76c5684099877a))) (q (q (w 0x2dd602e895c95a3 0x2272141c28304a5 0x74c4f8489d87ae 0x10ec29a8a0c93e3) (w 0x113c48284c111ea 0x15d41368282941b 0x220a141c2d30aee 0x2dee48b8b7983da)) (q (w 0xc2c5174b7d90da 0xabc5a2834116ff 0x1cea5a2c32110f2 0x1dfc4d14ae595ca) (w 0x134c51b41f383e6 0x285428f889c8eff 0x1d0228fc555125e 0x1d1c572851f0b2a))))) (q (q (q (q (w 0x2274518872e913b 0x1d1c572851f045e 0x1641fe89ce913b 0x263428986810e5e) (w 0x1ce439b88ab13e2 0x15f422988a50e7e 0x2a44155857b0a62 0x1cf40d0889d0e2a)) (q (w 0x1d043bf86e30f52 0x1a063a38ae50a3e 0x15ac371c94f1629 0x1a9422b81cf0b3a) (w 0x1a0657287470d02 0x2092371c1cf0dc5 0x1245be489d88a6 0x1a944ab895d0c8a))) (q (q (w 0x2a443a084570a26 0x1cfc39b88ab0a3e 0x1cf4245857b113a 0x1ce434086c70f52) (w 0x1cfe3a387490afa 0x115c47b85950e5d 0x1d044558b750d4a 0x1a04363851f0af6)) (q (w 0x1ce41cb873f0e2a 0x1d1c3d4873d0afa 0x147c06187368a3f 0x239a28fcae50e8e) (w 0x18cc0df890b0536 0x23fc57589228c67 0x1a9622788f48d03 0x1cba292c4650a49)))) (q (q (q (w 0x16343a046c78b22 0x151e20685468e2b 0x172a397c2d51415 0x10ea39bc055009e) (w 0x115450d47398896 0x247c3a6838e8e7f 0x1d061f38804871f 0xa640e380a70035)) (q (w 0x22ae4de84408037 0x16ba1a2c2af0689 0x1474283490b899e 0x110c099843a9247) (w 0xe8c017837e929f 0x454166437f8732 0x76415780bc92bb 0x12e425f86749347))) (q (q (w 0xa0614080aa939f 0x190250dc57d0e8d 0x262320c64f1052 0x2660e8800501d2) (w 0x9601283dd06d5 0x9d6169826104e9 0x29ec21f83a7142d 0x28e20780a286d7)) (q (w 0x1cec35980d10da9 0x6600c835e874f 0x3ee07d80fd0b95 0x1b0a1afc5bd0f81) (w 0x43449943dd833e 0x1ac459f86b2881f 0x1ef459f87ca9267 0x29c60688a70942f)))))))) (q (q (q (q (q (q (q (w 0x1d9a572c4c114c1 0xe0a575c491093a 0x4445714b158af2 0xa9612482a495c7) (w 0x151a5bac4a714c1 0x11343ef45478a56 0xa0e13a82828fbf 0x2afa1e3c10d078d)) (q (w 0x205c1974abf848e 0xaee28a82ba865f 0xc1a1e7c28f079d 0xfbc1c9430781a6) (w 0x2d413b80aa8727 0x21941644277817a 0x205e50a898e87df 0x248c442836303bd))) (q (q (w 0x19520efc4fb0fbe 0x1c123efc3531442 0xf82442c411080a 0x24e204dc09b0a9e) (w 0xb2249cc009022a 0x163c3b6431d863a 0x43c3374a218ef2 0x3bc1604b7d820e)) (q (w 0x28e04980a29703 0x1c6a528c49514a1 0x22e4325471b9236 0x22e63578163091e) (w 0x2bfa48dc1cb0dd9 0x21e44c04aff90f2 0x163c57f87ac9707 0x4040ca88b8970b)))) (q (q (q (w 0x22e60918b3f0f5e 0x24362618a111219 0x1e4a508cb690f89 0x12f451f4793897e) (w 0x13941ea84e8947f 0x164c44087cc89cb 0xb5616a843a970f 0x2c225c3cb870e59)) (q (w 0x7145834b09889e 0x1fac5618b090f9a 0x1cb20e2c72d170e 0x165c3e648819102) (w 0x2e1c3f5834f0ec6 0x71639681c51102 0x9a440c51b1529 0x1ebc2928075072a))) (q (q (w 0x21a40868ac711ba 0x1ddc2cb86170ec6 0x1f8c3d487cd038a 0x129436f80dd0af6) (w 0x131425d8a1909d6 0x2492013c4691086 0x434280891d0456 0x8bc013877b160e)) (q (w 0x16743d487cd038a 0xb22013c7bf08d2 0x1d8c18786030462 0x1ddc2cb88350c2a) (w 0x1dec06e828f0e6a 0x76c0ee86df0d36 0x9a118c19303a2 0x1f8c28882310822))))) (q (q (q (q (w 0x28642bd859d0aa6 0x210c0e284c50976 0x1efc3d487cd08d2 0x16742b48b24804f) (w 0x144411884690b5e 0x15ec2ce85530fc6 0x1f342348843038a 0x9e20f80270f52)) (q (w 0x9c118c57d0f7d 0x165c38d8762804f 0x15f43d487cd0566 0xec2013c0271086) (w 0x1f8a1d8c3ab07b2 0x25144214501928a 0x9c36081c50f5e 0x23cc2bd82310fc6))) (q (q (w 0x55424a8478804f 0x7162c8876282ab 0x163c3e682318222 0x154e2c787f48a4b) (w 0x16ca2b4c9b50fb1 0xe4059469b899a 0x1cd601f82a90122 0x154e2a988791621)) (q (w 0xe52421c3df0171 0x154c3e643958a42 0xeb620183ac9433 0x149454ac57f0fe9) (w 0x15a42a987cd1276 0x26d454a4525952a 0x1f3422885248ad3 0x14962b487d90aa6)))) (q (q (q (w 0x149454a85910fe5 0x2a542a987cd0462 0x149606e82ba8463 0xffa109c2130de1) (w 0x1f021ffc481091a 0x32411782590e52 0x34c36a80d90e76 0x16ec3e545698eda)) (q (w 0x1ca64a2873b0afe 0x27123f9c57f0f95 0x1ca64a2873b0e52 0x23ac3aa80ff0425) (w 0x17b4097812b0326 0x1ca43b688dd0c92 0x1cec12c87c100ba 0x1ca42b44213928a))) (q (q (w 0xe4433942138426 0x26dc33a45698cea 0x113c4e784e3092a 0x12c2394cacb0e76) (w 0x167c2cc83c11436 0x113c4e784e30e92 0x1ca63948acb0e76 0x19d454e86a50ad1)) (q (w 0x15a6565873b089e 0xb5233ac72911e6 0x113c35287298982 0x19d41dc8acb0e76) (w 0x10142b4467591e6 0x15a633a84170822 0x15a439e85bd0e91 0x147e2cc851f0e62)))))) (q (q (q (q (q (w 0x15a61dc83c10959 0x1fba33ac091118d 0x147c3a388210642 0x163c5bb873a8d4b) (w 0x147c3a386a50e7a 0x1a9628f87470e2a 0x2502012c02504dd 0x24c05c47158222)) (q (w 0x147c36387468e63 0xe4116451f8d4a 0x1b1e02a83a28d4b 0x10ba39dc7650f15) (w 0xfc402043d387a6 0xce42dc886a8083 0x23543f985850462 0x10be2628a7e87e3))) (q (q (w 0x152c2d582750ae5 0x1c044e084110946 0x1f144108b5f0aaa 0x235428f473d8b1a) (w 0xc9c16286f08e8f 0x208c3ee42c5861e 0x147a3a4c5910eaa 0x161428f4765910e)) (q (w 0x105c29088168b0b 0x15c30e82c48fdf 0x1f32162c3210eaa 0x16fc3e085bb0e7a) (w 0xae230ec7490eda 0x1cf606e82e51036 0x294a3f9c2130f61 0x121c3df4817888a)))) (q (q (q (w 0x221e267896a9037 0x434307827f117d 0xc844a082c90b3a 0x11ac57f885e8c1f) (w 0x14c4307446b8b32 0x1e9c4f4846b0b3a 0x11ae593846b11ea 0x21ec436827b0a4d)) (q (w 0xd2416982830752 0x14bc1558825068e 0xe9c07f82c48a4f 0x1c8437887550f8a) (w 0x21e41908b0d0d1e 0xbf419381a50566 0xd2414184190ffa 0x114c293852f068e))) (q (q (w 0x16543a94283906e 0x21e451782c58f6e 0x121406c8b36874f 0xb6c1798a19074e) (w 0xa6c4d8831b0686 0x114c2be85270506 0x6844b74283906e 0xa0a14dc48501b2)) (q (w 0x1bb2141c74708d6 0x21d43a8829b103e 0x1ebc26c8531146a 0xbce2be879f0af2) (w 0x21e41a1c321145d 0xbcc5c18751123a 0xd0e185834285e7 0x1d1c141846b05e5))))) (q (q (q (q (w 0xbce2bc87ae8507 0x1abc2cc8323106d 0xe9e41b86ae8647 0x224c3af88230685) (w 0x149c1598af70687 0xe9c22986b31266 0xa0c3578323083e 0x23c2141c74708d6)) (q (w 0x105c41983f50076 0xec451e88f50647 0x14bc20b84eb0af6 0x1f421d3ca3d0982) (w 0xe9e1d388f50b2a 0x119422985970f81 0x2e143d043a7874e 0x23d44c04465889e))) (q (q (w 0x15f41d387a308ca 0x21e45bf43a78506 0x224c3af88750642 0xd0a232c7510af2) (w 0xec21a1c5270af2 0x15ec27584c10646 0x297420b8a3d0fde 0x119429783430eae)) (q (w 0x1d1c15983a70afa 0x7c447d42838506 0x154417943438e3a 0x15f4469879e874f) (w 0x185c43485790f5e 0x26321d3c0d1074e 0xa6c3a88abf11ce 0xaac159879f0af6)))) (q (q (q (w 0x14c42bc87af0f46 0x75c0df86ed0afa 0x246a0dfc3a70da2 0x1e7c3d0846d1172) (w 0x22b45a2868a874f 0x1e9c44781b70b2a 0x185c43c89170bc2 0x1e8c3d283430c2a)) (q (w 0xacc1d3844f0af6 0x3642cf81bf0e3a 0x1e921a1c57d0f3e 0x6dc2bd85e5165e) (w 0x75c0e987a30d16 0x1e7c06c83430da2 0xd0e0df871d0afa 0x1e9c2ca8a310ea1))) (q (q (w 0xa0c0df834311ea 0x1c820dfc2f308d6 0x71c34142f39552 0x192c2f6866b036e) (w 0x165c2428a4f0c92 0x1f121a1c19301b2 0x11962ca83a790f2 0x17b62cb85278eaa)) (q (w 0x192c0eb848f0d91 0x3641a18ab70eae 0x286429385ed0ea6 0x30c14185790326) (w 0x30c1794343837e 0x1b82179c1bf0686 0x2b6407c8101063e 0x1c7c391872101b2))))))) (q (q (q (q (q (q (w 0xce44158ad88687 0xc7c07c83068bdb 0xc1e0c986f30e8a 0x1f3c1838101134d) (w 0xc1e06c81930bda 0x10d42f6c0d915b1 0xc1e0c983070f82 0x3e4080831f0ddd)) (q (w 0x10d60c989a6863f 0xb6c19088231145 0x22a42f288550d5a 0x34436981d30d1a) (w 0x1ec43d9831f086a 0x28641a183070f6a 0xbcc2ce88f308a6 0x6fc2bc852f0326))) (q (q (w 0xbce2be857b0506 0xea42b385c70a09 0x82c4364307881a 0x78a18fc00300d6) (w 0x261c47382cb030a 0x1ac116898d0642 0xeba0c2cac300fa 0x141418f83f507b6)) (q (w 0x61443682691386 0xc1c00f857504fe 0x209444e852f0556 0x78a00fc8790af6) (w 0xd0420188e70d36 0x61620c87fd0416 0x1d543d8829b0f81 0xd041938b0d0de2)))) (q (q (q (w 0x21b40c28265131a 0x15dc2b783a90aba 0x28642bd8879003e 0x117c44e88250af2) (w 0x14bc1798ac30556 0xacc141846b037e 0x227457d86b2803f 0x165c51886a6830b)) (q (w 0x20dc22986b310f2 0x7c35781850d5e 0x15fc28f401f88d6 0x55200fc01f030b) (w 0x55c4264155897a 0x132421e41578992 0x82e24e883c837f 0x99612987fd05b1))) (q (q (w 0x82141c4c11395 0x12c2010c521070a 0xe0425f84010e86 0x1f72179c3b90782) (w 0xa9c57943078b1e 0xd0e2c7861c863f 0x2b221c2c58f0d65 0x119c03a88f1072a)) (q (w 0xd961b283b90006 0x28ea1cac58f0da9 0x163c4e043a98a56 0xf6e2c68668875f) (w 0xb3e01c8037059d 0x4541a883530755 0x13041e14351823a 0x236c5b789bc8757))))) (q (q (q (q (w 0x29621fac44d022a 0x116410544018972 0xe4e1c987428417 0xd1a201c58d0f4d) (w 0xa744a344358642 0x117e11886c0853b 0x1b4a25ec1ff1701 0x9ca282c4850916)) (q (w 0x171e1a0884b142a 0x2492325c58f0f81 0x171e19086cf0b8e 0x140a335cb690f81) (w 0x2074358450381aa 0x63e266818e8d07 0x1da2013c0270fb1 0x13363b8876b128a))) (q (q (w 0x123c06981ab12b5 0x229c06b837481a7 0x96428f40d794d6 0xdd65b3816a84b3) (w 0x1a266c4cd0d51 0x196a345c4a5092a 0x184457e465b83e2 0x1abe229859c8c23)) (q (w 0x20b2368c8cd0d81 0xe5c00f435186a2 0x1bb617382b88da7 0x1d0e359830d0f81) (w 0x2daa2c5c58b0a3d 0x1d1616180ad05d6 0x25ea3afcaa50c59 0x5cc0ba479f8216)))) (q (q (q (w 0x1c741ac871e82e7 0x1e963f987c28e3b 0x1f763b7844f0ed9 0x1cb23f9c55f1215) (w 0x114c3d748258b7a 0x2cac1e4482b9432 0x20ce06a8053105b 0x1d12416c05d1059)) (q (w 0x68441688c10196 0x1d162f2874f01fe 0x20b607f81a11491 0x68441987451185) (w 0x2ae416a474581fe 0x20ce260843b8876 0x138c27481d10961 0x10f241ec3c10772))) (q (q (w 0x234c2a941138226 0x21e4558487b967e 0x80e1318202913b 0x121406c867f12b5) (w 0x1c7428f8b450e46 0x15f42bf87a90e3e 0x1cb40c9889d0e42 0x14bc1908579068e)) (q (w 0x15ac2948725003e 0xbee17d851e8a53 0x14a614d85290e2d 0x1b1406e82ed1229) (w 0x121429486a30dc6 0x15ac2cd88330e46 0x15e4396839710f2 0x207c370857f0a3e)))))) (q (q (q (q (q (w 0x1c942be871f06b2 0x19fa294c01f0af6 0xa6c4ad8717168a 0x233435181a101b2) (w 0x14a45068723090a 0x1c7c39286e106b2 0x15f42bd881f0a3e 0x1cb400f83970afe)) (q (w 0x227439045298af2 0x1caa294c5290aff 0x14da2cdc5290b22 0xe2c30d85730a92) (w 0xabc52d438b87ce 0x8e4451453783a6 0x1cac2dc872d1042 0x19fe38b83210a52))) (q (q (w 0x19fa0c8c4d50321 0x163439344d58b36 0x1c5c19089930b37 0x163c39084c10b22) (w 0x135439185290e56 0xe061c0879e89ab 0x1774059803b1285 0x15fa059c0410122)) (q (w 0x1044437457f8f52 0x135626a87188cff 0x1cac48285550b35 0x16ec26a459b8afe) (w 0x2da42cd87208d47 0x15fc39586a30e5a 0x1c8c2df84d48aff 0x2a042d844d58afe)))) (q (q (q (w 0x1354596459b8aba 0x1cac2948719104a 0x13562bf872309aa 0x147a19ac4d30669) (w 0x132439740eb81d6 0x1d042a245298782 0xc0e181851e8aff 0x147a0ffc1ff0a3d)) (q (w 0x1fdc28f41f783ee 0xbe617c851e8d47 0x147a160c2c10a3d 0x1fe428f415182a2) (w 0x3ce079851e8d8b 0x147a072c0e50a3d 0x3bc28f40e381c6 0x16262c4851e81df))) (q (q (w 0x147a0fec1fd0a3d 0x81428f42018402 0x8261598208840b 0x147a184c2b30611) (w 0xbd428f46e1902a 0x1c5e494851e85eb 0xc2a38cc92d0a3d 0x97c28f430b8566)) (q (w 0x1c764aa851e84bf 0x93238fca570a3d 0x1c3428f424d8566 0x1c2e159870a8e1b) (w 0x2a4a391ca6d0a3d 0xacc45047258566 0x1cae55e851e8e4f 0x147a0a9c1530a3d))))) (q (q (q (q (w 0x213c28f472d8fce 0x1d0656b851e8e5f 0x234214ac2950a3d 0xacc38d479f8566) (w 0x8c6118851e8567 0x147a38dcb810a3d 0x2abc28f445f88be 0xfc61f8851e8fcf)) (q (w 0x1f2a25ec4bd0a3d 0x1144294451f8c3a 0x6260c482808fef 0xafa140c70b1449) (w 0x16453841ef83de 0x20562bd87c28ff3 0x123c30b886912ae 0x20963d887cd0aa2))) (q (q (w 0x224c1ac865b0da9 0x1f0c2988721003e 0x15f40c286830af6 0x21ac3a487cb0e86) (w 0x5fc3e683390246 0x1c5a046838f82 0x1cbc11347438016 0x17dc0a585c4844f)) (q (w 0x21ae0eb86dc909f 0x13aa44ec47502bd 0x113456689110816 0x6c3b2409f813e) (w 0x102e4ce87ac8037 0x2982073ca5f01cd 0x16a2450c4bb092a 0x25c22d4c4ef0cb2)))) (q (q (q (w 0x2da45344659888e 0x22a62608706914f 0x127424886590019 0xd4c5b948b99152) (w 0x22e432c800b000e 0x12764548491093a 0x1d1a454c1c1105d 0x20844f548b983b2)) (q (w 0x13242d7483b9076 0x234643c89ea917f 0x1b722a9cb3f0aa5 0x208c3f44395872a) (w 0x16243f048d38b26 0x163c469876091ab 0xdd61ba817491d7 0x23ac3b087150f95))) (q (q (w 0x90c556823c91d7 0xf0425881b091eb 0xf5452641b18772 0xeea258c4c10a8a) (w 0x25022a2c0e901c2 0x1a0c293490b95c6 0x1ec2293c76d09b2 0x6143d0857d1242)) (q (w 0x1b542bc87cd11e6 0x1c84234814703a2 0x1e8240ac81515aa 0x245c12888f391e6) (w 0x15ec3e187770c2a 0x3c43f386d50f62 0x1c8440a80c901d2 0x3c6001852715aa)))))))))) (q (q (q (q (q (q (w 0x68c409830f126d 0x1f34378897905ce 0x15e408481850eda 0x7400184690d06) (w 0x15ec00280610d1e 0x1d43d0851709b2 0x1f1407880730e42 0xd642f3401d90f2)) (q (w 0x15f40c287b112f2 0x21e43e2801d0eaa 0x1e8403987210092 0x3c42bd87c300ea) (w 0x2b8c2be82b2803b 0x21e43e285950eaa 0x1f2c0c287cb003a 0x1863b6835f003b))) (q (q (w 0x184078c7e50f99 0x7b451588fc80c3 0x7c43683590a26 0x1843e588790f8a) (w 0xace4a080608213 0x1cc0848a990da9 0x1f343e182b315c6 0x15f458a857b0f62)) (q (w 0x4263e58061030a 0x245c27981ed10d9 0xd6428989530c8a 0xace24288790f8a) (w 0x20fa293c57b0f95 0x29e447a45e78556 0x191409d891716f2 0x1b5406e842b0566)))) (q (q (q (w 0xfc415585310bce 0x217c24283590a26 0x743e0812308c6 0x1f143e1859f00c2) (w 0x149c54887cb10f2 0x1f32030c1090f96 0x1f2c03081098af2 0xd643af893080c3)) (q (w 0x1f0c28b813b87fa 0x21e43e2857b003e 0x15f434787b10a0a 0x743e081cf03b2) (w 0x280c3e580610e42 0x3c6078801d0f82 0xace2d882750add 0x743e08b1513fd))) (q (q (w 0x1db40788746803b 0x191c3e540f1803a 0x1f0c4bc866687e3 0x1c842bc857b0f9a) (w 0x18407883f1003e 0x1863e5801d0eda 0x21e43e286fd140d 0x1b543e5801d0eda)) (q (w 0x3c630e806180c2 0x1b521f8c84b1145 0x15f451a8aab104a 0xe5c35981850a62) (w 0x15f43d244638af2 0x1acc2bd84630e42 0x3c430e87cb003e 0x1ff442544638eda))))) (q (q (q (q (w 0x179e2c887568a4f 0x1d82333c58d0fa1 0x29c42146838b2a 0x71c3b2801b0532) (w 0xbe01785d08037 0x26a2053c4a913f5 0x3cc0ba429981b2 0x2a741c846fd8116)) (q (w 0x21e41e0844f0ce6 0x12ac2cd82f68ce7 0x20122cdc40d0a96 0x2b742d54721937a) (w 0x129e253890511c2 0xf0a2d3c5a70855 0x21bc006800b000e 0xcf420b84c11372))) (q (q (w 0x1c044e843c3889a 0x118a3afc5910af2 0x1d9a3b6c33916d2 0x13044e144b98972) (w 0x1db43af8b1905fe 0xb023afc5910af2 0x144c516476d83fa 0xb223d8c95306b2)) (q (w 0xc8455947cd8e5e 0x1f9e28988628fcb 0xe8c1cc8015005d 0xbe4f78752802b) (w 0x1416282881b0dbd 0x14e06a805316ad 0xe7a36fc0d91485 0x2016028839f8062)))) (q (q (q (w 0x182409c1db1081 0xec21f47498e92 0x6143eb403b8286 0x6142c887d6902b) (w 0x50c088881b8eae 0x90c26a482581de 0xd1c098843e8487 0x158c2b082790722)) (q (w 0xbe43b287fd0b62 0x9e6412871700ea 0x1d1c09982cb0bcd 0x1ff422b87d70267) (w 0x1ff4099456385f2 0x115c3eb8563097a 0x16ca099c74904f2 0x4cc0ee84c104be))) (q (q (w 0x1d1a099c74901de 0x242c2f3425f83ba 0x97c40a813304be 0x97e51c82648267) (w 0x4cc001890b1035 0x158e15584d484f3 0x219a40ac89b0691 0x114408781450982)) (q (w 0x1d24099827903ba 0x9e60e787468267 0x191240dc5b90265 0xbe425e482596f6) (w 0x816102871a897b 0x206c41fc5850461 0x210e38686989037 0x1eb442f884d087d)))))) (q (q (q (q (w 0x1e62431c799021e 0x4ea433c107021e 0x27f43b2413b8a36 0x1352436c2f90ffa) (w 0x1db4437c7e10276 0x212c1034205840a 0x57c2c482490636 0x2a9446a415f8e3e)) (q (w 0x64c25984dd0c9e 0x1614118848507fa 0x1ef43a388b90d32 0x21ba103c1850b16) (w 0x81c4e181f70402 0x4dc34c84850582 0x16143a388b90462 0x217c0c2858b0f7a))) (q (q (w 0x4de099881b10da 0x1c62103c485107d 0x57a118c64f1052 0x9e44338799037e) (w 0x57e0c287470386 0x1eb426484390759 0xa410289c30286 0xb040af84bd0e2e)) (q (w 0x1a642c587bd040e 0x1e62014c1851172 0x61401480ef01c6 0xc00488628053) (w 0x12cc11884dc82bf 0x1ff412f42058882 0x1fa43d887e10402 0x57c1fe8205071a)))) (q (q (q (w 0x1a640c9883f03da 0x43c0df815d1172 0x4dc014800904f2 0x21b42c587bd040e) (w 0x1d1c06481c30266 0x57e40d8749030a 0x16c2e6835911a9 0xdcc023870f09aa)) (q (w 0x32408783fd040a 0x20fc09a815f10c6 0xc45c86990326 0x81c09b80290012) (w 0x4cc436858b0f7a 0x206c3a481850e8e 0x4dc014810f0076 0x1d24099881b10da))) (q (q (w 0xee44385ae8053 0x43e16081c31029 0xb040fb82ab1309 0x4cc2c4810e8267) (w 0x12f418c89e0821f 0x163c014410f821e 0xd0419087128267 0x1d9a09bc4311362)) (w 0x16c426b847707e6 0x4dc18d82d90b66 0xa42188185021e 0x43e43681330e46))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,402911604467305548626650698080924291088388),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(10,8296317647994327530687072294838290),(12,11953868503918762827785),(13,547232368628052522425602154548),(14,963854440950579265),(15,16711688264),(16,8523368657784785150085),(17,125355601207437),(18,584371778990724007074964283556),(19,138555176222816),(20,106113140441140),(21,59243416400319521383055493),(23,9298113876332685008950),(25,124824173590529663033212935),(29,1117023563901665400),(30,122607224676495),(32,126457260597391),(41,18135842833758628912242693),(47,178283314408939000453610389508),(48,117658012811350),(64,1139534415212847257),(76,8301958157964865118341),(77,8117504253867792375965),(79,74961702819324609671962744),(81,61964864567030738534408327),(83,64382863906313925882445969),(86,1491011),(89,569512871704852527901645709457),(97,16711868617),(105,37782068115730203068801032),(107,245448422574926069058695310666755232196014489836134421),(109,250091696365714678103039680517),(113,84122639949876),(114,86321663205428),(115,5030582340612753309935096401281144),(117,86321931657268),(119,84122639835188),(120,14362550358),(121,86321663090740),(123,8302025743298578620569),(125,14647012049144898576388),(132,136903559970902),(135,106113140949044),(137,999917878961758355),(139,1040435979809448071),(140,972895730502197383),(147,227806659411078104409348145160),(157,30528956027997586175893521),(159,68009493665100585403318407),(164,1013428677374107793),(168,56825417196149820548546612),(169,783720903834050612),(170,123709756268701),(171,66499000721093323551645828),(180,103914654621847),(185,4462669912998103529001676059066508),(191,139103321989303),(192,8302034753246813757597),(193,1139534415682822360),(194,2039860),(195,127557242003632),(196,927846536733384838),(197,1040449724912705683),(199,8080529676185585819798),(200,7637807818416556523665),(210,711654512695975969),(216,76170628643448888942133404),(219,10330613552982870097937),(223,120411020517526),(226,138550679928953),(239,1040457423105220809),(244,15089819494550180372486),(245,8302025743849005228185),(247,11363464594522804396052),(249,32644834507252272698957829),(250,881501563393400291938766487556),(251,95119098552372),(254,92919806599220),(255,95118829854772),(257,8560320682279919001733),(260,1026913085091250229),(261,1013427027905683604),(263,2150098843603716459575852614696964),(265,64681257979041852273532953),(267,2150190453584585897409895756611588),(268,8191345273908451582099),(274,1040432130981879958),(275,8523220013704891498548),(284,16980123837),(285,6752301057431852613767),(289,1044931881580167208),(290,1751958533056086060),(293,1035941177416278183),(294,1135012671898640437),(295,1878047777884643353),(296,13134536690777708732457),(297,12483674284),(299,1878058225996537901),(300,436896446344929305),(301,15503646889),(306,869298093853868186),(307,113260906135695),(312,732891939054826197901163962393),(313,1035925232349929606),(314,12819341489),(315,515045321926098099812703469702),(320,65289816399338940839026741),(321,123709488029868),(325,8194885793539350070424046468931616),(326,14610298719827592028177),(328,32038895664264827462058000),(329,106114214764697),(330,6235706646177697013812),(332,84627943648315083336130577),(333,37782510914143669815861273),(334,626460531142316860569103245448),(335,9335034403677772824780),(338,7121222419309793493125),(344,15100993695),(345,130857723297981),(346,227799103071321209012989624332),(349,3800484180133484503060),(350,1040455222470844551),(352,103365100077108),(354,126458065764436),(359,104465886683271),(362,8486502191785355886792),(363,548888),(375,107606942294677603507314729),(377,9298172441277165543580),(378,103915527053364),(379,139100905914525),(380,106115557072948),(381,106115556941876),(383,139102986444973),(385,103915459944500),(386,139100905988253),(387,15436791929),(388,1135012671898484789),(389,1135011021691519029),(390,136904768757913),(392,14610298723676822274079),(394,1013431975439237273),(398,106115154411686),(399,1044947826982265005),(401,4706088548475564387357162179453088),(404,105015642783903),(406,8301958157414907936913),(407,76473708396327772757753880),(410,14429814943),(411,4827787959669286061660499127902276),(414,1139534415481471191),(415,869299194304913553),(417,1753209),(418,869299194304897169),(421,7181353014),(422,123709488029849),(423,127005875314838),(424,574474001664461020513143545988),(425,109411205955716),(431,1008923972664475713),(432,9150553451591300604024),(434,8301998716202987495557),(435,990909029500002437),(437,8597218685024631701641),(438,544758907139040309621623595156),(439,1026937276696404100),(440,4706083592785844875715963922743428),(442,465521675725584822268471689356),(447,6653437518339196800118881595760708),(448,7969961827575354613913),(449,139104865665144),(450,117657945710616),(452,999920078253678749),(453,41210895622624905686661880343103381672),(455,1040457422366949576),(456,1035941177416278150),(457,313097166607874624240494194893600303759494),(458,136353804419100),(461,9150634525732254580777),(462,250091696365773224897927086088),(463,99135754459967082723344391),(467,136903559790678),(468,1062975421241958576),(469,8302007728896109232260),(471,981902380337037433),(472,574473095154568256077478568134),(475,15053020595190753755202),(477,112709740839044),(479,113809252466820),(481,139103322169545),(482,120406322233476),(483,7969961814378463568007),(484,1387164214124421140),(486,229253879308365),(487,31434469571377318393446417),(489,8117540287063730528404),(491,130857454641328),(493,1035908187637710969),(494,5829873724570430832665),(500,123709488152726),(503,12282331302),(504,1035934029919518903),(506,8302003219252859297939),(511,2535563672762438451610998977085456),(512,1013430877136019657),(513,126457259958344),(517,693321382779867144933582512148),(519,127005875183751),(529,240188780772708476631948460052),(531,136354877866071),(534,711647912471830561),(535,123709823770784),(538,106115154444448),(541,1035949974583173320),(548,977398225181523992),(559,138546787024920),(560,127008022970527),(561,14362001472),(562,136903559659575),(565,136902150922312),(569,13134568225872583925796),(590,123709488275657),(591,1013428127148810399),(595,1139540463198068893),(597,139101979771037),(600,8302007728900069138585),(604,74961702855361106359713912),(613,986407080079646870),(614,564564738362135384879714967593),(618,1376296),(623,120410818732189),(626,1013431976446238880),(632,15975740591099454292000),(634,1013431976445812881),(635,107598382910851808959569961),(639,1076488417469587590),(640,623990693146725068796143673369),(641,2150158270771006118239077379776518),(642,1135023664799686749),(643,127558852731087),(645,9150287705672744869909),(646,12544348975607361216585),(655,16644751446),(658,31133566480222945857052701),(659,106115489956009),(660,1035948325315731656),(666,122060287959175),(667,7674768878700193783944),(668,10330559516384881221654),(669,2150098845719447346883892655210500),(670,14647097636781151133702),(673,1639378441399271468),(674,923324245542609030),(675,125907840344240),(680,1387177408263856153),(681,8322211925),(683,1387177408263987241),(689,12953460776),(692,1135030266232471759),(693,15637946545),(696,1062977070912110768),(703,8302007728900203356313),(706,2072628),(708,1876020),(709,1744948),(717,139101979877533),(723,102763306844201000429395988),(724,37782916828106975731023932),(738,1751936540138848260),(739,12953551031),(740,14352044320389790793794),(741,1787965337157812228),(743,1823994134176776196),(744,1842008532686258180),(745,229254349103172),(746,89464348029142593159110694),(747,3514697),(748,3547445),(749,3514641),(750,62870636653085369849487502),(751,1008926177124515936),(752,3514649),(755,123157517115488),(757,3547421),(758,37782510914142568894898198),(760,3514653),(761,3252517),(762,11363757346092111798297),(764,262474118076966323544475885574),(765,1387177408666705956),(766,1026900988382969956),(768,3449129),(769,3481897),(771,900800198816596040),(772,1783483730447679532),(773,1004404982089474194),(774,69521536486925448300961942),(775,9187451432342023110809),(776,215421214094072904975223300116),(777,3449141),(780,1139531116677685405),(781,8781695134059420057773),(782,14362288214),(786,3547457),(787,954843394345042004),(791,3449161),(792,3481929),(793,12953313437),(794,864771401797632064),(795,14610298737421724516418),(796,262470492037476332793191841836),(797,1134987379439861884),(798,999917329072070806),(800,1589824000480419869),(801,2793757),(803,136903559659604),(805,123159664599136),(806,963850593599782998),(809,3514721),(810,819735405523927094),(811,3416421),(812,118211795869897),(813,309515538334565630801816657949),(815,139101979811997),(819,126458870571104),(820,1035908187637710950),(821,139103255052384),(822,684627416702812184),(823,1008886589873487968),(824,2924873),(825,1121520016971981000),(826,7674624745370176069774),(831,1139534415682797773),(832,869295344135151761),(833,136351656640615),(835,1581231),(836,657604719426961424),(837,1013431426018943109),(843,123709823377553),(845,14698397855),(848,126458065264724),(849,95118292983860),(850,1035927981531652233),(853,106115489849489),(854,1387164214594281513),(855,136904768676041),(862,127008694001823),(866,846769649215381556),(867,99135754491495030840303621),(870,1843407),(871,12953510023),(872,9298280537014607511576),(873,16711753921),(879,3136216737647471829014),(880,8322482228),(881,106114684526745),(883,864777999537676313),(884,118209782268063),(885,711649014467035166),(886,1387177409069359124),(894,66497856775238581174181940),(895,900803498021822473),(896,15503990991),(897,16644882519),(898,1026940575633997924),(899,1013431976714739913),(900,123709487784081),(901,954848892909838389),(902,7969714099905276977204),(904,14362787961),(905,16644751542),(906,118210453495961),(909,846766900167876660),(910,564567155770944674382266662964),(912,8043753311868269723849),(914,8264825944947502260245),(915,702645110458195989),(916,8486515702584237998280),(917,5608481308422950846488),(918,66497303408946816979468340),(919,7047480487808127369268),(920,62871706577752443885592718),(921,7416370328337436999816),(922,6383325638612743233671),(923,14647043593583743614985),(924,999917329072046233),(925,38552277399015948238422725936553730244),(926,25692072022792769380810781),(927,999917328266616985),(928,783716505653289012),(929,981897982155931678),(930,20771337619650504671431755893536186393),(931,12953321524),(934,15504023687),(935,1878056573977665577),(942,106115624304794),(943,139103321989175),(946,106115557081140),(947,1117012568181407864),(954,68725181423645),(955,93091014645392451370721300),(958,711652310518341665),(959,118210453299357),(961,9150409303414520447096),(962,8265145769249180598430),(963,89464347903048400192700433),(965,1071984270032773325),(966,981897982155882520),(967,999904682876256414),(968,1139534415481462938),(969,1013430876934693071),(970,15973408940),(972,1116972980930379896),(974,123709823844559),(975,5111711971772292256281481385705525),(978,68916667879307815548166169),(980,16711950551),(981,139101174227101),(984,31133566511757490439618580),(988,711647910324084761),(989,83571205636120),(995,18135842793220184280825864),(996,1008859096713248792),(998,6752269530584723914804),(1002,12282331286),(1006,9187455935386055524416),(1007,65289927048272686871511094),(1010,7047480478460130828312),(1011,13134568225872584286281),(1015,127008694149313),(1017,15503909071),(1019,8486515704233505390745),(1020,10330505473189151449105),(1021,6383316631413488566420),(1022,12953575596),(1023,28412966809682178847457288),(1024,154487558414356),(1025,1387155418501259289),(1026,99135754459967082857816071),(1027,3383639),(1028,19647073881740212246355976),(1029,12282355862),(1030,9335115471767653818518),(1031,130856984895678),(1032,118761685508249),(1033,1013430875927552145),(1035,1013430327111753888),(1036,9150310206077084893214),(1038,1121512867729973332),(1039,14429986975),(1040,1892542),(1041,15503728823),(1042,12581422609389813669961),(1043,12282224790),(1044,3416405),(1045,1135044009858662472),(1046,240188176051467677345383653396),(1047,1013431975707672733),(1048,123709487833241),(1049,1035951623850614984),(1050,160950945671151468505186172948),(1051,16711876809),(1052,18135842788718783878053908),(1053,954869235418038327),(1054,623989790068512244248981659801),(1056,1013430875927609497),(1057,614083547383455033781020688400),(1058,139104864895060),(1059,16979525716),(1060,100616656593031),(1062,968384434159108228),(1063,88556251396616849887117316),(1064,106114684543129),(1065,105015844151461),(1066,3416373),(1067,136903560691796),(1068,1535774206540029981),(1069,3726656680787848798228),(1070,3726625148993387438100),(1071,977365239832690760),(1072,1607906569784827977),(1074,12819292332),(1075,9150553418602596302968),(1076,3514709),(1077,9150598476589773553692),(1080,123708548309145),(1081,106115154411670),(1082,106115154387104),(1083,703187724824897537175839735820),(1084,2040039),(1085,1531271707766267924),(1086,7969952819276588228756),(1087,1013428126947401881),(1088,89464237222577361335427080),(1089,13134550210373489336356),(1090,1026944424730042468),(1091,1117015317564457080),(1092,12581147876616525348872),(1093,118210453495967),(1094,62871706505693199774892168),(1095,13134545706772720951337),(1096,120410953269398),(1097,106115154313373),(1098,1071984268623208631),(1099,89464347903039054343880729),(1100,8412616123095850721344),(1102,995397782834741403),(1103,1531279404817883209),(1104,123709756252305),(1106,8560316177031829520541),(1107,1116958684795822145),(1108,1013431975707664541),(1109,67103426741923787264565398),(1110,8412616117598292582454),(1111,84628017435291377369079833),(1112,11400556267444791484452),(1113,1261083214357930004),(1114,30528070408617470642561044),(1115,1071986469257322701),(1117,2924841),(1118,257515709381291294091886379016),(1119,15973703895),(1120,250085952787394322802864758806),(1121,10330505466592283009046),(1122,89464237222577360865640456),(1123,7674624745369370738828),(1124,89464237222577360865640473),(1125,8523260544995784310824),(1126,136904768675993),(1127,53199193175658590463164552),(1128,136903425425463),(1129,1116998822741868631),(1131,9150490368207477612664),(1132,963857191877664901),(1133,972895730301067411),(1134,1531279404348022804),(1135,9150553435095270719608),(1136,15101255870),(1137,123709488111799),(1138,983009019136208714960300400665),(1139,106115557081245),(1140,8449622206189340754073),(1141,1116998820728602678),(1142,1062963875161890992),(1143,13356163207),(1144,8560302678878136598664),(1145,1121520016635379784),(1147,8486475169635688054937),(1148,972869339471618183),(1149,11363757328497979400217),(1151,869295345208918173),(1152,122057469034655),(1153,8302007727800557576352),(1155,99135754595081671299113028),(1156,703177750965524787600768081940),(1158,8302007728900068868255),(1159,1013428677844263072),(1160,8302021240249377882269),(1161,8486358058452787724441),(1163,3481957),(1164,972865490711134341),(1167,15504023750),(1168,37782658488106155097006109),(1169,127008962699471),(1170,12953510054),(1171,1013431976379195542),(1173,8302003195060381991048),(1175,1892574),(1176,99135754491495030840434705),(1178,9298185943824139460677),(1180,69521425950597087592112275),(1181,123709555400854),(1182,1013430875927584921),(1183,8301827554674377588872),(1184,12953510038),(1186,3726625148993387438105),(1188,549710364511243523566135820422),(1189,123709488275606),(1190,12282224793),(1191,999917328065110169),(1192,139101174423721),(1193,12544240884268099248148),(1195,102762421323924269040902169),(1196,1265562078530797588),(1197,27808430103891370167140360),(1198,118209782268051),(1199,9334903781686459678748),(1200,9150553440590747844638),(1201,1531277205727518788),(1202,14429905055),(1203,84627943648308485461057558),(1204,10330559504839942021139),(1206,229254349103124),(1208,118761685901513),(1209,981897982156210240),(1210,127555160875089),(1211,9150292209824074612856),(1214,1013428677710028960),(1215,14899667103),(1217,37480722203628425615786028),(1219,14899749047),(1220,10330559509787811454981),(1221,8264843959344669401113),(1223,127558852673712),(1224,1135017063770292289),(1225,15503966398),(1226,15503909065),(1227,1004420926617862174),(1228,99135754491495030974652441),(1229,108312969494662),(1231,99135754568056224505602065),(1232,119688268305299409180672066),(1233,7674714813513627435144),(1234,1040449725718405270),(1236,10330505479785952739345),(1237,127558852591782),(1238,126456722620471),(1239,30527775260712291088408584),(1241,968378385771577503),(1242,138551350992993),(1243,1818831),(1244,1761487),(1245,105565331071040),(1246,981902929958609095),(1247,15571148966),(1249,14899749036),(1251,100616858026134),(1252,8523368657784785150088),(1253,14899667116),(1254,1135023660840157249),(1256,136354877866039),(1257,1117010918578241656),(1258,14899601567),(1259,257515709381282286892631638024),(1260,1818687),(1261,139104127606967),(1262,229253879201812),(1263,136902083248192),(1265,257506036793998641153001570312),(1266,8486326528306989678726),(1267,1026942767542566966),(1270,127008492732591),(1272,106115489833105),(1273,70125667467949770584162437),(1274,8560262140434175893637),(1275,7969916788280344584325),(1276,8191327264457543311495),(1280,7674633752569565028492),(1282,53198639737299335484866695),(1284,15503646895),(1285,120411020517574),(1286,136904298913992),(1287,981886983952621719),(1288,139103657705574),(1289,7969961814378463568020),(1290,15503728817),(1291,1139547059529613432),(1292,16913186940),(1294,139102986404013),(1295,10330469431197724491796),(1296,136353804714048),(1297,855787295843999891),(1299,4219219100147671792618166002262152),(1300,8302034749398522790045),(1303,1035932380182200488),(1305,119311441600695),(1307,122058743996573),(1308,106115624304815),(1309,1062977070509400240),(1311,8302021240249243664543),(1312,15504023718),(1313,2213847997219260776468),(1314,8301827550826086908040),(1315,999917878961954963),(1316,27808430103891370167156756),(1317,123709488177312),(1320,8302034752697594519705),(1322,14899724463),(1324,1013431976714756297),(1327,8117540287063193264261),(1328,1013431976714281105),(1329,118211795476633),(1330,15101190334),(1331,1013430876934693072),(1332,1135043453593067585),(1335,70126220946839223790018693),(1337,7563957791726800871560),(1338,869298094659117216),(1339,84628386424209449347653654),(1341,118761685901462),(1342,1121514519011123350),(1345,954848886466486293),(1346,127008090284239),(1347,169880721203220),(1348,136904768757975),(1349,382843355748802580),(1350,67103315957841915404238982),(1351,1013431976714297489),(1352,16711876777),(1355,1035947774888738918),(1357,118209782268057),(1359,972865490711109768),(1360,10330316306611035054088),(1361,136347764326487),(1362,1878056576125411401),(1363,7969961814378463568008),(1370,5608458752490387791896),(1373,981897982155915292),(1376,123708011634845),(1378,6973693511513893273736),(1382,9150598491985956544632),(1383,9150598493086474805368),(1384,1013430876934185105),(1385,5030423864941480082096185101459478),(1386,136904298537113),(1389,1013431426018943123),(1391,11342110772),(1392,1117016417612955768),(1393,824242854582845526),(1394,1013430876867109009),(1395,136351656640599),(1396,9150233644881338966041),(1397,9150598491986426708088),(1398,215427258907669953401432776724),(1399,9150233644879191466009),(1400,37782067949077225378332692),(1401,1044947826982125741),(1402,702645111263600673),(1404,126454038454296),(1408,126456722808896),(1409,1337624618693206057),(1410,26296350424615404213313556),(1413,126456051843159),(1415,16711598167),(1417,126458870366295),(1419,136904230830167),(1421,16644816983),(1422,6715317451105015078933),(1423,16644554839),(1424,16979525732),(1425,1117016413317300278),(1427,16711753881),(1428,136904834859108),(1431,1878056573507805204),(1432,981897982156275784),(1433,626472617706819949902139039764),(1434,626472617706819949902139039769),(1436,126454306889756),(1437,67102135271650004401569934),(1438,8486204891529061244949),(1439,16979255381),(1441,995412629462950021),(1443,66498779238544706290983045),(1444,6936696433976968110220),(1445,139101979730077),(1446,1695903),(1447,1878104955240751145),(1448,126456723087424),(1449,8486403073003550941265),(1450,9150485859658302169097),(1451,18135842811238431282331656),(1452,136904230862944),(1453,1607818055877165076),(1454,136354475016279),(1455,15503991003),(1456,5679688767732671858479633814249497),(1457,26296350433634148407255060),(1458,116560447348820),(1459,995397782834733202),(1460,2072663),(1462,65289669010057028514816145),(1464,15053466460350761779266),(1466,1139534415682314385),(1467,15503990999),(1470,8265109703064537825376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc36b81970d21 0x19c26a4133834a 0x4de2dc866e80cf 0x3bc3cc86cf15cd) (w 0xa4087858f01c6 0x7645a94029830a 0x66c3ad842310ea 0x214437b8597096e)) (q (w 0xd6449084d50556 0xe5c43c857b0fb6 0x43e01480dd091e 0x24840afc53109a9) (w 0x1f44186857b0fb6 0x43e43c8029021e 0x1b6c0e788931615 0x164c2358879021e))) (q (q (w 0x69656a84d4821f 0x70e083836b153d 0x24c41ac87750db1 0x4cc26e86510c5e) (w 0x15ac54886e309aa 0xff424284d90052 0x207c2ce85110af6 0x115c43c843b0966)) (q (w 0xe5c2cc810f00c2 0x149433d420188d6 0x13542b583590dc6 0x15ec548859d0d26) (w 0x21e401482010d2a 0x1664087806108ae 0x165436d420188d6 0xabc30786e30d92)))) (q (q (q (w 0x18422b88791522 0x8161008599021e 0x17f433481f10f61 0x268c1f58188840f) (w 0x81c48c806d054a 0xb4c0e1825304d6 0x13541a483470616 0x2a442bd82af0b3a)) (q (w 0x8140b180dd0502 0xa4242820103b2 0x115c2cf841f10f2 0x11ac2cc810f00c2) (w 0xd6432d86d682c7 0x20cc2b587cf0dc6 0x167423583970052 0x21e454884d50af6))) (q (q (w 0x43c030845702c6 0x129407b410f8b32 0x23dc2ca876281ef 0x115c2bc87eb1522) (w 0x21e4087855300c2 0x23443a9410f8b32 0x1d5a087c10f103a 0x15f408741638b2a)) (q (w 0x6262a48572821f 0xf4a0e1c3d50ae5 0x8062a7857307aa 0x1f5c41083210bcd) (w 0x192c3eb420590f2 0x8c642e84d4840f 0x9ba12fc1110fa9 0x11442bf426f854e))))) (q (q (q (q (w 0x1bc415887c084f3 0x1c4a140c19f0372 0xa961618595074e 0xaae164821b05e9) (w 0xb4e35c894d0ded 0x117c2dc81850df1 0xe12186c94d0b0a 0xc660c286bf12ca)) (q (w 0xc360d3830d0efa 0x163c1b5c1850d7d 0x104c39843858d66 0x12ec262878d071b) (w 0x8ac13f827d0b6a 0x27921d3c2d104e6 0xe9e34e83a70662 0x2a1b5c7e506d5))) (q (q (w 0x564532841b111a 0xbd439a825305b2 0xb4401c803f0446 0xfe34e83a706d6) (w 0x19e401f811d0709 0x1a7c0cc87bb0346 0x64c18686b50632 0x2445a4837482b3)) (q (w 0xe12111c2490606 0x2362168c66d022a 0x219435a82d111c2 0xfc0ac872b0446) (w 0xc343dd86b50326 0x68c33c81990d3a 0x19b201fc3190d3e 0x88c36282531446)))) (q (q (q (w 0x1f3416582ab0436 0x56634e872b0e5e 0x219415081f70475 0x56410f80630592) (w 0x6640d18679007e 0xfe0c983190d3e 0x1b540acc1111255 0x1bc211dc6d715be)) (q (w 0x6643798adf02b2 0x91c0fb87410476 0x1bc20acc0790326 0x664169823b8b26) (w 0xc344a6815904be 0x6141ca42d1807e 0x291214ac29505b3 0x19bc1df82ad04ce))) (q (q (w 0x414168829500f2 0x219412f87d50592 0x21244a6830d02b2 0xaac1ca4079807e) (w 0x6145628111058e 0x7f4039871b027a 0x1baa0acc19301de 0xb6212fc6890346)) (q (w 0x4ca14ac2cb0e5e 0x504397829508a2 0x97c08282cb01c6 0x21244a6819302b2) (w 0x6bc0cc867c8267 0xfc4a680790266 0x4ce2c786f880f3 0x21fc23481598de2)))))) (q (q (q (q (q (w 0xb34115804711f2 0x4ca12fc94d1016 0x1bc4375870d08d2 0x97c088810d020a) (w 0x6bc0cc86f30cfa 0xfc4a6830d0326 0x44411d413380f2 0x253437982d304be)) (q (w 0xa56421879884bf 0x163c347870d0c99 0x4340888185052a 0x4440784295820a) (w 0x44418340f1807e 0xa5423480f1084e 0xc3403c825f0346 0x28ba078c03f0326))) (q (q (w 0x219448982c9119e 0x3ac045822300da 0x3c436b86910cde 0x68c4a6810d020a) (w 0xfc03c813304be 0xe52036c193061a 0x3ac36b887f08d2 0xe402388f9027a)) (q (w 0x1b440582cd0456 0xc3401f80790266 0x209c36140398326 0xfe01c81ab033e) (w 0x12ec262838d0e85 0xcc413e827f0b6a 0xb34306822b04e6 0xfc30687b90326)))) (q (q (q (w 0x231a023c039033e 0x12940058407014a 0x2982036c091092a 0x24403681710c16) (w 0x1834432832b0606 0x1ee402382cb0012 0xfc01c81930c1a 0x1a8c07286ea808f)) (q (w 0xb343ea872f043e 0xfc02382cb104e 0x1bca01fc039033e 0x67c0dc803f104e) (w 0x2c4c3e0403f8072 0x1e82023c6f30236 0xac4023406d8426 0xe40dc819f007e))) (q (q (w 0x29611d86f680f3 0x21945728a650d15 0x47437580f30446 0x1e43dc80a5022a) (w 0x6e40cf803f008e 0x1b52023c1930072 0x11c361811b1672 0xe40cf81ab007e)) (q (w 0x1e5201fc6bd0073 0x8c0b58a0f0492 0x3ac504874105ea 0x11428740478b12) (w 0x2d7c02381210086 0xfc01c81930aaa 0xb02021c03904b6 0xcc443282f50ff6))))) (q (q (q (q (w 0x2b6c2af880e808f 0x2ad434f407982de 0x1314006832d0dce 0xbd42b085b50976) (w 0x414062804700f2 0x64c19c80430182 0x1a7a021c03f0072 0x1a72023c1ab0332)) (q (w 0xe52023c04707ba 0x10c01c88790332 0x1e62c786f08087 0xe443c804302b1) (w 0x157c2db4043807e 0xbd2052c6fd0d16 0x1f94052c0a513da 0x1afc33687bb0cf2))) (q (q (w 0x21e40c9819f0346 0x47408a84c10072 0xfc0218111008e 0x88c43280a48183) (w 0x1a7c37587b901e6 0x45408e80470182 0xfc02181110982 0x1ad201fc0390326)) (q (w 0x10e3be86f3033e 0x81a052c1110236 0xfc05288790372 0x16fc3e440c18072) (w 0x10c0bb80c10d7e 0xfc01c88790586 0x264c1958b668183 0x15a4011878502d6)))) (q (q (q (w 0xbd42c587410e3a 0x16140758a09044e 0x64c060894d020a 0xfc05280390b12) (w 0x6cc0d386c28047 0x1f240cc86d6814b 0x48c4a680a5814a 0x306011803f0586)) (q (w 0x3c657a898b0d69 0x8e01f80230182 0xe402386bd01e1 0xfa41c58742807f) (w 0xa0c4ca882f0552 0x2d7c2aa88790982 0x67c3dc86f900f2 0x8c35e834f10f2))) (q (q (w 0x264a023c1930072 0x1f942c786b30982 0x21e402386bf0f76 0x1aca023c03f0072) (w 0x21e435f858f08c2 0x134c03640798086 0x1ecc038858f1326 0x7fc05383d90056)) (q (w 0x54433780f30dfa 0x1f3c0c880910bbe 0x6d40dc86910fae 0x63c0a982f500f2) (w 0x10c1998117044a 0x21e40c9803f008e 0x8c1a784d50b12 0x68c3e4402b8072))))))) (q (q (q (q (q (q (w 0xf542ee842d0d22 0x15a423a8267095a 0x1d0439688530ff6 0x2942c280eb0b16) (w 0x48c1a781930586 0xb2c166880b129a 0x8c01587d50492 0x1c0456d403f8072)) (q (w 0x1cb43fd849502c2 0x25341a780eb0e82 0x11e3ea82491016 0x11441ca819902b1) (w 0x11c4a688790282 0xe4011802b007e 0x664375406d8326 0x1b407780e3001e))) (q (q (w 0x2534207803f008e 0x64c01c80230056 0x19e40dc8690801f 0x6d40dd86b48047) (w 0x1be40cf86be8057 0x1b740d586be8073 0x2a5c4ed880c807f 0x164432a8ae30b1a)) (q (w 0x2da41dd83c5077e 0x37455d84f310c2 0x1154303823106b2 0xf141df8b690c9a) (w 0x17f40f885190776 0x16443ef404789aa 0x2da4326804700db 0x189c225806c808f)))) (q (q (q (w 0x11e5b4864d008e 0x18ea036c41916d9 0x14cc26a40798b06 0x1e644ca83da814b) (w 0xf1414f8b310af2 0x1e41df83bb0c76 0x254411885fc814f 0x207c21f811f0b02)) (q (w 0xa7c1a985bf0c6a 0xefc1dd863b078a 0x48c238862701b2 0x1364053839700f2) (w 0x12bc17f40a78b32 0x160402382930a4e 0x1e342df86350472 0xf1403c84d9014e))) (q (q (w 0x11e1df83bb0c76 0xa7c260892f07b5 0x1e41df83bb078a 0x11e31d80470cde) (w 0xf1402385790ecd 0x11e1df83bb0c76 0xe0203cc5970549 0xac01140a788aa)) (q (w 0xae0de80a28047 0x14da051c4591205 0x114425840c1882a 0x3ae1928a3881c7) (w 0x1a02077c51b04e1 0xbec00d40f183a6 0x45e24283fe8037 0x1352090c2a109a9))))) (q (q (q (q (w 0x7e426a41338546 0x5060fb84d4827b 0x13520a8c52d09a9 0xab426a41538a46) (w 0x58614b84d482b3 0x135203ec07d09a9 0x1cc26a407f80fe 0x1be03784d480e7)) (q (w 0x1352031c06309a9 0x7f426a406b80d6 0x5be10d84d482d7 0x13520b8c21d09a9) (w 0x7ec26a418f8442 0x1de03b84d48333 0x13520d1c21f09a9 0x90426a41a7847a))) (q (q (w 0x6ee11f84d48357 0x8aa0fbc22f0451 0x8bc10441f9845e 0x20e117808283f7) (w 0x11e31d80470b09 0x16ec02341fd8b72 0x247c33441ff8f32 0x8262c68798840f)) (q (w 0x81e1a982070af6 0xfc2109c5630355 0x158c371421b8642 0x7de13d81f6843b) (w 0xeaa10fc0510a75 0x7f433783af08a2 0x8861dd83c5077e 0x19a422b85930c99)))) (q (q (q (w 0x88e110879910f2 0x89643c85930cd1 0x1f7a113c2210f32 0x88c113801d0b2a) (w 0x21e408786690c6a 0x19ba00ec2210f32 0x18d42de82219512 0x181c023801f0a5e)) (q (w 0x7433689450412 0x88e10385fc8413 0x265430342098412 0x19b41048669128a) (w 0x26fa104c223003a 0x19a4111c18f02a6 0x8242c8858d0caa 0x1f9c2d3824e844f))) (q (q (w 0x195c41480d906b2 0x1f9c4ba83a28453 0x8ae12189170092 0x254c31681ed0c8a) (w 0x144c1ac82290f62 0x121431a8563003e 0x19b406c80470b7a 0x21e4334815f003a)) (q (w 0x57c10385fd0442 0x81e11387990412 0x826103857d0c4d 0x7f610481fd0f31) (w 0x19ba0ffc20903fd 0xe4a104c1fd16ee 0x824222849d0982 0x7f433781ff0c6a)))))) (q (q (q (q (q (w 0x7600e82070c4e 0x7f600e82250c99 0x7600e858f0c99 0x7600e81fd0f31) (w 0x57c2ce41fd830a 0x7f60fe879883ff 0x113449d42078b22 0x16ec4c386348413)) (q (w 0x19540fe80470982 0x7f409b8207840e 0x163c0fe4047808e 0x24fa023c0470c9a) (w 0x242209bc15903aa 0x16120fec6dd0a16 0x88616d85d91006 0x24bc112c9d10ec1))) (q (q (w 0x107c50b84d312fe 0x4c15a42278df2 0x15e43bd4013802e 0x1dca117c01f002f) (w 0x8c643c86b9021e 0x94a11dc1330485 0x16aa11ec13302c2 0x87c2ea423f93b6)) (q (w 0x8fa10fc51b118a 0xb9c3fa82db08f6 0x85c3f4820f0ec2 0xb7417185ff043e) (w 0x217406f87ed019e 0x245c2a184f6847f 0xd6411f84210c8a 0x199417182e70a36)))) (q (q (q (w 0xdfa11fc85d0a7a 0x18ac11f83b507f6 0x18b428d835903d2 0xb8c2ff821f042e) (w 0x37c3f680cf05ba 0xb7410f880510ba 0x33c28d83590fda 0x18b42ff885d01be)) (q (w 0x1441cf8232843f 0x942028c62d0bfe 0x7c415b8615122e 0x87e09182d7043e) (w 0x10c43d6885f1155 0x16a2119c3c10772 0x12e211fc48f06b2 0x63c4924241897e))) (q (q (w 0x96e0918ad284a7 0x1f2a12fc44f0f25 0xd405c42718e06 0x43402340bd817a) (w 0x11a086ca9f028a 0x11a086c10d059e 0x284c48c83c701c2 0x51608881cf01c3)) (q (w 0x55a139cb4314bd 0x19641398a0b0932 0xb2c19881f882af 0x1a4023818b12ba) (w 0x4440a1807500fe 0x10fc477839080d3 0x29ec139c8790222 0x1f44088816284f7))))) (q (q (q (q (w 0x1d4074814310f2 0x1654034875680eb 0x10fc2ef83870a8a 0x25c403a8b7d037e) (w 0x1a63eb88790fa2 0x26f42ef84cf0881 0x15f43eb4075837e 0x50e1ea85aa81d3)) (q (w 0x48404a8415016d 0xfb4125409583ce 0x7c45ad82508243 0xca40c6867483cf) (w 0x8ee0af823a831b 0x1f3c15b85131161 0x7b40a0819905ce 0x8ee11d87d48497))) (q (q (w 0x6ae0c781530355 0x2d7213ec2e10571 0x4144a0427f962e 0x18e0318a048527) (w 0x152c2b682b30285 0x24bc2aa84c90bbe 0x15244e141438fe6 0xa5e1f388ec852b)) (q (w 0xc72102c2050ccd 0xa7e17c876502de 0x199a150c5850fb1 0xa8e33584c9125e) (w 0x14843e7885d0f45 0x16343e881430a3a 0x19ac2c187b301ba 0x1b5c5a585e6854b)))) (q (q (q (w 0xa8415185df054a 0xa863ec866b1372 0x1e3a0a1c1530285 0x132424d86190712) (w 0xa840a186668547 0x1dbc2dd87d90cd6 0x24bc5a84143840a 0x41c44842058992)) (q (w 0xa86294839108e2 0x22fc4b9854b116d 0x16343b9855502a6 0xacc2d542a59372) (w 0x54c45f89730a96 0xa945a889b90aaa 0x374243885a854b 0x2d2c2c8895e8557))) (q (q (w 0x1dac15586cb0956 0x8144b985830b0a 0x16044dc8771054a 0xa962c686da840b) (w 0x7ec13787fd1042 0x15cc2aa82a4855b 0x161432f82ad0ac6 0x152c2d583df07aa)) (q (w 0x10ec4a78470854b 0xab61a083490b5a 0x15dc2aa80a509fe 0x1f6a15ac5630ae6) (w 0x208415282ab0b1a 0x16140fd826f0ffa 0xa962a585ab07be 0x271c152883b0ea5)))))))) (q (q (q (q (q (q (q (w 0x99441080c503f2 0xad40fd826f0ffa 0x16142d583d507be 0x16042cc85830a96) (w 0x8143438239008e 0x1b241558758854b 0x224215bc2c50b22 0x29d2162c1bf074a)) (q (w 0x9bc162810703c6 0x2942bb8419013a 0x126c24b82a1056e 0xc6c17f82a70a9a) (w 0x24bc4e189870b0a 0xa9400684c90b66 0x11c102881f0472 0x2762c089b90b32))) (q (q (w 0x8e42d583d50569 0x6ea083c54b0b06 0x2944e18563027a 0xaac364413d80ee) (w 0x160c32f81070ea6 0x1ce415641078b32 0x13241c88891151a 0xaac3a94205917e)) (q (w 0x81424b86c9027a 0x270c17f82a70936 0x8b408380070992 0x1d2c3ac86870472) (w 0x16044dc85990b22 0x2da430e809d000a 0x86a083c1430b7e 0x41c5a8813d8472)))) (q (q (q (w 0x41e2c281430b7e 0xaac0a988cb0a11 0x15541618b4b0d96 0x26ec2c1876b0b0a) (w 0x70c2d542058ee2 0x152c1028239142a 0x155445f80070387 0x16044dc809d020e)) (q (w 0x50c2df8b690c3a 0x22fc0e1800a813b 0x1d42083c9b90aaa 0x16443ad8b1d0f62) (w 0x70c2c889e68387 0x2943ae85ad16ca 0x7ec2b985770436 0x99413782a703da))) (q (q (w 0x57423d83d507be 0x152c2c2865f0b56 0x207c2c083bd0b06 0x1d6a0aec2390d0e) (w 0x41c0e1c5910b1a 0x57400584c9130e 0x41c00180091372 0x2da430e8581013a)) (q (w 0x2d420aec1430b7e 0x2740ae8581020e 0x50c2df8b690c3a 0x41e2c687ea813b) (w 0xdc20aec3210689 0x22444e180370a92 0xc426800b0992 0x262b385650012))))) (q (q (q (q (w 0x1ac05281a30425 0x41c41181c4806f 0x50c04e89b50b72 0x2760b782c880d7) (w 0x291a075c30b01d5 0x81a090c8db0242 0x124c003800b001a 0x22141f041438946)) (q (w 0x2a2c1aa83590e0a 0x56c16d826b0f22 0x153425385ab0e4e 0x272c158832b1272) (w 0x16142c088e10386 0x296449782d508a2 0x1ac4dc84c10286 0x1a842018b690c3a))) (q (q (w 0x26e4497814314b2 0x2da430e806b0982 0x15640b083368287 0x272a0b0c15302e2) (w 0x160c0a1416f943a 0x152409985768287 0x16ec083417182a2 0x20f2083cb510286)) (q (w 0x2ddc50c41c5880a 0x16ec0a1810700d6 0x7ee28e878a8287 0x16640358b771441) (w 0x1b02083c143020e 0x720a1c7bf0a02 0x1fdc003800d0016 0xe6a071c0e304f2)))) (q (q (q (w 0x10142ad85750312 0x124425d84e68313 0x2c0038046840b 0x2e2028007801a) (w 0x54c2b1898f07ae 0x15ca006c55516be 0x1c42103c4110a9e 0x238c0e1806b16ee)) (q (w 0x1ae1a1810700d6 0x1a083c97d000d 0x72c4868a3f121e 0x205c08341c3888a) (w 0x1a083c445121e 0x774487891101ee 0x13a4262800681ef 0x11640518417040a))) (q (q (w 0x2411681a68147 0x13044e1831f04d2 0x15740c38a3b0fde 0x29420b85630aea) (w 0x19c039801c8013 0x98c1348242803b 0x68c08e82cc80cf 0x47613f87c080e7)) (q (w 0xef41c882191291 0x19fc00341878782 0x74427280068347 0x130422887f7038a) (w 0x299434d8006838b 0x8162ad85728397 0xc8410d809d11cd 0xa8c2cd80068427)))))) (q (q (q (q (q (w 0x6fc00342199372 0x29e22a80a70216 0x1c264849b02dd 0x42e4dc8b4b060a) (w 0x129424a8721000d 0x5be2608a59089a 0x1d5a11cc0ff14ed 0x8f40d542638b7a)) (q (w 0xb24082832b003a 0x1a00ec18f059a 0x4162aa88bf0a0e 0x158c2aa815307ae) (w 0x265c51b86c88357 0x7da11ec74b0dca 0x68a0fbca410e9a 0x60e26086cd0306))) (q (q (w 0x1a0d1c5490751 0x754450882f0312 0x1a0c4c2a902de 0x7ee2aa8b5f03f6) (w 0x111424e8b770875 0x9ae0a9857084cb 0xd12137c18f1355 0x251434942798602)) (q (w 0x134459d427f8cf2 0x46c20480a90cea 0x5844e840a9837a 0x1eb41ac84ab05ee) (w 0xa8c3b087e10ece 0x42c2c089b90432 0x1fa20b0c3390af2 0x144c17b82b30ab2)))) (q (q (q (w 0x1d9c3d6854b0956 0x26e410c82a30fc2 0xce4288810b0b02 0x15e4422857902c2) (w 0x1b74243884482c3 0x29a40b0c57902c2 0x39c43e87668543 0x111c1b0897102ae)) (q (w 0xa961bb863681cf 0x25a409783990e6e 0x2774155c5e50c5a 0x259428986fb09b6) (w 0x1e6c2bd87e3126a 0x1ebc43c87eb0fe2 0x1efc06c848308fa 0x13e2156c1b90afa))) (q (q (w 0x4cc2a48199004a 0xbe2ca802e804b 0x15f443c87eb055a 0x16f4357815f0da2) (w 0x5860b082a102be 0x6660f88b5b111d 0xa862de85830fe9 0xab63d689451641)) (q (w 0xab410cc10b0431 0x16f43fa81610672 0xa843de84870dba 0xace0858682855b) (w 0xad62de88470fe9 0x1eb410f8b4f0955 0x155410c87e10076 0xce421887e90b02))))) (q (q (q (q (w 0x1afc2de87f502c2 0xad424386dd055a 0xad424386dd0566 0x382156c5bd0fea) (w 0x15e43f540e188ae 0xade43c85bd056b 0x44407042c5855a 0x15f42bc87be81c3)) (q (w 0x1f8a163c5bd055a 0x20da164c5790af6 0x15e40a187af1056 0xb2620f82c909da) (w 0x136c1cc853d0549 0x197432b85d700a2 0x24d43d7888f0576 0x7c43f8812305ae))) (q (q (w 0x11f424187e30a2a 0xb242bc857b164e 0x16f415682c5058e 0x1004339416182c2) (w 0x1c2088a66854b 0x113c12fc25f054a 0xab62be87b3054b 0x26ca15dc16108f6)) (q (w 0x7e40238a47031a 0x24c4fa802b1402 0x106405481bd000e 0x14bc43c811b0996) (w 0x10c45983b28057 0xac29784190bc2 0xd543d186910c2e 0x79c1e782bf0eae)))) (q (q (q (w 0x7c428a85950332 0x1f4401382e716b2 0xae35a872510f2 0x114c3d1894516b1) (w 0x110a015c6b50056 0x6ec024812b01f2 0x1f443d180b30496 0x185c2f086b510f2)) (q (w 0x1cca054c7250dda 0x18c11680a900fa 0x57c43c81bd0122 0x2bcc03a40638266) (w 0x290c3d180f908a6 0x18c34880230532 0x259437686170bc2 0x134c19a89d50266))) (q (q (w 0x57c35a872505ce 0xb3410684fc8047 0x45c1f180f907ca 0x198415581291352) (w 0x8a428983590bca 0x16743e784530f46 0x10c2ca87570af6 0xac0af80230de6)) (q (w 0x1f4c013848d0902 0x1c9443c87d10f12 0x58415d85790d6a 0x94445d87868047) (w 0x1f3c3d181f10a2a 0x734348857b00d2 0x115c43c87d101c2 0xae43c87d102c6))))))) (q (q (q (q (q (q (w 0x8c015845703fd 0x97a011c2bb02c2 0x8c015c44f08f6 0x123c2bc80268047) (w 0xab423d82a50dae 0x8e011816108f6 0x10e3ce892f0e51 0x111424e847b0982)) (q (w 0x58401187d70f7a 0x1a6260826480c7 0x90453980391165 0x2dd40ea81590986) (w 0x1afc06c82990d32 0x10bc454800680eb 0xb9c127407d8382 0x16543b0810b0fea))) (q (q (w 0xa642f28b770fd2 0x5bc53087ad0d32 0x11ec03184c10d7e 0x18e01181610fae) (w 0x18c054c45103d5 0x8c23d81610fae 0xcf43c9800680c7 0x127402140b38cfe)) (q (w 0x2cc3fa848f0f7a 0x1f5c03184c10dba 0x10e23d802302c2 0x1be407d86770b81) (w 0x4bc34c8055151e 0x93c2f28a1f0532 0x11343de87ad091e 0xb943cb8043088a)))) (q (q (q (w 0x1b7435f80d1007e 0x5843eb80630982 0x1cf2021c47b0046 0x2d7c2944055850a) (w 0x1e7420b8411000e 0x10c228806394ce 0x11ec0b080230fae 0x1dbc242877a8047)) (q (w 0x8a42f240438ed6 0x12143db40b3825e 0xbac0f741178fd6 0x6362be804282c3) (w 0x86c0ddc68711cd 0x45c017850510f2 0xdf4281402f90f2 0x15f4017411786ee))) (q (q (w 0xbe0118579031a 0x64c3d180b30f9d 0x224c36986ff0af6 0x36443c87d101e2) (w 0x21e43e881630d6a 0x158c452821a831b 0x58c2bd887902be 0x1ecc24786d7031a)) (q (w 0x1f442bc802701d2 0x8c43c802f0ede 0x197c44389c2805f 0x1ef424386dd05fe) (w 0x1f5c23d80e98b06 0x58e01780230ef2 0x22c178860b02d9 0x3d400281d3168e))))) (q (q (q (q (w 0x5b62d28b568117 0x25c10d818702e5 0x1dfc4e1824905fa 0xe00180050356) (w 0xff445e81171485 0x86c3b080ff0b4a 0x1a645aa868711ce 0x1fb407a80030116)) (q (w 0x68423f84890f2e 0x144c35f877f0df2 0x39c3d685870fc2 0x12143de848b0dba) (w 0x11ec3eb81630fea 0x8c3bc81ab0fd2 0x86c3414003805e 0x160d587e905fa))) (q (q (w 0x1d8404bc8df0fa9 0x1b7400180050b2a 0x1f5c0b187f50916 0x8c3bc81ab0fd2) (w 0x7dc3f44003805e 0x261c3b085950682 0x164e182a705fa 0x1f843a289870ec1)) (q (w 0x1eb435f87ed000a 0x163bf86f901ce 0x121407ac5870f79 0x45c301800082e7) (w 0x230445e85e90062 0x3540f8805d1186 0x2c0c00041878196 0x26620c6c1f10f2e)))) (q (q (q (w 0x63408b84730ce2 0x16842d2818701fa 0x1d140b680d50196 0x1fb40b987e103e2) (w 0x17423f84890f2e 0x12143de80e70f5a 0x1dfc37c81a108f6 0x122c36e80230ef2)) (q (w 0x2e401a808282db 0xabc04580c10126 0xfdc1fe869903a6 0x1dfc002888702da) (w 0x39c3d680230ef2 0x122c36e86bf0006 0x58c3fa84850f7a 0x16017847b0fae))) (q (q (w 0x15540828a1507ad 0x144428b87e9006b 0xc07387ad000a 0x121424587bd0dba) (w 0x1f5c3bc81630fea 0xe011847b005e 0x163af817f0ec1 0xd02017c35b0d8d)) (q (w 0x56c0b4811f062e 0x249c29a8479018a 0x138c3c984110ece 0x1ef422281c3020e) (w 0x1fd423d86dd091e 0x1de42b18003000a 0x2b0434140838046 0x130400680830fd2)))))) (q (q (q (q (q (w 0x3601187790006 0x1ef4275848f10d5 0x11ec24e844d082e 0x18a041c0050fea) (w 0x1b7424787bd088a 0x1de400287f508f6 0x278a045c0030046 0x18e4108828901f6)) (q (w 0xbc1d083771342 0x2154318816104fa 0x67420585e50bd2 0xfdc34c86330df2) (w 0x1fb423d818114c2 0x1afc06c805d0f2e 0x41c3de848d0902 0x143fa808b03ae))) (q (q (w 0x20c3d6800d0a2e 0x130400180230ef2 0x7ea017c0030fd2 0x1ef44a287e11246) (w 0x1eb435f81d7020e 0x20c006808b005e 0xa9400180230ef2 0x1fd2001c47b0006)) (q (w 0x8c3bc847b01d2 0x219c4d2400d8fae 0x6ec1b6402f86ce 0x1d842ca87e9005e) (w 0x112407681cf028a 0x121424587bd0dba 0x11ec21887d7001a 0x8c3bc80030246)))) (q (q (q (w 0x123c08387bc801b 0xc04087f503ba 0xbe00680230ef2 0xbc36e845101ed) (w 0xc0118779001a 0x15f42bc8042801b 0x8c001800d021e 0x2da001c00d0056)) (q (w 0x221c01e8415011e 0xb2c46f806f130e 0x10d419080eb03c6 0x1d8409e85631116) (w 0x360d587e90b2a 0x8e2ca81ab0fd1 0x19640ab84a9000d 0x84a015c44701ce))) (q (q (w 0x3401187610356 0xbe1508778801b 0x96c3fa80ff044d 0xc01787bd0b7a) (w 0x10fa01ec6bf0ef2 0x105413580bb0082 0x6fc0f287670a96 0x1240ac89651372)) (q (w 0x14e4097869901f2 0x25b43fa85e50ff2 0xbc3de84710b7a 0x1b74068803d0ec2) (w 0x343bc81b90006 0xbe3d687d70d7e 0x1f84110864912a5 0x1ef42c084ab01b2))))) (q (q (q (q (w 0x26e42c182a30ece 0xc16185bd0fea 0xf63d687d70ef2 0x1d842de810b0fe9) (w 0x1f5c35f802f007a 0x89a017c00d0ef2 0x184c15c403d8472 0xb940bd81650bde)) (q (w 0x190c0b3404181a2 0x10426e80af084a 0x259437c896900be 0xb4009803d0ec2) (w 0x25b42f28539025e 0x1fd42c187bd0c82 0xc17280d10b7a 0xe5c3bc81b90f2e))) (q (q (w 0x16f410c87f48027 0xbc00986dd005b 0x343bc87d70d7e 0x1d840ae8698801b) (w 0x4e06c8239036e 0xc2c1896d0f79 0x6b402e812f0bca 0x15443fa402f81a2)) (q (w 0x4bc2f28855005e 0x3440d687ad00ba 0x1aac0e3829c805f 0x239433b85c28083) (w 0x12420c80410df2 0x17940db812f0d32 0x1ef42c087e1165e 0x6b43cb859f0b06)))) (q (q (q (w 0x1b743bc802f01a2 0x10635f87d7001a 0x18a444783cb0031 0x18f42e887e9110e) (w 0x106407c80bf1392 0x17c434c812902ca 0x15c02689170bc2 0x14c30a86170092)) (q (w 0x1f840f888fb16ae 0xc20f8587088e 0xbb41cb80d10f2e 0x15dc44382948033) (w 0x23ea021c52b0a8e 0x10c3f081f1150e 0x6dc34c8419055e 0x643de896d0bca))) (q (q (w 0x1de401780410fea 0x1f5c0d6800d0006 0x6635f86dd01a2 0x5940a681790515) (w 0x1f843bb86170be2 0x1be44b485cf0b02 0xf4026876112ca 0x17944c48539025e)) (q (w 0x160c3de896d0c3e 0x6417285bd0fea 0x343cb87ed0006 0x1b7406887d7035a) (w 0xf243f040198d7e 0x4bc2f288550b0e 0x68400687ad00ba 0x1afc00c877f0df2))))))))) (q (q (q (q (q (q (q (q (w 0xc41d0402f8fae 0xa4430483fd0b96 0x3bc44088c904ae 0x215430186310bf6) (w 0x7c402e85e50bd2 0x5f426e40318a36 0x18142ed86530162 0x45a01ec3fd1102)) (q (w 0xe8426e8357096a 0x18c43298001133e 0x17ec30a86170c06 0x1741fe803d051a) (w 0x146c0f880cb0342 0x35407d80fd0e8a 0x1a640dd8344807b 0xc8401888c3007a))) (q (q (w 0x161c3f087450ec2 0x68401780d50196 0x160c3fa877f0df2 0x343cb87ed0006) (w 0x1afc3eb87ad0032 0x2004205402f8ef2 0x1dfc37c81a10083 0x1de401787bd01b2)) (q (w 0x343eb80190006 0x2cd43de402f8d7e 0xbc2de87f50b06 0x343eb86bf0f5a) (w 0x74c5138278805f 0x1243b08419055e 0x6dc09782390d32 0x1f840d08b2f0bca)))) (q (q (q (w 0x1de43d585810df2 0xbc01587bd01b2 0x1afc3eb800d0032 0x364001896c809b) (w 0x1064157804280a7 0x14c2f281b70d32 0x221c52a404381b2 0x12447383210182)) (q (w 0x4bc00987610d32 0x17b42f280ff036e 0x68402187e1165e 0x1343fa877f0df2) (w 0x1de401587bd01b2 0x6400687d70d7e 0xce4016400d805e 0x1f5c00c802f001a))) (q (q (w 0xbb406887c6801b 0x1a645aa8aa08027 0xae06c88008033 0x1d8407f880112cd) (w 0x4a016c6bf01b2 0x12409b402f81fe 0x6407f80910256 0x2a1c3de40198df2)) (q (w 0x3442a884c104ca 0x1de400287f50006 0x270a021c6bf001a 0x13043bf802b0032) (w 0x75c08387bd01b2 0x1afc00180430dba 0x1d8200cc00d0ef2 0x3400c802b91c6))))) (q (q (q (q (w 0x127400440198ef2 0x2600687790032 0x1dc121899b11e1 0x21ca021c0a5008e) (w 0x10c1fa8115063e 0x11340528009006e 0x343bc85630032 0x75c01786dc8013)) (q (w 0x70c08386f90326 0x1de400287f50d7e 0x207c37c4019801a 0x1d8400c87bd005a) (w 0x2402e87790006 0x238c3bc40098d7e 0x263d68009001a 0x165402489c90fd1))) (q (q (w 0x1b740158195005e 0x105c22680050fea 0x243bc849f0df2 0x27a00cc6bf001a) (w 0x1de4004801903ae 0x1a40064009801a 0x2ddc14182248033 0x16041848019004a)) (q (w 0x2419c800d02a2 0x1eb442c8956804b 0x643de402d8d7e 0x1b7401287e1005a) (w 0x18a00cc0090006 0x9600684450942 0x5642ba855b1599 0x130434c841b14c2)))) (q (q (q (w 0x3644b685e50532 0xc0a880250f7a 0x1eb435f8009001a 0x256403a402d8032) (w 0x160c3de80d906b2 0x2400686bf0006 0x2b3429f8204805f 0x29840ac85130b52)) (q (w 0x2ddc34c87e90836 0x93c2f282990982 0xb9c01287bd06b2 0xb43f0802f0fea) (w 0x2400680030032 0x1ef200cc7ad0d7e 0x3e4009402d8082 0xb42c187f51296))) (q (q (w 0xc36e803f01a2 0x6402e8009001a 0x622009c6bf0f5a 0x240434c80071246) (w 0x1304417815513aa 0x1f840c98039036a 0x1ef406c8945005a 0x1eb400c8013004a)) (q (w 0x1afc004800d0006 0x6600683c30027 0x1fa40b882830d05 0x4c006841703be) (w 0xb60998042804b 0xbe0068b770449 0xbc1418a470059 0x130403183b1070e)))))) (q (q (q (q (q (w 0x113420b80a5004a 0x960068013093a 0x4c00681df13a1 0x11c1b48202805b) (w 0xa0c4fc8a470346 0x1134295802d0ec2 0xb600684c10026 0x124017c2a9016d)) (q (w 0x46c09281e10156 0x91c042843d01f2 0x17c414189f902ce 0x165430b87610bc2) (w 0x26543f087e90eee 0x130452582f3005a 0xfc17284170032 0x36422680030dba))) (q (q (w 0x34009849d0f7a 0x2419c80250d7e 0x26006801302de 0x2042006c4cf0465) (w 0x6ac3bc401388aa 0x211406e8b328033 0x83a012c7ad0dba 0x16c4628089010e)) (q (w 0x15cc13687fc805b 0x76420a83470692 0x52c0a6802d0d32 0x1e5c3f6887702ca) (w 0x185c2f886150c06 0xb60cd82ed0d5a 0x32441082010ff9 0x22fc37c8007005a)))) (q (q (q (w 0x155450a8a63150a 0x10c422485870fc2 0x1b7400481230006 0xd2016c7f50fae) (w 0x1ef449087e10a3a 0x6401287f5005a 0x1eb436e8761044a 0xb0c47540198ef2)) (q (w 0x663bc80190012 0xb63bc800901c6 0x6ac49081fb0fc1 0x243c08387bd005a) (w 0x114404081dd0fea 0x1b7400487790032 0x2543ea40198f5a 0x62016c111154e))) (q (q (w 0x241a01ac7d70542 0xf444c1803787f2 0x5940b384ef029e 0x19142f58631122e) (w 0x254c1ac85130c92 0x259437c85810fc2 0x1f5c3d687970b3e 0x29a408887d504aa)) (q (w 0x3740d987e905ca 0x1d843eb80350f7a 0x2436e801913a2 0xd343b040358006) (w 0x106004803513a2 0xec187805507ad 0x160c2aa88210f7a 0x1b743eb81b3006a))))) (q (q (q (q (w 0x1f5c00c8a690032 0x29a4012803502a6 0x10200cc0190fae 0x1a0a00cc01916ee) (w 0x1fa400487790e2a 0x10344f98798804b 0x134c08c80a70226 0xd603f80a508aa)) (q (w 0x6fc133802d0ecd 0x1d840888a9b001a 0xe5c03f80350b2a 0x1fa4004801908aa) (w 0x1752016c0250672 0x198c10b8245050e 0x9742a1814d0296 0x17c4239816502ce))) (q (q (w 0x185c1ae8603122e 0x14543bb81990c2a 0x167c2c087e103e2 0xf2c17287ed0f2e) (w 0xa843de8a6901ba 0x340df86f90ece 0x16543b081110026 0x1fa401281b3005a)) (q (w 0x11541cb86dd0006 0x26543eb80090032 0x1cfc3b0400d8032 0x243f484c10b2a) (w 0x1e62009c019001a 0x4c0c582bd0042 0x6422a800d082e 0x874004400d8012)))) (q (q (q (w 0x1fd2009c779001a 0x1fa400685bd0566 0x2b3200cc7d7004a 0x74422880a9121e) (w 0x66004800d0032 0xec255827507ad 0x3453485551042 0x643eb801302a6)) (q (w 0x10c4552821e8027 0x1eb400980090006 0x285437140138fae 0x1de4004800d0032) (w 0x2415087d68013 0x16f42c087f4801b 0x343de80130fc2 0x62004c0090fae))) (q (q (w 0x644ca800916ee 0x36444842a8013 0x4e3d9872512a5 0x115c0888a7d04e5) (w 0x8640e87528033 0x1f3a012c1cd01c1 0x21e415a402d8f52 0x7b4318822a806b)) (q (w 0xd644a987b10c8a 0x1f8c3df851301b2 0x158c2bd85790d82 0x8bc01a801702be) (w 0x36441640178afa 0x1f6c3db86f706b2 0x1bd201ac8790462 0xee35b87b50536))))))) (q (q (q (q (q (q (w 0x1060d386a50485 0x542ad8b710839 0x9a41fe856f0aee 0x27c428687fd0cf2) (w 0x229443480370682 0x33c32e862d0d76 0x220c55280d90e4e 0xd6402081ed0f62)) (q (w 0xd401d851311a2 0x136443c82c3015a 0x7c2b180170afa 0x57c40f86870af6) (w 0x3640f687b0802b 0x1d6c3ac87530082 0x1a1c00a8a330d4e 0x158c0ff801f0af6))) (q (q (w 0x560af857d10f2 0x90c1fb80490019 0x1a1429f81590aee 0x18c448b899f0fce) (w 0x254c3d8864503da 0x15ec3b888990a26 0x1aa43b9876b01b2 0x15f443c80150ed2)) (q (w 0x2094020400d82be 0x1a1c51980130a26 0x113c3e787d10f66 0x158c0ff801f0af6) (w 0x560af857d10f2 0x543ee88330edd 0x21e40018431001a 0x25143db400d8012)))) (q (q (q (w 0x21e411880158fb6 0xd62be8008802f 0xee3e789450f65 0x1332020c9450eb1) (w 0x68445a40438afa 0x1d4c4908758809b 0x14e0bb8965047a 0x1bba020c0410ea5)) (q (w 0x4ba026c7b5009a 0x25b437a85e50342 0x13602e804d128a 0x684346803d1185) (w 0x1ed4377803101e2 0x35454180cb0f02 0x14c020804d01b2 0x5c0a185950696))) (q (q (w 0x15e400f84310af6 0x74c47f86a6802f 0x9fc3938595055e 0x1adc0f8813b0f62) (w 0x5c35c86b10af6 0x3443c8003006a 0xea00bc009003e 0x15ec50686b50afa)) (q (w 0x34004801f002e 0x5c2bd8042802f 0x1d8a006c009001a 0x16f43f5401784c6) (w 0x13642ca80168063 0x12407c823a802f 0x1ec44ad8a4903da 0x3642de87e3126a))))) (q (q (q (q (w 0x26440188017139a 0x6e443c857b0af2 0x15e400440358afa 0x26442de81428077) (w 0x15f401a857b0076 0xd60018009001a 0x4c32485d90be9 0x28343d987cf0f46)) (q (w 0x15ec2be8579004e 0x240068003006a 0x15e42de86c08027 0xd450686b4806b) (w 0x30c004800d0026 0x21e44d6400d8012 0x4e00c810f0e96 0x160c00980170061))) (q (q (w 0x1d2a009c8790032 0x3742ca86cb004a 0x4ec0f886850f62 0x1da43b9876b0ee2) (w 0x4c15b810f10f2 0x5e22b81ff0af6 0x26e400340198b2a 0xdc4b183b70796)) (q (w 0x144316886903d2 0x9440f88aa50cba 0x1d6442e88ad0a2e 0x14a409182d70ea2) (w 0x115c0ff857b10f2 0x84218834b002e 0x9ea009c0130032 0x1b6a00bc4570222)))) (q (q (q (w 0x60c0e280271242 0x1e9c3e887b70fb6 0x7fc43c857b0afa 0x15ec016401988ae) (w 0x24840e286c8804b 0x165401087570ea2 0x642bc8027004a 0x7fc00b80130afa)) (q (w 0x2332009c45710f2 0x2400680130a5e 0x34441c40038006 0x3655187ca8013) (w 0xb9c52140138006 0x5e00187cb0202 0x1c4a00cc00304e1 0x234c3e540218006))) (q (q (w 0x1af43f440258006 0x9401040278b26 0x22016c779004b 0x155c2fc400985da) (w 0x10cc46280ef06f6 0x215440386030bf6 0x1742f285e30bd2 0x404004403583e2)) (q (w 0x29a400183828013 0x16f40064037805a 0x36001802d0fae 0x1f200bc0170df1) (w 0x1b7c3de84a109be 0xc3e587610206 0x4c173800d0d7e 0x22a40e5403b805a)))))) (q (q (q (q (q (w 0x28a4237403d8666 0x106c0e081490083 0x2d7c30d89aa8087 0x1fa40a9818f0aaa) (w 0x1d844e581330b26 0x3400187cb0b2e 0x10602084e8809b 0x2c8a026c4b30099)) (q (w 0x1b7401f80d116c6 0x4c17380030f96 0x14e00686bf005a 0xf40218ae90075) (w 0x1afc00180530077 0x10e259800d005a 0x26bc43d80f50fc1 0x1794414805d01a2))) (q (q (w 0x1be43d6804d115e 0x1f2c01680430d7e 0x5c35f40538006 0x4c01680430072) (w 0xa3c4ec833a802f 0x1ef42508a610d32 0x14c36e801701b2 0xe445785e10c46)) (q (w 0x12cc02680430df2 0x1afc00187ad0f96 0xb400982e7001a 0x1be40138760802f) (w 0xfc068800916c6 0x1afc00187cb0dba 0xb400982e7001a 0xc263803a804f)))) (q (q (q (w 0x9c006802d0d7e 0x54c13787608077 0xdcc1bc87e90b2e 0x1be401c81010ffe) (w 0xc3d687cb0076 0x10e00b802d0d7e 0x1fa401a891f0fc1 0x165c3ff837306f2)) (q (w 0x1be401c8101115e 0x1f2c3f680430076 0x1afc00187ad005a 0x11ba00bc0170026) (w 0x524199819115d6 0x1d8407c81c90d2e 0x245b18a430df2 0x1f2c36e803f01a2))) (q (q (w 0xb400982e70006 0x1afc00b8b550836 0x2b840204009801a 0x56400481d514e6) (w 0x1245aa805d0836 0xc3d6800d002e 0x19c51d40098d7e 0x364e580a50266)) (q (w 0x1c4a00bc4a10e0d 0x2c1201ac4c7007a 0x1f2c01a86f90072 0xb9c01386bf0006) (w 0xdc3eb802d0026 0x82c57080168027 0x3643de80370fae 0x2401380130192))))) (q (q (q (q (w 0x7421340098d7e 0xc3e580090042 0x177405e80aa8027 0x1e7c12682610122) (w 0x2c0c440401782ea 0x742c387e0803b 0x1eb402d86dd05ca 0x943bc8013051e)) (q (w 0x25f457084f4804b 0x62013c1db08ba 0xb601b87d70e02 0x1f8449080250f79) (w 0x1f5c009802d03f6 0x1fd436e87ad006e 0x6600c80030706 0x1a6401387750f79))) (q (q (w 0x1b741c187f50032 0xdc3eb80090006 0x96263803c8033 0x743f0838f084d) (w 0x4c3e5805b051e 0xe0c3fa82e70f5a 0x8456087790006 0x1f5c00c81d1085e)) (q (w 0xfba00ec009006e 0x2f405a82a904ce 0x24c00b89770272 0x106c4508ad10ece) (w 0x2b04217801d0d32 0xc00481d10706 0x1f5c0108019004a 0x2b844db4017806e)))) (q (q (q (w 0x6400b8acd094a 0x1de200bc0370fae 0x1922002c7f5000a 0xd5421485b309e2) (w 0x14ac3de88f101ba 0x11ec36e82e50b0e 0x5c233841709c6 0x6601b87d70012)) (q (w 0x105c27189b715d5 0x20d41878b1e803b 0x74016c7bd01ba 0x1f2c00c87e103e2) (w 0x1de414782e5032e 0x21c437c801303ba 0x5c23380030dba 0x6601b87d70012))) (q (q (w 0x235c0988135018d 0x138c124889d0032 0x8420b84671396 0x1f5c004801710e2) (w 0xc3c1654019806e 0xb200ec0c9106a 0x1f2c0f8801d0416 0xd943c182e5032e)) (q (w 0x84001801915c2 0x4c0ee8779051e 0x1f5c00b88710df2 0x7600486dd006e) (w 0x14ac1b181fb0e75 0x2b84262801d0fc2 0x2423380030032 0xdc3eb8017082e)))))))) (q (q (q (q (q (w 0x7ec19188e88033 0xc5426284670a56 0xa4c190810c803b 0x1fa428a8236805b) (w 0xc3c2e588210096 0x1de4147833b0622 0x594044814b005a 0x180c2f8861f02ce)) (q (w 0xafc30a861710aa 0x743f081f101b6 0xd941ec80dd0042 0x2b8423d87bd05da) (w 0xc5442080a30fea 0x1e5c0cb8019065e 0x4c09180030fda 0x21c437c8467072e))) (q (q (w 0xdc3eb8009002e 0x11409f40138dba 0xf6413b806d0e16 0xcbc0d88ae107be) (w 0x76c013881309ea 0x48c009869900f6 0x21c420b8467072e 0xdc3eb8009002e)) (q (w 0x24f456783148027 0x1f5c00b801303a2 0x1aca004c009006e 0xc43e8401380c2) (w 0x660018462802f 0x7600186470011 0x86004800308c9 0x5643ea80670aed)))) (q (q (q (w 0x4a434780f90836 0x2cc2f2804900b2 0x15ec3e182810452 0x21e43e280210eaa) (w 0x641af815f01b2 0x240018109003a 0x42400c835f11e6 0x1e92010c0030012)) (q (w 0x7420f80210af6 0xd7c47980030012 0x2400181090032 0xc50887ea8033) (w 0x7fa00ec00910f2 0x15f4004402188da 0x2409183970042 0x7c4ef40218006))) (q (q (w 0x215a010c0090042 0x2400181ff08b6 0x138421a40218042 0x11b45878563130e) (w 0xc00f81ff072e 0x6420f80090246 0x1dcc2c98018804f 0x2443c8021004e)) (q (w 0x6458780088043 0xc2be8856804f 0x164c00b402d8012 0x640168b3f10f2) (w 0x1bda00bc0090042 0x154c17380d915da 0x5c43c82b10b26 0x9c0108019005a))))) (q (q (q (q (w 0x16f400e40178012 0x21e42bd8014803b 0x107c2c980170012 0x2c0200ac02d0032) (w 0x2443c8015003e 0x15f43db40158032 0x642c9800910f2 0x21e41588b128043)) (q (w 0x642a985bd004e 0x9e0048021002a 0x15ec30881f10fb5 0x9c2c988790dee) (w 0x842a980d905ce 0x5400480170032 0x4c2c98230802b 0x5e0048003002a))) (q (q (w 0x164c0094019803a 0x6400ec003002a 0x542cb80128033 0x69457c40218006) (w 0x6408e801310f2 0x9e0048003002a 0x2443c801d0d71 0x1240004031802a)) (q (w 0x1440e885ff028e 0x33c06f8b3d0e9e 0x21741ac81f10192 0x21e42ce85111652) (w 0x5c173802705ae 0x84009802d0aa6 0x474004803108d2 0x164c00180150032)))) (w 0x600180150026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8053661749),(2,1117016410968490048),(3,14631420108),(4,16643981365),(5,123709689569484),(6,8302034742799775105064),(7,100609676443681),(13,66800826248541567678816308),(14,8053907509),(15,16711688264),(17,9150553440590747852840),(18,123707340349597),(20,12953264180),(21,9150598488686548942902),(23,7674624737122832187528),(24,10201530421),(25,124824173590529663033212935),(35,9798992004),(53,121),(57,118209782013992),(59,110510113595432),(60,1753143),(75,9150553435096680005752),(76,8301958157964865118341),(77,8117504253867792375965),(78,104465886994472),(105,37782068115730203068801032),(107,245448422574926069058695310666755232196014489836134421),(114,86321663205428),(121,86321663090740),(132,136903559970902),(144,69521204589664903401627795),(147,227806659411078104409348145160),(153,11879686184),(160,95118829191208),(170,123709756268701),(181,90718635196456),(183,123709488177309),(194,2039860),(196,5030607102133954216126028211953705),(221,12953559197),(249,32644834507252272698957829),(250,881501563393400291938766487556),(252,1035923583015108649),(254,386601978054487695099226113023435073650719),(259,1071980420131061933),(260,123709488177302),(267,2150190453584585897409895756611588),(269,126456790745271),(273,15503646760),(280,136896043286552),(287,309517654655852341340592898077),(297,127006546518056),(300,436896446344929305),(321,123709488029868),(331,129756265242800),(335,869298644212678696),(352,103365100077108),(375,107606942294677603507314729),(377,9298172441277165543580),(378,103915527053364),(415,869299194304913553),(422,123709488029849),(424,574474001664461020513143545988),(439,1026937276696404100),(458,136353804419100),(462,250091696365773224897927086088),(486,229253879308365),(500,123709488152726),(559,138546787024920),(645,9150287705672744869909),(646,12544348975607361216585),(655,16644751446),(681,8322211925),(706,2072628),(708,1876020),(709,1744948),(738,1751936540138848260),(739,12953551031),(740,14352044320389790793794),(745,229254349103172),(757,3547421),(761,3252517),(768,3449129),(772,1783483730447679532),(786,3547457),(792,3481929),(811,3416421),(833,136351656640615),(880,8322482228),(884,118209782268063),(897,16644882519),(900,123709487784081),(905,16644751542),(931,12953321524),(959,118210453299357),(961,9150409303414520447096),(970,15973408940),(980,16711950551),(1002,12282331286),(1015,127008694149313),(1028,19647073881740212246355976),(1036,9150310206077084893214),(1040,1892542),(1044,3416405),(1048,123709487833241),(1063,88556251396616849887117316),(1084,2040039),(1091,1117015317564457080),(1093,118210453495967),(1098,1071984268623208631),(1099,89464347903039054343880729),(1103,1531279404817883209),(1107,1116958684795822145),(1108,1013431975707664541),(1129,1116998822741868631),(1134,1531279404348022804),(1135,9150553435095270719608),(1136,15101255870),(1163,3481957),(1175,1892574),(1180,69521425950597087592112275),(1184,12953510038),(1195,102762421323924269040902169),(1197,27808430103891370167140360),(1200,9150553440590747844638),(1202,14429905055),(1219,14899749047),(1249,14899749036),(1253,14899667116),(1257,1117010918578241656),(1259,257515709381282286892631638024),(1275,7969916788280344584325),(1276,8191327264457543311495),(1291,1139547059529613432),(1292,16913186940),(1315,999917878961954963),(1317,123709488177312),(1320,8302034752697594519705),(1332,1135043453593067585),(1335,70126220946839223790018693),(1351,1013431976714297489),(1376,123708011634845),(1392,1117016417612955768),(1395,136351656640599),(1399,9150233644879191466009),(1400,37782067949077225378332692),(1421,16644816983),(1427,16711753881),(1446,1695903),(1456,5679688767732671858479633814249497),(1467,15503990999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x443c8b270f4d 0x1ac00e80310012 0xe208800a8003 0x1afa004c0010b11) (w 0x42c5400b80d6 0x5600081848027 0x11a00bc5530211 0x1ef200cc06500e2)) (q (w 0x4160401d80d6 0x9e00085848043 0xbd2016c0010dc1 0x412c40318002) (w 0xde0008746806b 0x117a01cc00103e9 0x4072403b8002 0xfe00080f2807b))) (q (q (w 0xa200dc0010035 0x40b540298002 0x3e000800e8083 0xa7a021c0010281) (w 0x1ac3eb40018002 0xfe01f8046808b 0x106c19f801b151d 0x286400b8a168037)) (q (w 0xe542858af0802f 0xfa024c0170246 0x16f401d403d807a 0xfe03587e08077) (w 0x11342908a6f06a1 0x11ec44f404b882e 0x17941fb882909ce 0xd6402e812d13ae)))) (q (q (q (w 0x142c247839c809b 0x14636e81230f7a 0x142c2478359024d 0x14e36e81230f7a) (w 0x1a0a01fc009007d 0x2d34003405580d6 0x1e37c81551152 0x27202bc5bd0089)) (q (w 0xd3402b40598662 0x15401387f50d7e 0x10404b405780d6 0xc401040418086) (w 0x8240224021807a 0xa5c49c40318b7a 0x14fc26083e90266 0x484289823f08e2))) (q (q (w 0xb343ea80310f5a 0x48c3f088df008e 0x8436e82e900ae 0x9c3fa80730082) (w 0x4c00e80590a3e 0x2427d805500d6 0x114260800c8063 0x9c3fa80770b7a)) (q (w 0x15403580310a3e 0x3f40278032801b 0x17242e280a106ee 0x5342fb85f30c12) (w 0x7f40b280390296 0x19142a085eb122e 0x255c11f86490c7e 0x343d6851306b2))))) (q (q (q (q (w 0xb343ea820d04aa 0x1f843cb87ed001e 0x48c28589650df2 0x1b7424782e900ae) (w 0x1fd403980410042 0x7402c851f004e 0x4402a806b0026 0xe2019c0090062)) (q (w 0x17ac48b8165109e 0x14c3248645009e 0x1eb4289835912ae 0x4401980f9001a) (w 0x142c174848f0062 0x48c02080210dba 0x1be401387f500ae 0x3c28f896500e6))) (q (q (w 0x4c00e80590f2e 0x2403587e100aa 0x9c534400d8b26 0x343f48b77008a) (w 0x1ac573806b0f96 0x1ac11187e88023 0x3600a800d0022 0x1ac00680230ef1)) (q (w 0x46389806b0ec2 0x4412980010435 0x54006806b0ef2 0x4c00a801c8003) (w 0x46013803a801b 0x7600080350089 0x1ac3eb87790022 0x1ac3eb8779114e)))) (q (q (q (w 0x23400c802e8023 0x7e437481e10156 0xa0c17982471496 0x105c013804b02de) (w 0x27e45238047069a 0x4008844d0982 0x155429088948033 0x122010c4171042)) (q (w 0x4c006851f0202 0x294400184e88047 0xb2001c45103a2 0x26c3ea402780d6) (w 0x264252836f0f06 0x1ac58d8ae10822 0x240098025072e 0x1ac00c89d2805b))) (q (q (w 0x85449787e88033 0x18843008235005f 0x1f8428d83130676 0x643d6805b0ec2) (w 0x1c2434c81af051e 0x130400186dd05d2 0x44013806b0ef2 0x1be2001c0090002)) (q (w 0x4403580031062 0x67c01788088007 0x1c000805d00d6 0x1afc02e80d30dba) (w 0x13043bc87610006 0x1f8400c87ad06b2 0x34008802700d6 0x225a001c0090002)))))) (q (q (q (q (q (w 0x7cc06685ff042e 0xb7c2d1895b0ba6 0x17428d83590b4a 0xbba003c00d0002) (w 0xcec30f88290cae 0x62434c828f000e 0x13043cb87ed0fd2 0x1f8402e805104aa)) (q (w 0x4006802700d6 0xc3c49780090026 0xd344e586bf11c2 0x13043bc8003001e) (w 0x1ac00c87ad0022 0x1e58d851e8007 0x1c0a00cc0030e25 0x443d6851f0042))) (q (q (w 0x8603580190006 0xa1419d830f1041 0x15543128795040e 0x227c57087e90c92) (w 0xba424780070b26 0x5c3f0802d072a 0x3428f800f00d6 0x35a003c0090026)) (q (w 0x20a431888dd0a1a 0x275c2f285e9079a 0x9437c810116c2 0x1c35f805d00a2) (w 0x841cb83590a36 0x147c00b8019001e 0x1f843cb80110006 0x2403587790fda)))) (q (q (q (w 0x5400680010026 0xa003c3390007 0x165c00e40098052 0x165403587e90fde) (w 0xc1cb801f0016 0x1654118400f8012 0x4600380090016 0x441618ae70039)) (q (w 0x2bba00bc01500d6 0x3fc5bb804d0312 0x443bf89c30df2 0x3c03587ad0a36) (w 0x5c0eb84c1007e 0x36001800d0002 0x1a6437c83270035 0x1b7402881a9032a))) (q (q (w 0x5c00284c1001a 0x1ac3d6801100ba 0x4c001803f001e 0x147a002c0070002) (w 0x1e2002c0050b2e 0x1600b80050f52 0x2e00480150015 0xc03585c70ec1)) (q (w 0xc006c1bb000a 0x10e44fb81e2801f 0x261c01b8887086e 0x1d844a088df1116) (w 0xc004800f00d6 0x2603587cb000a 0x1eb402e800d00a5 0x25840d080270012))))) (q (q (w 0x250407c803f0f96 0xc03587d70ec2 0x14000800b0026 0xc035876111a6) (w 0x1ac0154001800a 0x2600280030002 0x2b0401b80231031 0x426c806b0ec2)) (w 0xc00580070012 0x15000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z927,Z2042,Z3510⟩,⟨Z190,(R u85 Z1169 85),Z2335,Z3901⟩,⟨Z519,Z1542,Z2627,Z3985⟩,⟨Z747,Z1796,(R u122 (R u121 Z2977 121) 122),Z4081⟩⟩,⟨⟨(R u65 Z65 65),Z971,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3616⟩,⟨Z320,Z1220,Z2368,Z3920⟩,⟨Z560,(R u127 Z1586 127),(R u120 Z2679 120),Z4024⟩,⟨Z784,(R Z1843 u44 44),(R u64 Z3172 64),Z4104⟩⟩,⟨⟨(R u65 Z127 65),(R Z1040 u92 92),(R Z2221 u123 123),Z3708⟩,⟨(R u65 Z434 65),(R (R Z1335 u89 89) u92 92),(R u127 Z2414 127),Z3938⟩,⟨(R Z614 u92 92),(R (R Z1654 u92 92) u128 128),Z2770,Z4043⟩,⟨Z807,(R u101 Z1895 101),(R u64 (R (R Z3285 u56 56) u63 63) 64),Z4124⟩⟩,⟨⟨Z172,(R u85 Z1104 85),Z2264,Z3786⟩,⟨Z486,Z1507,Z2468,Z3963⟩,⟨(R Z670 u69 69),Z1749,(R u127 Z2850 127),Z4062⟩,⟨Z824,Z1957,Z3397,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z933 u81 81),(R u120 Z2047 120),Z3521⟩,⟨Z261,Z1188,Z2343,Z3905⟩,⟨Z544,Z1549,(R (R Z2642 u113 113) u123 123),Z3997⟩,⟨Z767,Z1801,(R u122 (R u121 Z2981 121) 122),Z4085⟩⟩,⟨⟨(R u65 Z71 65),(R Z983 u81 81),(R (R Z2142 u41 41) u58 58),Z3641⟩,⟨Z335,(R u120 Z1224 120),Z2373,Z3925⟩,⟨(R (R Z588 u28 28) u44 44),Z1591,(R u120 Z2684 120),Z4029⟩,⟨Z788,Z1862,(R (R Z3183 u58 58) u61 61),Z4108⟩⟩,⟨⟨Z141,(R u85 Z1062 85),Z2252,Z3715⟩,⟨Z459,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u127 Z2420 127),Z3945⟩,⟨Z618,(R (R Z1658 u92 92) u128 128),(R u120 Z2792 120),Z4048⟩,⟨Z812,(R u101 (R Z1904 u69 69) 101),Z3319,Z4128⟩⟩,⟨⟨Z176,(R u85 Z1109 85),Z2268,Z3854⟩,⟨Z496,Z1516,(R Z2486 u128 128),Z3967⟩,⟨Z700,Z1754,(R u120 Z2891 120),Z4067⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z3436,Z4151⟩⟩⟩,⟨⟨⟨Z35,Z943,(R u120 Z2051 120),Z3564⟩,⟨Z287,(R Z1206 u56 56),Z2356,Z3909⟩,⟨Z548,Z1556,Z2647,Z4011⟩,⟨Z775,Z1814,(R u59 (R u57 Z3003 57) 59),Z4089⟩⟩,⟨⟨(R u1 Z104 1),(R Z1011 u28 28),Z2170,Z3656⟩,⟨Z378,Z1229,Z2380,Z3929⟩,⟨Z596,(R u127 Z1597 127),(R u120 Z2691 120),Z4035⟩,⟨Z792,Z1869,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z4114⟩⟩,⟨⟨Z151,(R u85 Z1073 85),Z2256,Z3760⟩,⟨Z471,(R (R Z1393 u89 89) u123 123),Z2426,Z3949⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),Z2796,Z4053⟩,⟨Z816,(R u37 Z1915 37),Z3327,Z4134⟩⟩,⟨⟨Z180,(R u21 Z1130 21),Z2275,Z3875⟩,⟨Z500,Z1529,(R (R Z2563 u49 49) u58 58),Z3971⟩,⟨Z721,Z1763,(R u120 Z2908 120),Z4071⟩,⟨Z898,(R u101 Z1997 101),Z3456,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z962,(R u120 Z2056 120),Z3570⟩,⟨Z291,Z1216,Z2362,Z3915⟩,⟨Z556,Z1582,Z2662,Z4019⟩,⟨Z780,(R Z1839 u44 44),Z3052,Z4098⟩⟩,⟨⟨(R u65 Z117 65),Z1022,Z2214,Z3668⟩,⟨Z403,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2409,Z3933⟩,⟨Z606,Z1606,(R u37 (R u21 Z2710 21) 37),Z4039⟩,⟨Z796,(R u101 Z1889 101),(R u64 Z3276 64),Z4118⟩⟩,⟨⟨Z159,(R u21 Z1080 21),Z2260,Z3778⟩,⟨Z475,(R (R Z1496 u89 89) u125 125),Z2435,Z3953⟩,⟨Z654,Z1726,(R u120 Z2839 120),Z4057⟩,⟨Z820,(R u101 Z1936 101),Z3339,Z4139⟩⟩,⟨⟨Z184,(R u85 Z1159 85),(R (R Z2325 u105 105) u125 125),Z3895⟩,⟨Z512,Z1537,(R Z2590 u113 113),Z3978⟩,⟨Z736,Z1773,(R u122 (R u121 Z2973 121) 122),Z4076⟩,⟨Z921,Z2016,Z3491,Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z928,(R u120 Z2043 120),Z3512⟩,⟨Z191,(R u85 Z1170 85),Z2340,Z3902⟩,⟨Z522,Z1543,Z2630,Z3987⟩,⟨Z751,Z1797,(R u122 (R u121 Z2978 121) 122),Z4082⟩⟩,⟨⟨(R u65 Z67 65),Z979,(R (R Z2139 u41 41) u44 44),Z3618⟩,⟨Z331,(R u120 Z1221 120),Z2369,Z3922⟩,⟨Z565,Z1587,(R u120 Z2680 120),Z4025⟩,⟨Z785,(R Z1844 u44 44),(R u64 Z3173 64),Z4105⟩⟩,⟨⟨(R u65 Z128 65),(R Z1041 u92 92),(R (R Z2222 u105 105) u123 123),Z3710⟩,⟨(R u65 Z437 65),Z1341,Z2415,Z3940⟩,⟨(R Z615 u92 92),(R (R Z1655 u92 92) u128 128),(R Z2777 u56 56),Z4044⟩,⟨Z809,(R u101 Z1896 101),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4125⟩⟩,⟨⟨Z173,(R u85 Z1106 85),Z2265,Z3810⟩,⟨Z488,Z1511,(R Z2482 u128 128),Z3964⟩,⟨Z671,Z1750,(R u127 Z2852 127),Z4063⟩,⟨Z825,(R u37 Z1959 37),Z3432,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z934 u81 81),Z2048,Z3524⟩,⟨Z284,Z1193,Z2345,Z3906⟩,⟨Z545,Z1551,(R (R Z2644 u113 113) u123 123),Z3999⟩,⟨Z768,Z1808,(R u122 (R u121 Z2982 121) 122),Z4086⟩⟩,⟨⟨Z87,(R Z985 u81 81),(R (R Z2143 u44 44) u58 58),Z3651⟩,⟨(R Z352 u69 69),(R u120 Z1226 120),Z2375,Z3926⟩,⟨(R (R Z589 u28 28) u44 44),(R u127 Z1592 127),(R u120 Z2685 120),Z4031⟩,⟨Z789,Z1865,(R (R Z3208 u125 125) u128 128),Z4109⟩⟩,⟨⟨Z147,(R u85 Z1064 85),Z2253,Z3716⟩,⟨Z462,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2421,Z3946⟩,⟨Z619,Z1659,(R u120 Z2793 120),Z4050⟩,⟨Z813,Z1905,Z3321,Z4130⟩⟩,⟨⟨Z177,(R u85 Z1110 85),Z2269,Z3861⟩,⟨Z497,Z1518,(R Z2487 u128 128),Z3968⟩,⟨Z718,Z1760,(R u120 Z2892 120),Z4068⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1988 101),Z3437,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z944,Z2052,Z3566⟩,⟨Z288,Z1213,Z2358,Z3910⟩,⟨Z551,Z1559,Z2650,Z4013⟩,⟨Z777,Z1815,(R u59 (R u57 Z3013 57) 59),Z4090⟩⟩,⟨⟨Z113,(R Z1013 u28 28),(R (R Z2192 u41 41) u44 44),Z3658⟩,⟨Z400,Z1288,Z2382,Z3930⟩,⟨Z598,(R u127 Z1598 127),(R u120 Z2692 120),Z4036⟩,⟨Z793,Z1870,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z4115⟩⟩,⟨⟨Z155,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2257,Z3762⟩,⟨Z472,(R u85 Z1475 85),(R u127 Z2427 127),Z3950⟩,⟨Z647,(R u101 (R u65 Z1698 65) 101),Z2804,Z4054⟩,⟨Z817,(R u101 Z1932 101),Z3328,Z4135⟩⟩,⟨⟨Z181,(R u85 Z1156 85),(R u101 Z2304 101),Z3876⟩,⟨Z502,Z1530,(R (R Z2565 u49 49) u58 58),Z3972⟩,⟨Z722,Z1765,(R (R u120 Z2909 120) u128 128),Z4072⟩,⟨Z899,(R u101 Z1998 101),Z3458,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z967,(R u120 Z2057 120),Z3572⟩,⟨Z293,(R u120 Z1217 120),Z2365,Z3916⟩,⟨Z557,(R u127 Z1583 127),Z2663,Z4020⟩,⟨Z781,(R Z1840 u44 44),(R u122 Z3092 122),Z4099⟩⟩,⟨⟨(R u65 Z118 65),(R Z1036 u92 92),(R (R Z2217 u105 105) u123 123),Z3670⟩,⟨Z404,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u127 Z2411 127),Z3934⟩,⟨Z609,(R Z1627 u28 28),(R u101 (R u85 Z2736 85) 101),Z4040⟩,⟨Z797,(R u101 Z1890 101),(R u64 Z3277 64),Z4119⟩⟩,⟨⟨Z160,(R u21 Z1083 21),Z2261,Z3780⟩,⟨Z477,Z1500,(R u64 Z2449 64),Z3954⟩,⟨(R Z665 u69 69),Z1727,(R u127 (R u120 Z2840 120) 127),Z4058⟩,⟨Z821,(R u101 Z1937 101),Z3340,Z4141⟩⟩,⟨⟨Z185,(R u85 Z1166 85),Z2329,Z3896⟩,⟨Z513,Z1538,Z2594,Z3979⟩,⟨Z737,Z1774,(R u122 (R u121 Z2974 121) 122),Z4077⟩,⟨Z922,Z2022,Z3500,Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z929,(R u120 Z2045 120),Z3514⟩,⟨Z247,Z1182,Z2341,Z3903⟩,⟨Z541,Z1546,Z2639,Z3993⟩,⟨Z757,Z1799,(R u122 (R u121 Z2979 121) 122),Z4083⟩⟩,⟨⟨(R u65 Z68 65),Z980,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3619⟩,⟨Z333,Z1222,Z2370,Z3923⟩,⟨(R Z586 u28 28),(R u127 Z1588 127),Z2681,Z4026⟩,⟨Z786,Z1849,(R u64 Z3174 64),Z4106⟩⟩,⟨⟨(R u65 Z129 65),(R u21 (R Z1059 u5 5) 21),Z2250,Z3712⟩,⟨(R u65 Z443 65),(R (R Z1362 u25 25) u28 28),(R u127 Z2416 127),Z3943⟩,⟨(R Z616 u92 92),(R Z1656 u128 128),(R u120 Z2790 120),Z4045⟩,⟨Z810,(R u101 Z1898 101),Z3317,Z4126⟩⟩,⟨⟨Z174,(R u85 Z1107 85),Z2266,Z3813⟩,⟨Z491,Z1512,(R Z2484 u128 128),Z3965⟩,⟨Z694,Z1751,(R u120 Z2886 120),Z4065⟩,⟨Z826,(R u37 Z1961 37),Z3433,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z936,(R u120 Z2049 120),Z3545⟩,⟨Z285,Z1194,Z2346,Z3907⟩,⟨Z546,Z1552,(R Z2645 u123 123),Z4001⟩,⟨Z770,Z1811,(R u59 (R u57 Z3001 57) 59),Z4087⟩⟩,⟨⟨(R u1 Z90 1),(R Z988 u81 81),Z2161,Z3653⟩,⟨Z360,(R u120 Z1227 120),Z2376,Z3927⟩,⟨(R (R Z590 u28 28) u44 44),(R u127 Z1595 127),(R u120 Z2686 120),Z4032⟩,⟨Z790,Z1866,(R u127 Z3257 127),Z4111⟩⟩,⟨⟨Z149,(R u85 Z1066 85),Z2254,Z3756⟩,⟨Z463,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u127 Z2424 127),Z3947⟩,⟨Z621,(R u37 (R u1 Z1666 1) 37),(R u120 Z2794 120),Z4051⟩,⟨Z814,(R u37 Z1906 37),Z3322,Z4131⟩⟩,⟨⟨Z178,(R u85 Z1111 85),Z2271,Z3866⟩,⟨Z498,Z1519,Z2541,Z3969⟩,⟨Z719,Z1761,(R (R u120 Z2906 120) u128 128),Z4069⟩,⟨Z883,(R u101 Z1995 101),Z3439,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z945,(R u120 Z2053 120),Z3568⟩,⟨Z289,Z1214,Z2359,Z3911⟩,⟨Z554,Z1561,Z2651,Z4017⟩,⟨Z778,Z1817,(R u59 (R u57 Z3014 57) 59),Z4092⟩⟩,⟨⟨(R u65 Z115 65),(R Z1014 u28 28),Z2201,Z3661⟩,⟨Z401,(R (R Z1309 u25 25) u28 28),Z2386,Z3931⟩,⟨Z602,(R u127 Z1599 127),Z2693,Z4037⟩,⟨Z794,(R u37 Z1873 37),(R (R u127 (R Z3262 u123 123) 127) u128 128),Z4116⟩⟩,⟨⟨Z156,Z1076,Z2258,Z3763⟩,⟨Z473,(R u85 Z1481 85),(R u127 Z2428 127),Z3951⟩,⟨Z648,Z1712,(R u127 (R u120 Z2837 120) 127),Z4055⟩,⟨Z818,(R u101 Z1933 101),Z3331,Z4136⟩⟩,⟨⟨Z182,(R u85 Z1157 85),(R u101 Z2311 101),Z3881⟩,⟨Z503,Z1532,(R (R Z2566 u49 49) u58 58),Z3973⟩,⟨Z723,Z1770,(R (R u120 Z2910 120) u128 128),Z4073⟩,⟨Z904,(R u101 Z1999 101),Z3467,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z969,Z2059,Z3578⟩,⟨(R Z295 u69 69),(R u120 Z1218 120),Z2366,Z3918⟩,⟨Z558,Z1584,(R u120 Z2674 120),Z4022⟩,⟨Z782,Z1841,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4100⟩⟩,⟨⟨(R u65 Z125 65),(R Z1037 u92 92),(R (R Z2219 u105 105) u123 123),Z3689⟩,⟨Z405,(R (R Z1313 u25 25) u58 58),Z2412,Z3935⟩,⟨(R Z612 u92 92),Z1635,(R u101 (R u85 Z2742 85) 101),Z4041⟩,⟨Z805,(R u101 Z1891 101),(R u64 Z3280 64),Z4121⟩⟩,⟨⟨Z161,(R u21 Z1086 21),Z2262,Z3782⟩,⟨Z478,Z1501,(R Z2457 u44 44),Z3958⟩,⟨(R Z666 u69 69),Z1732,(R u127 (R u120 Z2841 120) 127),Z4059⟩,⟨Z822,(R u101 Z1938 101),Z3341,Z4142⟩⟩,⟨⟨Z186,(R u85 Z1167 85),Z2330,Z3897⟩,⟨Z517,Z1540,(R Z2617 u49 49),Z3981⟩,⟨Z742,Z1775,(R u122 (R u121 Z2975 121) 122),Z4079⟩,⟨Z923,Z2029,Z3501,Z923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z932 u81 81),Z2046,Z3517⟩,⟨Z258,Z1187,Z2342,Z3904⟩,⟨Z542,Z1548,(R (R Z2641 u113 113) u123 123),Z3995⟩,⟨Z762,Z1800,(R u122 (R u121 Z2980 121) 122),Z4084⟩⟩,⟨⟨(R u65 Z70 65),Z982,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3620⟩,⟨Z334,(R u120 Z1223 120),Z2371,Z3924⟩,⟨(R Z587 u44 44),(R u127 Z1589 127),Z2682,Z4027⟩,⟨Z787,Z1854,Z3178,Z4107⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1060 85),Z2251,Z3713⟩,⟨(R (R Z455 u89 89) u105 105),Z1384,(R u127 Z2418 127),Z3944⟩,⟨(R Z617 u92 92),(R (R Z1657 u92 92) u128 128),(R u120 Z2791 120),Z4047⟩,⟨Z811,(R u101 Z1901 101),Z3318,Z4127⟩⟩,⟨⟨Z175,(R u85 Z1108 85),Z2267,Z3830⟩,⟨Z492,Z1513,(R Z2485 u128 128),Z3966⟩,⟨Z697,Z1753,(R u120 Z2888 120),Z4066⟩,⟨Z827,(R u101 Z1985 101),Z3434,Z4149⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z941,Z2050,Z3563⟩,⟨Z286,Z1199,Z2348,Z3908⟩,⟨Z547,Z1553,(R (R Z2646 u113 113) u123 123),Z4003⟩,⟨Z773,Z1813,(R u59 (R u57 Z3002 57) 59),Z4088⟩⟩,⟨⟨(R u1 Z92 1),Z989,(R Z2165 u105 105),Z3654⟩,⟨Z366,(R u120 Z1228 120),Z2377,Z3928⟩,⟨(R (R Z591 u28 28) u44 44),Z1596,(R u120 Z2690 120),Z4034⟩,⟨Z791,Z1867,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z4112⟩⟩,⟨⟨Z150,(R u85 Z1068 85),Z2255,Z3759⟩,⟨Z469,(R (R Z1392 u92 92) u123 123),(R u127 Z2425 127),Z3948⟩,⟨Z622,(R u37 (R u1 Z1672 1) 37),(R u120 Z2795 120),Z4052⟩,⟨Z815,(R u37 Z1907 37),Z3325,Z4133⟩⟩,⟨⟨Z179,Z1128,Z2273,Z3868⟩,⟨Z499,Z1527,(R (R Z2562 u49 49) u58 58),Z3970⟩,⟨Z720,Z1762,(R (R u120 Z2907 120) u128 128),Z4070⟩,⟨Z894,(R u101 Z1996 101),Z3454,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z946,(R u120 Z2054 120),Z3569⟩,⟨Z290,(R u120 Z1215 120),Z2361,Z3913⟩,⟨Z555,Z1580,Z2657,Z4018⟩,⟨Z779,Z1818,(R u59 (R u57 Z3015 57) 59),Z4097⟩⟩,⟨⟨(R u65 Z116 65),(R Z1015 u28 28),Z2203,Z3665⟩,⟨Z402,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2389,Z3932⟩,⟨Z604,Z1600,Z2697,Z4038⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z4117⟩⟩,⟨⟨Z158,(R u21 Z1077 21),Z2259,Z3776⟩,⟨Z474,(R u85 Z1487 85),Z2430,Z3952⟩,⟨Z651,Z1724,(R u120 Z2838 120),Z4056⟩,⟨Z819,(R u101 Z1934 101),Z3337,Z4138⟩⟩,⟨⟨Z183,(R u85 Z1158 85),(R u101 Z2317 101),Z3889⟩,⟨Z510,Z1536,(R Z2567 u58 58),Z3974⟩,⟨Z724,Z1771,(R (R u120 Z2911 120) u128 128),Z4074⟩,⟨Z920,Z2011,Z3488,Z920⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z970,Z2117,Z3615⟩,⟨(R Z298 u69 69),Z1219,Z2367,Z3919⟩,⟨Z559,Z1585,(R u120 Z2678 120),Z4023⟩,⟨Z783,(R Z1842 u44 44),Z3158,Z4103⟩⟩,⟨⟨(R u65 Z126 65),Z1038,(R (R Z2220 u105 105) u123 123),Z3707⟩,⟨(R u1 Z417 1),(R (R Z1314 u28 28) u58 58),Z2413,Z3937⟩,⟨Z613,(R Z1653 u92 92),Z2753,Z4042⟩,⟨Z806,(R u101 Z1894 101),(R u64 Z3283 64),Z4122⟩⟩,⟨⟨Z164,(R u85 Z1103 85),Z2263,Z3783⟩,⟨Z479,Z1504,Z2463,Z3959⟩,⟨(R Z668 u69 69),Z1734,(R u127 Z2849 127),Z4060⟩,⟨Z823,(R u101 Z1940 101),Z3351,Z4143⟩⟩,⟨⟨Z187,(R u85 Z1168 85),Z2332,Z3900⟩,⟨Z518,Z1541,Z2626,Z3983⟩,⟨Z746,Z1791,(R u122 (R u121 Z2976 121) 122),Z4080⟩,⟨Z926,(R Z2035 u56 56),Z3509,Z926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
