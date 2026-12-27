import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550679928886) (lf 57349) (lf 57349)) (lf 100617059377319) (lf 1925325) (lf 70927023726655)) (node (node (lf 7379382255801213173892) (lf 16644923512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745419407) (lf 122610110882003) (lf 3178801)) (node (lf 87421443301511) (lf 1548349) (lf 140202699612375) (lf 3383707)) (node (lf 8191210140627843072142) (lf 96718788228421268288176160) (lf 2056427) (lf 10603749406))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 5436465223) (lf 70927023841345)) (node (lf 927837191354310790) (lf 11879702673) (lf 15101272265) (lf 3227975)) (node (lf 7896026205551422750854) (lf 106115557138605) (lf 1585337444088922144) (lf 117657408552976)) (node (lf 35736342700049) (lf 1630403) (lf 17114718383) (lf 13422362659))) (node (node (node (lf 13355835527) (lf 13422649416) (lf 13355835527) (lf 13355835527)) (lf 1044931881915941000) (lf 8781650092566125265038) (lf 3482023)) (node (lf 29139004497941) (lf 12282388627) (lf 15101288605) (lf 3359067)) (node (lf 972861642219094152) (lf 35738356211759) (lf 128108608413863) (lf 10201096216)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 2056419) (lf 123156577386536))) (node (node (node (lf 79791760605864921497911300) (lf 15772418144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 1761491) (lf 3522847)) (node (lf 1237015) (lf 170427993604118) (lf 53332690001999) (lf 3244399)) (node (lf 12684861595) (lf 140200686117039) (lf 66527500509225) (lf 100066027552796)) (node (lf 55528088969221) (lf 44535120453641) (lf 2040040) (lf 12080472116)))) (node (node (node (node (lf 1597573) (lf 117660629778496) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 1794243) (lf 1720445434923434046)) (node (node (lf 112709673787525) (lf 138555109113976) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959783715618958) (lf 972895731106496662) (lf 3424567)) (node (lf 118207768879239) (lf 35738221977645) (lf 122609976598687) (lf 3309953)) (node (lf 35736342749213) (lf 106115691421857) (lf 15906480301) (lf 123155906297886))) (node (node (node (lf 13221666949) (lf 1597540) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 5302181903) (lf 70926889590881)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 14564270233) (lf 3457353)) (node (lf 1261025489527685140) (lf 139101174472877) (lf 15101206689) (lf 9664552976)) (node (lf 88521357631641) (lf 55530505183301) (lf 140203773255855) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 139651399532616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 53331750395921) (lf 3211529)) (node (lf 99516339626131) (lf 1387141674136010772) (lf 2072801) (lf 3473761)) (node (lf 50029859676187) (lf 69823350956079) (lf 1071984270166769830) (lf 123155503644696)) (node (lf 123708011454617) (lf 113812943986823) (lf 1859763) (lf 136350717116456))) (node (node (node (lf 92919001325703) (lf 15435874404) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 14430134419) (lf 3309863)) (node (lf 30238650343447) (lf 104465887019158) (lf 53332689936415) (lf 3482023)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 136904835915977) (lf 117658213859356)) (node (lf 99517413499013) (lf 12101532530700077006856) (lf 17114833147) (lf 139650057355316)))) (node (node (node (node (lf 106662426886276) (lf 12885778496) (lf 106662426886276) (lf 106662426886276)) (lf 819750800968704134) (lf 5436448837) (lf 140203773386943)) (node (lf 918828892453732493) (lf 35737416605713) (lf 14564384969) (lf 3350935)) (node (lf 118209782145171) (lf 68723839311901) (lf 9371954918371161194654) (lf 9663963152)) (node (lf 53328528793625) (lf 106115624304816) (lf 69826438291535) (lf 136350046027806))) (node (node (node (lf 2617368583) (lf 16644595832) (lf 2617368583) (lf 2617368583)) (lf 128104984289447) (lf 14966989007) (lf 3195139)) (node (lf 1812111379) (lf 12953460905) (lf 136904298930329) (lf 3244363)) (node (lf 88520954929289) (lf 139100905971869) (lf 1892455) (lf 139647641436176)) (node (lf 88521357598865) (lf 13490495621) (lf 16040927409) (lf 17046683683))) (node (node (node (lf 13745036271621) (lf 14362173526) (lf 13745036271621) (lf 13745036271621)) (lf 128655344124076) (lf 15101206735) (lf 3277079)) (node (lf 10537345173) (lf 103366241173652) (lf 2072781) (lf 3539301)) (node (lf 102815008776339) (lf 69823216672799) (lf 57731273498697) (lf 15771828248)) (node (lf 8265006124671624773776) (lf 127008023109831) (lf 991333) (lf 105565196386356))) (node (node (node (lf 110510650499205) (lf 16912449636) (lf 110510650499205) (lf 110510650499205)) (lf 7449485359) (lf 1613973) (lf 3457321)) (node (lf 47832447000599) (lf 4228358203) (lf 69825364418591) (lf 3449251)) (node (lf 105014166282391) (lf 140200551768223) (lf 15638012073) (lf 136349911810076)) (node (lf 56628003282983) (lf 8560262142083443769540) (lf 17114816699) (lf 109963377180726)))) (node (node (node (node (lf 4630683653) (lf 139650862661696) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652230) (lf 1679557) (lf 140203706269886)) (node (lf 113809185431687) (lf 97318524493969) (lf 136904298930391) (lf 3506497)) (node (lf 118209782145159) (lf 139101174472891) (lf 70925010329681) (lf 105562780467216)) (node (lf 53328528777241) (lf 106115489988768) (lf 17114718439) (lf 12080021539))) (node (node (node (lf 10134560903) (lf 117661166649416) (lf 10134560903) (lf 10134560903)) (lf 792726454291169416) (lf 16040714439) (lf 3293443)) (node (lf 1220629) (lf 12282405043) (lf 1827035) (lf 3424599)) (node (lf 119307817394313) (lf 1564735) (lf 1612345848116068390) (lf 92369177608216)) (node (lf 123705863954577) (lf 47834058006599) (lf 130857723297968) (lf 11274838056))) (node (node (node (lf 22541666230281) (lf 139652339056726) (lf 22541666230281) (lf 22541666230281)) (lf 11879686309) (lf 14027432081) (lf 3473689)) (node (lf 99516339626117) (lf 1499191) (lf 1826911) (lf 3506535)) (node (lf 981886983952621714) (lf 106115691372719) (lf 57731273269289) (lf 86871887822876)) (node (lf 24741763391493) (lf 7896134315035445444742) (lf 827445) (lf 117659824472116))) (node (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 188022797295638) (lf 3195179)) (node (lf 84023517546408279781031942) (lf 12685107355) (lf 123710025162911) (lf 3219847)) (node (lf 122608365592727) (lf 1581121) (lf 909419) (lf 92369580261406)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 16980484285) (lf 126456051843126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650191573046) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 1695939) (lf 70927023595583)) (node (node (lf 7379454313395251101828) (lf 16913358972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452263) (lf 122610110881943) (lf 3211569)) (node (lf 100615985504407) (lf 35738222026805) (lf 122610245099679) (lf 3441023)) (node (lf 8191210140077751713934) (lf 11806492703664705503264) (lf 13429788191944845393964) (lf 13087522846))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 7449747535) (lf 70927023808609)) (node (lf 6493974569610265067656) (lf 106114751766697) (lf 16711950553) (lf 3293511)) (node (lf 1253401) (lf 106115557138589) (lf 12987084341976450596896) (lf 123154966773776)) (node (lf 53328528744465) (lf 1728707) (lf 16040714415) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 15772221512) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 1712209) (lf 3514795)) (node (lf 29138736029701) (lf 12550824083) (lf 2072795) (lf 3318163)) (node (lf 972865490711134344) (lf 35738356211743) (lf 1071984270166999238) (lf 13087473688)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 2056403) (lf 11275108392))) (node (node (node (lf 84122371432583) (lf 136354475212896) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 1794259) (lf 3178789)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 69825498701911) (lf 3285391)) (node (lf 10805813397) (lf 140200686117023) (lf 16712016103) (lf 105563585773596)) (node (lf 88255274414894044026257412) (lf 12101532530700077023300) (lf 2040024) (lf 15772057652)))) (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 1925339) (lf 1720445434923302974)) (node (node (lf 95118293082253) (lf 139654620758136) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 999917878962077846) (lf 3473719)) (node (lf 118209782161559) (lf 35738221977629) (lf 140202699579551) (lf 83572547584016)) (node (lf 53328528793629) (lf 106115691323553) (lf 139104127393965) (lf 10604019742))) (node (node (node (lf 13221798021) (lf 15435874371) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 7449862223) (lf 70926889394241)) (node (lf 7674638256168252850312) (lf 12953460909) (lf 16711884953) (lf 3490121)) (node (lf 1261025489527685128) (lf 139101174472861) (lf 1013431976446263456) (lf 15771762704)) (node (lf 88521357631633) (lf 55530236715013) (lf 9372022478413690945710) (lf 1925155))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 53331750363153) (lf 3211535)) (node (lf 12147925139) (lf 103915996995749) (lf 1843357) (lf 3490145)) (node (lf 87421711769747) (lf 69823350956063) (lf 1071983720075411622) (lf 10201366552)) (node (lf 123708011454609) (lf 127008023060679) (lf 1728691) (lf 138549740404776))) (node (node (node (lf 110511187370119) (lf 876644) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 1777875) (lf 3326247)) (node (lf 47830836387863) (lf 100617260679318) (lf 69825498701855) (lf 3252619)) (node (lf 86441664369572614550798350) (lf 105015642808479) (lf 136904835915945) (lf 123155772080156)) (node (lf 98967590600869) (lf 128106595147973) (lf 16980599003) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 15772155968) (lf 1089541) (lf 1089541)) (lf 1035927981531660455) (lf 7315497029) (lf 140204511707358)) (node (lf 918828892453707908) (lf 35737416572945) (lf 16711885015) (lf 3375425)) (node (lf 100615985488007) (lf 68723570810909) (lf 9371954918371161129118) (lf 92368640737296)) (node (lf 35736342749201) (lf 106115624304800) (lf 69826438291503) (lf 138549069316126))) (node (node (node (lf 4764852231) (lf 16913031292) (lf 4764852231) (lf 4764852231)) (lf 97318121808009) (lf 16040730831) (lf 3227907)) (node (lf 10134659219) (lf 11879653521) (lf 136903761928345) (lf 3293515)) (node (lf 119307817394327) (lf 139100905906333) (lf 61029808136231) (lf 85772107743256)) (node (lf 106113677910169) (lf 13758931077) (lf 15906709713) (lf 98967321215016))) (node (node (node (lf 22541666164741) (lf 15772336214) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 14027448465) (lf 3375385)) (node (lf 99516071190661) (lf 99517749035156) (lf 1679517) (lf 3359079)) (node (lf 120409073901723) (lf 106115691405495) (lf 57731273498665) (lf 136349643374616)) (node (lf 303139) (lf 118211393151111) (lf 991285) (lf 12080144436))) (node (node (node (lf 92919001325701) (lf 17046683748) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 118761350267028) (lf 3506473)) (node (lf 47832446984211) (lf 4094124059) (lf 140202833862875) (lf 3506553)) (node (lf 122606352326807) (lf 7084410014100092207262) (lf 136904835670185) (lf 138548935098396)) (node (lf 30239321546759) (lf 7969930299079227113608) (lf 2072701) (lf 117659958689846)))) (node (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1941709) (lf 1148555359906676926)) (node (lf 96217938927759) (lf 11879702697) (lf 123709622509721) (lf 3522881)) (node (lf 6715326495144419672198) (lf 103916399665309) (lf 53332689952801) (lf 9664225296)) (node (lf 35736342732817) (lf 565315) (lf 16040911055) (lf 12214255651))) (node (node (node (lf 11208302727) (lf 123158724870216) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957412) (lf 13893165199) (lf 3326211)) (node (lf 15944596496403) (lf 12550840499) (lf 1794203) (lf 3473751)) (node (lf 720660063086346376) (lf 35738356244535) (lf 13208364209916567142438) (lf 98966247473176)) (node (lf 123708011454623) (lf 56630687899719) (lf 130857723101360) (lf 13087604776))) (node (node (node (lf 40133852274697) (lf 15033204832) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 15101206729) (lf 3490073)) (node (lf 12147990677) (lf 34638307581975) (lf 53332690034775) (lf 3539303)) (node (lf 1286173) (lf 106115691372703) (lf 66527500738633) (lf 10469269532)) (node (lf 55528357437477) (lf 8486430125394151096454) (lf 2039929) (lf 123157382692916))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 188022327394326) (lf 3244331)) (node (lf 87421443301523) (lf 12819325107) (lf 140202833862863) (lf 3375485)) (node (lf 8191075032088930599054) (lf 70922862583857) (lf 1941739) (lf 98966650126366)) (node (lf 56628540137479) (lf 1695949) (lf 139105000063164) (lf 12214689846))))) (node (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 1794255) (lf 69826438225983)) (node (node (lf 7379454317793297612932) (lf 17046683755) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226767) (lf 999917878962176198) (lf 3391797)) (node (lf 118208171548823) (lf 35738222026781) (lf 140202699612319) (lf 3506559)) (node (lf 1318945) (lf 11806492703664571285536) (lf 16980484301) (lf 109961766567966))) (node (node (node (lf 11074117765) (lf 15033983072) (lf 11074117765) (lf 11074117765)) (lf 10920940888539839889416) (lf 6375989319) (lf 70927023808577)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 15101272217) (lf 3375433)) (node (lf 10330320810210796666888) (lf 139101174472885) (lf 1585337444088807456) (lf 9664495632)) (node (lf 53330676293657) (lf 1859779) (lf 140203773452495) (lf 15033172003))) (node (node (node (lf 13355901063) (lf 136352864600136) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 53331750412361) (lf 3547567)) (node (lf 10182836931262867980292) (lf 837769598330101906) (lf 1794205) (lf 3375457)) (node (lf 972865490711117960) (lf 69823350956087) (lf 1071984270166999206) (lf 109961363914776)) (node (lf 106113677861009) (lf 118211393167559) (lf 2056371) (lf 126455112319016))) (node (node (node (lf 92918464454791) (lf 138553498501216) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 1728659) (lf 3326245)) (node (lf 47830433718291) (lf 105015642742935) (lf 53332690001951) (lf 3309935)) (node (lf 12684894365) (lf 105015911309471) (lf 15638257865) (lf 13087506460)) (node (lf 99517413531813) (lf 12101532526851584983048) (lf 16712007896) (lf 136351522422836)))) (node (node (node (node (lf 1597575) (lf 12885721152) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 1053962173398220994) (lf 14093889002892771967038)) (node (node (lf 112710479126669) (lf 139654889193596) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 999917328870719638) (lf 3506487)) (node (lf 100615985488019) (lf 35738221912093) (lf 140202699514015) (lf 85771570872336)) (node (lf 18144022437905) (lf 106115557105825) (lf 1135037413930401964) (lf 126454441230366))) (node (node (node (lf 7231862348606289805445) (lf 15436636262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 7449731087) (lf 70926620958785)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 136904298930377) (lf 3539273)) (node (lf 1261025489527668744) (lf 103915996946589) (lf 128658297348290) (lf 136349106503696)) (node (lf 106113677910173) (lf 11953940561512599404548) (lf 16040960233) (lf 16643981347))) (node (node (node (lf 22541666164743) (lf 14362116182) (lf 22541666164743) (lf 22541666164743)) (lf 1925295) (lf 14027448521) (lf 3293455)) (node (lf 86321931657349) (lf 103915996881045) (lf 15101173917) (lf 3514795)) (node (lf 102815008792731) (lf 69823216705591) (lf 1908841) (lf 126454038577176)) (node (lf 7084274890716363292816) (lf 118210990497927) (lf 137454121795762) (lf 139649252048936))) (node (node (node (lf 110512261111943) (lf 1925220) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 1728661) (lf 3375401)) (node (lf 30238247673863) (lf 104465886920854) (lf 69825364451415) (lf 3375481)) (node (lf 86441664369572614550765582) (lf 140200551833775) (lf 16712016073) (lf 10469802012)) (node (lf 94569275629700) (lf 110514274869385) (lf 16980598971) (lf 12214362166)))) (node (node (node (node (lf 1409359877) (lf 136352327729216) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 1712333) (lf 140204511707326)) (node (lf 9961593105863934074886) (lf 11215841098488869093392) (lf 14564384921) (lf 3440961)) (node (lf 118208171532423) (lf 106115557187765) (lf 9371954918370892693662) (lf 98965710602256)) (node (lf 53330676293663) (lf 869299194305052832) (lf 13503516619794991923246) (lf 139648580960286))) (node (node (node (lf 2617434119) (lf 17046683715) (lf 2617434119) (lf 2617434119)) (lf 128104447385737) (lf 14027448463) (lf 3252619)) (node (lf 10403111059) (lf 12953460881) (lf 9150593986187843141784) (lf 3342667)) (node (lf 119307280507017) (lf 7084401006900703232156) (lf 1612349146718330950) (lf 86871619387416)) (node (lf 123705863954585) (lf 918844288368394372) (lf 15906709681) (lf 100066832859176))) (node (node (node (lf 40133852209157) (lf 136353804124246) (lf 40133852209157) (lf 40133852209157)) (lf 4094009381) (lf 14027432137) (lf 3408153)) (node (lf 10268876933) (lf 846776247694688404) (lf 2072733) (lf 3424615)) (node (lf 981886983952629915) (lf 106115691405471) (lf 66527500755017) (lf 138548666662936)) (node (lf 319523) (lf 127007486173319) (lf 1024101) (lf 13087703092))) (node (node (node (lf 110511187370117) (lf 15435915366) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 1761367) (lf 3522857)) (node (lf 47832447049751) (lf 12819341499) (lf 123710025162959) (lf 3539321)) (node (lf 105014166282383) (lf 9371810785588751483038) (lf 1117020816129196200) (lf 139648446742556)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 1711438235534458940) (lf 123157516910646)))) (node (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (lf 26940786663433) (lf 1679501) (lf 70927023841401)) (node (lf 113810124972175) (lf 106114751783057) (lf 119311441666201) (lf 3547567)) (node (lf 7895918115861830975622) (lf 139100906021045) (lf 1585337444088922192) (lf 13087408144)) (node (lf 53328528777233) (lf 581699) (lf 16040911023) (lf 12885426211))) (node (node (node (lf 13355786375) (lf 13422592072) (lf 13355786375) (lf 13355786375)) (lf 1044928033423917192) (lf 16040845519) (lf 3350935)) (node (lf 29138736029715) (lf 12148170899) (lf 14967070875) (lf 3490135)) (node (lf 7969714099905612644488) (lf 35738356244511) (lf 131407277777095) (lf 100065759117336)) (node (lf 88521223381137) (lf 47833655336967) (lf 130857454665904) (lf 109962437656616))) (node (node (node (lf 40134926016521) (lf 126458870415456) (lf 40134926016521) (lf 40134926016521)) (lf 11879686285) (lf 14027399313) (lf 3522841)) (node (lf 12147925125) (lf 170428463505446) (lf 69825498701915) (lf 3309933)) (node (lf 33537051025429) (lf 140200686117047) (lf 66527500738601) (lf 92369446043676)) (node (lf 29139809902597) (lf 8486466157489704943750) (lf 206716776947816) (lf 12080414772))) (node (node (node (lf 110512261177481) (lf 139653412798566) (lf 110512261177481) (lf 110512261177481)) (lf 11879702671) (lf 1540282755446259734) (lf 3309867)) (node (lf 100615582834835) (lf 12819325083) (lf 123710025097375) (lf 3416479)) (node (lf 8191210140627843104918) (lf 11806208975238779502624) (lf 1958123) (lf 100066161770526)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 2089087) (lf 15772074038))))) (node (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 1925327) (lf 1720445434923434078)) (node (node (lf 86321394720901) (lf 17047576702) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 999917878962176150) (lf 3359031)) (node (lf 100615582834823) (lf 68723839311931) (lf 140202699579599) (lf 3539327)) (node (lf 18144022470681) (lf 106115691421873) (lf 16980484269) (lf 117658348077086))) (node (node (node (lf 11074183301) (lf 819267) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 7449731143) (lf 70927023611969)) (node (lf 7674638247921714299016) (lf 11879686313) (lf 16711885001) (lf 3424585)) (node (lf 10330320810210796666888) (lf 106115557073053) (lf 15101321377) (lf 126453501706256)) (node (lf 53330676293649) (lf 1613893) (lf 140203773452463) (lf 819235))) (node (node (node (lf 13356032135) (lf 138551887888456) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 53331750395977) (lf 3383707)) (node (lf 99516071190675) (lf 1482805) (lf 1843405) (lf 3440993)) (node (lf 32437673631771) (lf 35738356146207) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 123705863905425) (lf 127007486189767) (lf 1859795) (lf 15771959336))) (node (node (node (lf 110510650499207) (lf 139653010145376) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 14698602707) (lf 3211559)) (node (lf 17044108140551) (lf 104465887019174) (lf 69825498701903) (lf 3342703)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 15638257833) (lf 109961632350236)) (node (lf 99517145063557) (lf 12101532530700077023240) (lf 16712007896) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 1679437) (lf 140204578693311)) (node (lf 112711552868493) (lf 35737416605737) (lf 15101272279) (lf 3522871)) (node (lf 118208171532435) (lf 68723839311917) (lf 8265145767599913156766) (lf 86871082516496)) (node (lf 35736342749209) (lf 869299194305052832) (lf 1957999) (lf 15771877406))) (node (node (node (lf 2617319431) (lf 16643981379) (lf 2617319431) (lf 2617319431)) (lf 128104447402149) (lf 14027448519) (lf 14167680482238421467200)) (node (lf 1543675923) (lf 106114751733905) (lf 123709622395033) (lf 3195211)) (node (lf 119307280507029) (lf 139100905971885) (lf 13134568226422339960868) (lf 138548129792016)) (node (lf 123705863954589) (lf 13758963909) (lf 16040960177) (lf 16912449571))) (node (node (node (lf 40133852209159) (lf 126458199326806) (lf 40133852209159) (lf 40133852209159)) (lf 1925307) (lf 114912858284177) (lf 3277077)) (node (lf 99516339658901) (lf 103366241173668) (lf 16980385949) (lf 3539297)) (node (lf 120407194837147) (lf 69823216672815) (lf 66527500755045) (lf 10201423896)) (node (lf 8264866511433774596240) (lf 127007083520135) (lf 1024121) (lf 100067638165556))) (node (node (node (lf 84122371432581) (lf 16643981412) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 1777813) (lf 3424553)) (node (lf 47830433718279) (lf 855784546461073558) (lf 69825364418639) (lf 3424633)) (node (lf 105014166282395) (lf 140200551833759) (lf 16712016041) (lf 126454307012636)) (node (lf 1368103) (lf 119310502125705) (lf 17114816731) (lf 13087719478)))) (node (node (node (node (lf 2483200005) (lf 138551351017536) (lf 2483200005) (lf 2483200005)) (lf 1035927981128999046) (lf 15906513101) (lf 140204511576254)) (node (lf 87420906365063) (lf 106114751783081) (lf 123709622509769) (lf 3473729)) (node (lf 118209782210711) (lf 106115557187741) (lf 1843297) (lf 100065222246416)) (node (lf 35736342732825) (lf 106115624206496) (lf 13503584176538449985582) (lf 11274616867))) (node (node (node (lf 4764917767) (lf 17047249022) (lf 4764917767) (lf 4764917767)) (lf 128104984289417) (lf 14966972615) (lf 3260675)) (node (lf 7748434236364146507923) (lf 7084346957107568115856) (lf 190221820583962) (lf 3359063)) (node (lf 119307817394325) (lf 9298023808194401632412) (lf 1612349146718330918) (lf 10200834072)) (node (lf 106113677910161) (lf 1630279) (lf 130857723298000) (lf 105564391079976))) (node (node (node (lf 40134925950981) (lf 138552827412566) (lf 40134925950981) (lf 40134925950981)) (lf 7315365933) (lf 15101206733) (lf 3424537)) (node (lf 12147957909) (lf 103366241058964) (lf 1135030266031079580) (lf 3457383)) (node (lf 981886983818403986) (lf 140200686117051) (lf 66527500754985) (lf 139648178307096)) (node (lf 1351717) (lf 127008023044231) (lf 1024053) (lf 109963242962996))) (node (node (node (lf 110512261111941) (lf 15772467302) (lf 110512261111941) (lf 110512261111941)) (lf 7449468943) (lf 188022797295686) (lf 3162411)) (node (lf 47832446984199) (lf 12685107379) (lf 140202833862871) (lf 3187075)) (node (lf 122606352326799) (lf 9371806279240076607646) (lf 893035) (lf 10603487262)) (node (lf 56627600613383) (lf 8560262142083443753096) (lf 16980598973) (lf 12214632502)))) (node (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (lf 57727112241161) (lf 1695823) (lf 70927023841377)) (node (lf 113811198828687) (lf 12953460911) (lf 136903762043033) (lf 3342661)) (node (lf 7896026202252887867526) (lf 139100906021021) (lf 1585320401457250336) (lf 109960827043856)) (node (lf 53330676293661) (lf 1614019) (lf 17114718415) (lf 1597475))) (node (node (node (lf 11208351879) (lf 126457259802696) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957384) (lf 14966972559) (lf 3449251)) (node (lf 15944596496389) (lf 12550856883) (lf 1843419) (lf 3539287)) (node (lf 972865490711134356) (lf 69823350956091) (lf 131407277777063) (lf 105563317338136)) (node (lf 106113677893785) (lf 56630687883271) (lf 129757943038128) (lf 117659019165736))) (node (node (node (lf 40134926082057) (lf 15033262176) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 15101206673) (lf 3490079)) (node (lf 6641530511650192507012) (lf 170428463505430) (lf 53332690034719) (lf 3211631)) (node (lf 10537361549) (lf 106115691307167) (lf 57731139051561) (lf 98966515908636)) (node (lf 55528894308389) (lf 1646665) (lf 16712007896) (lf 126455917625396))) (node (node (node (lf 110512261243017) (lf 16643981419) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 1540282755446259734) (lf 3326251)) (node (lf 118207768879251) (lf 9224227824150620029082) (lf 140202833862815) (lf 3359103)) (node (lf 8191210140627843104910) (lf 11806492703664705601568) (lf 1925347) (lf 105563719991326)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 70927023726687) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dc2447c3bb08ed 0x1bc4363489189aa 0x148444ac6571127 0x7a419682d6912f) (w 0xae4174489981b2 0x3640f382d69137 0x227e1a8860a913b 0x2286130826302cd)) (q (w 0xd5e1ab836104a1 0x194c32386b708f9 0x229627288a38256 0x1212453c4e508f9) (w 0x1c0435b48a98a0e 0x11f4456c6a51157 0x22be1dd855907ca 0x1aec32086d70a71))) (q (q (w 0x15640fa847d0c83 0x1c0434348b18776 0xb7c45ac6531167 0x13ac30f889e916f) (w 0x1340298002913f 0x22ee2e485449173 0x10340498099014d 0x22fe2e18612917b)) (q (w 0x11e4460c8ab0ca5 0x16c462c12b1187 0x18fc381860a918f 0x3d416f463f8d72) (w 0x232e08284869193 0x59a466c7010dfd 0x11e2467c14b0192 0x3d427888d18c7e)))) (q (q (q (w 0x3741d8847291a7 0x229a46bc5c311ab 0xc942fd48a781d6 0xd541af825091b3) (w 0x1f9425387d691b7 0x12ac254884491bb 0x1d4c253874491bf 0x6ec40a48e191be)) (q (w 0x1b12471c8630f22 0x1bfe37f88e58e02 0x189430548e78a46 0x23ae1b8825091d3) (w 0x23b625284a91075 0x1aea024c3cd0091 0x179a477c6d70dd2 0xdbc17448f18ae6))) (q (q (w 0x23d6362851e91e7 0x1ada47bc4a9100d 0x23e623b88e591ca 0x1a64365c6cd0d95) (w 0xe061c0852311f7 0x23f640c88f30fd5 0x122a47fc5e90bf5 0xd143054901879a)) (q (w 0x241645986929207 0x15b42f3490785ba 0x242e06b875e9213 0xe62486c2a304a1) (w 0x1a1c16e490f8562 0x244e06b87e49223 0x1fa248ac5c50bf5 0x1b0c359491781ae))))) (q (q (q (q (w 0x246612183f90cfa 0x246e2be85a104a1 0xbaa48ec5e31089 0xaf4168491f840e) (w 0xe42491c0cb1243 0x79416b49258562 0x6cc1b18396924f 0x90c31e867e9253)) (q (w 0xd6c10382ec8cff 0x7941ab83909257 0x142c465492d864a 0x242e068890a9197) (w 0x42497c25904a1 0xcc416848319062 0x24ce10082ec9263 0x1bba49ac36704a1))) (q (q (w 0x24de34a86ef8de2 0x90a49cc7010da5 0x13fc295467d8cfa 0x1adc23c493b836a) (w 0x24fe362893d8c8e 0x25060df80cf0289 0x24c23c1c7830021 0xac411f49318572)) (q (w 0x24141bf49438ae2 0x25162ec883c920b 0xb724a3c5d50e95 0x1a4c1bf4949868a) (w 0xd1448282dc9297 0x3360668144920b 0x253633786f10d29 0x253e1d7845507ed)))) (q (q (q (w 0x1d2a4a8c4a70bc9 0x65439a49538bb2 0x190c35e847692ab 0x138c16e86438d1a) (w 0x1bc435c4957868a 0xe0a4acc7030d73 0x1a9a4adc1950696 0x257636386a78de2)) (q (w 0x2586291895f87ce 0x1a224b1c5e90c25 0xb74344c7030de2 0x17438549658c16) (w 0x25a6375863292cf 0x19ba4b5c32f04a1 0xc744b5496d8de2 0x1ac24b7c2d112d7))) (q (q (w 0x25a61fc800312d2 0x17824b8c2b905a5 0x138c23b49738a82 0x25de1a2838292eb) (w 0xb0e16185ed0b99 0xc7e18f833304a1 0x148c4bcc6ff0c15 0x18ea4bdc34b09d6)) (q (w 0xaf405b463b8c7a 0xd9413082508c7b 0xae444d82d305a2 0x25fe15f85cc92fb) (w 0x13ac38286cb0a39 0x1b3435e451d913e 0x248244fc68d0d7b 0xafc12849218192)))))) (q (q (q (q (q (w 0x260e06c89309303 0xe4a4c2c5eb0b99 0x23ec1bf498786a6 0x23e429049898a42) (w 0x10bc2c4840c91f3 0x262e1d085bd0b72 0x26362de825f0b6d 0x177a4c7c8e50a41)) (q (w 0xbec2e649918926 0x16dc4c6858c9327 0x26562f88250931b 0x11f444fc89f05c1) (w 0x3ac452499781e2 0x26663628520914b 0x19cc355c6cd0d55 0x19724cdc22707ce))) (q (q (w 0x2676096865d8c8a 0xe641cb832711b5 0x18cc001499f835a 0x191c48849a18c6a) (w 0x9fc13c83909223 0x225e44b812c9347 0x16e42de84170b19 0x269e02c812a934b)) (q (w 0xb3a4d4c0e10251 0x224c33749ab8572 0x19d632286748cdf 0xb74322c6450d1d) (w 0x224e4ae85248d1f 0xf9233dc67b0485 0x1ac41fc495d80be 0x26b618a82508d63)))) (q (q (q (w 0xc6e196831b04a1 0x195634286fd0ca9 0xb42342c02705a1 0x1ba435446fd84c2) (w 0xb8a4d7c6590d53 0x6643b149b181d2 0x22d409549b3834a 0x26de1a889b0936b)) (q (w 0x19c24dcc89f08f5 0x26ee32c86718dd2 0x14824dec8c108f5 0x38423e49bf8332) (w 0x26562c089949383 0x270e2f785050c35 0xc4e2c0ed0255 0x18ce31a86331172))) (q (q (w 0x229231ac1b7071d 0x1bc432b48a58322 0xb8a45cc6950caf 0x263c4ba49c78686) (w 0x17a430a498f89c6 0x272e075877c9393 0x25d24e6c0550259 0x1bdc33146b78d6e)) (q (w 0x84415c896e8cc7 0x1b1438086b692df 0x273e02f812a8d6f 0x8924e8c0c30259) (w 0xb824e9c1df0abe 0x228a323c6470d0e 0x2394291468780be 0x26bc09549d588fa))))) (q (q (q (q (w 0x119416085cc935f 0x27660a580b693af 0x1b3a4edc3690c35 0x23ec292499d933a) (w 0x17924efc38313bb 0x1c0433645e58956 0x278e03c80aa93c3 0x121a469c35111a5)) (q (w 0xa0405149e588c2 0x276e2f889da93cf 0xe124f4c07f0289 0xc844d649eb8526) (w 0x9861308336935b 0x177a4f1c2b313c5 0x118423949ed8932 0x13c41a5860a93df))) (q (q (w 0x16f420b85b893e3 0x3a44da89b0882f 0x28614080a093e7 0x11f24fac05f044d) (w 0x26b24fbc3bb09e2 0x27e61cb8393053a 0xb3a24cc4990bc5 0x97c2fd85c504b2)) (q (w 0x27ee460812684bf 0x49a4fec29f072d 0x2aa4ffc6530172 0x1bc43814a018136) (w 0x280e25185e28de3 0xdd2502c5630bc1 0x472503c245048e 0x26aa504c007000a)))) (q (q (q (w 0x19da342c2b90d0a 0x198e12181e30cc6 0x282e08884690911 0x1c7a506c1111061) (w 0x942507c05f00b2 0x185a18bc317064e 0xaac1284a1189fe 0x285615583989427)) (q (w 0x38407588fd0efd 0xaec0f682ce91fb 0x11c1754a17848e 0x9c4184a19808a) (w 0xae416889ab0166 0x287625689089437 0x55a50fc5630bcd 0xec0a14a218976))) (q (q (w 0x51401082d29447 0xd6418b4a2581a6 0x261a513c3970732 0xaac14f8251062e) (w 0xa7c4d64987944e 0x28561908a14944f 0x1b52514c56d1085 0xaac46d46d58de2)) (q (w 0x1b5a378c3930732 0x114429546d78dd2 0x114427a852a8dd3 0x1b4e4f086d29457) (w 0xba413c81070429 0x1d406649e185ce 0x28b61db854a819b 0xd7430a853f05cd))))))) (q (q (q (q (q (q (w 0x7bc07082ea8a7f 0xb4417a8260945f 0x9e41cb426185a6 0xc844d688db1463) (w 0xe6415488da9467 0x26c1444a358726 0x28cc46d829d146f 0x28ce51a8321135a)) (q (w 0xe641a983591425 0x8341734a138726 0x28ee1a982509473 0x11e20a6c14d05fd) (w 0xd74173495992b2 0x28fe24789e4947b 0x290600f802105ad 0xaec497c27b125d))) (q (q (w 0x290e1cc82d105ae 0x1852522c0d708e5 0x27f2523c54b0b82 0x16643094a4986ae) (w 0x29362308a449497 0xb9a31dc63b0005 0xbaa518c3591462 0x83c1754a4f8076)) (q (w 0xe5c1ac89ac94a3 0xeec29d4a538732 0x295604b80aa8a77 0x24d21bac2f506e9) (w 0x92c19b493586da 0x185414182e694af 0xbaa52cc5e906da 0x296e15c889b04fe)))) (q (q (q (w 0xb4a1bac89b06ea 0x1409046fd8dfa 0x1a7434d4a5d800e 0x297e49a889a8d37) (w 0x27c2530c3bb0a71 0x18844acc4f112b2 0x296c4be837493e3 0x226a531c2b905a2)) (q (w 0x29644b54a6586ba 0x265430a4a598572 0x29a60f682d294cf 0x29ae22d856507e9) (w 0x29b601d803f0145 0x29be0dd88db072d 0x27f2538c04305cd 0xca418c825106b2))) (q (q (w 0xca418c825093fb 0x29d62e2861494e7 0x198253bc02308e5 0xf3c53546618d3a) (w 0x200418887608d3b 0x185c2d0899494d7 0xc443b74a798c32 0x40c4794a7b90f6)) (q (w 0x23ac53c4a7d8572 0x284a475c59913b6 0x185a513ca53144e 0x294e4ca825106d2) (w 0x290c2e2857b0bf5 0x290e192839305a2 0x29fe15c82bd0241 0x2a06012826303d9))))) (q (q (q (q (w 0x16aa01fc03f0141 0xe841ee40a18afa 0xf6e1d083da87bb 0xf62296c3a50a59) (w 0xe7c1da43d98742 0x16362bd858c876b 0x160a2d5c4951499 0x7540fe45778aee)) (q (w 0x7fe0ea81fe83fb 0xf0a1d6c39b0759 0xe741e043c3873a 0x160e2bc85968783) (w 0x78a2cac5790b29 0x44c49541e383a6 0x24ae2a88a608b2f 0x271a4fbc0eb13ed))) (q (q (w 0xcbc12f4a4d81ea 0x926124898a84bf 0x23f228ec61f0a39 0x6dc51a48fd81e2) (w 0x25ee313897a9317 0x25f2519c1b71465 0x3445e497d94b6 0x18e631c8002917b)) (q (w 0xa318c6310005 0x19dc12140038c6e 0x90e33c82428c6f 0xfe233bc6af07f1) (w 0x1ad41fc46798d66 0x1c0436084b687f3 0x196e366865a896f 0x18da32fc6cd0cbd)))) (q (q (q (w 0x1be431846378dee 0x90e37c82428c63 0x1a8233bc6f90ced 0x1b8c00146a18dd6) (w 0x1936361864c8007 0x18e2351c6c30d45 0x1b0c33c46398d86 0x199634886648cf3)) (q (w 0x42335c6910cd5 0xe8c00844038806 0xe7e1cf80108747 0x42348c79f0021) (w 0xe9400843a18742 0xff61fe8010874b 0x42204c4090021 0x20a400846af8f76))) (q (q (w 0x1ad640e80108d67 0x42360c8050021 0x20dc00846c39066 0x1b8e41080108d9b) (w 0x42375c7ef0021 0x1d0c00846f7905a 0x1c0641280108df3 0x423a1c7d50021)) (q (w 0x1d94008471d8e3a 0x3e007840c8023 0x1032004c0090819 0x6544bd400d801a) (w 0x1d9600288bc881b 0x1e7e2b0855d1079 0xb4c37e802103d9 0x3400788308f77)))))) (q (q (q (q (q (w 0x20c23eac8810012 0x23223f7c10701fa 0x8242a348058686 0x1c1c32282de903b) (w 0x209630e88d29043 0x20a627984fb0019 0x17c437e833705a1 0x24d4174482d8b8a)) (q (w 0x20de49b837e9067 0x22f63eb83bb0fbd 0x25ee2b385990b71 0x258c30b828706e5) (w 0x79c1694a358bd2 0x21ca541c2b914c3 0x1e12542c8490ab6 0x1fc2543c78b0ab6))) (q (q (w 0x21c2544c7f70ab6 0x2a362e78a8b8ba2 0x2a3e2e885d30fb9 0xe4c14e82a91475) (w 0x29b41754a3b8732 0x163c3044a918232 0x2a5618083849527 0x2a5e13d82850145)) (q (w 0xaec54cc027059d 0x9ec1288a17942e 0x290c1cc839304be 0x224e44983e89537) (w 0x185a54ec4930bc5 0xc9454d4a9f8bd2 0xaec50b82d09537 0xaa414e8250942f)))) (q (q (q (w 0x8a402580ac853b 0xaa610d81d71502 0x4b2550c0e31341 0x7d429b4aa3817e) (w 0x2a9626f85208a6f 0x89a0a6c2bb0299 0x88a16dc12b05b6 0x2da553c1d503a6)) (q (w 0x52c15e8469021e 0x197416d414b8192 0x6dc39242db8cea 0xc3284aa98f16) (w 0x194601a80f981f2 0x18ea50dc1191435 0x13431d4aab81da 0x1bfc2904aad80a6))) (q (q (w 0x2ac607182de955f 0x89c0f081f30c76 0x7ce5588aad0452 0xae408b835b05d1) (w 0x2ace3ff8791155b 0x4a255ac4dd0a41 0x1df255bc223145e 0x1e5255cc80306c6)) (q (w 0x2ae655c835b06ba 0x2a7c21e85010fa9 0x75c16a4abb9392 0xc3274abd8172) (w 0x121c08a839e8007 0x9640f6464f857a 0x193c16a82a9157f 0x11cc1d8852109b2))))) (q (q (q (q (w 0x1bd433a84610436 0xaa624886f30d96 0x89c05d80bf0ca1 0x19d432e812d0256) (w 0x75c05c8ab68c9f 0x194615c89ab05a2 0x2ade07180bb0251 0xfca560c1f50a71)) (q (w 0x19d40f94ac38792 0x10643ea4ac58c8a 0x23fc20d8aba958f 0x2b2626187d49577) (w 0x1f52565c8ff0836 0x18e2566c5090a06 0xf145644acf8176 0x13445668ad1890a))) (q (q (w 0x3c3604ad388c2 0x1b3256ac009001a 0x2b5e4438009001a 0x2b6604380710159) (w 0xe5252ac06714a9 0x22c0514adb86c6 0x2ab43fb4add812e 0x39c0954aad901a)) (q (w 0x3b455040e7809a 0x240608a89009543 0x2adc09580bf1555 0x12445694aab825a) (w 0x12342688acc956f 0x211402f812b01c2 0x182a569c461156e 0x14242454adf919a)))) (q (q (q (w 0x2b8e26287d495c3 0x2b9608781151061 0x1822506c1191419 0x2a7a573c26f04e2) (w 0x2ba647f858706ae 0x13409580350449 0x16ea575c6750cba 0xae41684a939526)) (q (w 0x1184248848695db 0x28de1b58a3695df 0xb82578c36f153d 0x1974322812b043a) (w 0x6600c812c843b 0xd741c8832114f1 0x9bc13682e295e7 0x7540e9822484df))) (q (q (w 0x2b6e0db8ada95eb 0xb5a001c0030189 0xc9457440c583ae 0x1094215853495d3) (w 0x660298018884b 0x4b409580af0c75 0x2bb2110c22103c2 0x197437a442b864a)) (q (w 0x2be62cc85bc95ef 0xe4257dc3251355 0x161c46d4afd86ba 0x2c062bc860695ff) (w 0x1862581caf70bb9 0xdbc3c94b058b32 0xdfc179816a960f 0x39c4d0867b067a)))))))) (q (q (q (q (q (q (q (w 0x17c1f340e781f2 0xbce22283e682d7 0xe7a584c0af0005 0xcf41bf4b0b8056) (w 0x32c359433d860e 0x2bac55e812c961b 0x271255ec65d009a 0x641d649c5809a)) (q (w 0xedc02f844707ca 0x1184577848d107a 0x20f424888d4961f 0x44409586b300be) (w 0x2c4623080e10232 0x2bc0f18aeb0c75 0x1994095812d0032 0xedc34f805f07ca))) (q (q (w 0x2bbc2468b0f107a 0x209c3d382c71622 0x2c3a00cc4610cba 0x19fc34f821d01c2) (w 0x78e32e87a710d6 0x21c4332c4d50ed9 0xcec1bf8307060a 0x69400c87f703c6)) (q (w 0x1bd434d828f051a 0x18b42ee86f30d56 0x1b2c290852509b2 0x18b40d285dd0de6) (w 0x299427588728033 0x19743658b110a42 0x78e2ee86f50de6 0x21c4439832515f9)))) (q (q (q (w 0x1e2c0f186290c46 0x78e40687f7155a 0x1acc43483d70919 0x1db4112814b03ea) (w 0x14c0968aab002e 0x209c3d3863b0026 0x1e2c07180e1138a 0x1a7c587401781d2)) (q (w 0x136423080e1002e 0x1484292821d002f 0x197433a86ab0d96 0x78c2ee86f50de6) (w 0x1aca0f1c28b0032 0x876004800f001a 0xd5c4e48a9f087a 0x23fc2c285870986))) (q (q (w 0x188c4388873064a 0x2a32575c86d0c52 0x78c0cc876d09aa 0x174400c880d15d6) (w 0x10f4280821c8033 0x161c1ab89c9153e 0x21cc19288ff0b0a 0x21b4314862310e2)) (q (w 0x2bae2cc861a83c7 0x4ac09680351611 0x89a553caa7044e 0x1aac3794aef8ce2) (w 0x2c262cc854895fb 0x4b411480b90189 0xe1449b85dc818b 0x19d406249378c5a))))) (q (q (q (q (w 0x204c56a40c58cba 0x2c3e273860a95ab 0x135a588c4d50eb1 0x258a589c4730832) (w 0x161c47f4b158b3e 0x285c1284b17865e 0x5ec0af80a89633 0x25c006850908a6)) (q (w 0x114c054415f822a 0xf442204b1b813a 0x142404e84530b36 0x2c7e00783a0963b) (w 0x13642e78a9f10e1 0xce437986cb0a42 0x177437a869b0706 0x20343168019034a))) (q (q (w 0x9543314b218ba2 0xbbc02981ef0446 0x1e2c15c8117018a 0xd141a583490fee) (w 0xce41788b2110e6 0x1bd434d86750706 0x69449b85dd0602 0x64163880d0c5a)) (q (w 0x9562e887a710d6 0x6b453c82ab0729 0x2ba443842f186c6 0x21b429084d90b9e) (w 0x78c2ee86f30d96 0x2ba637385948cc7 0x20f43928aa90551 0x4ac05c805f00b2)))) (q (q (q (w 0x1bcc35580170252 0x19d432e86510fee 0x13ac3c584430dea 0x21c419285250a42) (w 0x1b2c33188730b9e 0x5e0f185dd0de6 0x117456c8a550d65 0x57c00486b28553)) (q (w 0x2c7443684c509a6 0x17c11381f510d2 0x2ab415a82a9107a 0x1db43c587250296) (w 0x6140cc81910346 0x177437a8675002e 0x174412a837903c6 0x225409540178032))) (q (q (w 0x95607085210033 0x1244242848909b2 0x1174392465188c2 0x1944025805907ea) (w 0x203431686518922 0x155c43483cb0a9a 0x198e00b879f0aba 0x29561ca8aff0b7d)) (q (w 0x153433181e30ca1 0x15742ab88690796 0xaa20f1c0170f3e 0x1e2c392814b056a) (w 0x6440d1876d101a 0x78c0c28199034a 0x5e00b879f0aba 0x2bc31d8ab507f1)))))) (q (q (q (q (q (w 0xaa62d0896a83c7 0x1576146828f0cf9 0x19462ce820d0a89 0xd7457982ab14f1) (w 0x2400686e28cc7 0xe423cfc853001e 0xd6c1c84aad86b2 0x2bce2e8884c95b3)) (q (w 0x2b7c3494017802e 0x19d43278aa695bf 0x224c36783ab0cba 0x240a327c05f0a4a) (w 0x170430d4aa7955e 0x2c762ea886e95ff 0x28342434b21802e 0x32c37e8a689647))) (q (q (w 0x1212534c8d5057a 0x13645348831079a 0x1222592c46111aa 0x2b1a593c3cd0232) (w 0x282c23984bd078a 0x20c408880cb016e 0x235415c8b23164e 0x24d430b44bd88c2)) (q (w 0xdfa505c5e9162e 0x2a540624ac78d36 0x257c29240c58d36 0x18ec0fb853892bf) (w 0x1f541e88879017e 0x4b405784d10986 0x1a5449c86570256 0x1dc4182837f0d26)))) (q (q (q (w 0xfe448c833f09aa 0x12341db895f088e 0x20bc43f87ad08c2 0x189c02f886f0abe) (w 0x19f254ac28f051a 0xe1419f8349061a 0xd40f14b238706 0x25b4095812d044e)) (q (w 0x1dc459186950cae 0x19e41f284d50756 0xedc22386ad0d9e 0x2a54246864f018a) (w 0x13ac3c8811708c2 0x222c31384e709ba 0x1eb416384d91416 0x2054417888110fe))) (q (q (w 0x21bc2af8b211112 0x21543ff884500be 0xaa455d41e3802e 0x220458b89351392) (w 0x2b7c1bf42a99112 0x892505c3050c9f 0x10a404a4a9583de 0xdc31880e70c96)) (q (w 0x157c449895f0756 0x4b405786610d36 0x1484367865d0256 0xcfc30540e780be) (w 0x14e443c464b9232 0x2af401b896b041a 0xd2c17780f903de 0x20bc44087ad0672))))) (q (q (q (q (w 0x3843ff82b90abe 0x1974095812d015e 0x57425b40f980be 0x1a6c05f80f906fe) (w 0x17c32e812d1272 0x1114223864b1122 0xa4c146828f01ce 0x1b3c36280c5119a)) (q (w 0xaa444586270a42 0x21fc3d687ff03c6 0x222440a8855105e 0x17c437855f1642) (w 0x2c62062c017108a 0x10542dd40e792d6 0x9ec3ea858501f3 0x258c30a85010a0e))) (q (q (w 0x17a458b80e70b42 0xdfa0f1c8891102 0x2aac18286570d2a 0x1ac455886328553) (w 0xeac1d486450cba 0x157c29288930d9e 0xaa444844b780be 0x1eb4146828f1232)) (q (w 0x20bc43f83f900be 0x22cc4b681f28553 0xaa41c186930d2a 0x137425b844707f2) (w 0x20bc43f87ad09ce 0x189c437855f1112 0x189c5538815068a 0x211406281e31116)))) (q (q (q (w 0x2c8440a88550436 0x22e409640c5802e 0x12f624884bc8553 0x1ffa319c8cd0c19) (w 0x5c42a84bd897a 0x12445924abd818a 0x189c5534adf8436 0x222c0628abd15be)) (q (w 0x86c42a8b2103c6 0xb7a062c017102a 0xd5c53c41e39166 0x2b7e3698226957b) (w 0xaac14f835714cd 0x2c5c1ab8aba94cf 0x222c58e8889064a 0x31400b88551102))) (q (q (w 0x2c661d583e49577 0x149425b82db0d9d 0x2bb216dc05f0abe 0xf0a591c32301b6) (w 0x24e429b86a1138a 0x1b1430286b10cba 0x149425b83a90d9e 0x17c2af895f1126)) (q (w 0x2b221e1c4dd09ce 0x24e429b887907a2 0xf9c1fc86a5081e 0x12343b883b71556) (w 0x21fc3d6846109aa 0x17c437855f105e 0xea44b4440f908a 0x196435483e90756))))))) (q (q (q (q (q (q (w 0x38407180ed081e 0x157c417887f0f5a 0x103e422805f10de 0x103c25bc8b70255) (w 0x1eb41e186030bfe 0x2acc02f882f10fe 0x2aec27384dd09d6 0x2114590888909b2)) (q (w 0x5c4378855018a 0x181626887d48787 0x16ec2f585750b36 0x236c2c385fb0b7e) (w 0x1cb42f5c1b7072a 0xa2c1e184430896 0xc9442288810436 0x1e440628b211112))) (q (q (w 0xf0e00b8abb09d6 0x7cc1f483a907f1 0x196445986710d52 0x17fc207812b0ca6) (w 0x21fc3d682db0c06 0x17c437855f105e 0x137427384d9108a 0x161c3838a9283e7)) (q (w 0xe5419c88db158a 0x1cb41fc82b5036e 0x110c28c844b088e 0x1e4455983c303e6) (w 0x1eb427384dd09d6 0x2154417888110fe 0x2aec43788450abe 0x3145908889064a)))) (q (q (q (w 0x286c17541f3802e 0x1964338822503de 0x2bec05c81d7025a 0xb6e19282b90856) (w 0x3a41db8ad30f21 0x1974353812b07ce 0x157c28f86cf0d8e 0x1b942ca43c380be)) (q (w 0xd4407484b6881f 0x12dc2f58790896f 0x110c225872d056a 0x7cc16d87ff0786) (w 0x2aec5908889064a 0x86c422855f00be 0x5c42a886f1102 0x175444441f3818a))) (q (q (w 0x136455e8b1705b7 0x26d417143c39102 0xf0e1e1888a896f 0x17ae2758ab70f21) (w 0x18d22ffc68f0db5 0x17ac4444603856a 0xf0e1e188550baa 0xad422e81b714a9)) (q (w 0x5c1e1886e8bd7 0x12121e1c1f3018a 0x13445684893878a 0x118424885d51112) (w 0x7cc00b885510de 0x26d630f852092d3 0x22d609588b5136d 0x22d24dbc5af0bf5))))) (q (q (q (q (w 0x161c04948b581d2 0x10f421f85bb014e 0x135456684c30a26 0x23542ea888909a2) (w 0x215428b84610922 0x21bc22e82b50bfa 0x3140258abb12d2 0x7cc00b80590e5a)) (q (w 0x194c1a881e2818b 0x384572812b0f22 0x118424888d50912 0x11543ea43cb8796) (w 0x26744da4513889a 0x134423988890172 0x2b342308491075e 0x21e40fa88b50f22))) (q (q (w 0x25a425e80c50796 0x5c42a81f30786 0x134c57140c59576 0x100c04380a883e7) (w 0x13140af809d08a6 0x52c44081f309a6 0x20543c8872d056a 0x6940c881a30ee2)) (q (w 0x215406281850332 0x10641da4017802e 0x1c06580c588e6 0x57e557860a800f) (w 0x2a7c4b1828714a5 0x1b2c29041f3962e 0xf2e54e80168787 0x260c19881ed1355)))) (q (q (q (w 0x26ac34281ec897b 0x25a62ce8548916b 0x17ea4cec9bb0449 0x9444b589b58b0e) (w 0x1214022811a9437 0x183c2e6411b890e 0x1204241852d1136 0xae42f085e30ac6)) (q (w 0xdd450388b48c1f 0x12042e643759136 0x183c2f185810afe 0x241da44818572) (w 0x1512307c4730832 0x158c2cc86130b82 0x189c275860a94ab 0x184c2e085429527))) (q (q (w 0x29542cc89731557 0xdc453c4a558ac6 0x139c26e8678955f 0x271411082249567) (w 0x88632e8675158a 0x271627384dd0d61 0xeac1d48aa112ca 0x2ade1a284b70c4e)) (q (w 0x111c1f4868f0d59 0x2aee55b83450abe 0x14bc2bb82571209 0x2a8411081e10da2) (w 0x2acc4e283f90dba 0x157c27384dd1576 0x2adc1a284b70c4e 0x786313834512ca)))))) (q (q (q (q (q (w 0x2b5a110c9110cd9 0x4aa12bc887001e 0x88411244dd933a 0x14be31986c48443) (w 0x211a0f0c5d503c1 0xd0c4f945778baa 0x1b4647d85208c67 0x154c0fa8adf0a71)) (q (w 0x89c4dd812a8dbb 0x27e414389ac91f7 0x24160db898b1466 0xaae155829f04a1) (w 0xe42488cb1706ad 0x2254291498b8556 0xf5c244499d825a 0x36c06e801087af))) (q (q (w 0xf141e68b1e9377 0x27ce2ea8792879b 0x27e616a8a8102cd 0x1a4a519c2a10151) (w 0x118446a4ab783c6 0x26ee06589ba9577 0x220a562c34503c5 0x15fc2964ac98baa)) (q (w 0xfd401183f08a5b 0x19be337822687e3 0x23fa54cca9905a1 0x1bfc3034ad18836) (w 0x167c4c64ad38a42 0x2b7e2d0861495af 0xf2c42685d510ad 0x2b962f0801695c7)))) (q (q (q (w 0x2c7e2d083710c29 0x185245aca591169 0x25ac1b488ff0b5a 0x18cc3c38b1f1436) (w 0x2c5c45a87f303ea 0x158c4278ae30bd2 0x17c0d288530436 0xf2c404883915ca)) (q (w 0xdac51c4ae3802e 0x36c18d82d09643 0xf2c2ea884c964b 0xdd42758254964f) (w 0x17c0d2821b0f0e 0x2b8c42c86271072 0x2a5212ac3cb1012 0xdac32c82e70ce2))) (q (q (w 0x3840eb80e70256 0x86c4be89710dfa 0x178c12a846f0572 0x5c3f98b2710ae) (w 0x17c40481a510a6 0xf2c42688390abe 0x39c0fa81e081cf 0x5c5728563109e)) (q (w 0x694428881f0f46 0x2164426883900be 0x39e1e5880915c6 0x26aa0f0c56d12a1) (w 0x296445a85fb04ca 0x254400b42558bd2 0x5c073856d01ce 0xdd6074878681cf))))) (q (q (q (q (w 0x178a45aca171315 0x2a56215898b88de 0x7d416b81d70441 0x20e4427805f08de) (w 0x178c2a6856d0ac6 0xce454a87f30bc2 0x2c9c42b8325116a 0x39c1e588530436)) (q (w 0x10942914017802e 0x108c210853481cf 0x160a073c0e70443 0x7405443cb8dbe) (w 0x13a4291401d8156 0x108e10082e68843 0x1512212c0e9138d 0xf6a274c54312e6))) (q (q (w 0x56229ec53d0872 0x127c2f14545816a 0x22d62258522893f 0x10ec1ee49738346) (w 0x1d406981448877 0x17ec13281ec938f 0x2b9625885e295c7 0xf624fec9fd1425)) (q (w 0x1664533442f885e 0x14f629e86129427 0x2c9e175803b0281 0x23fa49fc93f0a41) (w 0x168453983910b5e 0x1bc0a245af9392 0x121c21b83da9653 0x4040a14b2b8912)))) (q (q (q (w 0x28541ab8392965b 0x4fc01c8144965f 0x2cce37e81ec9663 0x28a59ac08b0159) (w 0x122259bc09b04f2 0x29c444d4b3988c2 0x24442d74a718572 0x2cf622185ba9677)) (q (w 0x28f259fc3bb08f9 0x29d610685a714ea 0x14d25a0c0430429 0x29a5a1c47d11de) (w 0x290614281ed1482 0x2ce25a2c2790429 0x136c49f4b478232 0x2d2e078847a9693))) (q (q (w 0x2c2a5a6c5d9104d 0x2c2e16b82d1057a 0x4a25a7c0c10251 0x2b043dc4b51834a) (w 0x15342b1856f1056 0x2d4e2f086d7073a 0x2d2a5aac4ab0bc5 0x168430c4b57873a)) (q (w 0x2d6e2e8882696b3 0x1bca5aec3c70a85 0x2d7e2ee83c38786 0x232e23084951195) (w 0x167c5b0c4fb0c31 0xe742b083e496c7 0x16942a54b658736 0x2da61ce8ac096cf))))))))) (q (q (q (q (q (q (q (q (w 0x15845b28afd0bb9 0x13fc30c4afd80be 0x167c286861896cb 0x2db62f48b1e96d7) (w 0x57a460c8c10251 0x11fa5b7c1a50686 0x1e409d447f9182 0x106423948c18362)) (q (w 0x2dc6159823e8833 0xdfa5a9cb530d75 0x18844814b73956e 0xd0c32188c896eb) (w 0x1b6435e8b4a8c87 0x2dde2b1882a9193 0x2de62428045090d 0x1a9449c8b6916ed))) (q (q (w 0xf4c2454b6987ca 0x2de208ac11507a7 0x15225bbc4610926 0x16642744b798b1e) (w 0x2df602d812a96f7 0x2dfe1a281f512c9 0x26e24abc1f512ad 0x1a411f49b983ea)) (q (w 0xe3e46d838e9703 0x2da5adcb5b105d 0x3fc06382bd08d2 0x8ec13f8396816f) (w 0x9ec2dd4b838536 0xf4e08483d2970b 0x2e1e21884330c31 0x18325c4c56f0bcd)))) (q (q (q (w 0x189c31f48e791ce 0x2d5a31fc4e3068a 0x2d543a087ed16a6 0x116404680ac96a7) (w 0x2d4c4c8881e811b 0x207c2a68b68903f 0x1fb41cd839d00be 0x78440d8b550e82)) (q (w 0x1ee42b7881e8fdb 0x16f23dccb5b0fda 0x86c2ba47ed889a 0x2d4e0cf837e903f) (w 0x14825abc59f0b79 0xf6c2424b5b89ca 0x135c20284b916d3 0x2e1c2dd4b8b8832))) (q (q (w 0x121e2338486971b 0x2e3e083806b0285 0x160a593c107164d 0x2d544174b9184e6) (w 0xbaa5c9c8270ba2 0x35c1694b958412 0x8c0148140972f 0xa606b842a8047)) (q (w 0x2c525ccc07f0285 0x2bf43a04b9b89f6 0x1c41f94afd9726 0xfec2288ad680e3) (w 0x5361b4814c95af 0xa8412889950636 0xa5c4864b9d855a 0x81414d823e921b))))) (q (q (q (q (w 0xcc61988762973f 0x2e8612082790479 0x14d429c827303f9 0xae406d82d29747) (w 0x69c0ca870e974b 0x25560d28954974f 0x24006800f0df1 0x32c31e4ba98ea2)) (q (w 0xbf40ab463d88ca 0x2eae49a89c885fb 0x22cc5d6c0f105bd 0x2ec63168520975f) (w 0x8e25a7c187169d 0x5125d9c027003e 0x1a425dac07f0952 0x271c3dd806b057a))) (q (q (w 0x11e25dbc4b3028a 0x1af423c4bb989c6 0x298a5ddc0f50d1a 0x23bc23e4bbd8f56) (w 0x2ef25dfc3bb1256 0x4b409580b901c2 0x894339c6730cb6 0x15342b7879700be)) (q (w 0x17842fe81d303aa 0x1e825dec1a506f2 0x1a425decbbd03c2 0x25ac34282d10166) (w 0x226c53882e70402 0x2a0a5e0c2b90f56 0x2efc3d44bb39766 0x13c43d38bc38f42)))) (q (q (q (w 0x8fc3d185730ad6 0x3840ea80390232 0x15cc2b58bc2978b 0x1e9c27885e103aa) (w 0x2f1434881110f46 0x1e822b9c0e11766 0x1c440e8844b176e 0x25c43dd8025014e)) (q (w 0x1a4420680d30886 0x2ef439b810701fa 0x15cc25e8a030f4a 0xdb43ce87770f62) (w 0xdac13f828504f6 0xae4122835914b6 0x24d40f28254897b 0x1eac25e896b059e))) (q (q (w 0x280c3d245738572 0x1e7406b8737177a 0x25ac16887b1152a 0x15cc15c87ab097a) (w 0x1cdc5de87a4897b 0x9543d884b3095a 0x178c25e8bc10f56 0x17c3398af4895b)) (q (w 0x2f043d582550f2e 0x1e842f0854d097a 0x2efa2b9c79d095a 0x1ddc3d287a309d6) (w 0x7540818ae50216 0x65c2b9467381c2 0x1e8433987370ae7 0x8343ad87a9095a)))))) (q (q (q (q (q (w 0x10ac4b789310f3a 0xae41738a711136 0x1eac12a87b10f4e 0x1e72256c4bd1782) (w 0x260c192875b0ae6 0x4bc34887370d0a 0x29c42f184ad0166 0x1e9a097c4bd1136)) (q (w 0x4bc256c7af0baa 0x17c1dd88a4825f 0x15ce2b687a0897b 0x2982339c4ab1489) (w 0x46448f468581ba 0x1c462488aba8d23 0x1d6e3d685d10f4d 0x7c11e412f825e))) (q (q (w 0x18944ac477783ce 0x12a446a479d81d6 0x1a8635086e08f43 0x1ea622f81c70155) (w 0xb423d5c4e30c0d 0x16409647ad81ae 0x1ec606b8a428f5f 0x172c16949598392)) (q (w 0x24ac1dd88c892df 0x260e2b785e09193 0x15ca44fc89f08f1 0x1a2c338822500be) (w 0x74c0ea80f105c2 0x17842a689830f2e 0x1cda097c12f0f36 0x1cda097c12f16aa)))) (q (q (q (w 0x13243d2849f002e 0x4bc3d189830f2e 0x74e2cc89c8825f 0x1862097c12f0eb5) (w 0x18220eac58f09b2 0x12b22b9c3450d12 0x112c292412f825e 0x1a261028968895b)) (q (w 0xe3a39bc46514d1 0x29244d6438f8366 0x2d6a3adcb2f142a 0x167c3f647978322) (w 0x1e8e25789e88f37 0x1e9627183bb132d 0x1e9c09785d90f31 0x1e662d08a72825f))) (q (q (w 0x2ec214cc2991401 0x2dea3d3c4e3034a 0x10cc05047ed8ac6 0x14aa219c5b90b7e) (w 0x2e4c3a0496988be 0x265e2a785388e83 0x2e7a4f4c2b515b5 0x159c3444a498ace)) (q (w 0x20b62f4882c8d13 0x1eaa530c40715ad 0x101428a47ab8c3e 0x154c29b45118a22) (w 0x1e23280068a2b 0x1c9a29bc36d14e9 0x2bea534c7250a9e 0x2fc5674a7583ca))))) (q (q (q (q (w 0x259c3a24a95825e 0xab42df4967941e 0x7cc3bf4abb8b0e 0x136427184e51032) (w 0x13244054acf9026 0x202424f873f002e 0x1fac4c5897c95af 0x228c3bf80e101e2)) (q (w 0x202c4d98acf114a 0xeec26a88130992 0x17c2b1880f15ae 0x15bc3db856d100e) (w 0x2b52567cb550e7e 0x2b6e2688ad78986 0x11ea567cacf0bc1 0x4a257ac3bb01ca))) (q (q (w 0xac1da48c39186 0x35c5228419165f 0x2e4e1dd853496f7 0x2e7e42d862310e5) (w 0x173210ec86d0439 0x17444394bb38bd2 0x2ef61dd847a976f 0x2ca25e0c8ad1695)) (q (w 0x2ccc5cb4b2981a6 0x3845df4b3381ae 0x12940e481449787 0x26b41028b8a978b) (w 0xe342058a5d0472 0x5140a08b130366 0xc9415c8073000a 0x35c0f382d70646)))) (q (q (q (w 0x297634285cb0f42 0x22225c5c5d510d1 0x2a344374bc7951a 0xb5c1928bc70baa) (w 0x35c52e84ab03ce 0xff420484d694bb 0x13ac27288589793 0x1e1c27187949797)) (q (w 0xc945464bcb9796 0x2f3e58e8888979b 0xc942558a8d064a 0x2f4e25c850e97a3) (w 0x24fa0aac4bb02a9 0x1fdc426878b01ea 0x17444404bd58ba2 0x12ac5ecc86d17af))) (q (q (w 0xfec20284d697b7 0x2e7e2e88b9e89af 0x11f25eacbcb17aa 0xeec28f88e591ca) (w 0x21e4396844b01ea 0x1e4446f87ff10aa 0xd5c5248bcb17aa 0xe440c281c50272)) (q (w 0x2f6c128838f121e 0xb5c15d81e50562 0x35c5e882d115da 0x216a09cc4ab092a) (w 0x13c423c438f8ba2 0xe3c4314bd181ea 0x4e6255813917ab 0x185c23185a90a1d))))))) (q (q (q (q (q (q (w 0x8e25edc5cd0c2a 0x173c4324bdd8406 0x218a5f0c32517bf 0xc9447888650b9e) (w 0x35c15e82d1000e 0x250c5bd48f18272 0x10c16882d70b96 0x4e406b80690282)) (q (w 0x2f8452e88f10e02 0x23c45aa886291e3 0x504021894291e3 0x11cc1da839f00fe) (w 0xb442e582bd0832 0x14744454be181ae 0x171c230844b17b6 0x15c45bd88450b86))) (q (q (w 0x22043ff888904a2 0x2d543f7872d0f22 0x5040e281b30712 0xc8406b8235028a) (w 0x2f841658315064a 0xb2e52e813911e2 0xc9452e8b811791 0x8cc0a2451d8646)) (q (w 0x1fc00345c7871a 0x4e42e3823f0a3a 0xa0c4d2451d81ae 0x179c44087ef84a2) (w 0x35c16585c70a3a 0x2f8418a83250642 0x942165ca5d0272 0x102c034890d17ba)))) (q (q (q (w 0x172c15e8b131792 0xc8c16582d30a3b 0x2f841908325062a 0xb2e09c8a5d01ae) (w 0xc9418a83230a39 0x35c16b82d30642 0x1fba28ec13914ba 0x2f242328b130816)) (q (w 0x79452e8325062a 0x10c4a0822f0456 0x35c28e822d0282 0x16ac53f422f8272) (w 0x10c11782d11616 0x8b40a281410366 0x8be28e813901ae 0xe7c1da80691285))) (q (q (w 0x172c15e841908e6 0x4e452e80d705a2 0x173c42b4139845e 0x4e45e682ca845f) (w 0x24007871c8273 0xb8a165c72b001a 0x1c2171c35101ea 0x63c09540718762)) (q (w 0x4bc31843b581d6 0x171e097863a8a3b 0x18e22f3c12f1341 0x4bc33e4631825e) (w 0x18ee097867e8c73 0x18da33dc12f0cf5 0x4bc1214637825e 0x192e097864a8487))))) (q (q (q (q (w 0x157233ec12f1231 0x4bc001455d825e 0x4be0978aa08007 0x19fe3a9849510a9) (w 0x1fbe24984ab0e8d 0xd2c549467f8cfe 0x18c433481fe91e3 0x1fdc2a787f89233)) (q (w 0x2bc05881689283 0x23c45638706815f 0x3438040b18696 0x23c6430800f0012) (w 0x15724d0c5c707f1 0x29761bf83850676 0x2ea2549c19f0a41 0x2af44e484b9087a))) (q (q (w 0x244419288ff0836 0x1d4a20dcb170ea2 0x62c39a4aa18ba2 0x2dee31685dc958f) (w 0x8ea3ccc7991391 0x11da5c0c23f0042 0x230a5e4c4ef0772 0x136c3584bcd81d6)) (q (w 0x8044c04bdb89c2 0x28b24c0c2ed05d2 0x16042fd4bdd83de 0xf41ec4be18af6) (w 0x1a3e34786f497c7 0x50e0a180b30289 0x26c25f2c1f505b9 0x2f8456449b183ea)))) (q (q (q (w 0x1f8a1c3c86d070e 0x173c2e9888311b2 0x2366440857b0b02 0x2da65bb846116d1) (w 0x21b25bbc21505cd 0x17643f14be78ba2 0xb9c5a082e897d3 0x2ea400b88f09683)) (q (w 0x102c3cf849f0932 0x1f1c5f48401080e 0x1e7e5f3888110da 0x2dde53882b916ed) (w 0x210c49588ef111d 0x19b2421c5e30966 0x3c402c82270c8e 0x1d42477c1f50aa6))) (q (q (w 0xb2c2f188ef0956 0xa2c5bb87fd056a 0x102c2038401049a 0x21b43e38531070e) (w 0xb2e4368bd70f3e 0x2d3a1c3c3bb0d0d 0xb2c5f444018cb6 0x21da165c2b110da)) (q (w 0x15f427482cb0ac6 0xb2e16588770afe 0x2ba2343c0f10c8d 0xedc4e0479f8c76) (w 0x2362477c54b05de 0x3cc23c42cb8596 0x27060218a2291b3 0x2f642bf857d09d1)))))) (q (q (q (q (q (w 0xe0c0ca878e89d3 0x138c31f847c8aff 0x1a4c46688e89447 0xae45994b778706) (w 0x13a42b18bd89667 0x69c159872a89d3 0xae4173472b8706 0x2fae26a833497af)) (q (w 0x2fb65f385e11101 0x14825f7c8ab111d 0xc3c33e4bf1834a 0x2fd62c9867a97e7) (w 0xa2c19c836f0afd 0xb722bfc2cb1026 0x214a5fbc7fd0672 0x9341b9850b111e))) (q (q (w 0x21dc26c82cb049e 0x143a5fcc8ab09d2 0x102c203836f093e 0x15f42c086130c2a) (w 0x142c421885297f7 0x2fec3fe837303ea 0x145c2748877049e 0x934165886d0c2a)) (q (w 0x15f42c0861309b2 0x77c24087e2849f 0x25b41b782290a1e 0x101c349869517f2) (w 0x21b428b828b0816 0x23fc441448180be 0xdf41c183010c56 0xa2c2bd81a50902)))) (q (q (q (w 0x120619c82cb1026 0x184c240824f0ea1 0x15342be85810c2a 0x7d45fb424f97da) (w 0x13a443b857f0ffa 0x177437a86450d36 0x120616588130c5a 0x15fe2be85810c29)) (q (w 0x15fa3f1c1a50705 0x153412788810902 0x28a45ec424f97da 0x1caa127cbed049e) (w 0x1bd434d857f0672 0x204c145862d0bba 0x93c3e3854d0596 0x15bc440448197da))) (q (q (w 0x2fb412787c70902 0x120607a88b0849f 0x15fe0c780eb1145 0x21845f38a031101) (w 0xae45f4424f849e 0xeec4ab87fd05d6 0x13a443b824f110e 0x273a395c2cb1026)) (q (w 0x1e3c0818751034a 0x1afc34d865d12b6 0xa2c39580e108fa 0x255c3fe84e30c4e) (w 0x21dc12788870776 0x21b4165881309d2 0x2fb45148a0310c2 0x2a74429424f8f8e))))) (q (q (q (q (w 0x2f645f6856f049e 0x84c0238b46849f 0x18ec37342cb842a 0x11e02383da8e57) (w 0x220412782310bc1 0x124c165423197ce 0x1d465aa87508597 0x24ac36d867513ea)) (q (w 0x28a443682cb10a6 0x21dc1458bed0a9a 0x93411887c703de 0x2f9c44084e9049e) (w 0xd14410860c8463 0x19a2126c4e301e2 0xb2e5d1824f8c62 0x138c511853312c9))) (q (q (w 0x9360788345049a 0x21b45f0832517d1 0x1ae444744e99592 0x1ae627187ab0e06) (w 0x1f1a274c4e910d9 0x24aa381cbed0ade 0xdbc3fe81f50bfe 0x185430983390a1e)) (q (w 0x102c203857d0b02 0x214c4368a290e06 0x145c5f6856310ee 0x148c0d28750880f) (w 0x221c27186270d6e 0x110c2748813080e 0x8c42bd857d0b76 0x21dc51488530776)))) (q (q (q (w 0x2182118cbed0ac6 0x8c654e82311406 0xed2203c6d10709 0xe12205c3831172) (w 0x20845ba44e98552 0x8a22bdc34501e2 0x181a2bec385129a 0x15722c0c4e70b22)) (q (w 0xa3c11445ff8c62 0x111c29241db83b6 0x13c28e86828453 0x18c2303c29500aa) (w 0x171a341c12d00a6 0xf8a35bc0e501de 0xbc17046d18752 0x90c333402f81e2))) (q (q (w 0xcfc31c424383fe 0xd6c1cb42e18692 0x1c0e41b85dc8ccf 0x2f623a8c0d50281) (w 0x13fc57842318462 0x171c1df847a8f1f 0xdbc30c447b8d6e 0xcc23d5c59909fe)) (q (w 0xa3c33d4331864a 0x1fdc21588708f8f 0xbc41938a788ffb 0xf04351840e85e3) (w 0x1ccc2678754864f 0x29f43c4440f8e92 0x204e06789308d47 0x1d5a351c6a30fe9)))))))) (q (q (q (q (q (q (q (w 0x106e39d87550836 0xba41a9835904a1 0xae417548378462 0x214e2b28b089087) (w 0x24d2430c2311755 0x289c3fb486d8462 0xdf243bc2310fba 0x166430a415d82ba)) (q (w 0x1a8e35187489103 0x1fa43e78af10ef5 0xd5e11883569107 0x1d92128c23104a1) (w 0x8c446d47658462 0x236e118892c910f 0x267a496c23112f9 0x8c44d249318462))) (q (q (w 0xc7e118831e926b 0x26b218dc2310635 0x8c418b494d8462 0x256e118898c862f) (w 0x23aa378c2310de1 0x8c451348eb8462 0x24be118892e92db 0x29ca4bec23114dd)) (q (w 0x8c44b5498d8462 0x267e1188a5292d7 0x29624d2c23114c5 0x8c452f49ad8462) (w 0x20ce1188832944f 0x2a6a004c2310011 0x8c451d4a298462 0xa76118829c9477)))) (q (q (q (w 0x3a006c2310019 0x8c4414400f8462 0x17ae11885ea9053 0x299a0f9c23103e5) (w 0x8c450d4a538462 0x183e118860e9437 0x2c9252cc2311579 0x8c459d4a5f8462)) (q (w 0x16be11885ae94c7 0xaaa482c2311209 0x8c412a42ab8462 0x1d6e118875a84ab) (w 0x284a488c2311221 0x8c44fe4a138462 0x261e118898693fb 0x24321e6c2310799))) (q (q (w 0x8c45ce490d8462 0x2606118898094cf 0x219a118c2310f31 0x1d0a351c7db0d46) (w 0x44c17647438012 0x1d6453e87748f33 0xd0431c4a6f8ec2 0x2400786ea94e7)) (q (w 0x2af600786c29537 0x24007800d0ded 0x25a60e589688def 0x1d0a564c5671611) (w 0xd5a3a1c00f001a 0xa8e1c983990546 0x243253cc86d14f1 0xb5c16888db0576))))) (q (q (q (q (w 0xc6448648db864a 0x1dec0d989290546 0xc944888924964b 0x2400786ae9677) (w 0xd5c48683968d5f 0xa8e15183290632 0x2d6258fcb1f133d 0xdc41284b7586e2)) (q (w 0x2e8e4d68aec973b 0x267a5d5c2bb1469 0xb5c5d581e516da 0x186a5eccba305a2) (w 0x246e2e282bb1236 0x2af25f0c59912b5 0x18e255ec009001a 0x1aca181c3030612))) (q (q (w 0x25aa184c113021a 0x2e444cb4be78b42 0x68438649978a6a 0x108e43684229723) (w 0xdb4436831b124d 0xa6c1538250924f 0xdac1b2825097d3 0x2fde20d873e97db)) (q (w 0xf7421b84390c25 0x272421e850e97f3 0x143456a4bfb953e 0x340084bfd8a0a) (w 0x1be25ffc009001e 0x300639980c901b2 0x1c9248fc2b9123d 0x14344784c0380f2)))) (q (q (q (w 0x26341c84c058a0a 0x23f455c82e8980f 0x2e5247ec0eb01c2 0xa9c2dc4c098582) (w 0x1aba605c5670b32 0x3454d46af801a 0xd4e1a982509537 0x2e542e485671039)) (q (w 0x303e15c8b94981b 0x30463fa842b10c9 0xbb4089810d0d81 0x2bb44b5820106d6) (w 0x81c3cc4c139506 0xd4e1ac83528f33 0x7fe0ff866b15d1 0x19ae08681130e01))) (q (q (w 0x2ba64b5827b0471 0x3056089810d1061 0xae437e88371349 0xb361668ae8906f) (w 0x1782574cbe3047d 0x404418456b8ad6 0x26540a64be381f6 0x69c256414d84a2)) (q (w 0x2e862b88ba0895b 0x24fa320c6411695 0x8fa60bc4e5032a 0x305a60cc29b0406) (w 0x10bc2de4c1781ea 0x8ae11582ce885f 0xa6c60dc5a30b75 0x1f5260ec96b0bf2)))))) (q (q (q (q (q (w 0x18fc23c4c1f8a0a 0x19456e463f89c6 0x1acc07d878a95bb 0x33c18d82d69843) (w 0x309619c82de9847 0x1a22613c5e90c2a 0x9421f7ca4907de 0xb4416b82bb03ca)) (q (w 0xa961528adc9853 0x1f4256ec0f10c7d 0xf9a195c75f0656 0x2abc4cf4c2b8d52) (w 0x13cc27d87d4955f 0x231e463872c985b 0x186260fc50d183d 0x2fa42d0823f04fe))) (q (q (w 0x30be5ec831d12d6 0x2ba2618c36917d1 0xafc45d843917d2 0x22ee1048b95181a) (w 0x2602574c3bd1341 0x28641d0498197da 0x2e5613c82189433 0xdfa606c36b05dd)) (q (w 0x63c09442a98552 0x30d614389349867 0x2de261bca050ff1 0x2740554b79876e) (w 0x29ce19d8a729873 0x30ee2d383711391 0x13642718af11115 0x30ca61ec4e50f22)))) (q (q (q (w 0x143454d4c3381d6 0x6ac0514c3f8a0a 0x12ce25989089883 0x294a621c56310d1) (w 0x17646214c458b62 0x185421e8a9e9887 0x2b3c3e8443d8bd2 0x269e0d189a6988f)) (q (w 0xa72624c1a30f5d 0x6dc51d83970632 0xd742d7429d86b6 0x312e2cd85489477) (w 0xa62626c58706ad 0x161c443429980fa 0x23fa627c5fb0722 0x31460e98c4d989a))) (q (q (w 0x1f52629c59b0b79 0x243411f44b98972 0x31562d389c8921b 0x315262bc35305cd) (w 0x31564c6832906ae 0x1ad253aca7506a5 0x1ad60078009001a 0x312a164c6550591)) (q (w 0x161c6054655878e 0x312e2268c529817 0x314e2cc859b04ad 0x31662b185651089) (w 0x2d72500c2a11401 0x16844304b5d8b36 0x16da18fc31f0666 0x7843eb43338b46))))) (q (q (q (q (w 0x13c45dd82e298b7 0x167c25c861685c7 0x161c2c2886110da 0x2bc225cc5e911fe) (w 0x16b44304bbb983e 0x31760cb876a8b5b 0x16b25bcc1ef16f1 0xda45ce45ad8b0e)) (q (w 0x317e1dd8956973b 0x163c630c1ef0a91 0x25d430683b71292 0x9424a4c8ab119a) (w 0x19462e085ed0ca2 0x1ad2602cc0515e1 0x4aa631c5050a1a 0x141437b4c65809a))) (q (q (w 0x30361068c0c98cf 0x13a602f819709d1 0x1952342c2b90d09 0x15945ae46558aca) (w 0x31a628581f296bb 0x2a4a5b4c49316d1 0xc6c0a64a938c56 0x30163c78c04829b)) (q (w 0x2eaa609c42b1825 0x18945bb4bab8572 0xbc61b182f096ef 0x22ea47ec2d911f9) (w 0x15445c948bb8ace 0xa960d582a498d7 0x23f2126c6270499 0x236c5ec48fd8bfa)))) (q (q (q (w 0x31b6323865297b3 0x3092637cc3f163d 0xda450d4c259166 0x17a43c5837118e3) (w 0x11342d185bc98e7 0x31de50287de98eb 0x186263cc5c505dd 0x30c62cf879b1862)) (q (w 0x218263dc06b07e9 0x2f9e58b84b917ce 0x17a461d8c7103a5 0x54e0a982fe9877) (w 0x5f217fc1970251 0x694399414f829e 0x267c3c1417d833e 0x1684004800f001a))) (q (q (w 0x139463ec9630b3e 0x2b446314c7f89b2 0x1e145b68b1f12d6 0x285a5b6cb170bd2) (w 0x5740b44c63863a 0x1a34459865f0d26 0x7d4171415d8312 0x1f8c5d7869285c7)) (q (w 0xa6622e82989903 0x8fa641c34511a1 0xc744b58be90402 0x25ac6144c8595da) (w 0x156c2b087c2990f 0x1a3c5bc860c9913 0x233445584e312ea 0x21b25bcc3450dda))))))) (q (q (q (q (q (q (w 0x21f2605c1d31816 0x1f7a645c8730a9e 0x32362e987dd0a9e 0x163c17783390c19) (w 0x3842a385490b92 0x23344ba8479076e 0x24622a3c4e31156 0x44c366491984e6)) (q (w 0x2bde57b8128991f 0x1d32648cc3b0ef9 0x321a649c74b0a9e 0x20fa64ac07f1492) (w 0x21a264bc55b0a9e 0x325e64b883d0aaa 0x1f9464cc5d910dd 0x32764a287d69937))) (q (q (w 0x216a64fc3e10a45 0x13543b54ca18bb2 0x329607288c29947 0x218a4ecc46513b1) (w 0x13443574ca78992 0x176440646af8986 0x32ae2ec87f69953 0x19a22b4c56912a1)) (q (w 0x281464d46698c9a 0x2c0e581812c995b 0x2f32657c05f0ac2 0x2a3c6564bcd89ca) (w 0x32c626a8732995b 0x18120c0c09d0301 0x9ec12846058986 0x30ae61586589967)))) (q (q (q (w 0x32d626184d117fd 0x1e9c3ba4cb789aa 0x20723d3c4d50ed6 0x18e240ec3a50742) (w 0x24f231cc305061a 0x2d446514cb981e2 0x32e265dc0f105fe 0x10f43024cbd89c6)) (q (w 0x314662a8c50997f 0x2ee262ac4d50ecd 0x330e3298cc19156 0x151a5bcc56716f1) (w 0x13543b045478412 0x1c0e0d28702998b 0x2ba2663c5670a8d 0xfa61f483e70752))) (q (q (w 0x228a574c39d08ed 0xf921dec04f077a 0x3bc6324cc98822 0x332e07783bc98cb) (w 0x2ee2666c4d50ebd 0x2b143764ccf81e2 0xe761ce897499a3 0x4aa669c4d50ec5)) (q (w 0xcfc2ae4cd58ca6 0x272a66bc38506fe 0x13543ba49cb81e2 0x336e286896299b3) (w 0x33761fd83ff0a1d 0xd1427188b31291 0x302607e8c089293 0x181266fc0970149))))) (q (q (q (q (w 0x1e6c3024c4b9896 0x16fc2c3835299c3 0x9140f64ce38722 0x17142e58a1b0f42) (w 0xc9416b82d118c6 0x7b416a4ce58272 0x33a631387e899cf 0x4a2675c1f50c8d)) (q (w 0x22ac47a4ced98da 0xeec396847d0896 0x33be21885ba91eb 0x258a678c4c317f5) (w 0x96c302859f19de 0x12e625c886d0b0e 0x167c677c4c31751 0x33d6261821c99e7))) (q (q (w 0x2cf428f4cf789a2 0x2e342874b3d8bf2 0x2e3630c84c30bf2 0x250a67cc5d31931) (w 0x3044614cfb80fe 0x33f607881991187 0x1b1267fcbef0d49 0x2fbc3294d0197de)) (q (w 0x3416225851e9a07 0x2052675c0f519d5 0x2062683c88b0c4e 0x341e683862d0c46) (w 0x3d45d684010d19 0x120624087fe8803 0xc6444382ab072d 0x12e46784bad8652)))) (q (q (q (w 0x145c23a87c90902 0x120643c879109ca 0x134460f8b150c09 0x9442d08b8c962b) (w 0xca418c83570556 0x2e362e887f68633 0x161c261835717f5 0x11d428b831911fe)) (q (w 0x34262e888688633 0x1394685c5d10f15 0x145c18c8b9e9a1b 0x343e2e8880c973f) (w 0x15242de85c90455 0x2e7c687422b8a86 0x174467b4b9f8c5a 0x269a67bc36316d6))) (q (q (w 0x7941674d1181e2 0x249462788870b8a 0x28a2689c3250562 0x33dc5db4d158366) (w 0x346612f81ec9a2f 0x345e5cf86231a2d 0x2b5468dc36916d5 0x2ff45ba84c31436)) (q (w 0x1f4468385e909a2 0x33e43168b9f1a2e 0xc9421e8aca973f 0x19342ae4bfd9222) (w 0x51c2148033012a 0xa4c0b4816d08fa 0x1a341be865f0d7a 0x7d46758a4d0d26)))))) (q (q (q (q (q (w 0x2012019c34301ea 0x9ec59e44299166 0x1684019887903a6 0x21fc180896b04d6) (w 0x13543b8818b09ca 0x20543e484290d8a 0x19363c88be70ffe 0xcc2c1830d0e55)) (q (w 0x5a40b6814704ee 0x1a3436b865f0a2a 0x3d40fa8a4d0d16 0x9fc1b940338686) (w 0x9de2e482bb0a96 0x2e44898cbb0ea5 0x292c21b827705a2 0x21bc019887903a6))) (q (q (w 0x1934565841f0b3e 0x145c3e484290ca6 0x1e440c584e510fe 0x17a42fe84d50ee2) (w 0x20543f28be70ffe 0x22ac59f88448067 0x2cf460e86c5089a 0x1dc40c584e50c0a)) (q (w 0x9de18e8be909aa 0x1936396805b1089 0x2f9c3ff80f504ed 0x25ac3c880330b42) (w 0x17e44bd42778fca 0xc745f4827710f2 0x211213bc0330fca 0x1a42b8876511ea)))) (q (q (q (w 0x10c415e88310b7a 0x2f64168829b03ce 0x139406b8c2905ae 0x134426a87710316) (w 0x2f9c3ff80f5162e 0x1f94565859f080a 0x2a5437285828d17 0x2efc1de8b4303f2)) (q (w 0x15342b888450776 0xa6c61443bd905e 0x2e422183bd0b7a 0x194c3628c330a3e) (w 0x13943458753175e 0x17f426a87710316 0x2f9c3ff834301ea 0x1f94565859f083e))) (q (q (w 0x10c411543bd90de 0x21e45258567086e 0x9dc565859f077a 0x1e445fe88150066) (w 0x17a45cf8cf90fca 0x23640a483e88457 0x198445586a702d2 0x1b3c36286c70026)) (q (w 0x161c28f855f03da 0x107c225805d10de 0xd4407a872d0bf6 0x7142e28605108a) (w 0xb4467282d70ffe 0x145c06b80291486 0x62c272887f105e 0x1f2419284d50ee2))))) (q (q (q (q (w 0x29c0338574838b 0x1814229809919c6 0xad41c8835304c6 0x32c06e81cf1062) (w 0x1ffc2158afb12da 0x1e4426a853105c6 0x312a04cc7c9064a 0x17c15a884518b2)) (q (w 0x194c4d3812b0e5a 0x1dc40c58351175e 0x16ea053c0eb09aa 0x18142c384530b36) (w 0x73c15a839106a6 0x21e405387ff12da 0x1f240e287530132 0xc9426a87910a2e))) (q (q (w 0x20c401e87648133 0xa1415e81e70882 0xb4416b8245050e 0x29e20283fb1852) (w 0x716122824706ed 0x37441880650eca 0x101422980a70196 0x73c53a860507f6)) (q (w 0x4e4158890f124a 0x144444583250132 0x145c23a822b1a0e 0x33e45cf87e509aa) (w 0x181468d8250814f 0x134458b8c1f16ea 0x33e45cf87e50457 0x6cc3d84263814e)))) (q (q (q (w 0x6dc15a8c3884ef 0x269c095872d0096 0x191c42286530a26 0x101407881f51162) (w 0x2b6454c8d18850b 0xc946898afb0572 0x1974367851e85c7 0x113422989670256)) (q (w 0x231a1dec0f10886 0x161c62c88870c06 0xfa60cc85bb0b7a 0x16d41db8c610c8d) (w 0x269c2fd88a30ca6 0xaac39685ed00b2 0x166c1de83e9056a 0x1ffc078828510f2))) (q (q (w 0x9dc3a9819905c6 0xc9430284e30f92 0x98c683888b1a26 0x1f9426a8771014e) (w 0x8c2053ccf9173e 0x3134118c32906ae 0x28d41d1899284c7 0x143c0078009001a)) (q (w 0x190a142cbfb0bd2 0xca63bc87bd0776 0x281429684c30509 0x3045e6428589a2) (w 0x345d4819f0f06 0x32d456a800f0012 0x11d4142831f0986 0xa162688b550a2e)))))))))) (q (q (q (q (q (w 0x21b463e84010dd5 0x240068ba90672 0x32d45fd850f001e 0x23fc2c384d50986) (w 0x134428b8475050a 0x96c2dd428596aa 0xca43db431f8b0e 0x1764447883c8653)) (q (w 0xca45f2868d0d7a 0xca62b6856f1886 0x1fc44aa80eb070d 0x1fac3be873d0f6a) (w 0x15bc2b68329186e 0xce41b9827b0b7a 0xbd418f8bea84f7 0x167c4b18431087a))) (q (q (w 0xc2c3b04329850a 0xbec13d43878fd6 0x178c296846b0b9a 0x10c426c843d140a) (w 0x17a4142859f12c6 0x21b418c80a716aa 0x23fc2c38285087a 0x9ee05383190652)) (q (w 0x167c4b18431063d 0x134419a84c30e86 0x22c463b42fb85ea 0xc7e3d98c5b0f9e) (w 0x161c26a82fb11fd 0x110c5ab42fb90da 0xacc261851f0e86 0xed446e805b0e2a)))) (q (q (q (w 0x15bc32986c50bbe 0xbec3e7831f0852 0x13940ca80eb19e2 0x9ec3bd873b0fa2) (w 0x11d4268831916aa 0x9ee05385db0a2e 0xbee3ae8cfd0e71 0xc7e3ac8cfd0e69)) (q (w 0xca63b78cfd0e99 0x22c43b38cfd0e89 0xbec18f80f50652 0x914123837285f7) (w 0x2dac2ec821c863f 0x336a194c4c309a2 0xdbc16243358b3e 0xe8c2e6832906d2))) (q (q (w 0x17a4004800d074a 0x13442618335001e 0x130c19a8743058b 0x1ef213dc27b09a2) (w 0x78445587c513ee 0x3ac5a78653140a 0x1f343bc875d0e72 0xba40f78bc28653)) (q (w 0x78441e436985ce 0x17643c584bd06e7 0x21a2194c32912a6 0xca41dec5d9140a) (w 0x1df425e87f08653 0x2d5426a832887d3 0x10062ec88688653 0x3040cc8cc30251))))) (q (q (w 0x3c42ec88730eda 0x4b2288c4d512a6 0x16c22583bb1856 0x1c4c3de87c50a9a) (w 0xa740f08a050bc2 0x1ed439c80c10332 0xeec61545138eba 0x20f42a6844b1892)) (q (w 0x7842f08725141e 0x1db43fb80c1053a 0x144428989530bb2 0x2d5419484d5077a) (w 0x653 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,118760679055507),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(11,815204864639705113),(12,1589788262325731336),(14,7674638256168252850309),(17,972885831676248197),(20,1139516820879220889),(23,11437373169105750794247),(25,42374274429350211445133870736104677428),(31,113260906135695),(35,1035941177416278183),(36,64987179143083960426365063),(56,7969930299079226695813),(70,7563957791726800871560),(76,42041865882179235351160032615478337623),(80,1144045712428351662),(83,1139547053824417879),(87,86441664369572614550757395),(88,38690312137547757826342943),(91,968373436022988947),(98,972892981655928964),(102,7969898751339095335045),(115,886471458323293278057397870624),(124,130857723076784),(138,8191327264457945768071),(141,549710667370013839713662861458),(151,14647012062339038109700),(156,1008912431551160473),(161,972865490711109768),(165,968373436358566035),(166,9408654724793481027741),(167,67103463518288104782012566),(169,75565944255605904046964895),(170,102265185861787),(174,6308062139110387334531966749032469),(175,4722938493354943954976),(181,99135754491495030974652441),(190,702645111263600673),(192,67103020796430335752716433),(226,1144019320927789214),(233,140204712976574),(234,140200484135007),(237,89464348029149190027550728),(240,2040009),(241,227053312335894),(249,1148557008100040863),(254,10846928735012546469894),(255,33551454981403058733637638),(270,119860593524836),(272,1612345848116158543),(276,12987084341975309688864),(277,9408979024649185910904),(279,138552827387990),(280,140204712665277),(289,262474118076930293647676858374),(292,8781695134059420057773),(294,38387195238940657437827097),(295,1328598175166021636),(296,12483674284),(298,1148557005482795176),(299,1144034165945630846),(303,139100369068205),(304,76169411045732989051043988),(305,140204712665279),(311,1396146124343336982),(315,1139516820744822937),(317,9408978987262300397655),(322,5172640921854287554872678879518773),(332,7416379340485500854417),(334,1139516820879040657),(337,1148557006153785504),(338,6383334645262242160775),(340,316932297389292586809755336712),(341,12953534641),(353,1139534964633067667),(354,1148557005281288245),(356,1265544484197007380),(357,59485062437010571816014483202435497988),(358,626455393059973521956687487112),(365,138555109081189),(368,14905541226988472623148),(369,1139516820879220895),(376,1148539963723473053),(377,99135754568059523376398344),(381,313093011674994058902737257473532360056885),(382,981889732597473426),(383,10330469431197724491796),(385,14905446628856040955950),(388,824246153117728868),(395,106115557081245),(396,9408978994411072135255),(397,103915996954781),(399,864796144030818462),(403,33551454981417354465230854),(404,628950013702411640744981487669),(405,9334903780586948034588),(408,1139514621720789020),(409,1062977069368598703),(410,140204712779935),(414,96718788498638895130607647),(425,106115691372716),(427,140200686117036),(436,470472529852196690280275697737),(441,16710926408),(442,7895918079571503816727),(448,2596388618047743710802222395031584),(451,7084369465202650300469),(455,15033376864),(462,1540300898059345987),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(470,1459221259950268420),(474,10330568530181138620424),(478,16710942773),(480,12027736546106405347334),(481,1697927434773184544),(485,1765480330611507246),(486,8043748802220925706372),(489,8191327264457945718919),(491,8523368657784918950023),(492,963883583378350214),(493,1035941177416278150),(494,1035945575865442438),(500,4056932578661004304163546341908505),(503,1040450824424513705),(504,8560262142083443769477),(508,15053020595190753755202),(510,112709740839044),(512,15435874357),(513,113809252466820),(515,38689205319392536371265568),(516,120406322233476),(517,2596363850481581651626321066008584),(518,572010484359241759),(519,684615319523917848),(523,130857454641328),(524,118761350340756),(525,7121127828872801714200),(528,106390194929463386641268767),(529,9408663734191960457385),(530,11437274089914821238809),(532,1860034479222349855),(533,1139516820879220884),(535,71939646520200921903136902),(537,9372008966515296960686),(541,1035945575395221638),(542,140204712779966),(573,1012738319093439244299231444996),(575,28412966809682178847457300),(576,42374274429361696240420209713264386121),(579,999919528296767638),(588,16711950551),(591,16711868569),(598,12987084341975041187857),(601,16711753881),(603,18740379517029239962648584),(604,9408979024649857196152),(606,31133418915280303409061913),(619,138553499181212),(622,257503921063124843910433783816),(628,2596329188160407874007276720431124),(650,13208364209366676987945),(654,1769950938648330244),(662,1884387),(663,13023977846617617973310),(667,1148544911525994671),(669,108202919607636519171989542),(670,77078245421930237054738566),(671,77078245421935184387170482),(674,981886983952621719),(675,8377209640308586653792294803349591),(686,14905446628855839596585),(692,16711999689),(693,16711999657),(697,11474451344426015399991),(699,138551887700040),(701,38388006882169101775986713),(702,2596405940442843567584320935952392),(703,28412966809700321191993352),(704,14093889002892302229583),(705,1648386740299874350),(710,138554371571884),(714,1648378493358686254),(715,869295344739147911),(725,118210654806169),(726,1148557009107099831),(727,140204712665278),(739,1842008532686258180),(754,16712007833),(755,1787965337157812228),(757,76473118285205137123434641),(767,2150098845719447346883892655210500),(769,869299194304913553),(770,139104865599608),(771,12130544221903226470881691335905116169),(775,8043753309119423512724),(792,1823994134176776196),(793,19647073881740212246355976),(794,7121298999746992791697),(795,1751958533056086060),(796,14905446628856040898589),(797,1842030525603495980),(798,99516138307731),(799,4685909891719199383574),(800,31435871731111196889497625),(802,3547447),(803,227052842434582),(805,4259616578594857141790073091914923799635935276),(806,9150485859658302169097),(807,38690312124036959078678560),(808,9335183032362355581100),(810,127007486189734),(811,3449113),(813,3514649),(814,3547417),(815,3514655),(816,3547423),(817,1148539963723669685),(818,16979361820),(819,869295345208918175),(820,2416911),(821,8264965591174996852832),(823,13023869716791220813832),(824,3481897),(825,1121511769090990233),(826,3547433),(827,14499618272979467206722),(828,14942340130748496445506),(829,1783483730447679532),(830,262470492037476332793191841836),(831,119305065381912),(833,8215069155849715135436939159814150),(834,100617462030469),(835,1860034478551121945),(836,127006881996969),(839,207262103035942),(840,968374537145360519),(845,3547457),(846,8523409190730717003911),(848,3006791),(849,67704494910301063121977368),(852,3481929),(853,3514697),(855,139102046715944),(856,14610298737421724516418),(857,80273342496868),(858,981897982156275784),(859,15089828501747556081668),(860,38388006954235494054682697),(864,864771401797632064),(865,1134987379439861884),(869,3514721),(870,1143994578694602878),(872,99135754586074471910154310),(873,2941225),(874,3137895),(875,3481959),(878,31133566412661804285370376),(881,963850593599782998),(884,1013431976446255264),(887,3449209),(888,106115489857695),(891,1035947774888738918),(892,684627416702812184),(894,99517749108884),(895,3137889),(896,1008886589873487968),(897,316949223900460345140441481241),(904,118210990350469),(910,657604719426961424),(923,972888032578699411),(928,548888),(929,981897982156111924),(936,972861642218995845),(941,140200686035104),(946,4422080338314117699579800034803847),(955,8560104494653659848837),(961,711649014467035166),(967,1148557008301383839),(971,12987084341975980433433),(972,855784545857036423),(973,1148545462221480112),(974,4686017978110256078873),(975,33551602663459632861003820),(976,945866434814353541),(977,8301940149613870915732),(978,314467903397401870128726196249),(979,7140037130498167739362786417016857),(980,8301827550826086908040),(981,1148544913673478303),(982,103366241173657),(983,10330361346455935025169),(988,1491011),(989,815249400364433545),(995,119687567144357779625852969),(1002,1117012568181407864),(1009,96718788372538105765691417),(1014,140204444541154),(1015,136903760986136),(1022,7121258445356623757366),(1033,1139511323186667673),(1038,70126220757662196286144644),(1039,1117020816129196073),(1040,210560637919254),(1042,4686036011201939824671),(1044,1148541615004549255),(1046,9408969986663605567636),(1048,1116972980930379896),(1049,1148518522240204950),(1051,1144014922813980820),(1057,100617462005910),(1065,1148544912062988454),(1072,1148557009173799084),(1078,140200551833772),(1083,869282695724056628),(1088,140204511649982),(1089,76472749255711228124626974),(1091,106115691282591),(1095,1540287703718486089),(1096,139104864895004),(1097,8191327264458147487945),(1098,2892057),(1099,38689205319374392080367624),(1100,99517413433477),(1101,104465887043734),(1102,846776247090651269),(1103,423386197419933718),(1104,6383316631413488566420),(1105,28412966809682178847457288),(1106,3579060201952221798408),(1107,12618009843414641926169),(1108,9408812373322977894598),(1109,3383639),(1110,2810185),(1111,255044061059611549399232200712),(1112,31133308234815862091358230),(1113,3383607),(1114,106390194929471082820010001),(1115,154485544902678),(1116,2629913),(1117,8523359642337515217046),(1118,8486403092793753395252),(1119,140203706269907),(1120,6235715653377287422097),(1121,28412966733120985450618902),(1122,3468379716618840883208),(1124,31133566489232894025056281),(1125,140202162249881),(1126,3383679),(1127,56826191963905616159858828),(1128,4722938491705206751254),(1129,576530577130709023),(1130,972892981723308165),(1131,1130522267216158853),(1133,9408978994412616229012),(1135,119307280253000),(1136,119305065267224),(1137,9150310206077084893214),(1138,1589822351347335190),(1139,316951037510550711912844738592),(1140,14093884495993535733822),(1141,1148544913472061599),(1142,119307280056392),(1143,56829324605287432133439569433671221335),(1144,1008926177124515936),(1145,1148518522240098454),(1147,977386682523910208),(1148,4722803383716385701920),(1149,257506036793998641153001570312),(1150,77075773310452154306338839),(1151,140204713017532),(1152,8191327264457543114887),(1153,14093889002891697987639),(1154,106115020087441),(1155,176475777458214),(1156,16711876809),(1157,84122639171612),(1158,8560158547195238596744),(1160,1148557006153965749),(1161,1116976830227611700),(1162,139104060145843),(1163,1143998427991883828),(1164,274853518764904977228000968708),(1165,9408839381174900383916),(1166,118760678555720),(1167,824258248953741447),(1168,103366241001619),(1169,12617949331),(1170,106115624304809),(1171,77076068480927015890034836),(1172,1148524019664019609),(1173,13208332683068834390054),(1174,824258248282652820),(1175,105015844151461),(1176,106114684543133),(1177,855784546259771542),(1178,1135037963551768748),(1179,36573843402994766131363872),(1180,3383655),(1181,9408852906269245431961),(1182,227055460081686),(1183,4722803383716385390614),(1184,1035927977974374454),(1185,905329639316308104),(1186,13422362677),(1187,10201571352),(1188,8377209640306557322775957288263735),(1189,15200693613227263098912),(1190,106115557138606),(1191,1044953874564718728),(1192,16712007881),(1193,10200981528),(1194,711652310518341665),(1195,314467903397401868480129982505),(1196,1139534413736353945),(1197,1135037963552030924),(1198,99135754459968184181399577),(1199,316944085707396009139433111560),(1200,2596405950115504647231149126713352),(1201,140204713033950),(1202,4722938491703528972326),(1203,900803498021822473),(1204,1013431976446140561),(1205,139100905971886),(1206,106115154485408),(1207,116010624778388),(1208,100617461989524),(1209,106390194929471082819952657),(1210,1540300898059345990),(1211,96718788507646094117044256),(1212,1589841045729558590),(1214,1013416030843011231),(1215,1126024165750956215),(1216,824253301151490198),(1217,2039977),(1218,1139534965237235890),(1219,106115154313373),(1220,38689205319392536505581600),(1221,2039957),(1222,139101174472878),(1223,4722938493354474258464),(1224,16712007895),(1226,140204578291884),(1227,7424248318090267605799171332358214),(1228,1855553421731151904),(1229,257515709381291302889053274120),(1230,316941969976531196553111699464),(1231,1148539962448511135),(1232,262470492037476332790507159556),(1233,106115489980583),(1234,9371810781190369230996),(1235,10330613552982870114321),(1236,1261090910939324436),(1237,103366375415972),(1238,1148557005885464757),(1239,1481701871268839432),(1240,93695551328666361425813529),(1241,864776896871931929),(1242,139104999669933),(1243,1139548160718766257),(1244,3800421130838347161622),(1245,99515802632220),(1246,154487222747158),(1247,12987084341976450179097),(1248,972869339471618183),(1249,1148548761561579679),(1250,119688342092277903713206338),(1251,7969898762884168753285),(1252,140204713033918),(1253,819741999438700567),(1254,10330505461644010881029),(1255,10330505466592283009046),(1256,10330415389651463372805),(1257,89464237222577360865640456),(1258,316941969976562748141802356758),(1259,137454121574547),(1260,6567757048903082606739),(1261,1148548761762881695),(1262,1445725855640322080),(1263,38689205256342141722296352),(1264,69520245214845787398537369),(1265,7674606730971398152334),(1266,122060287959190),(1267,53199193175658590463164552),(1268,1148524020469325969),(1269,96718788228420167501348881),(1270,136904768757975),(1271,118761685811348),(1272,4686035992508765560854),(1273,138549069127710),(1274,89464347903039054343880729),(1275,103367843513964111937658905),(1276,465520165232438128281692356756),(1277,12654610563498200170504),(1278,139101174423712),(1279,15200788170675012681736),(1280,7674633752569565028488),(1281,2040033),(1282,2040039),(1283,1144019871287582878),(1284,963857191877664901),(1285,316951036920110768772467654685),(1286,9150553435095270719608),(1288,1148555359033999519),(1289,140203236270257),(1290,106115020202144),(1291,103366643851432),(1292,896316943107244164),(1293,1139548157161939118),(1294,16711950537),(1295,16711999704),(1296,102265051635858),(1297,38386973832966430800666646),(1298,7969808689242353901701),(1299,1148518522441531542),(1300,1139516820744896672),(1301,1013428677844263072),(1302,1071983720075149383),(1303,100617259638807),(1304,869295345343258784),(1305,7674633752568625479820),(1307,71937838568131166416920721),(1308,1040435979809603759),(1309,140204712665271),(1310,1148524020133937318),(1311,123709958054038),(1312,283146668410161359447921797319380058644620),(1314,972892981387763865),(1315,9408911461310067622054),(1316,127005338443912),(1317,140204511650014),(1318,11437373174605322436639),(1319,824256598411124871),(1320,1040432131183132807),(1321,140203706032305),(1322,140204444541150),(1323,9298023808193663434908),(1324,140202632290476),(1325,100617462079638),(1326,8194885800189954724829349793832992),(1327,99517749117085),(1328,1148556459015676111),(1329,140204712665269),(1330,1148524020133961878),(1331,9408654726441876037777),(1332,1035907087253446672),(1333,9297978754048064987190),(1334,6494006103054195196039),(1335,54709649410832983379918876),(1336,104465887043719),(1337,14905446628856175190060),(1338,9334921801040758481065),(1339,972892978166177925),(1340,140202632208556),(1341,9298194926832661831741),(1342,1148518522441425049),(1343,7896021713497137275014),(1344,11275640973),(1345,824258248953725061),(1346,1144024264971591785),(1347,900806795013726238),(1348,900819989153259574),(1349,16912449657),(1350,2064505),(1351,1474681),(1352,532369531816794499237045960839),(1353,12987070831177568362525),(1354,14942159953224739758086),(1355,7047444454062500708488),(1356,103366241173637),(1357,981897982156128310),(1358,2040023),(1359,140204712902846),(1360,136349643218968),(1361,10330320812410021150725),(1362,12987084341976248877087),(1363,38690312137563701080678432),(1364,869283245479673872),(1365,9408911461862038290630),(1366,869298094457880751),(1367,140202632118431),(1368,1396149973036507155),(1369,122408425186410819356295234),(1370,12987084358469326430240),(1371,176475777458198),(1372,869299739899117598),(1373,1139538263033618577),(1374,1135026966690889852),(1375,97318054699140),(1376,13208337187766832390185),(1377,65289669037080275546341511),(1378,1860056469454905366),(1379,5829855727764107403288),(1380,1148544911861424294),(1382,9150589481488032718968),(1383,1139547607808778304),(1384,140204712763580),(1385,4722938500501971124256),(1387,1139523969114177600),(1388,869298094457880735),(1389,139102046912576),(1390,4685909891719199383577),(1391,140204511314095),(1392,7969961827575153287318),(1393,9335178504569244393604),(1394,16711950489),(1395,1720445434922934319),(1396,188022797295683),(1397,1148555359436914878),(1398,103366375415956),(1399,15680200863405396246536),(1400,1148557008100057247),(1401,14362288214),(1402,12618036865012607426579),(1403,1697874653382623252),(1404,1148545463832150192),(1405,1139516820879220900),(1406,576527277656399913),(1407,1148548762098712766),(1408,1720445434923409502),(1409,38690090808125926412550152),(1410,140203236507838),(1411,9408974489713611079710),(1412,1148545463832068262),(1413,887312492832915590),(1414,815233455163998308),(1415,14093889002891899428926),(1416,139098824359964),(1417,76170591758970140002320532),(1418,1148557009844691064),(1419,140204712566957),(1420,99135754586070623149162501),(1421,7637744768021773295756),(1422,16644022392),(1423,1148555358832525471),(1424,1040432131183337631),(1425,106115154485405),(1426,631425891714888518797667762206),(1427,7969817696441138839687),(1428,7969808679346279424133),(1429,69521204589670402100478086),(1430,7969714103204348756103),(1431,112163609419941),(1432,972865490711117959),(1433,824258248886657156),(1434,62870636653085369849487496),(1435,52896666541324006669254792),(1436,118761685827734),(1437,1148557006153883817),(1439,12618036868861838041110),(1440,8486358058452854882472),(1441,33249297426092078395867158),(1442,1035925232349929606),(1443,972895730301067399),(1444,4722803382067117948950),(1445,1540278906014588953),(1446,548917),(1448,10330613566177009647636),(1449,96718788372538105765789725),(1450,2039961),(1452,140202632265903),(1453,12987084341975980441631),(1454,127008761307337),(1455,4722911475605672017952),(1456,1148548761964372158),(1457,140202833731774),(1458,1148548761964232863),(1459,9408879933364501004454),(1460,9187514498681872695496),(1461,140201625632927),(1462,9408978998260906131486),(1463,316951037030921839252917706777),(1464,1044928033423761544),(1465,38688024583653881769361430),(1466,140202632143007),(1467,38387859308204417270284320),(1468,7647040399956668412726554235772983),(1469,1693419987324903489),(1470,10330505461644010897425),(1471,38690312164585298844901417),(1472,1044931881915957381),(1473,8560158541147924627616),(1474,1071986467646464175),(1475,140201759989950),(1476,16711876777),(1477,15436062822),(1478,12214804534),(1479,7969898763983680381063),(1480,5756032705080064180249),(1481,13208364209916567281737),(1482,1035927981732978822),(1483,99517749035161),(1484,7969898756287098986646),(1485,140204712927439),(1486,140200551743647),(1488,905319743711641736),(1489,1148557005482795156),(1490,100617461989533),(1491,711647912471830561),(1492,981897982155882520),(1493,77078356052838589461323934),(1494,1139516821281702047),(1495,1860034479021023257),(1496,12987052816779058880544),(1497,1148557008368713906),(1498,905316444572688532),(1499,17046683769),(1500,1540300898059345942),(1501,77078356169938776976777336),(1502,1540287703248609302),(1503,31133566520765789206003734),(1504,1481732110858772505),(1506,1013416029299310728),(1507,16913465468),(1508,1540300897388191817),(1509,1144031963700273247),(1510,3579060181061500870676),(1511,16913465464),(1512,1540300897387995167),(1513,1008928926440472734),(1514,16644833376),(1515,104465887043750),(1517,119687567288493311217205314),(1518,1071983720074371111),(1519,138553498476640),(1520,9408974512256821362892),(1521,9150301217023463555192),(1526,105015642783903),(1527,1860043277261791305),(1528,12987084341976450474009),(1529,20771337592410081520240230993746149422),(1530,119688342114800850189107244),(1531,5608377720134768689176),(1532,9408965503956914069638),(1535,981897982155915292),(1536,6678405983748827086872),(1537,761192458859872272),(1538,9408979000460064317536),(1539,1139516821348941998),(1540,1040432130579177619),(1541,1148557008704037033),(1542,8523220018653901873302),(1543,1040432131384615062),(1544,67706967156864590407270454),(1545,76471310414200724954185792),(1546,9150409306713055330424),(1547,4722803379866618486815),(1548,1044931332159897735),(1549,1062963875161702575),(1552,5645383803774993989662),(1553,815247201072816281),(1554,227061969379350),(1555,11438129882709094752278),(1556,846776247426293908),(1558,9408956494009484279928),(1559,5172640916716943117333512808726664),(1560,77077581289595741339459743),(1561,10330568530181138620436),(1562,9298203953278337015980),(1565,1148557008704020639),(1566,76473708499910564254572631),(1567,9408843892471176093750),(1568,53198602834803988945272968),(1570,140203370487985),(1571,1139547607807819828),(1575,9335178507319365730463),(1576,140204712976577),(1577,1076487319165960318),(1578,139101643276316),(1579,869295345343234214),(1580,128108607766600),(1581,136901277843508),(1582,8264843959344669401113),(1583,314467903397401870129397424169),(1585,139100771754152),(1586,10330568516987066195975),(1587,77077507507122496574054502),(1588,1148557007630278815),(1589,13208364209366677250121),(1590,154485075001366),(1591,77078245291303855749062710),(1592,77078356178938829271842975),(1593,9408978993313104035870),(1594,1044948926493753519),(1595,136901278089268),(1596,1130507972356915350),(1597,70125667467947571359719559),(1599,631425892637333810519711932503),(1600,316941969718209242021455331353),(1601,38690312124049053907869718),(1602,76473118204133745485840520),(1603,1139510223205376148),(1604,92367097765961),(1605,1144040757646008425),(1606,126455917781097),(1607,76773541770015293968515198),(1608,77078356093365488548495390),(1609,1035911485299957784),(1610,76473081391710391359447188),(1611,126457259958377),(1612,16643981365),(1613,16644472952),(1614,13423247432),(1615,871548476862227110464139296777),(1616,15033172021),(1617,139103254085660),(1618,3468379716618840866835),(1619,139104864895072),(1620,12885426229),(1621,12214255669),(1622,1892532),(1623,38690090668519286236192788),(1624,139098421690392),(1625,105015844151468),(1626,139102046617628),(1627,16980230172),(1628,1860038328989442073),(1630,15237582615368918556697),(1631,1148557009844945016),(1632,1860056471602651158),(1633,1265581320789745686),(1634,139100435169308),(1635,1022608294668076361593505194071),(1636,99135754496000829826842632),(1637,3468379739159299039239),(1638,139100300935196),(1639,12618144956902162227225),(1640,1697926882869567510),(1641,139101106339868),(1642,1855500640340590600),(1643,8194885800190729672730779431804960),(1644,139654956302364),(1646,1008928926440464542),(1647,62870046294216368882516103),(1648,77078356169954171347665016),(1651,56826192044977557016313988),(1652,9371756708302388994100),(1653,15237474523478155927583),(1654,2029313002487754702868),(1655,1139523969113849880),(1657,9408979019702927032344),(1658,139102047010916),(1659,1148557006153703545),(1661,905329639316308121),(1663,1481740908562669641),(1664,1589827299619561545),(1665,1265568126448885833),(1666,12986944728737324990481),(1667,1144050657679908961),(1668,15436030054),(1669,10604191774),(1670,711635268088356951),(1671,12885893184),(1672,84628386433217748785111057),(1673,1139516820744904863),(1674,9334921795542193528985),(1677,140201625608351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2682288cb55014d 0x5a405780030292 0xeac32e8661024e 0x7dc30085910752) (w 0x2efc5a188af0d7e 0x22f42a9805f13ee 0x28140f08c770fae 0x1f8405380eb0322)) (q (w 0x9ec3f484e30fa6 0x3c44588c5a8293 0x16744c686028757 0x7bc68285490e2a) (w 0x2ebc32386cf0672 0x4ac1db86530cba 0x1d7c02f81991146 0x158c2b484d50fae))) (q (q (w 0xeae07883ab0fbe 0x1c542258cff02d5 0xa743eb88bd0aa6 0x1f3c50281e118ee) (w 0x1cec0a4877b0756 0x1f743f484e30a22 0x9ec05383290f66 0x21cc313880c8293)) (q (w 0xeae13d81490bb2 0x1e543ab84bd1091 0x24ac36989d28a23 0xb26164812c8a27) (w 0x1f422b4c30b0182 0x9ec0a483ab19d2 0x1d5c46488488293 0x1e943a5427b9006)))) (q (q (q (w 0xeae3fb883d10e6 0x5222dac9af07cd 0x26e20a4c0a71306 0x2d5439c45df8776) (w 0x1cd419a8cee8bdb 0x14673460189a2 0x9fc4b5821108de 0x2c2421b8cee8c87)) (q (w 0x287c0e985c90c86 0x1d3452a85630fda 0x134416c80f51162 0x7843a285ed162e) (w 0x18065aa860109ca 0x2d5430082550e79 0x309a300cb550eae 0x2d0c35f858f0c8a))) (q (q (w 0x15441dd80f108fa 0x2c7c3bc468b8f86 0x177c34584d909ca 0x18040788b170bd2) (w 0x5a40a3855c8d17 0x2d4432f8a9502ba 0x12dc329868d009a 0x13941a18429084a)) (q (w 0x21043b381f516da 0x26cc0f0868b0f7a 0x1ee40788acf09aa 0x51e16c860114c6) (w 0x190c58484370d5d 0x1fb450f81d30b92 0x2c5c3e28a550ac6 0x319c3c6415d85b2))))) (q (q (q (q (w 0x5a654f81d3087a 0x5a4212c339175d 0x17c09586530852 0x13544d984d102ba) (w 0x57653180f1159e 0x152421b84c30d69 0x74c2cc85c90c86 0x29542b187ed143e)) (q (w 0x2c5c268815d107e 0x51c0aec2d903c2 0x31bc1f441478c02 0x2c5c2f482550f6a) (w 0xedc3218b0882d3 0x74c64888a50b92 0x17c2b187ed143e 0x9543da87f90fe2))) (q (q (w 0x2c5c0f0814702d2 0x16d20a3c60109a2 0x17c45881698a32 0x2bba1f4c0f10776) (w 0x4ac25b865906f6 0x10de0f0884886f7 0x156421b43e987d2 0x1dd40cc80a707d2)) (q (w 0x281443e43e989aa 0x228a1f4c0a707d2 0x11bc496416982d2 0x664288816901c2) (w 0x15342f184d50eea 0x17842b1887d0776 0x784424805f0292 0x1f3405383e91006)))) (q (q (q (w 0x5245aa8601028e 0x29040e74169814e 0x313c50d85870b66 0xb5c2e28a810bf6) (w 0xaac237839105a2 0x13545148c630bc2 0xfa619285e316aa 0x5a43138437959e)) (q (w 0x260c0a480a70a2e 0x13cc52540a7814e 0x5a602f83b48293 0x2f5228cc1f51255) (w 0x14345ba455d814e 0x17ee2e887c28b67 0x190e45989b110f1 0x24aa2aec4c90ab9))) (q (q (w 0x22ac49c847d145e 0xd8c5b5465f8776 0x130c26888f08d17 0x1abe2e8874a8d4f) (w 0x190235ec9bd0255 0xeec32046d383ea 0x17643ed46e583ea 0x2ebc32983b48dd7)) (q (w 0x2d542ae471380be 0x1cae0fa885c8e4b 0x1baa35ec3bb0d79 0x157442d8983086e) (w 0xedc5a546eb814e 0x158c2cd85490ef3 0x7d4329885d1156 0x17c1bd812b03de)))))) (q (q (q (q (q (w 0x1c943a480f10aba 0x260c3e0437b814e 0x1c943a4819706f6 0x13543b586a70aba) (w 0x77c2b4437b814e 0x17dc2e641df832e 0x11ac29685cd85a2 0x178c15c856308de)) (q (w 0x17c0ef87db0bc2 0x260c5aa87c10e92 0x1574375837b0fea 0x29c26a876b10b6) (w 0x194a1bdc0a71076 0x7841bd45f7958a 0x281442e437b8aba 0xdec2ae80a70aa2))) (q (q (w 0x20ea353c0a710b6 0xdec2a686a712a2 0x1cfa053c55d014e 0x1324053437b96aa) (w 0x15765d686f0814f 0x22ac3bc46a78366 0x4ac0f786530a92 0x15fa25bc0f1096e)) (q (w 0x156437244f189e2 0xc6667b83188aff 0xe1a375c5db17aa 0x23fc2c384d510c2) (w 0x1bac68743878602 0x18645ba8c708dd7 0x1de62868c668e4b 0x130c50d8d1b0ded)))) (q (q (q (w 0x17a43ef877916ea 0x2dac67a46f789a2 0x1bb4214878b18e6 0x20f43ee8c890bba) (w 0x1de626880a70ba2 0x17a44308c3f0e49 0xd9c0a94725962e 0x25ac35a87f1057e)) (q (w 0x16842cf8c6b1436 0x54e2f487250b1e 0x21b4261843d0439 0x17443fb87dd162e) (w 0x13442e986eb0ef2 0x3c40cc812a857f 0x6643a646b580be 0x62c39946eb8ede))) (q (q (w 0x2972392c5210f2e 0xa341c147798c72 0x1de43d2c3410707 0x345435a874a8ef3) (w 0x19744558bd10f16 0x29c2ee86f50dda 0x1d2a35acc890f86 0xa40c280b9195e)) (q (w 0x1ad43fb88770ffa 0x1db43e180a70be6 0x2d7a35ac7dd09aa 0x1db435a880d033e) (w 0x21cc64484d509c6 0x174c2e8885b107a 0x343a15fc0a7057e 0x6643af46b58632))))) (q (q (q (q (w 0x21ca3d8c73b09aa 0x234218cc80d0632 0xf0a3e9c35101ea 0x87c66a43c389c6) (w 0xf0c2ee889f197a 0x1e2c68a874b01e2 0x138c3e180a70fa6 0x1e2c5e6874a843f)) (q (w 0x1ff417180290172 0x87e2f9821f0fee 0x1f7410f81851451 0x174440683190ba6) (w 0x16cc638421f871e 0x31ea18cc5e916d6 0x6545ad45b38952 0x9cc21383268fdb))) (q (q (w 0x183416e89750a66 0x138c5dc834501ee 0x109e0cf8664864f 0x21843c58c170fed) (w 0x130c10e859f0632 0x13442e987dd162e 0x1ff610f85d1014e 0x22cc45588cd064d)) (q (w 0xdc35083c0864f 0x263c49f82750b2a 0x17742ab8ad311d2 0x1b1c20f88cd0dde) (w 0x1344290821d0d8a 0x1ff443984e30986 0x29c2e887c3084e 0xde10f82bf07be)))) (q (q (q (w 0x87e54a8ca50d05 0xe3a13ac3490705 0xce44bc4037806e 0xc643ac42bf8a42) (w 0x67c3ba875f196a 0x9421c1c4d5032a 0x67438542a18542 0xcc419543c18e66)) (q (w 0xcc604e817e8657 0x109e254807b07ed 0x165606b8103106d 0x2a8a341c0630275) (w 0x14c4e846a180a6 0xc3414783848d8f 0xde28b80368ddf 0xdc28b8139151d))) (q (q (w 0x1fdc66388688ebf 0x20160538b5e8ffb 0x218640c819f19b1 0x1ad243bc19f1621) (w 0x20143af88610706 0x2f240ff43838ba6 0x183407b8273111e 0x343c1a28ac50d1e)) (q (w 0x233445580370436 0xe0c3af85dd0dda 0xebc56b41ff814e 0x11744f183f7013a) (w 0x13543b1819d0e32 0x201c47b807f0ae2 0x6140ff83270efe 0xdc1c187d3100a))))))) (q (q (q (q (q (q (w 0x1d7c05385dd0dda 0xc9e3af8d0e83ff 0x1ff21d7c0a70a41 0x17743768bef0ba2) (w 0x7fc05380370706 0x1c6606b8c848707 0x2e3c0a180d50d81 0x23dc3f5807f176a)) (q (w 0x3444604143900e 0x2e62068c71f0ece 0x331408180d10952 0x6540cf81a71622) (w 0xe0c40281850286 0x3463af803703fe 0x201a0a1c1391019 0x1fa20ffc7d70272))) (q (q (w 0x1dfa1c1c139164a 0x31ac43a46c183e6 0x35c643475f8af2 0x19dc13983ca8ffb) (w 0xf2e3af8c6b1256 0x1bdc1e587fd0fb9 0x292c292844716ea 0x48c3a080a70bd2)) (q (w 0x292403c87308ebf 0x31ac539887d0522 0x18e42c1893706fe 0x8a433b86790dbe) (w 0x1354643877504d6 0x22143f4891710e6 0x1d0401b8d0d0ebe 0x138427184d90246)))) (q (q (q (w 0x1bd434d80d109b6 0x1bcc36586ed1272 0x174c05383270bba 0x1ff611483ca8ebf) (w 0x227e053878b0f1a 0x2bc43fb87fd0ff1 0x17a40538a4b113e 0x1bb437989390d96)) (q (w 0x1364091874116f6 0x139426d84e109c6 0x2edc3af832701a2 0xf2a3afc0d109c6) (w 0x1dfa368c3bb0da2 0x24e436842a38546 0x1b4637986ab0dda 0xa8e0c288770545))) (q (q (w 0x17a452586d10ded 0x138c26c81230e82 0xa8c28d84db09c2 0x1d7c01b80d109ca) (w 0x199405385dd0ba6 0xa8e3af8327033e 0xa8c2e9838310c1 0x139427180370a2e)) (q (w 0x1f42151c75f01a2 0x145c2e983830d82 0x139427184d9006e 0x35c617432781a2) (w 0x1e143bd807f0ae2 0x7ce0f987d68707 0x1fc6178c310e85 0x110c1fb84710ae2))))) (q (q (q (q (w 0x1fc2b884c30a4a 0x13441c181f30952 0x136401b8379014e 0x1b2c15180d109ca) (w 0x29c19385dd0de6 0x2ed462a41f38ba6 0x7cc0c2819f1216 0xa8c01b83270ba6)) (q (w 0x1b340f38ba083e7 0x321c0a080fb0202 0x1fc2e987e9122e 0x7cc5e588490952) (w 0x344271803708ea 0x130c54d40d18546 0x13442b88af11862 0x1cd40cc8b1083e7))) (q (q (w 0x30c05e85c68547 0x148c1f0847c817b 0x204446d87e0864f 0x8a45ed83268707) (w 0x2f6c2248524864f 0x192419380610a42 0x5405d85e70a3a 0x334c46d8ccc80c3)) (q (w 0x2e4017838300c2 0x86c05381290256 0xc9e07882d90f72 0x13541ca82af0e19) (w 0xcac1518cd306c6 0x6140cc81910346 0x197445586cb064e 0x1bd437686f30c8a)))) (q (q (q (w 0x17cc2e98bf70bba 0x17f40688037014e 0x134418c8cee8547 0x1bb421487350e76) (w 0x29c06882a30bba 0x174443543278ba6 0xdc10d80610657 0x1bcc36586ed1156)) (q (w 0x177437a865d0256 0x2dac65b4383814e 0xc55883391622 0x5421487b90706) (w 0x4ac3768645005e 0x177437a865d16a2 0xb642e9832701e2 0x32c2001c0a70546))) (q (q (w 0xa8c00181a5033e 0x344c39d400381a2 0x29c3e987350ba6 0x1d5c271873f006e) (w 0x336200ac0d10006 0x11e4271888500c2 0x1b2c094812b005e 0x1bcc322865d1156)) (q (w 0x3c42ee86f50dda 0xdc10d80a7002a 0xa8e00182d90f72 0xf0414c898d0bd5) (w 0xa660c2857109aa 0x542ee8cb90dd9 0x138c66c4327814e 0xa8c00a8199064e)))))) (q (q (q (q (q (w 0x2de43a640158006 0x1a3c30684770a66 0xdc3ab84e3068a 0x1bb446688ab0006) (w 0x29c06880150bba 0xbc03087a68547 0x2d44667812b110a 0x1b2c15181a501e2)) (q (w 0x1bcc322865d1156 0x542ee86f50dda 0x29c16c87b90006 0xe01b821b0a2e) (w 0x25aa00ac0d10d5d 0xbe15c832f0846 0x220a030c3c30bb9 0x138c26c80030ba6))) (q (q (w 0x1faa068c80509ca 0x14b45d942a39676 0xae401782d108da 0x29d449242a38546) (w 0x24cc4b54327864a 0xcbe18087030672 0x304c2cb80cb0d99 0x2f2c40188190d0a)) (q (w 0x54c3fb42a38546 0x24e426c84d103e6 0xdc06885dd0dda 0xc272877d014e) (w 0x26a44194153900a 0x2bb44d580b903ca 0x54c017c2b9005e 0x3442ee86f50cba)))) (q (q (q (w 0x54e0538015006e 0x1e620f9c10d191d 0x32c0f2840317da 0x134457689ab04ae) (w 0x1a140f9832f0986 0xa8c0a98bcb1006 0x29c23a880509c6 0x34400a8003006e)) (q (w 0x3ac64841538a62 0x177437688ab08f2 0x1fe40688015014e 0x200a12bc1530006) (w 0x29c001825700c2 0x1394648880280c3 0xc3fc806109c6 0xba030c15301a2))) (q (q (w 0xbe2ee86f50cba 0x2f2c43e81f3181d 0x1a1440284e3005e 0xdc053847500c2) (w 0xbe0a980d1002a 0xbc0cc80031989 0x6144fe4003802a 0xbc0cc81a519a6)) (q (w 0x1d0a001c003002a 0x32b464640158986 0x50c3a5402f8006 0x31d40b9850e80c3) (w 0x50461784c30536 0x12a403f8c87028a 0x11d43a58c9701ae 0x1841bc85310a9a))))) (q (q (q (q (w 0x145c01b80030a9e 0x138c3e98c2081a3 0x2e8460c887303ce 0x1fc64380d10282) (w 0x1fdc64b80d70952 0x153401b80a70e96 0x346001854f0a62 0x344c27187d30f15)) (q (w 0xdc053880d10e6 0x14c435a89410287 0x32020a9c0030a9e 0x1e6c3c5828b0686) (w 0x325c261821d0632 0x1344001854d014e 0xc2a785310fee 0x21ca10ec15301a2))) (q (q (w 0xc078854f0c7e 0xbc10e80d102a6 0x34600185311282 0x8763a68139101d) (w 0x32520ffc1ff0e89 0x2f4439e425781ae 0x1cd429086c51156 0x1cfc5fb8d1309c6)) (q (w 0x156c10e81ff04ae 0x145c05385f300c2 0xbc1638003006e 0x1f4c3c6421d81a2) (w 0x203c43e8d1309c6 0x17440a142a3814e 0x138c4e5893e8287 0x50c3f588031a26)))) (q (q (q (w 0xdc05386b5043a 0x1b145d84143805e 0x1cd412b8a86843b 0x30ec26c821d0852) (w 0xdc2f48d091496 0x112c60143198006 0x1b140f78523047e 0x1d2c41e894912ca)) (q (w 0xd145bb828b0ba2 0xcbe2a68a8509c6 0x29c19782570d5d 0xc646848003006e) (w 0xc660a180d1005e 0x1cf43fc82571511 0xbc00180370632 0x138c641431981a2))) (q (q (w 0x13645d7821c865f 0x17a40e98a4b0672 0x2edc078832e83a7 0x2e340538d0903a6) (w 0x34606881430632 0x50e407854f1019 0x1baa0e9cc8d0005 0x54c151421d89aa)) (q (w 0x250401b81d30d6a 0x156c40341538006 0x2b1c39941d3901a 0x7fc12b873f0532) (w 0xb1c030855b09aa 0xc0688cad0a2e 0x2032030c153006e 0x6442e8878b1a26)))))))) (q (q (q (q (q (q (q (w 0xdc0a98061195a 0x10421d406181a2 0x1fc22e89e307ea 0x325c6498a690952) (w 0xc01b84750a9a 0x1840d381a5030a 0x174c666404181a2 0x54e0688061033e)) (q (w 0x31540ffc55b0ed9 0x54c357825709aa 0x1840d2819f0082 0x1060688003006e) (w 0xdc0a18327151d 0x74a030c0410006 0x41c40e8b810562 0x3024104854d1176))) (q (q (w 0x195467d8ada81a3 0x2662068c20901a2 0x20640cc84e30a8e 0x135419387630e7e) (w 0x29c23a80d1195a 0x18460580030a9a 0x2a3a030c0370082 0x153401b807f0e32)) (q (w 0x3460018c970082 0xae45d9846d1745 0x81c5868c868287 0xbaa0a9c6850402) (w 0x1a143c581530612 0x322c3ce85d10572 0x3446498a8f0286 0x10400180370a5a)))) (q (q (q (w 0x41c40e40d180c2 0x26da0a1c54d1812 0x8fc64282cd0ca2 0x11401c8a070a92) (w 0x303c605881d0226 0x54e10482b905ce 0x74e34284b5000e 0xfbc34483ed08e5)) (q (w 0x11940658c85190e 0x50c0e9868502a6 0x11d40178685181e 0xc2a685170bb6) (w 0x104068806106f2 0xe264838f006e 0x20f2017c3bb12b9 0x2a5431c40378ba2))) (q (q (w 0x18608982ee8083 0x22068c0dd0df1 0x2c620a1c44d08aa 0x2bd4165415380aa) (w 0x1b545c941d38776 0x22ac0788bbc84af 0x3ac0c3812a8533 0xb2e15786348547)) (q (w 0xb3654a89cd0c61 0x182177c5d10d65 0x8245eb4061841e 0xc660018c9a8613) (w 0xcbe00185e51935 0xc2688bbb0901 0xf061948ca88707 0xcbe1978b550ae9))))) (q (q (q (q (w 0x185a1e1c5d90f85 0x30423f826309b2 0x17a426a875d0332 0xeec19480f10f6e) (w 0x1f143de87390f6e 0xc19787c10f92 0x1564372895287c3 0xcbc1f08c9d0802)) (q (w 0x1f5c2bf87b287c3 0xf841f6c7df0e76 0x98c2d743e1865e 0x1edc194c32907df) (w 0x108e00187c10f92 0x134467982631391 0x12f455c85ae8853 0x1dfa214c5fd0852))) (q (q (w 0x10a439f82c5097a 0x108e1f08423065e 0x10a64058a3b0fe9 0x108c4078a3b0ff1) (w 0x3262211c3e10852 0x328421183c10006 0x20ec19488068783 0xca600183c1108a)) (q (w 0x1fa422584e312c1 0xa742d787150f62 0x17c25e877b06b6 0x1f4445e87cf0ab2) (w 0x1cec3ed87d70f66 0x29c1f083290fbe 0x31fc17d429d865e 0x101421e831f09aa)))) (q (q (q (w 0xde416c82c5050a 0x1b9441d42fb89a2 0xbec42e87c10e92 0xcbc18c85e10a9a) (w 0x9ec1d542fb853a 0x9ee16c81f518be 0x9ec43e8add0e99 0x15fc3a4427b8786)) (q (w 0x327413d885d0f82 0xfb4197829d05f6 0x24e40e9427b865e 0xe0c3ff41d39156) (w 0xe1c4c442fb8006 0x167c19c896309b2 0xb141428955087a 0xa741bc80a705f6))) (q (q (w 0x328a13dc27b065e 0x1f043a4805f03be 0xa74197827b10b6 0xeb435283e483bf) (w 0x77435b869f17de 0x9ee02f85590776 0x111c13d85690cc9 0x21cc27189611146)) (q (w 0x69402f85d9104e 0x29c1dd855912a6 0x77c65083c30802 0x228a0efc32f053a) (w 0x136077804d077e 0x520efc1df1289 0x1fa200ac4d1066a 0x6940538015131e)))))) (q (q (q (q (q (w 0x1f5c3d984bd0ef6 0x1f7c3ed88bd0e76 0x1324197829d03be 0x77e2f687c8802b) (w 0x9dc53180991115 0x8ac01942778006 0x252a019c2c70006 0x29c1b4865f0672)) (q (w 0x13540018771033e 0x2ccc15c8a990602 0x222c27189570ffe 0x1d4c13b88150066) (w 0x77c1dd886310de 0x2662115c003002a 0x1cf413dc2b90cbe 0x67c30084e312ae))) (q (q (w 0x10dc3a4874b0e66 0x29c0ef822b16aa 0x5426a83bb0006 0x1ffc61e88f883bf) (w 0x1dc42a986d30332 0x29c431886f0f92 0x77c26a83bb0006 0xa160a387cc8457)) (q (w 0x1ed214ec0f11445 0xa14271829d04f6 0x29c3e087c3034a 0x173213dc4370776) (w 0x178c15c846f08d6 0x1b4c0a38803050b 0x263a14ec3bb0ab2 0x29c14e81a50776)))) (q (q (q (w 0x1fd214ec0150a5a 0x1b4c296829d050a 0x77c13d83bb0ab2 0x77e00a822b086e) (w 0x3c40ae863f10f9 0xc43c8b550e9a 0x20dc07088c482bb 0x1114325422b8172)) (q (w 0x1b3c0ed8275156a 0x111c46686710d32 0x194c32c865b0cba 0x138c115812d133a) (w 0x5743fc825510fa 0x21d441580a7086e 0x217437588690abe 0x2d543a6805f09aa))) (q (q (w 0x543e2800310f2 0x17f40a3415d83be 0x77e19f867c828f 0x24fa115c46f1349) (w 0x178c115825581c2 0x2124271824d0fe2 0x29c21b83e9028e 0x1d1426a87670332)) (q (w 0x20ec001884516aa 0x13240ae883f002a 0x66407888c4802b 0xb8c3a987ff00be) (w 0x222c271809904ee 0x13543b887c918a2 0x29c55340998006 0xc26a8771033e))))) (q (q (q (q (w 0x24f44a5414789c6 0x1e4418080e10696 0x35c2ca82d1106e 0x4aa0aec2b91116) (w 0xb844c4422b9986 0x9d410f81db0c72 0x1b3c34d865d0cea 0x17c11580ef0a42)) (q (w 0x51c3ff815d0ea6 0xcc0cf888b09c6 0x20bc0538099102a 0x1f24437855f10fe) (w 0xc6400184d50ee2 0x218c0018845002a 0x2a5c39640338006 0x281400a40998896))) (q (q (w 0x1324019c033002b 0x5761a6860a828f 0x23fa03ac0750ea1 0x87e2f089ad0b5a) (w 0x21441958a9d10fd 0x9de2ec886a8457 0x102a13dc1a70a45 0xaaa142c343031e)) (q (w 0x1bc44be829d862a 0xc40442c5942a 0x6840c7870e85c7 0xc662ec884c85f7) (w 0x2065c08081047d 0xca627a84971125 0xcae053861f1111 0x190200cc05f0031)))) (q (q (q (w 0x15f20fdc1fb077e 0x694147830f0c56 0x9b613682dc865f 0x4de0998137106d) (w 0x9444ca82f70a7d 0x14dc1cb839304b6 0x6844f542f786ba 0xe0e276888e869b)) (q (w 0x4b407080b91259 0x253461443878256 0xefe00b87be8757 0x18221e0c5d90d65) (w 0x67445a43c3868a 0x167c1ed848c833b 0xf6e30b86190b86 0x28fa1f0caf70bb9))) (q (q (w 0x6843d743e989ee 0x1006249847287db 0x10161c9892f0731 0xbd41228361066d) (w 0xc2e787548817 0x10a606a84728847 0xae453280431479 0x10ee083891e886f)) (q (w 0xb5c20c8b2f08e5 0x11260d389ea887b 0x216222ac5d51119 0xd5416542998532) (w 0x2efc4a682511796 0x15bc11f81ef0406 0x12c02d8731055e 0x194c5a881271032))))))) (q (q (q (q (q (q (w 0x129c42488730532 0x664249885901e2 0x2f2a157c4a310ce 0xa0c5a18081120a) (w 0xc9414b89350b1e 0x21cc2a8856f0756 0x212424988590776 0x2062518867094e)) (q (w 0x20645a882990ca5 0x32c15e82d10102 0x128c43382af0d9a 0x1d5c07884a71092) (w 0x1152040c49310b2 0x1fa4040877509aa 0x2f2c5a1408190e6 0x15bc2de89050b1e))) (q (q (w 0xeec221844b0e62 0x15bc486428390b2 0x1544025864103de 0x124c42c83bb10e6) (w 0xeac12584a71092 0x2f041f342998172 0xeac14b82830532 0x128c43387e91032)) (q (w 0x21241dd88730aa2 0x124c42c80f1094e 0x24e41e542838172 0x1114223865309b6) (w 0x14c42da812b1146 0x2dc214bc3bb0aa2 0x12c02d87310ade 0x69432081ef052e)))) (q (q (q (w 0x20d407880810506 0x154425188670eae 0x124c42c83bb10e6 0x74a040c4a71092) (w 0x26020e9c055009e 0x19a404a41f383e6 0x256027805b03fa 0x54c0fe80af049d)) (q (w 0x19743548031024e 0x19840b6842d012a 0x1afc35d833904e6 0x229c1b48bbf1686) (w 0x1e545e5819101d6 0x20440182b903e6 0x1d5c41a85510776 0x212443987e90436))) (q (q (w 0x21642518867094e 0x15ac44540318926 0x7945c4803110fa 0x222c5aa87e903ce) (w 0x21cc01984548063 0x129c24988590946 0x13841dc88a28103 0x9641328432812b)) (q (w 0x15fc42440af848a 0xc404085e2824f 0x175c44640319116 0x15a20b6c4c90103) (w 0x135404041f3832e 0x7f62f1888a8103 0x7cc040c0810ee9 0x27422980a483e7))))) (q (q (q (q (w 0x212402f81f2849f 0x129c0eb88190eae 0x10d405141f38f9a 0x314c2dc4273815a) (w 0x2be1328259015e 0x158c498851110f9 0x129c26284d3015e 0x2be12c849310b2)) (q (w 0x3040cc83130591 0x7ac44680af0eea 0x219c16381d70066 0x17c249885902da) (w 0x1f343ab84a71092 0xce44581fd03e6 0x1122057c503090d 0x22320b6c44b13ba))) (q (q (w 0xca0f5c0a70c56 0x222a019c88b16aa 0x11144ea41f396aa 0x9c20041fd89c2) (w 0xca013c4610056 0xc644580311306 0xce26984c50011 0x96626384bf0011)) (q (w 0x59a018cbb70061 0x562141c0b3016a 0x285c15541598976 0xa6620883ac852f) (w 0x1222157c3b10851 0xf1400440ff81fe 0x6429142cb879a 0xc4e2ea87dc8033)))) (q (q (q (w 0xd565d786c50f2d 0x52143c28704a1 0x316c1ef80159306 0x2a743ec43ab8fce) (w 0xa1a189c3130756 0xbd42df85bd04d2 0xeae08b8a3e850f 0x1f921d6c2b50ccd)) (q (w 0x208430543138626 0x1bc414f8316879b 0x179a0d6c931035a 0x1212027c055009e) (w 0x22a214fc461092a 0x2a3c1894317917e 0x124c23084848627 0x167c28389628803))) (q (q (w 0x10b60318cde8853 0x10ce160811105d5 0x1b7206ac0d514ed 0x137c33e44358526) (w 0x188c1a287028893 0x188c66885dc88ab 0x11ae0d18b7c88cb 0x2fca236c9c50a41)) (q (w 0xcf43f18385068e 0x10821a3c62b034a 0x96c6594385888a 0x108611c82f585ea) (w 0xf2a23bc5610bb9 0x119c4c243cb8a62 0x11e60c7875888cf 0x269223fc10714a1)))))) (q (q (q (q (q (w 0x120615c86fd1066 0x121639181930f11 0x83e10783d516cd 0x1d2068c0cb01a1) (w 0x31942f340758952 0x40434143d58d42 0x12fc26387d4890f 0x7ae31381ea8913)) (q (w 0x3421d5c4f90755 0x11a407f40d181ae 0xbe2ac802e81ff 0xc5a143c2f5050d) (w 0x15e43cf43178a0e 0x7f61dc81fc892f 0x1c92253c0f119d9 0xd3c13644df89ca))) (q (q (w 0x74e02f81d284db 0x2be20b6c1a702d9 0x17bc0a4434f88b6 0x13d65098af88293) (w 0x295a27cc4510881 0x117c5194507848a 0xf9c14c83e48a1f 0x14462b689ec8533)) (q (w 0x28f228dc3430e25 0x41c17b8a31042a 0x178c15c8a650266 0x141430b42f78bc2) (w 0x2d545e3451d8bde 0xf762b283dc8a4b 0x14de06a85cb1449 0xfca29fc58d0b75)))) (q (q (q (w 0x844b745478286 0x121a06ac0d701aa 0x38c1f044878362 0x1a6c3bc8631152a) (w 0x177437a865d0d42 0x14414a43e1832e 0x18c454a86811606 0x25dc13686390c6e)) (q (w 0x3b4071869b0c8a 0x119437a8305061a 0xf840d285dd08aa 0x1ee423280ed0c5a) (w 0x2f2c290405185b2 0x3b62e8885481c7 0x24ea14ac05f112d 0x33241f343e188b6))) (q (q (w 0x1b7c3708677009e 0xee417944558b06 0x1196271857a85e7 0xa822adc30716e5) (w 0x10e44ad42a1855a 0x654275815e8873 0x764197434b8696 0x139447287ec83b3)) (q (w 0x11141dc8960865f 0x136e26d88f88773 0x25fa2b0cc790c35 0x148a2b1c251132a) (w 0x7bc2b04569888a 0x158629a85390b1e 0x86223ec0eb08f9 0x1a1c37642198076))))) (q (q (q (q (w 0xe4c14e83968ad7 0xac41928296853b 0x21640c282be852f 0x212c1cc81b31796) (w 0xa5c1c8891112b2 0x1fbc2f142bf864a 0xafc311856d90aa 0x256442588590246)) (q (w 0xc9414b83911222 0x15d627d86e8857f 0xc4a2bdc75b0625 0x132442b457d929a) (w 0x116c2b284f48b2b 0x165e192831289eb 0x622d6c0031519 0x21c200cc19109ca))) (q (q (w 0x4241eb45af8bae 0x16fe416831287af 0x4c609a81310a6d 0x4da09ac2b9172d) (w 0x4de4c1896d05ee 0xe6217bc06b1659 0x271229bc325052e 0x63409245c7825e)) (q (w 0x636271893e824b 0x260c41e81470aed 0x2a7441c457783c2 0x27ba2bbc57703c2) (w 0x13ac1e645cd9616 0x29e2074c0e906a2 0x132454643cd89ee 0x17b62e78abc8bcb)))) (q (q (q (w 0xc4a300c96d0625 0x173c42346098cc6 0x183659183128c17 0x1d5231aca1b0625) (w 0x100c05046378a4a 0x2aec1f9856500ce 0x73c50c845d0b76 0x161c014892308de)) (q (w 0x58c23881ed06ba 0x2a641c88aad15b2 0x2bec2158537052e 0xae45468327064a) (w 0xa601b85e50626 0xa2050c0a715e5 0xc42540298ba6 0xc96001884c82c7))) (q (q (w 0xc0e13a830319ad 0x53a193c5d7102d 0x280c432414f8a0a 0xc5a31fc5d707e7) (w 0x18ea18bc5a507a2 0xdb451c430f861e 0x5e00b83128c77 0x59a00cc0eb0031)) (q (w 0x17c26e464982b2 0x1334260800889bb 0x192e2ea87f68983 0x2032328c5d50f85) (w 0x9a42c6465f8baa 0xaf406582d48cc3 0xbfe07882fe8cc7 0x2d822adc33b0ab5))))))))) (q (q (q (q (q (q (q (q (w 0x173418946658b4a 0x199e0828ae08b9b 0x13ac1a8818b02bd 0x10b60d8842c86a3) (w 0x5fe04d837102fd 0x1da21b8c0f106e9 0x24a1bac8090622 0x24e05580a504ba)) (q (w 0x1482052c3bf1095 0xea4358425d8a5e 0xd8c58243a98bce 0x14be0cb8b90877f) (w 0x1efa334c2a10039 0xc8c1894677953a 0xf7c0a386768647 0x194632885770f96))) (q (q (w 0xc4a194c4610651 0x14340c046779532 0x1a062e184728303 0x122a333c3c50ccd) (w 0x74042410f821e 0x1b2c5f8401d8156 0x2ae2b2834e810b 0x185206dc0db0625)) (q (w 0x1f221a7c5a1170a 0x142c557448b8ca2 0x33e06783128ca3 0xc4a341c89b0625) (w 0xdbc28e42bd857a 0x7d42b585dc8d13 0xcb619683128ad7 0xc4a0f4c1e90625)))) (q (q (q (w 0xb3c18941e583ca 0xb4e1698312859f 0xc4a2eec8990625 0xc5418942d185a2) (w 0xc861908312862b 0xc4a06bc0d70625 0xb5c18942d585aa 0x1a3e467831285af)) (q (w 0x37a350c89d0625 0x36418940df858e 0x326064831281b3 0xc4a063c0c70625) (w 0x34c18940cb8196 0x37606e831281a7 0xc4a0f3c1e70625 0xaec18942b98572))) (q (q (w 0xb1e18e83128577 0xc4a18ec8d70625 0xc6c18946b19356 0x1ad64b883128637) (w 0xc4a360ca650625 0x291418946d194fa 0x16ae2d583128da7 0xc4a12fc25f0625)) (q (w 0x98418946d58dfa 0x1b764b5831284c3 0xc4a36fc9a50625 0x289c18946e5935a) (w 0x1bde52d83128de3 0xc4a37eca250625 0x2a0c189414b8296 0x1c4e53f83128e07))))) (q (q (q (q (w 0xc4a38ac7bb0625 0x2c5c189442b8856 0x1c9663483128e33 0xc4a398caed0625) (w 0x1cdc1894007800e 0x1ce646a83128e6f 0xc4a39dca5f0625 0x298c18947439376)) (q (w 0x1d6e48283128ea3 0xc4a3aeca710625 0x271c189475f93f2 0x1dee48883128eeb) (w 0xc4a05bc0b70625 0x2e5c18947778eee 0x18f631e83128f0b 0xc4a388c7110625))) (q (q (w 0x2e9418947958f42 0x1e6653383128f2f 0xc4a09cc1390625 0x1a14189479b9652) (w 0x1e7640983128d0b 0xc4a3cfc8430625 0x304418947a1906e 0x1ebe5d583128f4f)) (q (w 0xc4a3d8c91b0625 0x303c18947b39802 0x5360a683128f6b 0xc4a3dbc9210625) (w 0x29bc18947bb924e 0x1efe61183128f7b 0xc4a3d6c7ad0625 0xe1c18943098612)))) (q (q (q (w 0xb161628312870f 0xc4a10fc21f0625 0x19cc189443d887a 0x10ee21d83128ce7) (w 0xc4a3e0c9230625 0x12041894437886e 0x34606883128903 0xc4a3e1c96f0625)) (q (w 0x4d418940d581aa 0x14de29b8312826b 0xc4a14ec29d0625 0x198c18942bf857e) (w 0x4c609883128cc7 0xc4a14bc2970625 0x2941894137826e 0xc263dd8308814b))) (q (q (w 0xa22189c9391581 0x92c19b840b071a 0xc1e183830e8513 0x222205dc0bb1949) (w 0x19743678a93075e 0xc3e05d882f07aa 0x144419485ed0911 0xca626484bf098e)) (q (w 0xcde2f785010c25 0xebe07a84e5177d 0x72205c1c70f35 0x42409e401d88be) (w 0x8ba09ec06b093a 0x2d5442a422f857e 0x4de09b85e2857f 0x2d4c13a86ef03bd)))))) (q (q (q (q (q (w 0x27620efc19f0c4e 0x174c1174511857a 0xafa2f6c809057e 0xc64052422f845e) (w 0x2bcc42a89831406 0xb12052c5ed0e8e 0x2bcc42a41bb8376 0x113e2278ac2858b)) (q (w 0x58a2f6c0f50c8d 0x187443346478992 0x18a4446461d90ca 0x263a30ec61d0c46) (w 0xdc43f946298c3e 0xe644d943719396 0x58c5ef47bb830a 0x155e2ab856a8f8b))) (q (q (w 0xb4a2b5c5cf0f25 0x21b430a47c98196 0xcce19986dc8f97 0xb52227c067089d) (w 0x1f3e19687cd83d2 0x2c6a13dc44b04f5 0x122a3e8c799010e 0x7840a3448b8bf6)) (q (w 0xb7401a82de8bf7 0x211459f88548fa7 0x1e403d81468faf 0x1b1c318830280f7) (w 0x108621082e68d8f 0xf7c2f180150fdd 0x178a00ac74b1542 0x54014875311c2)))) (q (q (q (w 0x1f662e78752802b 0x5600a89470ea9 0xe1629083850891 0x112624d89f110a9) (w 0x13244258319002d 0x126e2ed82bf0e8e 0x14e06180530591 0x8a402a812f08d9)) (q (w 0x196c365812d0252 0x30e4c1848a80ab 0xf459c42c98936 0x35c0848141007b) (w 0x904245449b892a 0x1f6e19182d68483 0x14923eec59705a1 0x1f862cb87df8b9e))) (q (q (w 0xb4a158c2b10915 0x17323f2c0c7057a 0x165c06b84950936 0x8bc2e7849b8a4a) (w 0x7fe0ff87668fcf 0xe641c982bb125d 0xe663f3886e8727 0xe6411785d50935)) (q (w 0x532117c22f093e 0xe665008799166a 0x173c24dc6a7179d 0x126c11780030a4a) (w 0x127e2e282d08937 0x1d44353cb1d0a49 0x1d443ef47e796aa 0x12ac21e47518fce))))) (q (q (q (q (w 0x192221ec7ad0b96 0x1f9e0df82d71502 0x1e243fa882510c5 0xb5c1c987ac8fd3) (w 0x1e441a887708727 0x173c1a8c61f0ffe 0x6fc01887e90ffb 0x8bc3a883930366)) (q (w 0x6320dfc2d70572 0x218c402c79101ea 0x29c01880030ffe 0xb5c15c81bf0a4a) (w 0x1d441c981b3030a 0x222a0dfc2d1045e 0xeba1a8c86306a2 0x10f40df439383ea))) (q (q (w 0x8bc3f48866837f 0xaec3f387fc887b 0x10f409c87c10f5a 0x1d440df84b30936) (w 0x4e42e7888a8273 0x1cc43a881bf0966 0x33ec3ca8ae28273 0x172c15d83771346)) (q (w 0xa5c21587dd0722 0x12cc24d81390a4a 0x1d4416b849f037e 0x101415d82d08273) (w 0x4e616b81390392 0x8bc23a87370241 0x2cc409f81bb095e 0x6fe25781c90f46)))) (q (q (q (w 0x1c4c20581ed0f09 0x4e4190822f08ea 0xdde0e4813f1662 0x25a415a8179072d) (w 0x12940e4813f06ee 0x354598808282f3 0x5e40e48bc5094a 0x30d41cb4083837e)) (q (w 0x165c11a82330afa 0x2e0c2be41798642 0x11d40038120846b 0x8dc1cb8887045e) (w 0x51409f8179046a 0x20c0e483211662 0x20e2528139037e 0x337429f8b8717a5))) (q (q (w 0x15f41ab85a116b2 0x165c190822f08ea 0xaac49480830272 0xa72090c139062a) (w 0x6cc09c8321110e 0x6ce3f0813882f3 0x165c292832306a2 0x5e409080830272)) (q (w 0x1a9a041c13716aa 0x6cc09c80830b2e 0x1a4245408381ae 0x4862b7848a80d3) (w 0x122a09bc1f51335 0x174c0414139847a 0x6ce4a1848a82f3 0xd5c478858b01f1))))))) (q (q (q (q (q (q (w 0xcdc50989c90852 0x28144318bdf0b32 0x28143e28862837f 0xd5c1ca41bf837e) (w 0x8be502884e8393 0x7c36e82010841 0x79c15c87030cee 0xb9c100831a803f)) (q (w 0x1bc05142358572 0x3f41408783010e 0x8d44f082e7020e 0xcb418d886d0de2) (w 0xae416886d10572 0x1ef406786d10e1e 0x28a11bc5fd05b2 0x134c5d440a38e2a))) (q (q (w 0x8f61b7814f0302 0xa7651b85a90065 0xca155c50d0065 0x44c08686f90fa2) (w 0x2554385817d047a 0x67c0ca81a7046e 0x280c3ec4237830a 0x8dc3a4878f0c6e)) (q (w 0x6242658732847b 0x8dc3a4823d0e6a 0x22c1418648847b 0x1e12141c247065a) (w 0x1ea218ac2b903ca 0x1c0420182b3007e 0xb9c07e868500f2 0xae418a886d0de2)))) (q (q (q (w 0x8f421d86d1046e 0x1c740c98782807f 0x3f40638480862b 0x1b441bc8685062a) (w 0xfe11e803f0876 0x1e7c10a84a51381 0x12943cd43158dee 0x41c07e8783065b)) (q (w 0x6243c4870f062a 0x1b4411b81850336 0x1e2a18ac03f047a 0x1e7431b83518baa) (w 0x421bbc6d10eb2 0x4c407e81070996 0x12944858145072b 0x8f40c28315072f))) (q (q (w 0xb9c4f38b40880b 0xa0c037886d13c2 0x1c8c38080cf010e 0x41c07e84050ed6) (w 0xddc0c986d10572 0x8dc11e803f062a 0x35c09d4237830a 0x1bdc3cf82150076)) (q (w 0x61411e803f046e 0x1d641b786828077 0x132c01d8197031e 0x60426988f0807f) (w 0x1c8c3c4836f029e 0x6840c2803f0ed6 0xec0cb818f034a 0x53e26c8368807f))))) (q (q (q (q (w 0x2d1410a809b0145 0x21c06c81130572 0x1e6414e40a38cd6 0x53418d87cc8303) (w 0x36415c80a30302 0x8d435040a38cd6 0x1e24335836f0146 0x132c051c76b0e46)) (q (w 0x6940c78197007e 0x6060c2803b0342 0xcc211ac4ff133d 0x131c25f8bff02ae) (w 0x28840bf4157848e 0x55c11a417f8496 0x4341b784ff02fe 0x28c0c0852f0eb2))) (q (q (w 0x6940c78197007e 0xee0c2803b0342 0x91c3e5403f8f56 0x2a040b3849f0a8a) (w 0x33c31d87bf0636 0x133441440a38572 0x1142a585c10c26 0x524051811d0086)) (q (w 0xfc01d81850b32 0x28643bb8702808b 0x82415c8ac90ace 0xb5a022c03b008a) (w 0xdb4436831b1142 0x13ec266800e8147 0xc6c2d3861909e6 0x2d418480a30ebe)))) (q (q (q (w 0x61415c80450166 0x62439a40458076 0x11e439940a3832e 0x6241cb40b38146) (w 0xfc02280b3030a 0x66c196870e816b 0x2cc0c287bd0f06 0x2cc23f80fd016a)) (q (w 0x17f415c82d9008a 0x186a022c03f0076 0x13040ac85a50be2 0x186205ac08702ce) (w 0x2d605a831b0b4e 0x63c3a985cf081d 0x28c28b803b140a 0x28e01f80450216))) (q (q (w 0x364141886d0169 0x28c39a878305f6 0x13dc08881190166 0x61401f80450216) (w 0x63c3a4403f8076 0x1d4a022c9550f12 0x18ec39d40a38d5e 0x1d6205ac03b0572)) (q (w 0x1daa0abc19f032a 0x1b440ab86a30312 0xfc2fe82d90246 0x31743a44159816a) (w 0x2d40ac816782fa 0x1eac0b3403f807e 0x132c05ac03b0166 0x1a3c3e686f882b3)))))) (q (q (q (q (q (w 0x1ecc0d3870b0116 0x5340c2815b0e92 0x1f320bec31b008a 0x22c347870101b2) (w 0x5f40d081a50e46 0x184606814d0636 0x2d40ac804506de 0xec01f81850572)) (q (w 0x2d6067848080c3 0x5661bc803f0901 0x31c00881890f05 0x11fc05a815901a6) (w 0xec01f80610da2 0x1c3a01dc3790572 0x1d643c1819b00de 0x44037870c807f))) (q (q (w 0x3f401f81890326 0x61409f8b31028a 0x1202008c4a501ae 0xde4008810301ae) (w 0x443ce87de8023 0xde40818480807f 0x1b7a030c011019e 0x4401d8379019e)) (q (w 0x2d6008815b072a 0xfc3c884491115 0x4ec0a280e10962 0x33c2928061016a) (w 0xec0c280110f3a 0x1e744f883f28023 0x6543b5886310ce 0xfe008803b0312)))) (q (q (q (w 0x38401f84ab0f21 0xfe08582bf0206 0x18638081950f05 0x1f7a05acba70909) (w 0xfc085819502c6 0x3f403080b50f36 0x6140088103020e 0x2d43cd803f1a16)) (q (w 0x40c08380fd00c2 0x1e82008c011030a 0x4606b80110076 0x1c8a01fc4230e8d) (w 0x1d22030c70b034a 0x2a4205ac1a1034e 0xae437c80cf855a 0x69406787008207))) (q (q (w 0x2fb42ee808b0206 0xae408b814b0d06 0x2d40308045030a 0x1f12067c0110996) (w 0x44067803f034a 0x24bc53640cf8996 0xc6c04587010d62 0x2fb41b280d90192)) (q (w 0x1a0c3d082eb0dee 0x2afc35840c98572 0xc6c04582a514da 0x1bdc5f680d90f66) (w 0x69434187a105d6 0xec0c282b90192 0x2d4030804502b6 0x2cdc17340c98022))))) (q (q (q (q (w 0x21c5f6831b0042 0x40e36a82d105a6 0x56c15c87b30df2 0x19ac06c81028277) (w 0x44c086813b034a 0x11405a80610192 0x18600881850572 0x21e04d80870a1d)) (q (w 0x21c60a8a1d0039 0x26c089820104f2 0x7615c836b05ce 0x7600e82b90e75) (w 0x21e3c8818f0ea5 0x33c030801d1406 0x1d1200ec1850022 0x19b450e89391256))) (q (q (w 0x154c14981ef0446 0x75c3a5848b05ce 0x1b5435a870317da 0x4343a387b30df2) (w 0x1d3439a81170226 0x1d4c3858a050326 0x33c0ad80110572 0x1cb204dc01d00c2)) (q (w 0x7404d81a11406 0x1e8200ec061019e 0x7600e803b01b6 0xee3b881970ea5) (w 0x23c054892f0d61 0xbf40bd84fd17fe 0xd945f681130016 0x293c0494061812e)))) (q (q (q (w 0x1415c806107fe 0x2a2030c0970226 0x117c030825b04ce 0x6140cb852f012e) (w 0x740598bed02ce 0xeac01f40618022 0x2cc0b38061007f 0xea030c011003a)) (q (w 0x740b380611406 0x2cc08986830022 0x1da2030c011003a 0x45c341409b8006) (w 0x2cc2e787730136 0x2a60cb8011003a 0xeac04d874304c1 0xde415c81970152))) (q (q (w 0x4400e81670166 0x59c059803f00c2 0x59a01fc011003a 0x7401f803b1406) (w 0x173c31b40118022 0x1e1c24c8788803b 0x260c2458147002e 0x5c3c4403f83c2)) (q (w 0x1e4424580030992 0x942030c793007e 0x1ac40f2852d0586 0x11a437b87b50dba) (w 0x1a4400f87830222 0x1e44001878700c2 0x7e15c8793007e 0x1fca01fcafd1035)))))))) (q (q (q (q (q (q (q (w 0x5c24540618006 0x1b8c00188308137 0xe7c1e085ab0ce6 0x17ea054c3a30d86) (w 0x1b0c00187d51306 0x2d6201840907fa 0x26c23984d501bd 0x26e4c884930ade)) (q (w 0x1be404d82ef1061 0x132438083a30152 0x2d437186c3073e 0x2a62b8848a8137) (w 0x106a05ac0a70591 0x188c19540c98106 0x37e24e8666819f 0x2da2081c5090229))) (q (q (w 0x12bc1f0410d940a 0x3a631180e88227 0x2b7a08ac4a9055d 0xae462b413b86c2) (w 0x56627083b8828f 0x15ca0adc62b0695 0x153c4cb41638c4a 0x5fe2fc833282fb)) (q (w 0x122a0c0c2450511 0x7942454189854e 0x6562b3848a8327 0x122a0cbc2b30915) (w 0x8cc245419b8536 0x1e603c848a8343 0x122a03ec07d0915 0x1cc245407f80fe)))) (q (q (q (w 0x196032848a80e7 0x122a036c06d0915 0x80424541e583ce 0x806101848a83cf) (w 0x122a101c2050915 0x82424542058416 0x1de03b848a8413 0x122a105c22d0915)) (q (w 0x8ec2454207840e 0x8b611c848a8447 0x85a119c23f0915 0x86c10942178436) (w 0x84610d82108427 0x7b210ac21b0429 0x86c15b41ed8436 0x8d60d2830e8437))) (q (q (w 0x8ca11bc57908a9 0xae43d642398562 0x1acc2ea809a8477 0x16641d085428137) (w 0x8f60ca86cd074a 0x16e449a82650445 0x47211fc58f03de 0x11ec373411d82e6)) (q (w 0x2bd41dd893902fa 0x614300417d9156 0x3643e7424b870e 0x281443a40d98b8a) (w 0x13ac5b7425b90fe 0xa0e2c8853484cf 0xa265028b550e99 0x94214dc1890481))))) (q (q (q (q (w 0xfd20c4c1890336 0x1f6a14ec07f0152 0xc3aa42a581b6 0x6fe0df880a854f) (w 0x3ee08080fb0135 0x218a080c5330ac1 0x85417342af8bc6 0x8ec59382610a0e)) (q (w 0xace06b80830572 0xade1e782050a91 0x742161c1e50269 0x1e60a0813f00f2) (w 0x34e06981e505ad 0xb2650c8b470135 0x9e06e80270d69 0xf2177c4611655))) (q (q (w 0x9fc10a403d8072 0xb04088843305d2 0x9045ca813884ff 0x41c07e809a8583) (w 0x218c23a87c481fb 0x16c430a42e996aa 0xce457f8a2c85f7 0xa3c53982dc85fb)) (q (w 0x15f40f381468613 0x10541a741478642 0x17a42c28ad10dba 0x8c61188ad0861f) (w 0x174c3bd43159a1e 0x3c18dc501153e 0x10a404d8d0f062a 0x119c52c87ae862b)))) (q (q (q (w 0x1c6418780090a02 0x10a429685d30e4a 0x18b40538af3062a 0x284c07c4321871e) (w 0xcdc00485851a1e 0x10a418a83210b32 0xe3c31680a715e6 0x8c418d800c81f3)) (q (w 0x29c57980f90852 0x3e61c7862d1a1e 0x8c60548599056d 0x2c4a07cc0f91519) (w 0x88a15bc5010906 0x5e440c43158326 0xe3c311862d01f2 0x29c2e9801682f3))) (q (q (w 0x3e40bc87570c3a 0x8b20bcc38f0c46 0x18d4100846f007a 0x3742e282bb0136) (w 0x165c33182d7059e 0x5e42e9803d8562 0x18b440c80a10062 0xe3c31180f90c3a)) (q (w 0x16ec40f81888143 0x132405040f98b6e 0x8840be40a1951a 0x74c355815307ce) (w 0xeec37686f31272 0x9f410d41798aaa 0x74e247831682fb 0x86e43d857f1001)))))) (q (q (q (q (q (w 0x11442cf881f0b79 0x34004809a8443 0x362288009801e 0x3e22b85890b75) (w 0x199413ec4c70011 0x12fc13e43178292 0x2213ec48f1456 0x2218dc4bf09fa)) (q (w 0x116c25f852b09f6 0x1e7a190c4a1098e 0x212a08cc2070232 0x234004432b85d2) (w 0xcc61878008865b 0xcce0d280110e79 0xd2e5b1851d0011 0xa6a1a7c6cb0fd9))) (q (q (w 0xbd4116429b8326 0x1404004422d85ca 0xd86195874885cb 0x10a418783370011) (w 0xd9615d82ce866f 0x1de03680770479 0x6540cd82030465 0x8ce5cd83308337)) (q (w 0x23ac55581890491 0x6542cc84ff13b6 0x62418a423d8292 0x824173836710da) (w 0xe120c4c1950572 0x20c39e42098452 0xc3c17242498fd6 0x2002172ca9f0852)))) (q (q (q (w 0x17bc004430f960e 0xc5627b8b630c2e 0xcc640680830e95 0xcb63e8806f0659) (w 0xdde2c7833916c9 0x2202dc05b0c0d 0x134421483858986 0x10c2464395951a)) (q (w 0x17bc3074043808e 0xe5e2e8876c808f 0x10620dec1bd0119 0xe7e230849501ae) (w 0xe86054807f129d 0x55c3b1818b0efd 0xe8e22980088317 0x39e36786db01cd))) (q (q (w 0x1602138c271092d 0x139c29186c5119a 0x10c63c43a5888a 0x2dac30b83db0b86) (w 0x10e502836f022e 0x1b1a1dcc5030011 0x84a1e0c69b0cba 0x142c02143cf84f2)) (q (w 0x2814005827e8087 0x13c097812a8017 0x79c1a98c06809f 0x117403e82391576) (w 0x2203ec2b10152 0x181211cc4d3098a 0x1354444427f8852 0xf860db855c87b7))))) (q (q (q (q (w 0x22da057c0af0011 0x16409243f58672 0x496315888880b3 0x127422683c50539) (w 0x7c45738226878b 0xffe081840287fb 0x902201c5d710f5 0x326210cc2230432)) (q (w 0x6944614223953a 0x11ac44a8972880b 0x102e68085208813 0x111c1fc80bd0529) (w 0xe0c1e086be817b 0x228c4b080e5017a 0x5641dd84e31996 0x2f60d2805f0ab2))) (q (q (w 0x17fa1e0c4c91111 0x22e44d3440f867e 0x274049434d869a 0x1b5c22383ca8127) (w 0xeec5a486bb13aa 0x20bc42287d703fa 0xefc44541fd90aa 0x25821dfc4d909c6)) (q (w 0x1e421e5c3bb0ab2 0xbc626c84e505e2 0xf2a20ac68b0471 0x38a1e5c05d0896) (w 0x29c09240e38d8a 0x23e04780ac824b 0x32fa20cc19f11f1 0xf74213441b8972)))) (q (q (q (w 0x12a41d8807109ae 0xeec09b407188ba 0x77402941378ab2 0x7765aa874a80a7) (w 0x5aa1eec44712bd 0x49c43e416b8d4a 0xc661118318824f 0xe12210c0c31931)) (q (w 0x108e26889630b3e 0x48c10e857f1989 0x1ba4004421d8332 0x128c26384bf0636) (w 0x61c26587608637 0x61e0c2831b0efa 0x280c213c1e11075 0xef61de8c988867))) (q (q (w 0xc641de857f1955 0x17641b9443b8842 0x10ee64c843b087b 0x26d20d7c1af0635) (w 0xbb42e283530712 0x2aa428981ef05d6 0x61445183cb01c2 0xeec02f843b13fa)) (q (w 0x2d418c8421097a 0xa521a9cc990446 0x13543b189b30182 0xd4c11180b50842) (w 0xef418c84e31932 0xbb41ad89f2852b 0x12f427188a301c2 0x17c28981ef0776))))))) (q (q (q (q (q (w 0x1c341d6875885db 0x6140d18199130e 0x12f421d85af05da 0xa5419383190842) (w 0x13246504295877a 0x326414a863f052a 0x2f631380bc852b 0xe6c1ce88ad005d)) (q (w 0x15e412b8b0085db 0x138c31382ed017a 0x104433c40bd8ab2 0x1aa434c802f0606) (w 0x16d409586590cb6 0x13b41dd855900be 0x103c154425789de 0x30418584e900a6))) (q (q (w 0x133c3b642ed80be 0x39407782ed10b6 0xef414a80bd04ae 0x88c05a83190842) (w 0x6bc3b640ef9932 0x394176885b0f16 0x13c40778ccb1146 0xa5405e805f0776)) (q (w 0x2d418c8421077a 0x3be2ec8c990446 0x176442d831b0f15 0x13c464c80ef030a) (w 0xa5405e805f0776 0x18fc18c8421077a 0xef414a80bd1932 0x2d3413b83190842)))) (q (q (q (w 0x1a7a05ecc990aee 0x1aa457a829908f6 0x4b432986591156 0x3040cc85d900a6) (w 0x14e1dd855900be 0x203443983ef10e1 0x3062eb80bd0bb2 0x3be5028a0310b9)) (q (w 0x1a2400484d10805 0x21f421d836f16d6 0x6be64c8a05017a 0x10143b784d50805) (w 0x6bc3c680eb09ca 0x326450280c10632 0x14e1858052835f 0x108406080bd0102))) (q (q (w 0x302040c319035e 0xc6421081af00a6 0x1dcc19a8cb680a7 0x2dac11c42238eb2) (w 0x88c26a8793061e 0x12f4029843b05b2 0xc6421081af0bae 0x136408040538102)) (q (w 0x2ba429a853901c2 0x19744558939139e 0xbc1b786ad0d4a 0x14c1cd88350f02) (w 0x6bc2ac83bb097a 0x10ec2108319034a 0x1e2a029c0c1017a 0x136405988a301d6))))) (q (q (q (w 0x13542688423180a 0x17c060863f0246 0xc641de83bb0842 0x10ec05e805310e6) (w 0x326421e85d91932 0x32642ec81dc80a7 0x75428f405380a6 0x1aa449c86c918d6)) (q (w 0x1c2c22583e70d4a 0x15641ef81b712ce 0x22040c1850776 0xeec19740b3866a) (w 0x134426180b2817b 0x1560cc80548167 0x152029c5d300a5 0x90a02ac2d90f72))) (q (q (w 0x79c17340c18fa6 0x6be1b18b648203 0x776425839510cd 0x13940c88c9f0255) (w 0x32111c0eb114e 0xc432400d88ae 0x18603088008487 0x19e212bc2e3102d)) (q (w 0x8a455a8ab30ad2 0x104c2fa4277833e 0xe1214ac44707c6 0x7545f7429989a2) (w 0x21320eac9390a76 0x20e2171c873072a 0x25c04d42ed8006 0xc0e28483b8812f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979533911),(3,118760678776884),(4,14631420108),(5,1121514516997365801),(6,15101280465),(7,1071980420131061933),(8,100609676443681),(10,106115154247704),(11,436896446344929305),(12,316941969718276802062240178201),(14,16912424984),(15,6752219967892031258649),(17,972885831676248197),(19,1121514516997251124),(20,106115153993800),(23,99135717629532080812924953),(24,17047003262),(25,13825712261),(27,13422764104),(29,9150287705672744706081),(30,9335020881330796134440),(31,900790302338998313),(32,2150098845719558013830939430526982),(33,9408960992110009835679),(34,1008893188150665249),(35,77078282238850594141438100),(36,64987179143083960426365063),(38,31133308234798268361678855),(39,8052809881137044397161287738605572),(40,2576165633193640785307732891901977),(41,53),(42,71282447736864191189984439664172539924),(44,84626320145663420233056273),(45,1480779323962796200058800211902473),(48,963870384137904182),(50,79723788034088),(52,84121834545192),(54,110510113611816),(56,5111721881942768440343818459463813),(57,84121834528808),(58,110511187476613),(59,8523301065852458090536),(60,4543794599349214674518097890803752),(61,1139494828096168023),(62,9334957830937288777768),(63,110511187370024),(64,23294834625514276262612280768460849245654111035416),(65,12953264180),(66,15827882929327721422873),(67,9150296712871999447073),(70,7563957791726800871560),(71,62871706577759590912499848),(73,4219253766396932070222623862227076),(74,240186664672854735527751106568),(75,716152614832693380),(76,41209942242894065477437570340572766281),(77,9798992004),(80,1056889),(81,16644243480),(82,14362001472),(83,16979599447),(84,15638011944),(85,1148544913673625776),(87,7969961827025800126614),(88,38690312137547757826342943),(89,17114833055),(90,139104932774017),(91,968358592548855860),(93,3468379716619109343251),(94,316943783475972630679195475990),(96,51509735024641985656579100647662878759),(97,2039848),(98,972892981655928964),(99,84122639949876),(100,869264005636980760),(101,10000425012),(102,7969898751339095335045),(103,1116963634611494999),(104,81922609283096),(105,846760851511083048),(106,972861641346555956),(107,10268876852),(108,1130498624762978356),(109,10537312308),(110,10000310324),(111,968387732828315801),(113,124528731330153439713566752),(115,130568711353293813119049760),(116,4686017983607143129113),(118,136353803968598),(119,16710942816),(124,74962182529262064435265722),(125,87421443301508),(126,100615582834820),(127,972895730300821651),(128,855784546461147176),(129,972895730904850567),(134,1121518367436030152),(135,8191327264457341788307),(137,1148541613527785625),(138,115462211051653),(140,968374534258720808),(141,549710667370013839713662861458),(142,67405510375142237202956422),(144,16712015912),(146,9150166090889076334657),(147,628943060570866151695617171481),(151,14647012062339038109700),(152,689133765310586932),(154,100616321048628),(155,255041945181172799619887079432),(156,1044926384022028328),(157,140204511338671),(158,7933005263191407755399),(161,119860794826885),(163,869298644212678696),(164,140203236532443),(165,968361341596360756),(166,9408623198495705374772),(167,552178688250021325833803325513),(169,99135754586070623149301765),(170,102265185861787),(171,711654509541597217),(172,316944085707427537635560914952),(173,572025878662881311),(174,14093889002891697938487),(175,4722938493354943954976),(177,11474446837527853146167),(179,1008892088639037473),(180,84628017435291377369079833),(181,124523196703402243643482137),(182,38689205224816944196427793),(188,62642425184586843694616584489724723225),(190,7084346956006177234985),(191,9335097450773685444660),(192,5172638442649035714316601402818702),(195,9187491958682697343001),(196,1148544910853832744),(197,864778000343506977),(198,4722938493354473947158),(201,95118829191208),(202,15638257704),(203,11879456808),(205,127005338173480),(206,106390194929471082819985425),(208,97317853143080),(214,12953313437),(215,1148548761964257439),(217,905329639114735656),(221,123708011438132),(222,7563957790077264994440),(223,1148544913605656640),(226,1144019320927789214),(228,9408708775685859410080),(233,1148544913673740495),(234,1022615548480955718678128173094),(236,2535558721303479567159450054754309),(237,89464348029149190027550728),(238,1008875593884500054),(239,3568292112821534100119627774984186879459794973),(240,2040009),(241,227053312335894),(242,90718635196456),(243,100617059360808),(244,95118829854772),(245,1143985230362370113),(246,94569074032681),(249,139648245416056),(253,3837386685925652897799),(254,2765583719557177947924479425870264404478787606),(255,900805695502098460),(256,96218475716648),(257,127005338427432),(258,127004801294376),(259,100616522227752),(260,479138842422789515630427776307415400841247),(261,91820295004200),(263,9408879933364500881543),(264,819750800901324841),(265,1035927981531652137),(266,1035923583015108649),(267,1035927981061619753),(268,70126183859674299409661992),(269,623991299749632836744430034969),(270,5132019137151647744854337782030361),(271,1148557009911996468),(272,631424381922875744842813931561),(273,7140255016101789365741372838240281),(276,12987084341975309688864),(277,876630),(278,57733181580107307199561768),(279,136903559790678),(280,1148544912062472232),(281,1148557008301670452),(282,65967969625543085155113219779864010777),(283,3657493733317098383164714666171748146913419282),(284,1687709),(285,103366375186484),(286,1148544913673281576),(287,9298203945027636625447),(288,1044931881580167208),(289,1008874494372872279),(292,819690320177823768),(293,84631928640482640589430792),(294,38387195238940657437827097),(295,7637672709877039988872),(296,12483674284),(298,5571493224345210904608),(299,963875881696043072),(300,15101182085),(301,8053940326),(302,38690312196112147450150944),(303,139100100599860),(304,76169411045731338307141684),(305,140204712665279),(307,38690312137547757490790425),(310,1396185707164606511),(311,1396146124343336982),(312,4095636594410358448172),(313,7637744768020833730696),(314,96718788507646093580116000),(315,67299307011742888816721209636501856285),(317,106390194929471082820280337),(318,15101255840),(319,1148557009845149816),(321,13208440771110232514630),(322,316938946591958422510832394248),(323,127557309030589),(324,16710942744),(330,63144982747083934537109856429162414140),(331,139101174374452),(332,2072782),(333,1044930230432989224),(334,7969930299079226761256),(335,122060220711065),(336,12483698833),(337,10330568511489306730504),(338,106113879220276),(339,684615321202122776),(340,316932297389292586809755336712),(341,1148540511197569157),(343,123159798808672),(344,12953460776),(345,623991301004277184073214361641),(347,5172638438419049904430585555902612),(348,12282388532),(349,12550823988),(350,12013690932),(351,117658012811350),(352,70126183859667699789512744),(353,824242853374230568),(354,16644751446),(355,139100906020916),(356,7969961814379671470212),(357,981902929958609095),(358,8215069157966257656968425051930630),(359,103366039732276),(360,103366039601204),(361,97867541938228),(362,846774597487591476),(363,103365100077108),(365,138555109081189),(368,14905541226988472623148),(369,69277353541718),(370,1148557007630352436),(372,123155570753623),(374,1139528366891671624),(375,8486475169636828758150),(376,631424380557510390777977233495),(377,99135754568063921825587208),(378,12819341489),(379,7969898751339229552775),(381,1148555359570870449),(382,77077802691065266488008767),(383,84628017399257081986621460),(385,122609976574111),(387,15089999660526313381934),(388,1000349247404609903721594560550),(393,15237479035874883067945),(394,1148541614467678398),(395,140203236532414),(397,136904298463391),(398,1130522267215765556),(399,864796144030818462),(400,140202833682592),(401,106115556941876),(402,139102583201892),(404,15101255881),(405,123159664861280),(406,42373564366741046240971477182202290228),(408,54979876782104),(409,5608247083309310836769),(411,1148557009174061108),(414,96718788498638895130607647),(419,3568289390562598732611920067987327424508715033),(421,1148541613729366175),(422,316941968906529973233212637201),(423,15827882929327251660831),(424,10604224542),(426,38689205287865689376546841),(427,140200686117036),(432,123159664394264),(434,103366643712052),(436,470472529852196690280275697737),(440,963870386418819095),(441,16710926408),(442,7896071240446439505981),(443,1148541610708820031),(445,136902083084312),(448,2596388618047743710802222395031584),(449,12618144960200965808201),(451,84631559597455950127243272),(455,15033376864),(457,255046177048793809618980904991),(458,17114521721),(459,10469974044),(460,631412290081838163164841181236),(463,118211258556468),(464,972890232944009256),(465,119860794851473),(466,38690312164586949052014624),(468,17614319690372887953074616392818409476),(469,123709488029855),(471,255046177048793809618980880415),(474,10330568530181138620424),(479,614088082072790711954651734103),(480,136354542354552),(481,14093889002892771729463),(482,968387732828266536),(485,2596403474235426107995794773901329),(486,1148541614467506348),(487,1035927981732978729),(489,8191327264457945718919),(490,8052809885368284702762095335383058),(491,8523368657784918974599),(492,963883583378350214),(493,136349978951800),(494,316944085707382498340551000072),(496,139101174227089),(500,140202833797270),(502,10330469437794794242065),(503,17114833089),(504,8560262142083443769477),(505,138555176222816),(506,154494201946134),(508,15053020595190753755202),(510,7748613367788507216164435339321352),(511,7969961827572535935108),(512,136904097587398),(515,38689205319392536371265568),(516,38689205319396932068753425),(517,38689426693848164498743328),(518,572010484359241759),(522,140200685854877),(523,130857454641328),(524,38689205319404631670399005),(525,1148557009844887672),(530,1860091655303389209),(531,136904230830152),(532,140204712845519),(533,1139516820878950452),(534,7674561691126296838279),(535,71939646520200921903136902),(537,16710893640),(538,255046176052570540550318596104),(539,1148524020133584948),(540,9298203962626266464455),(551,7969925795479465107591),(562,38388006895679900658098201),(563,1139534965237276850),(566,8032705751524030573694388225458208),(571,1693423836756254761),(574,12617996332615759814681),(576,864791743836618804),(579,716156463324733575),(580,136354543026296),(587,4095636594410358423596),(595,3209981187697835974676),(598,12987084341975041187857),(603,4827787959666002072814074915397640),(606,31133418915280303409061913),(619,138553499181212),(621,4722803382067118260256),(622,257513592580371234784836526102),(623,106391228194855883369013279),(632,38386604821521011883319304),(634,1148544913673625793),(636,8781663611061588770958),(643,1135012671898640540),(648,5866771763054439981108),(650,13208364209366676987945),(652,108202661339699891323461673),(653,26296830094017161244958745),(654,140202430939295),(662,1884387),(667,139101174235188),(670,77078245421930237054738566),(675,65894427067769522454855813),(683,38690090803652565368381465),(685,38690238206452976041852950),(689,9408857406568660320428),(693,138549069291550),(694,117655797940248),(698,1148541614534811808),(699,2039880),(701,140200685862964),(702,106115557081140),(703,3800421132487614603289),(705,1648386740299874350),(710,138554371571884),(714,123709420437590),(715,139101174472756),(725,118210654576692),(726,991319),(729,8560226109437932413063),(735,9408969986661927780404),(739,21103644608692608973194863281422131204),(742,7969961817126437175348),(750,95118292983860),(751,3800421132487614603286),(754,1843321),(755,1787965337157812228),(757,76473118285205137123434641),(758,1860034478551121951),(763,1265581318641999894),(768,106115154313268),(769,869299194304913553),(772,1148539963723669556),(773,138551887863880),(774,106115154288692),(788,4686035998007800414240),(792,1823994134176776196),(793,19647073881740212246355976),(795,16912449560),(796,14905446628856040898589),(798,84672462872628),(800,31435871731111196889497625),(801,8377249254085287559378848803184665),(802,3547447),(803,139102583201888),(805,12214837302),(806,9150485859658302169097),(807,38690312124036959078678560),(808,140202162356383),(810,127007486189734),(811,3449113),(813,3514649),(814,3547417),(815,12885925952),(816,138554371571901),(817,103365100068916),(818,1148544913673674942),(820,7674683292164526555269),(823,13023869716791220813832),(824,3481897),(826,3547433),(827,103366039478324),(828,14942340130748496445506),(829,1783483730447679532),(830,262470492037476332793191841836),(831,119305065381912),(832,138003206406292),(835,1860034478551121945),(836,140202430881951),(845,3547457),(846,8523409190730717003911),(852,3481929),(853,3514697),(855,10201538584),(856,103366375276596),(858,100616321007668),(859,15089828501747556081668),(860,38388006954235494054682697),(862,31133049917325893372657672),(864,1148524020133707828),(869,3514721),(872,1148518520964980788),(873,972892981387534388),(874,97868145918004),(878,139100905914420),(882,1148557005885464628),(885,8486204919017993150497),(887,96718788228411921164140573),(891,100617059221556),(894,7969795168547397214260),(895,3137889),(904,118210989957172),(905,7896012694752540540980),(914,1148557007630098484),(917,8486511133003174191143),(920,103366375145524),(924,972892981722914868),(925,97868213100596),(928,548888),(941,106113543577652),(942,104465886666804),(946,4422080338314117699579800034803847),(954,7969898751338826735668),(956,8194885800189954724826600075165725),(971,100616321081396),(972,9408636702147627589684),(976,1144014920733589556),(978,96718788228417419125006368),(979,67706967008232606685118516),(981,1148544913673478303),(982,103366039642164),(983,77078356052838589326934068),(984,9408839381174766108724),(987,103364630306868),(988,1491011),(989,6936768491017625411609),(992,12617670708),(993,116009483796532),(995,119687567144357779625852969),(996,97867541930036),(1009,96718788372538105765691417),(1010,90170222338100),(1015,136903760986136),(1026,5030428809448340686453929696223264),(1039,1117020816129196073),(1065,1148544912062988454),(1078,140200551833772),(1088,140204511649982),(1091,106115691282591),(1096,139104864895004),(1105,28412966809682178847457288),(1106,3579060201952221798408),(1107,12618009843414641926169),(1109,3383639),(1113,3383607),(1119,140203706269907),(1125,140202162249881),(1126,3383679),(1129,576530577130709023),(1135,119307280253000),(1136,119305065267224),(1137,9150310206077084893214),(1139,316951037510550711912844738592),(1142,119307280056392),(1143,56829324605287432133439569433671221335),(1145,1148518522240098454),(1149,257506036793998641153001570312),(1150,77075773310452154306338839),(1152,8191327264457543114887),(1153,14093889002891697987639),(1155,176475777458214),(1156,16711876809),(1161,1116976830227611700),(1162,139104060145843),(1164,274853518764904977228000968708),(1166,118760678555720),(1173,13208332683068834390054),(1175,105015844151461),(1180,3383655),(1182,227055460081686),(1187,10201571352),(1199,316944085707396009139433111560),(1203,900803498021822473),(1211,96718788507646094117044256),(1220,38689205319392536505581600),(1221,2039957),(1224,16712007895),(1226,140204578291884),(1247,12987084341976450179097),(1249,1148548761561579679),(1253,819741999438700567),(1255,10330505466592283009046),(1259,137454121574547),(1261,1148548761762881695),(1263,38689205256342141722296352),(1266,122060287959190),(1268,1148524020469325969),(1274,89464347903039054343880729),(1275,103367843513964111937658905),(1277,12654610563498200170504),(1278,139101174423712),(1279,15200788170675012681736),(1280,7674633752569565028488),(1281,2040033),(1282,2040039),(1284,963857191877664901),(1285,316951036920110768772467654685),(1286,9150553435095270719608),(1288,1148555359033999519),(1308,1040435979809603759),(1315,9408911461310067622054),(1317,140204511650014),(1318,11437373174605322436639),(1321,140203706032305),(1328,1148556459015676111),(1333,9297978754048064987190),(1340,140202632208556),(1341,9298194926832661831741),(1349,16912449657),(1350,2064505),(1354,14942159953224739758086),(1358,2040023),(1360,136349643218968),(1362,12987084341976248877087),(1368,1396149973036507155),(1370,12987084358469326430240),(1371,176475777458198),(1377,65289669037080275546341511),(1382,9150589481488032718968),(1388,869298094457880735),(1390,4685909891719199383577),(1394,16711950489),(1395,1720445434922934319),(1397,1148555359436914878),(1401,14362288214),(1402,12618036865012607426579),(1412,1148545463832068262),(1415,14093889002891899428926),(1417,76170591758970140002320532),(1418,1148557009844691064),(1422,16644022392),(1424,1040432131183337631),(1441,33249297426092078395867158),(1444,4722803382067117948950),(1449,96718788372538105765789725),(1450,2039961),(1452,140202632265903),(1454,127008761307337),(1457,140202833731774),(1458,1148548761964232863),(1465,38688024583653881769361430),(1466,140202632143007),(1471,38690312164585298844901417),(1477,15436062822),(1478,12214804534),(1486,140200551743647),(1495,1860034479021023257),(1499,17046683769),(1503,31133566520765789206003734),(1507,16913465468),(1511,16913465464),(1513,1008928926440472734),(1514,16644833376),(1518,1071983720074371111),(1520,9408974512256821362892),(1521,9150301217023463555192),(1527,1860043277261791305),(1530,119688342114800850189107244),(1532,9408965503956914069638),(1547,4722803379866618486815),(1549,1062963875161702575),(1554,227061969379350),(1558,9408956494009484279928),(1561,10330568530181138620436),(1568,53198602834803988945272968),(1570,140203370487985),(1571,1139547607807819828),(1576,140204712976577),(1580,128108607766600),(1583,314467903397401870129397424169),(1586,10330568516987066195975),(1589,13208364209366677250121),(1590,154485075001366),(1611,126457259958377),(1619,139104864895072),(1631,1148557009844945016),(1632,1860056471602651158),(1633,1265581320789745686),(1637,3468379739159299039239),(1648,77078356169954171347665016),(1653,15237474523478155927583),(1665,1265568126448885833),(1667,1144050657679908961),(1669,10604191774),(1672,84628386433217748785111057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc2638b630011 0x43c04d430b8d12 0xec416585090206 0x124423984c30532) (w 0x134c0e6410388c2 0x29840048321032e 0x52411e84f50156 0x139439a40ab8152)) (q (w 0xb2e2ca832a821f 0x2ba187c49513c9 0x2be24e810501be 0x37e26385750011) (w 0x12940da8319897e 0x40e2688102836b 0x8e20f8c1f11255 0x22e04582ad04e6))) (q (q (w 0x71e25281c70631 0x77e13b863903bd 0xf5c1e880ff0135 0x9ce08587a081ff) (w 0xf2193c8df1239 0x8a40ef403d80a6 0x1b3c07383fd156a 0x197446686710d32)) (q (w 0x156432986590cb6 0x20ec12687f081cf 0x17dc4e741df907e 0xcbe02985108657) (w 0x18c1cc81bd0745 0xcb407d832f0136 0x13140d480d70f32 0xa4c09b41bd80a6)))) (q (q (q (w 0x2d4a09bc44b00ba 0xc4a196c1f5120e 0x19f2189c3bb0ab2 0x1bec35286ef052a) (w 0xd0419d83130d26 0x106426d84e1065a 0x6f43b88311033e 0x15641dd81370e5a)) (q (w 0x222c43f82d90f72 0x14c04188150c56 0xc4e15e87c8852b 0xc4a152c0530549) (w 0x35c139431380a6 0xeec314427380a6 0xffc11c432d8332 0xb820a5c0530296))) (q (q (w 0x1adc183864f03b2 0x228c2c9867907f2 0x1ae41d284db07ba 0xeec02f81a509c6) (w 0xf920ecc6210ab2 0x19b402b82250036 0x17b4362401b8d4a 0x330c4e7405789be)) (q (w 0x26c03982c0844b 0x1b741b282508583 0x90409c825f0402 0x1b72120c05300d2) (w 0x1cc06981390406 0x1f94120809b0582 0x9dc3bc407380a6 0x4e634d86cb033e))))) (q (q (q (q (w 0x174149866f0959 0x14c0d583988483 0x1cb44f4879084bf 0x1e4a0d1c1a30322) (w 0xb06029872f0eb6 0xb3a0f4c05303d1 0x14c16942cf80a6 0xc1e02985dc85a7)) (q (w 0xb52168c05305a1 0x14c16b42d580a6 0x36e02980da85af 0x32a063c053018d) (w 0x14c06e40cb80a6 0xaf602982bc81bb 0xaea15cc0530571 0x14c16342bb80a6))) (q (q (w 0xc76029831c858f 0x244a197c0530b2d 0x14c358433580a6 0xd0602986b48677) (w 0x1b021a9c0530af9 0x14c368436580a6 0xe6602986d2870b 0x18021cdc0530b55)) (q (w 0x14c36a439d80a6 0x9860298260874b 0x1b921d6c0530db9 0x14c37e43b980a6) (w 0xf760298712877b 0x10aa1f1c0530b7d 0x14c39243e580a6 0xfe6029873087cf)))) (q (q (q (w 0x1822003c053000d 0x14c39c43fd80a6 0x5e029801687ff 0x1d72201c0530e75) (w 0x14c3ba440580a6 0x1046029857a881f 0x2da209c0530ced 0x14c31e40b780a6)) (q (w 0x108e02987108843 0x1e62215c0530f2d 0x14c623443b80a6 0x32602980c8887b) (w 0x1e9a222c0530f41 0x14c3d7444980a6 0x115602987b088a3 0x53222bc0530ded))) (q (q (w 0x14c3db414d80a6 0xe1e029838688bf 0x1eb210fc053043d 0x14c3e0446980a6) (w 0x10de029843688d7 0x342239c0530901 0x14c3e140d180a6 0x35602980d488f3)) (q (w 0x173209ac0530269 0x14c29b447b80a6 0x1206029866288ff 0xa5a098c0530261) (w 0x14c306429780a6 0x35e02980d68907 0x6ea191c0530645 0x14c0bf41bb80a6)))))) (q (q (q (q (q (w 0x20e029808282ff 0x79200fc053003d 0x14c00841e580a6 0x64e02981928023) (w 0x34a11dc0530475 0x14c12540d380a6 0xa6e029829a8497 0x462159c0530565)) (q (w 0x14c0a3411980a6 0x9e0298026828f 0x362161c0530585 0x14c11940d980a6) (w 0xcce02983328467 0xcc2172c05305c9 0x14c19b433180a6 0x9260298248866f))) (q (q (w 0x6221cfc053073d 0x31c09f405380a6 0xbdc20780fb0136 0x1e240228632818f) (w 0x15fc422413f8246 0xaec128418990aa 0x103e193874485ef 0x26a1f9c3f31111)) (q (w 0x8bc42a42bd857a 0xba40ee8862845f 0xce420244858e92 0x85628382148917) (w 0x1d92246caf30ad9 0x74410983cf048a 0x12609e806b0092 0x91c17c81ed0901)))) (q (q (q (w 0x122035c0b702aa 0x26c08483d3087e 0x35c211844d00d6 0x114c0bf4049873e) (w 0x31400282ee80d7 0x118426182990092 0x114c07c40b781ae 0xb1c2fc81d10b46)) (q (w 0x3540698145075a 0x35c23083c5018a 0x114c0e840f98532 0x11ec06a817f028a) (w 0x12408480c5103e 0x130c14c80f9016e 0x2052024c46101ae 0xd4205bc80d0ba2))) (q (q (w 0x3e631b80b702b6 0x10c42dd82a103a1 0xa7c16385f9028a 0x166c1e8847b01aa) (w 0xa6402483d701fe 0x35c24a80f909aa 0x2f5424680a308c2 0x28e2e78b1c8093)) (q (w 0x35668580e91719 0x3543ff82670f21 0x2054074877e81f3 0x17f468380f90fd6) (w 0x26a024cbd50092 0x3a621184911202 0x41401180af0189 0x35c1cd839f092a))))) (q (q (q (q (w 0x2be357802388c2 0xe7c0828acd061d 0x2be05780f98ea6 0x2440f283b10059) (w 0xa6c0d481b101f6 0x2a41d080c70282 0x24606b84a900fe 0x3a2057c0af0919)) (q (w 0x40c26880cb0606 0xe5a074ca8d018f 0xb72028c22b00a2 0x3061a2826d0182) (w 0x58c3838b0f04e1 0x94c18280c10c8a 0xd140d2897706fe 0x2462060c5d110d6))) (q (q (w 0xb7c1e180bf006a 0x233402a8ab105ba 0x30434986991166 0x14c42e8886b107a) (w 0x13540288c9703fe 0x5c1a280e9151a 0xb6a01ac7b9171a 0x4ba028c86f018e)) (q (w 0x19ec166812b0002 0x2ac4573863900b6 0x25dc12986450cba 0x61a2837f060a) (w 0x1b3c13b8ae70c71 0x6941bf89770002 0x171c1374001868a 0x8a405f86390a42)))) (q (q (q (w 0x1914365805504ee 0x1dc400087070e0a 0x144422887f07b6 0x6941bf8977163a) (w 0x13c2364001868a 0x1b2c02a8229017e 0x22cc32b8ab11122 0x434986950d32)) (q (w 0x1444228b1d1112 0xd43ff887f068a 0x5c2fe8d070f72 0xb1402480af034a) (w 0x1aba000cbd5016e 0x26a01ac5fd04e6 0x342a024c46b0826 0x46402483010162))) (q (q (w 0x4415c8035002e 0x32c06e809a809f 0x5c08c847300a3 0xd60278117006a) (w 0x13e06e81e505a5 0x283404d80cb08e5 0x1d4c00b8119009e 0x415c803504e6)) (q (w 0xd616285fd1a0e 0x26c065811108e5 0x15615c8119009e 0x1cfa01ac03517a9) (w 0x20241398055002e 0x17f400080351016 0x148c37f815c8003 0xcbc1588390806b))))))) (q (q (q (q (q (q (w 0x16c0c9888680b7 0x79416b403d807a 0x11ac068809b015f 0x1b410081b28163) (w 0x4640a38048816f 0x174419840bf8572 0x352063c3790183 0x64c10c40cb817e)) (q (w 0x2ba068c35f110e 0x2a32057c09b01ba 0x406380cb007a 0x64c05b8250807b) (w 0x26c06d82d10576 0xc8c22f82a503ca 0x2be23580ae816f 0x30201ec03d071d))) (q (q (w 0xf40008379002e 0x8140d9403d871e 0x2a4068406d80da 0xb3a063c2b100b6) (w 0x221c0c98587122a 0x2bca065c32f00b6 0x3465e7803d807a 0x163c12e40d589aa)) (q (w 0xac4054845d0b7a 0x1d9206ec05b0672 0xa6426884c308a6 0x2fc05781c500ca) (w 0x32c02d82b1065e 0x17f4065847f039e 0x406888550106 0x1d4c00b803d01aa)))) (q (q (q (w 0x4041803d10c6 0x43201ec0c30003 0x2a74000406589ae 0xae401382c8817f) (w 0x1d1a005c00b0926 0xf42ed82bf002e 0x600080bf1096 0x21bc00ec0030039)) (q (w 0xf61e4809a804f 0x1dc40cf80cf1009 0x4001881509aa 0x28041d680b0817f) (w 0x1cb403d81b1090e 0x1b14291827b0886 0x2fc048884517de 0xc3b88815033e))) (q (q (w 0x33c27180d709aa 0x18dc00187530002 0x10e400440918002 0x9c2ea8090817f) (w 0x175412b40918002 0x244126880d102a 0x11a2048c00108ea 0xa6c1d682510576)) (q (w 0xf62068c1950336 0xa442a48497083e 0xe0413582030b3a 0xc041d6803511ce) (w 0x1cb405888450896 0x34403d806900fe 0x21e40cf8345032a 0x13540018771102a))))) (q (q (q (q (w 0x24406784e308ea 0x18dc00187530002 0xbdc20140358002 0x1ee0ca819b0536) (w 0x401385d50069 0x11d456e8256804f 0xd140d2815e806b 0x24606784e3102a)) (q (w 0x9c04885cf0069 0xc31b40278002 0x3f422b83ac806b 0x1d4c3ff82c30476) (w 0x9c0008637006a 0xc54540358146 0x81c1d680ae8123 0x3ac0c640b183ce))) (q (q (w 0x3840c640d58f22 0x69415c80b105d6 0x24440a88890ffe 0x401a8027019e) (w 0x9c58e85cf004f 0xeec20c40278186 0x1754434876d107a 0xb5412281ec806b)) (q (w 0xfc42d9817f0422 0xf1c5ae844d0b92 0x3164048c2990caa 0xf7c2548b7f10f2) (w 0x4e438240b185b2 0x13543b889030e0e 0x33c27180b1108a 0x4001833510fe)))) (q (q (q (w 0x1d612a80748163 0xa62074c2550281 0xf2c40f872d00d6 0xc422823b0a62) (w 0x4cc04c840c80d7 0x2c8422b8a390f22 0x2114074806b10f2 0x7b4012802100ea)) (q (w 0x8ec09a83a5075a 0x2c43ff82b90022 0xc40a8753066a 0x9c27187410c6e) (w 0x1f1a035c001019e 0x9ac4c48407067e 0x6942718301075a 0xa3c186840680eb))) (q (q (w 0x2fd204cc1a509c6 0x2c64c4825d060a 0x3a61a4833f0cf5 0x2640d284e30161) (w 0x9d404286988163 0x6942718a0b0cf6 0x8d404c80e90132 0x224443f80cf09c6)) (q (w 0x2160008bc70006 0x3a640a8003102d 0x9c000806b010a 0x2160b280cc80d7) (w 0x7b2035c0a300d5 0x2d543a240cd874a 0x317c199840a81fb 0x78407e8b550e9a)))))) (q (q (q (q (q (w 0x2814013800109c6 0x77a07fc62700d6 0x416c80f10656 0x340c1c34103834a) (w 0x211c25e805f003e 0x2814271887b1002 0xb840584105834a 0x26407382cd07aa)) (q (w 0x1d8402f8ccb0176 0x1ee43f887fb0ff2 0x2660d2862709c6 0x13405d85e700e9) (w 0x206c41f88410ece 0x13740d2862709c6 0x28241b582e703de 0x3840f683ad0026))) (q (q (w 0x11141d282d103ae 0x281423a85fd0682 0x262c15c81a50246 0x135404c85e10a9a) (w 0x7840818105140a 0x2814013800101fe 0x10f440b401380d6 0x1fe2009c06b0026)) (q (w 0x1ee43f887fb03b2 0x138c01a404d88ca 0x1c6c0ec40358c3e 0x310438f87290e4e) (w 0xce417382790502 0x28240128021069a 0xc040f680e10c9e 0x100c16883a5088a)))) (q (q (q (w 0xae401a80db0856 0x48c0d281e1009a 0x138c23a85fd01fe 0x1ac50280270002) (w 0x4c32f80130c3e 0x9e15387528027 0x31c23f80dd039d 0x1f4041800109c6)) (q (w 0x2bc3dd81cf00da 0x2f1c197847f0196 0x9c06780b70562 0x21ea01ac0010106) (w 0x26fa026c8890aae 0x13543b88cc10d8a 0x33c271804d0006 0x136041802701e2))) (q (q (w 0xc3c885eb0e59 0x194c6888bc7065e 0x234c0268565127a 0x9c06784e301e2) (w 0x1843ff404d8106 0x11c4237844e80c3 0x2b6402481cf0532 0xcbc23f829707ca)) (q (w 0xae401484831112 0xf7c01a804d00c2 0x4009808308ea 0x32c0cc80d48053) (w 0x2f1c00184d50ee2 0xd60418027019e 0x1cb432984250c05 0x1e440cc8409139e))))) (q (q (q (q (w 0xc26a8771108a 0x3c42718bc7065e 0x33c041802711a6 0x2b640c280d4809b) (w 0xcbc00189fd052e 0xd40268061178e 0x20c23a80270052 0xa600080cf0026)) (q (w 0xa201ac5cb0189 0xe4c09040298146 0x1c2c1f085e10e6a 0x1ccc5f786c5033a) (w 0x138c23a80b509aa 0xde419882890106 0x1ae2ea8636809b 0x1361bc8331009a))) (q (q (w 0xde402680150491 0x1c9a00ac5770106 0x234c204878d07c2 0x138c061821b0afe) (w 0x3c416c8577140a 0x8fc5a1404d802a 0x15445df82b10242 0x21c443d821b0776)) (q (w 0xb645028475016a 0x54271804d01e2 0x4c01485770002 0x1e340d686ea809b) (w 0x30c2bf88d3044a 0x3c42bb8a050106 0xa4026861f002a 0xf92026c0010026)))) (q (q (q (w 0x178c3fb806d88de 0xf84071407590e2 0x8741e5871717de 0x11d42fe88010ff2) (w 0x3ac4ff407d89c6 0xe241608bef07f2 0x138c43d83690796 0x1b40c282b900be)) (q (w 0x281403e85e3073a 0x2e44fd406d80ea 0xfe407589f700fb 0x6141ad83890f26) (w 0x86c15c839d06d2 0x1d403680b510f6 0x17c50284e308ea 0xa400a85770186))) (q (q (w 0x1b602680010026 0x1fdc241832d0ed9 0x15dc00a85d510d2 0xa4026806d140a) (w 0x21c2009c0010026 0xbfa00ac86f064a 0x7ec32981f90082 0x15440f1864116e6)) (q (w 0xd1421380f10776 0x217c411836110b6 0x281442e8475016a 0x135417481670ed6) (w 0x2194000824310c6 0x7dc1d440298026 0x24ac141802f02a6 0x24e43548af50706)))))))) (q (q (q (q (q (q (q (w 0xe1c32986591156 0x17c1dd84f10f12 0x1fd406184330abe 0xd8442d81670052) (w 0x217c41182e908ea 0x218c26a8a0510ba 0x4c43280010486 0x15fc4c584488053)) (q (w 0xa440585770186 0x281442e847506c2 0x4c000824310c6 0x6009885b0baa) (w 0x4e2e788710992 0x4c4378a030001 0xa616587468027 0x46a020c5d10025))) (q (q (w 0xfca026c461000e 0x428b80410992 0x1dfa000c0130baa 0xb4a009c7350106) (w 0x198460d4041819a 0xa72036c353071a 0x116c25f84c7017e 0x1d4a03ac4a10152)) (q (w 0x12204cc8150106 0x281420282e7042a 0x16b417140498572 0x1d5a057c00110de) (w 0x222a058c747072a 0x2d6000856d04fe 0x338205bc0af0ba2 0x12a40a281d1032e)))) (q (q (q (w 0x13940fe80a900fe 0x3d426a848502ae 0xcd444587910992 0x9c053800300c2) (w 0x2bc1bc80b708ea 0x2162054c0010c6e 0x8e00080230166 0x452058c0010161)) (q (w 0x2c205bc1e508f2 0x3e42b640238046 0x2c5444540238046 0x2dc5f140bb8002) (w 0xcd403f84a90282 0x11a40698034816f 0x8c00180ba817f 0x119a011c6370152))) (q (q (w 0x1344308800908a2 0x2a619b82e50852 0x222c298852d06f2 0x3162e880ae8177) (w 0x442a80bb1111 0x2154444888b07ce 0x2a205dc001018a 0xd0c1aa40a987ce)) (q (w 0x2cc3c88ca7018f 0x8c00080a71116 0x31444480bb0ffe 0x275a011c0af0baa) (w 0x52057c09b07c6 0x8c1bc80550ba2 0xae41b6810080ab 0x2be02880ae8177))))) (q (q (q (q (w 0xcea02ac5cf00a9 0xe44368193045a 0x2bc10382eb05ce 0x2ec15c804f0806) (w 0x14b4011888b0073 0x402a83790a62 0x13e0008bb68047 0x15600085d105c5)) (q (w 0xc4c10586550471 0x1de000807b00ee 0x214a03dc5ad00a9 0x105c5f040af876e) (w 0x6542cc8149001a 0x166419b82da8177 0x222c011887910de 0x316000807b10aa))) (q (q (w 0x2f4c1ee826115d5 0x1e41f180d109ae 0x1dc03f84a90462 0x1d4c06b888b016e) (w 0x49460b40778002 0x6842178b0880f3 0x34403980690416 0x1dc16d8599032a)) (q (w 0x21e4445886f06f2 0x31428b84750046 0x1a6000807b0ea6 0x31c3c880b305b5) (w 0x494445886f00e7 0x314034807b0ffe 0xa1c05f40698002 0x166400680750c2a)))) (q (q (q (w 0x129406b84c9032a 0x132c06b83e3097e 0x21e444583790ea6 0x1ec03488630046) (w 0x193414240758002 0x16f4055828b032e 0x52400682330f22 0x1ffc0ca8599047a)) (q (w 0x314445802310f2 0x48c03d806910c6 0x12da03bc00100ea 0x1e44043864d0686) (w 0x6542cc823d032e 0x1dc05380ab0176 0x1ffc44580750246 0x218c062802310f2))) (q (q (w 0x1a6000807b00d2 0x4296803910f9 0x40298bb68073 0x1a41bc80230072) (w 0x222c02988788073 0x401180690072 0x2edc44540238186 0x16b405240398002)) (q (w 0xe40118053872a 0x2f3c131805a80d3 0xe40118069102a 0x14a456184888047) (w 0x30c01140398942 0x16e2e8888a8047 0x4439884903c2 0x21bc1ca801480d3)))))) (q (q (q (q (q (w 0xe5405a401586e6 0xd3c346407588ea 0x29c0598791149a 0x7d4076800301d2) (w 0x18dc03a84850192 0x24203bc0010046 0x35c254807f8aca 0x8c3a3884f1072)) (q (w 0x21e406b807e810f 0xc01388e1064e 0x18dc03a8077010e 0x560118069002a) (w 0x182013c1e101f9 0x1a40138075002a 0x2c43a940158c6e 0x9c051801480c3))) (q (q (w 0xfdc2a08bf8802b 0xc7423181430a8e 0x20e417384a9022a 0x41c085813110da) (w 0x11cc02083a50056 0xae404180d7026a 0x212015c0610046 0x1c40e840618952)) (q (w 0xaa030c3bd00c2 0x1c600a80690b5a 0x23844228cbf00c1 0xe94083886d00e2) (w 0xe1411d84730082 0x11d415c808301ae 0x8c03480150056 0x1842d6875280c3)))) (q (q (q (w 0x9c03480150056 0x12fc0e080de802b 0x145c2e78028804f 0x1102014c395002a) (w 0x16341f585bb02fa 0x298445f831f0732 0x71c0898b630b3e 0x2427d845b0106)) (q (w 0xae01184bf098e 0x145c47680290006 0xa601b8069002a 0x96443686650565) (w 0xae402083a50c8e 0x9c06b83950052 0x54034851711da 0x132401540298046))) (q (q (w 0xac2b282b28057 0x131c00484c914c2 0x12fc0138029081e 0x1a400a851711da) (w 0x242455040278046 0x9c3a2874b0942 0x16b400b4015802a 0xe3c0118015004f)) (q (w 0xae00b80228053 0x784437812500e5 0xde00a80690056 0x70c15a808b0391) (w 0x3444095872d0096 0x8c19181a301e2 0x7bc057887880c3 0x22ac3438ceb08fa))))) (q (q (q (q (w 0xbc43c880610ca6 0x18601181e1082a 0x21e43c881f500ad 0x22243178c510166) (w 0x2c740008023102a 0x31940948a950e12 0x1dc40cc80f10246 0x1a40f0881500c2)) (q (w 0x1e4202bc023002a 0xb6c05380b309be 0x18402b865d0d9e 0x1ee40918037102a) (w 0x78443780150056 0xa40f087ff00d2 0xdc0f08862806f 0x106c44440378052))) (q (q (w 0x78458e405783c2 0xdc014806900ae 0x1042118a08806f 0xff4208805102e6) (w 0x78440a8365086e 0xe8a02bc0230572 0x6ac21d825f011a 0x15dc4224061898a)) (q (w 0x2822014c0370052 0x11cc1b68b590556 0xae406d84030082 0xca416240378046) (w 0x1ce0f085ad00e3 0x13e421083ff0079 0x5c40ba816f117e 0x13fc2448b630b3e)))) (q (q (q (w 0xf619081e10942 0x30b4244859f0c25 0x1d60f084c707c6 0x19c329869d0c85) (w 0x1d405c80511866 0xf43c881cd0686 0x132c03880730ffe 0x5409181e10642)) (q (w 0xde401484a100d2 0x99416b403d8046 0x1b41ab838b0b76 0x131c2448b630b3e) (w 0x1b6190845b03c2 0x1b405c8c6d00b1 0x72c43c872d03ea 0x205407885f309ea))) (q (q (w 0x16b43ff88e30782 0xf405281e10642 0xca428b8069002a 0xa201ec0230052) (w 0x9a416a40598bca 0xab42cf85bb04ca 0x131c6168a790912 0x1b622d8a030572)) (q (w 0x14403384710071 0xc2c0e6805900da 0x5409183210996 0xa4034803d1406) (w 0x179402b403986f2 0x54091803d0072 0x182a00ac02900d2 0x211201cc39505da))))))) (q (q (q (q (q (q (w 0xa403480391406 0x1e940114015802a 0x1d5c02781f28053 0x281402d40398002) (w 0xf7c01c8017024e 0x4401886710e6 0x122c154403d8046 0xd0418080b900a2)) (q (w 0x4400b81eb0676 0x409a875700be 0xd6420240578046 0xcec169835300a2) (w 0xf415c80571032 0x400a803110ce 0x15e1ca8af2807b 0x1bc03183130135))) (q (q (w 0x18c15e804080b3 0x108202dc02300de 0x2b404d82a102a2 0x2422c841d085a) (w 0x18e07d85991386 0x19e1568459011d 0x12ec210809702f5 0x2e7403380090a0a)) (q (w 0x24a031c0fb00c6 0x18e03183fb08a6 0x224016405980b2 0x17bc525402d8766) (w 0x19a2033c0090a0a 0x114c286809d13b6 0x164037802d00ce 0x18a016c59901ae)))) (q (q (q (w 0x152202cc0d700b6 0x2b4108899505f6 0xf6403384591402 0x8c5ce80050b32) (w 0x8401281e9049e 0x15a010c02d00b2 0x1aa012c03d0b5a 0x1ffc3c88079016a)) (q (w 0x45aa848510de 0x15b4054806a805b 0x14b43a681f5075e 0x1cf439a8753140a) (w 0xde4016874b0e92 0x7bc17e402d8046 0x174120895f13be 0x8c0d382930896))) (q (q (w 0x21e42cc82390a1a 0x15b4315855f026e 0x1cb4242886f0ffe 0x18dc0de8b551196) (w 0x15e00080230166 0x364002853d0801 0x19440a589910a16 0x1663a9856d0cfe)) (q (w 0x18c40258309044d 0x18432286750036 0x1b6c49c80f701e6 0x14641dd85df0e16) (w 0x1d340fa8059026e 0x1cf43a9855f140a 0x15c3a5874f0e92 0x6e011874107be))))) (q (q (q (q (w 0x21e439681b10041 0x18ac188829502da 0x12143ff87710ada 0x18dc1ef8b551196) (w 0x8600080230166 0x251a025c50b00c9 0x2cc31b801b0042 0xf400a8025005a)) (q (w 0x8ec1dc8a8c8037 0x1ac43740218d5e 0x9611d8b550772 0x12420c836f021d) (w 0xdc31583bb0e66 0x178c54e86370fde 0x1d4c502821f0e9a 0x6c01080250e92))) (q (q (w 0x8c1bc803d002a 0xdc402289ce8037 0x11dc37a865d0246 0x102010c0230142) (w 0x60a012c023006a 0x534168809f02c2 0x47c2868b9d08aa 0x940028033060e)) (q (w 0x2a32012c00701b6 0xe54010802d8166 0x1e4409280c68043 0xce01180170ffe) (w 0x5c063857f0f19 0x1af43fc40358046 0x281410d862b006a 0x17c00b89cb0066)))) (q (q (q (w 0x1caa02bc023002a 0x1fd4431813f140a 0x48c022805700b3 0x116011801500be) (w 0x19f2012c4b50049 0x1b3c0ed82290052 0x19742af86710d32 0x96c43486590cb6)) (q (w 0x273c04a855b1692 0x5c02f80f10afe 0x192c011862b034a 0x94014ca050436) (w 0x48c1ef801708ea 0x8c26a80210f72 0x212c24982ae804b 0x218c502885d0afe))) (q (q (w 0x135402280250fea 0x5401e801b0042 0x2f43fc40258046 0x272c50280350efa) (w 0x5400b8033014e 0x17c02280590046 0x6c00a803d0042 0xa45e740338046)) (q (w 0xa601187b9002e 0x12c42e857f1095 0xa43fa8863140a 0x8401280330166) (w 0x6c01e801507be 0x5a43c440218046 0x11dc37a865d03ba 0x9c00080230142)))))) (q (q (q (q (q (w 0xb4011801b002a 0xa341a34025807a 0x76c19e8aa50412 0x111c33886990d9e) (w 0x56432c865b0cba 0x22242af83b50032 0x21bc092882f0f22 0x8c00b805f10fe)) (q (w 0x136c11b85348033 0x12f41dd8af50f02 0xaa43f18a7b051a 0x1a6432989391156) (w 0x196435482f30cb6 0x17c00b8011025a 0x21ea013c0230002 0x9c315801f097a))) (q (q (w 0x153419c82610172 0x281401b85e10092 0xae409183790032 0x8c00b84750022) (w 0x7e10f841a8033 0x2a7442580eb0d79 0x218c3c48a0510ba 0x7c008805f0032)) (q (w 0x7c5e740198046 0xa601b8048804f 0xde400b8475004e 0x641b7801f0246) (w 0x10c01440178046 0x641b7801710c6 0x48c0108025003e 0x541ef83790036)))) (q (q (q (w 0x20200bc023007a 0x1fbc1d7801306c6 0x1cfc0fa84110bc6 0x2645aa82890e92) (w 0x5412483310182 0x4e0118017007a 0x2ebc0f78339148d 0x4ac1db86530bda)) (q (w 0x21e40c888a50b32 0xdc43ff81890f22 0x1fe200cc02308ea 0x2e2a00dc77d097a) (w 0x8c00d80230afe 0xf7c02f8019140a 0xfbc21e401b8046 0x64502801b0436))) (q (q (w 0x66011805f07be 0x2e44518bdd094d 0x17042e18b130332 0xefc440851d0ee2) (w 0x21e41b184150b32 0x62440a84b501e2 0xac23a81230ffe 0x203a00dc0230166)) (q (w 0x8601187eb0afe 0xeec0ea844b02d5 0x2e425387f90e2e 0x7bc10b80050082) (w 0x2dd42e281770302 0xe441a985a10276 0x6140db854d188a 0x10442f08363082a))))) (q (q (q (q (w 0x2cc00d8a050042 0x17c1ef802b0032 0x292002c02300a6 0x178c42e84930afe) (w 0x143fa8863037e 0xf400a801300a6 0x302002c023002e 0x53c1fe4013802e)) (q (w 0xdec3f7801986ba 0x4c04c82890bc6 0xae400b80150662 0x15aa009c03d000a) (w 0x173c07440038006 0x17c11180030496 0x19741ca80a50bb6 0x1b2c37688ab0dea))) (q (q (w 0x8c05084770de6 0x6fc0bc885c8007 0x29423b800310b6 0xf7c0508395007e) (w 0xe011800105b2 0x10dc1fe8051056d 0x6e230848306ca 0x6c40a800b0045)) (q (w 0x1c08e400b803e 0xd9421b83fd073a 0x1e0058815096a 0x229a00dc483006d) (w 0x62c1dd826100fa 0xae43bf880f0092 0x860118a0500be 0x10dc50480510081)))) (q (q (q (w 0x23f4091802106ca 0x1042010c0230572 0x23cc02483fd02e6 0x9601182b906de) (w 0x216c405801901dd 0x1c00d80250042 0xc00f800b014a 0x1415c80130246)) (q (w 0x541ef803d002e 0x29842f1881e8007 0x131c25f800903a6 0x1542b6867f0992) (w 0xf7c00e80058046 0xc4455b837c800f 0xa4c07a83430ee2 0x1cb43c881850382))) (q (q (w 0x132418c87ff1112 0x129457281c7036a 0x259c21a400b8046 0x1cd418d81b90e16) (w 0xeec36d8645149a 0x28143a681f50a32 0x2c3a5873d0ea6 0xf7c01c8005000e)) (q (w 0x160118003002a 0x401881350ead 0x29e42938318800f 0xae406b84a5074a) (w 0x1c2648637128e 0x1862002c003000a 0x262003c599184a 0x1419885d11406))))))))) (q (q (q (q (q (w 0x280c44540058006 0x2e0008003009e 0x13426381710629 0xfa424784f704fa) (w 0x17c0c786328027 0xdf200bc02303ea 0x1a5c28a801986ee 0x27d433686711272)) (q (w 0x6140dc87210526 0x1e1c265831b06ea 0x16542a881f5002e 0x21543f9822f109a) (w 0xf7c091801306f2 0x146c3c840178046 0x28145c5401b8046 0x6e011857f0036))) (q (q (w 0x166409583f516c9 0x3c409188790076 0xce4263834a803b 0x196c149869906fa) (w 0x6140dc812b0e4e 0x74502831b14f6 0x13241f9801b0996 0x17c28b80f10afe)) (q (w 0x107c023401b8046 0x163c2c18613117e 0x41ef8c6b03e2 0x1a0450840018046) (w 0xdf40178339074e 0x1b6c36c869b0d56 0xf5405c86e10002 0x8c14984ff07da)))) (q (q (q (w 0x1a6400c8c6a8003 0x4329865b1272 0x1d840dc87170526 0x394265831b14d6) (w 0x61c3fc86bd06e2 0x1ffc50284c90946 0x4c00b801b0fee 0x17c09183df00f6)) (q (w 0x1400a80230f72 0x3a000c0030016 0x74c11040178516 0x9f40e68489055a) (w 0x280c26583cd0756 0x298424440198046 0x280c26483df103e 0x5c2b1401b8046))) (q (q (w 0x23bc0f7820d11f6 0x2426c85c10b86 0xae45b186191102 0x5e01181490b32) (w 0x9a4107805105a9 0x3c2dd800904ca 0x1dc4188837d0516 0xae452585c10996)) (q (w 0x13241f98a030022 0x52400685990a2e 0x24bc17a833a8013 0x21b40048c2d001e) (w 0x1a6400b833906ce 0xed4329865b1156 0x16643d5879101d6 0x157c00c88550036))))) (q (q (q (w 0xf7c501807b10de 0x54002805f0246 0x44001800b06f2 0x21e2000c0230002) (w 0xf7c50187ff0312 0x1c32940098046 0xd5c2c482a3185a 0xc5c3c885bb0ee2)) (q (w 0x294c00680f10996 0x5243ff8815035e 0x16b40048a050b32 0x48c1ef8013014a) (w 0x54005802300be 0x1e00080050006 0x14427b8a090081 0xd9421b83fd0376))) (w 0x48c50185e5102a 0x1c00580230572 0x180050002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h81 h92 h106 h110 h114 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4063,(R u1 Z3 1),(R u1 Z3 1)⟩,Z967,(R u101 Z1892 101),Z3220⟩,⟨⟨Z189,Z4157,Z189,Z189⟩,(R u85 Z1167 85),Z2197,Z3545⟩,⟨Z543,Z1500,Z2420,Z3881⟩,⟨Z775,Z1630,(R u101 (R u85 Z2746 85) 101),Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R u37 Z1959 37),Z3268⟩,⟨(R Z352 u69 69),(R u120 Z1218 120),(R u106 Z2260 106),Z3645⟩,⟨Z564,Z1537,(R (R Z2458 u44 44) u46 46),Z3908⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u120 Z2841 120),Z3993⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u92 92),Z2009,Z3335⟩,⟨Z471,(R u121 Z1277 121),(R u110 Z2359 110),Z3733⟩,⟨(R Z615 u92 92),Z1558,Z2630,Z3926⟩,⟨Z816,Z1788,(R u121 Z2939 121),Z4025⟩⟩,⟨⟨⟨Z164,Z4136,Z164,Z164⟩,(R u85 Z1107 85),(R u121 (R u106 Z2093 106) 121),Z3467⟩,⟨Z512,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2387,Z3821⟩,⟨(R u110 Z707 110),Z1588,Z2667,Z3945⟩,⟨Z899,Z1825,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4069,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u101 Z1898 101),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z286,Z4165,Z286,Z286⟩,Z1180,(R Z2220 u123 123),Z3575⟩,⟨Z547,Z1511,Z2426,Z3891⟩,⟨Z780,Z1635,(R u120 Z2795 120),Z3972⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4088 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1015 u28 28),(R u37 Z1971 37),Z3276⟩,⟨Z403,Z1222,(R u106 Z2264 106),Z3656⟩,⟨(R (R Z588 u28 28) u44 44),Z1541,(R u110 Z2476 110),Z3912⟩,⟨Z804,Z1724,Z2852,Z4003⟩⟩,⟨⟨⟨Z139,Z4113,Z139,Z139⟩,(R u85 Z1064 85),Z2026,Z3352⟩,⟨Z491,(R (R Z1309 u25 25) u28 28),(R u110 (R u106 Z2367 106) 110),Z3761⟩,⟨Z622,Z1562,(R Z2645 u123 123),Z3931⟩,⟨Z822,Z1798,(R u121 Z2943 121),Z4031⟩⟩,⟨⟨⟨Z175,(R Z4141 u114 114),Z175,Z175⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3505⟩,⟨Z518,(R (R Z1390 u92 92) u123 123),Z2391,Z3830⟩,⟨Z747,Z1595,Z2681,Z3951⟩,⟨Z926,(R Z1844 u44 44),(R u121 Z3132 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4073,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z983 u81 81),(R u37 Z1906 37),Z3257⟩,⟨(R Z297 u69 69),Z1196,(R u106 Z2251 106),Z3613⟩,⟨Z554,Z1516,Z2431,Z3898⟩,⟨Z784,(R (R Z1654 u92 92) u128 128),Z2823,Z3978⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4098,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1022,(R u101 Z1986 101),Z3319⟩,⟨(R u1 Z411 1),(R u120 Z1226 120),Z2268,Z3665⟩,⟨Z596,Z1545,Z2594,Z3917⟩,⟨Z808,(R u106 Z1753 106),(R u120 Z2892 120),Z4015⟩⟩,⟨⟨⟨Z152,Z4127,Z152,Z152⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2045 120),Z3427⟩,⟨(R u106 Z498 106),(R (R Z1337 u92 92) u122 122),(R u110 (R u106 Z2372 106) 110),Z3783⟩,⟨Z656,Z1572,Z2650,Z3935⟩,⟨Z827,Z1808,(R u58 (R u57 Z2948 57) 58),Z4035⟩⟩,⟨⟨⟨Z180,(R Z4146 u114 114),Z180,Z180⟩,(R u21 Z1133 21),(R u110 (R u106 Z2161 106) 110),Z3512⟩,⟨Z522,(R u21 Z1449 21),Z2401,Z3861⟩,⟨Z756,Z1599,(R u120 Z2692 120),Z3958⟩,⟨Z943,Z1865,(R u121 Z3144 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u81 81),(R u110 (R u101 Z1936 101) 110),(R (R Z3262 u123 123) u128 128)⟩,⟨Z333,Z1214,Z2255,Z3618⟩,⟨Z558,Z1530,Z2443,Z3903⟩,⟨Z790,(R (R Z1658 u92 92) u128 128),(R u120 Z2837 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1036 u92 92),(R u101 Z1996 101),Z3325⟩,⟨Z459,(R u121 Z1265 121),(R u110 (R u101 Z2304 101) 110),Z3719⟩,⟨Z609,Z1553,(R (R Z2618 u49 49) u59 59),Z3922⟩,⟨Z812,Z1770,(R (R u120 Z2907 120) u128 128),Z4020⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,(R u85 Z1103 85),(R u120 Z2053 120),Z3436⟩,⟨Z502,Z1341,Z2382,Z3791⟩,⟨(R Z670 u69 69),Z1584,Z2657,Z3940⟩,⟨Z895,Z1813,(R u58 (R u57 Z2955 57) 58),Z4040⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,(R u85 Z1156 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3519⟩,⟨Z538,(R u85 Z1481 85),Z2415,Z3868⟩,⟨Z769,Z1606,(R u37 (R u21 Z2716 21) 37),Z3963⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R u110 Z3204 110),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4064,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,(R u101 Z1894 101),Z3221⟩,⟨⟨Z190,Z4159,Z190,Z190⟩,(R u85 Z1168 85),Z2203,Z3546⟩,⟨Z544,Z1501,Z2421,Z3883⟩,⟨Z776,(R Z1631 u28 28),(R Z2777 u56 56),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4085,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1011 u28 28),(R u37 Z1961 37),Z3270⟩,⟨Z400,Z1219,(R u106 Z2261 106),Z3649⟩,⟨Z565,Z1538,(R Z2460 u44 44),Z3909⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),(R u120 Z2842 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,Z3337⟩,⟨Z473,(R u121 Z1280 121),(R u110 (R u106 Z2361 106) 110),Z3756⟩,⟨(R Z616 u92 92),Z1559,(R Z2641 u123 123),Z3927⟩,⟨Z817,Z1791,(R u121 Z2940 121),(R Z4026 u114 114)⟩⟩,⟨⟨⟨Z172,Z4138,Z172,Z172⟩,(R u85 Z1108 85),(R u121 (R u106 Z2096 106) 121),Z3488⟩,⟨Z515,(R (R Z1366 u28 28) u59 59),Z2388,Z3823⟩,⟨(R u110 Z710 110),Z1589,(R u120 Z2678 120),Z3946⟩,⟨Z908,(R Z1839 u44 44),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R u101 Z1901 101),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z287,Z4166,Z287,Z287⟩,Z1182,(R Z2221 u123 123),Z3577⟩,⟨Z548,Z1512,Z2427,Z3895⟩,⟨Z781,Z1640,Z2799,(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4089,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R u37 Z1972 37),Z3280⟩,⟨Z404,(R u120 Z1223 120),(R u106 Z2265 106),Z3658⟩,⟨(R (R Z590 u28 28) u44 44),Z1542,(R Z2486 u128 128),Z3913⟩,⟨Z805,Z1728,Z2858,Z4006⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R u85 Z1066 85),Z2029,Z3384⟩,⟨(R u106 Z495 106),Z1319,(R u110 (R u106 Z2368 106) 110),Z3762⟩,⟨Z645,Z1563,(R Z2646 u123 123),(R Z3932 u114 114)⟩,⟨Z823,Z1799,(R u121 Z2944 121),Z4032⟩⟩,⟨⟨⟨Z176,(R Z4142 u114 114),Z176,Z176⟩,Z1129,(R u110 (R u106 Z2144 106) 110),Z3506⟩,⟨Z519,(R (R Z1391 u92 92) u123 123),Z2392,Z3854⟩,⟨Z748,Z1596,Z2682,Z3952⟩,⟨(R (R Z931 u81 81) u114 114),Z1847,(R u121 Z3137 121),Z4050⟩⟩⟩,⟨⟨⟨⟨Z35,Z4074,Z35,Z35⟩,(R Z984 u81 81),(R u37 Z1911 37),(R (R Z3258 u123 123) u128 128)⟩,⟨(R Z298 u69 69),Z1199,(R u106 Z2252 106),Z3614⟩,⟨Z555,Z1519,Z2432,Z3900⟩,⟨Z785,(R (R Z1655 u92 92) u128 128),Z2824,Z3979⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4100,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1027,(R u101 Z1987 101),Z3321⟩,⟨(R u65 Z434 65),(R u120 Z1227 120),Z2269,Z3668⟩,⟨Z598,Z1546,Z2613,Z3918⟩,⟨Z809,(R u106 Z1756 106),(R u120 Z2897 120),Z4017⟩⟩,⟨⟨⟨Z155,Z4128,Z155,Z155⟩,(R u21 Z1078 21),(R u120 Z2047 120),Z3432⟩,⟨Z499,(R (R Z1338 u92 92) u122 122),(R u110 (R u106 Z2373 106) 110),Z3784⟩,⟨Z660,Z1580,Z2651,Z3937⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u58 (R u57 Z2950 57) 58),Z4036⟩⟩,⟨⟨⟨Z181,(R Z4147 u114 114),Z181,Z181⟩,(R u21 Z1142 21),(R (R u106 Z2167 106) u122 122),Z3514⟩,⟨Z528,(R u21 Z1455 21),Z2411,Z3863⟩,⟨Z757,Z1600,Z2693,Z3959⟩,⟨Z944,Z1866,Z3158,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u110 (R u101 Z1939 101) 110),(R Z3263 u123 123)⟩,⟨Z334,(R u120 Z1215 120),Z2256,Z3619⟩,⟨Z559,Z1532,Z2444,Z3904⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),(R u120 Z2838 120),Z3985⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4105,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u92 92),(R u101 Z1997 101),Z3327⟩,⟨Z460,(R u121 Z1268 121),(R u110 (R u101 Z2311 101) 110),Z3721⟩,⟨(R Z612 u92 92),Z1554,(R Z2619 u59 59),Z3923⟩,⟨Z813,Z1773,(R (R u120 Z2909 120) u128 128),Z4021⟩⟩,⟨⟨⟨Z159,(R Z4133 u114 114),Z159,Z159⟩,(R u85 Z1104 85),(R u120 Z2054 120),Z3437⟩,⟨(R u106 Z504 106),Z1358,Z2383,Z3792⟩,⟨Z671,Z1585,Z2661,Z3941⟩,⟨Z896,Z1814,Z3052,Z4041⟩⟩,⟨⟨⟨Z185,Z4152,Z185,Z185⟩,(R u85 Z1157 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3521⟩,⟨Z539,(R u85 Z1484 85),Z2416,Z3873⟩,⟨Z772,Z1615,(R u101 (R u85 Z2736 85) 101),Z3964⟩,⟨Z956,(R u101 Z1889 101),(R (R Z3206 u122 122) u128 128),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u101 Z1895 101),Z3231⟩,⟨⟨Z191,Z4160,Z191,Z191⟩,(R u85 Z1169 85),(R Z2217 u123 123),Z3564⟩,⟨Z545,Z1503,Z2424,Z3885⟩,⟨Z777,(R Z1632 u28 28),(R u120 Z2793 120),Z3969⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1013 u28 28),(R u37 Z1969 37),Z3271⟩,⟨Z401,Z1220,(R u106 Z2262 106),Z3652⟩,⟨(R Z586 u28 28),Z1539,(R (R Z2461 u44 44) u46 46),(R Z3910 u114 114)⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),Z2849,Z3999⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4111,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),Z2016,Z3339⟩,⟨(R Z484 u42 42),(R Z1282 u81 81),(R u110 (R u106 Z2362 106) 110),Z3758⟩,⟨(R Z617 u92 92),Z1560,(R Z2642 u123 123),Z3928⟩,⟨Z820,Z1796,(R u121 Z2941 121),Z4027⟩⟩,⟨⟨⟨Z173,Z4139,Z173,Z173⟩,(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),Z3496⟩,⟨Z516,Z1384,Z2389,Z3824⟩,⟨(R u110 Z713 110),Z1591,(R u120 Z2679 120),Z3948⟩,⟨Z920,(R Z1842 u44 44),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4071 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u101 (R Z1904 u69 69) 101),(R Z3236 u59 59)⟩,⟨⟨Z288,Z4167,Z288,Z288⟩,Z1187,(R Z2222 u123 123),Z3578⟩,⟨Z550,Z1514,Z2428,Z3896⟩,⟨Z782,Z1646,(R Z2804 u114 114),Z3974⟩⟩,⟨⟨⟨Z87,Z4090,Z87,Z87⟩,Z1018,(R u37 Z1974 37),Z3283⟩,⟨Z405,(R u120 Z1224 120),Z2266,Z3660⟩,⟨(R (R Z591 u28 28) u44 44),Z1543,(R (R Z2537 u81 81) u114 114),Z3915⟩,⟨Z806,(R Z1737 u42 42),(R u120 Z2886 120),Z4011⟩⟩,⟨⟨⟨Z149,(R Z4125 u114 114),Z149,Z149⟩,(R u85 Z1068 85),(R u120 Z2043 120),Z3388⟩,⟨Z496,Z1331,(R u110 Z2370 110),Z3763⟩,⟨Z647,Z1566,Z2647,Z3933⟩,⟨Z824,Z1800,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4033⟩⟩,⟨⟨⟨Z177,(R Z4143 u114 114),Z177,Z177⟩,(R u21 Z1130 21),(R u110 (R u106 Z2150 106) 110),Z3508⟩,⟨Z520,(R (R Z1392 u92 92) u123 123),Z2394,Z3858⟩,⟨Z749,Z1597,(R u120 Z2690 120),(R Z3953 u114 114)⟩,⟨(R (R Z932 u81 81) u114 114),Z1848,(R u121 Z3138 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4076,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),(R u110 (R u101 Z1933 101) 110),(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z323 u5 5),(R Z1205 u56 56),(R u106 Z2253 106),Z3616⟩,⟨Z556,Z1527,Z2433,Z3901⟩,⟨Z787,(R Z1656 u128 128),(R Z2829 u56 56),Z3980⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4101,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1031,(R u101 Z1988 101),Z3322⟩,⟨(R u65 Z443 65),(R u120 Z1228 120),Z2274,Z3670⟩,⟨Z600,Z1547,(R (R Z2615 u49 49) u59 59),Z3919⟩,⟨Z810,(R Z1761 u114 114),(R u120 Z2898 120),Z4018⟩⟩,⟨⟨⟨Z156,Z4130,Z156,Z156⟩,(R u21 Z1081 21),(R u120 Z2049 120),Z3433⟩,⟨(R u106 Z500 106),(R Z1339 u122 122),(R u110 (R u106 Z2374 106) 110),Z3787⟩,⟨(R Z668 u69 69),Z1582,Z2655,Z3938⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R u58 (R u57 Z2951 57) 58),Z4037⟩⟩,⟨⟨⟨Z182,Z4148,Z182,Z182⟩,(R u21 Z1144 21),Z2170,Z3515⟩,⟨Z531,(R u85 Z1475 85),Z2413,Z3864⟩,⟨Z758,Z1603,(R Z2697 u114 114),Z3960⟩,⟨Z945,Z1869,(R (R Z3182 u46 46) u61 61),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,Z995,(R u110 (R u101 Z1940 101) 110),Z3265⟩,⟨Z335,Z1216,Z2258,Z3620⟩,⟨Z560,Z1533,(R (R Z2456 u44 44) u46 46),Z3905⟩,⟨Z792,(R u37 (R u1 Z1672 1) 37),(R u120 Z2839 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4106 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u92 92),(R u101 Z1998 101),Z3328⟩,⟨Z462,(R u121 Z1271 121),(R u101 Z2317 101),Z3722⟩,⟨Z613,Z1556,Z2626,Z3924⟩,⟨Z814,Z1774,(R (R u120 Z2910 120) u128 128),Z4022⟩⟩,⟨⟨⟨Z160,Z4134,Z160,Z160⟩,(R u85 Z1105 85),(R u120 Z2056 120),Z3439⟩,⟨(R u106 Z505 106),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2385,Z3816⟩,⟨Z677,Z1586,Z2662,Z3943⟩,⟨Z897,Z1817,(R (R (R Z3077 u28 28) u44 44) u59 59),(R Z4042 u114 114)⟩⟩,⟨⟨⟨Z186,Z4153,Z186,Z186⟩,(R u85 Z1158 85),(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨Z541,(R u85 Z1487 85),Z2417,Z3875⟩,⟨Z773,(R Z1627 u28 28),(R u101 (R u85 Z2742 85) 101),Z3965⟩,⟨Z957,(R u101 Z1890 101),Z3211,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u101 Z1896 101),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z284,Z4161,Z284,Z284⟩,(R u85 Z1170 85),(R Z2219 u123 123),Z3572⟩,⟨Z546,Z1504,Z2425,Z3886⟩,⟨Z778,Z1634,(R u120 Z2794 120),Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4087 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),(R u37 Z1970 37),Z3274⟩,⟨Z402,(R u120 Z1221 120),(R u106 Z2263 106),Z3654⟩,⟨(R Z587 u44 44),Z1540,(R u110 Z2465 110),Z3911⟩,⟨Z797,Z1712,Z2850,(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),Z2022,Z3341⟩,⟨Z488,Z1288,(R u110 (R u106 Z2366 106) 110),Z3760⟩,⟨Z621,Z1561,(R Z2644 u123 123),Z3930⟩,⟨Z821,Z1797,(R u121 Z2942 121),Z4029⟩⟩,⟨⟨⟨Z174,Z4140,Z174,Z174⟩,(R u85 Z1110 85),(R u121 Z2102 121),Z3500⟩,⟨Z517,(R (R Z1389 u92 92) u123 123),Z2390,Z3825⟩,⟨Z718,Z1592,(R u120 Z2680 120),Z3949⟩,⟨Z923,(R Z1843 u44 44),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,Z1905,Z3253⟩,⟨Z289,Z1193,(R u106 Z2250 106),Z3579⟩,⟨Z551,Z1515,Z2430,Z3897⟩,⟨Z783,(R Z1653 u92 92),Z2806,Z3976⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4097,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1019,(R u101 Z1985 101),(R Z3286 u56 56)⟩,⟨(R u1 Z408 1),Z1225,Z2267,Z3663⟩,⟨Z595,Z1544,(R Z2564 u49 49),Z3916⟩,⟨Z807,(R u106 Z1749 106),(R u120 Z2889 120),Z4013⟩⟩,⟨⟨⟨Z150,Z4126,Z150,Z150⟩,(R u85 Z1073 85),Z2044,Z3417⟩,⟨Z497,(R (R Z1336 u92 92) u122 122),(R u110 Z2371 110),Z3764⟩,⟨Z648,Z1571,Z2649,Z3934⟩,⟨Z825,Z1801,(R u58 (R u57 Z2947 57) 58),Z4034⟩⟩,⟨⟨⟨Z178,(R Z4145 u114 114),Z178,Z178⟩,(R u21 Z1131 21),(R u110 (R u106 Z2156 106) 110),Z3510⟩,⟨Z521,(R Z1393 u123 123),Z2399,Z3860⟩,⟨Z753,Z1598,(R u120 Z2691 120),Z3954⟩,⟨Z936,Z1853,(R u121 Z3143 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4077,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z986 u81 81),(R u101 Z1934 101),(R (R Z3260 u123 123) u128 128)⟩,⟨Z331,Z1213,Z2254,Z3617⟩,⟨Z557,Z1529,Z2435,Z3902⟩,⟨Z789,(R (R Z1657 u92 92) u128 128),(R Z2830 u56 56),Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4102,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1034,(R u101 Z1995 101),Z3323⟩,⟨Z455,Z1229,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3716⟩,⟨Z604,Z1550,(R (R Z2616 u49 49) u59 59),Z3920⟩,⟨Z811,Z1765,(R (R u120 Z2906 120) u128 128),Z4019⟩⟩,⟨⟨⟨Z157,Z4131,Z157,Z157⟩,(R u21 Z1085 21),(R u120 Z2051 120),Z3434⟩,⟨(R u106 Z501 106),(R (R Z1340 u92 92) u122 122),(R u110 Z2379 110),Z3789⟩,⟨(R Z669 u69 69),Z1583,Z2656,Z3939⟩,⟨Z883,Z1811,(R u58 (R u57 Z2953 57) 58),Z4038⟩⟩,⟨⟨⟨Z183,Z4149,Z183,Z183⟩,(R u21 Z1145 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3517⟩,⟨Z532,(R u85 Z1478 85),Z2414,Z3866⟩,⟨Z759,Z1605,(R u37 (R u21 Z2710 21) 37),Z3961⟩,⟨Z946,Z1870,(R u110 Z3194 110),(R Z4057 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,Z1958,Z3267⟩,⟨Z346,(R u120 Z1217 120),Z2259,Z3641⟩,⟨Z562,Z1536,(R (R Z2457 u44 44) u46 46),Z3906⟩,⟨Z793,(R u101 (R u65 Z1692 65) 101),(R u120 Z2840 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u92 92),(R u101 Z1999 101),Z3333⟩,⟨Z470,(R u121 Z1274 121),(R u110 (R u106 Z2356 106) 110),Z3724⟩,⟨(R Z614 u92 92),Z1557,Z2627,Z3925⟩,⟨Z815,Z1785,(R (R u120 Z2911 120) u128 128),Z4024⟩⟩,⟨⟨⟨Z161,Z4135,Z161,Z161⟩,(R u85 Z1106 85),(R u120 Z2057 120),Z3465⟩,⟨Z506,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2386,Z3820⟩,⟨(R u110 Z706 110),Z1587,Z2663,Z3944⟩,⟨Z898,Z1818,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,(R u85 Z1166 85),(R (R Z2196 u41 41) u59 59),Z3525⟩,⟨Z542,Z1496,Z2418,Z3880⟩,⟨Z774,(R Z1629 u28 28),(R u101 (R u85 Z2745 85) 101),Z3966⟩,⟨Z959,(R u101 Z1891 101),Z3219,Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
