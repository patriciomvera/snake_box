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
private def s2540566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 57349) (lf 57349)) (lf 1318945) (lf 69823216607263) (lf 140202699612375)) (node (node (lf 84122371432583) (lf 9664552976) (lf 84122371432583) (lf 84122371432583)) (lf 56627600613383) (lf 118211393167559) (lf 15638257833)) (node (node (lf 12013756563) (lf 15033172003) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488437388) (lf 6375989319) (lf 1024053)) (node (node (lf 18143619768341) (lf 876611) (lf 18143619768341) (lf 18143619768341)) (lf 170428463505446) (lf 999917328870719638) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (lf 53330676293661) (lf 140200551768223) (lf 1585337444088922144)) (node (node (lf 7379382255801213173892) (lf 123155503644696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1035927981531660455) (lf 44535120453641) (lf 2056427)) (node (node (lf 10537312403) (lf 15771959336) (lf 10537312403) (lf 10537312403)) (lf 16040452263) (lf 53331750412361) (lf 1711438235534458940)) (node (node (lf 972865490711134356) (lf 138551887888456) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819325083) (lf 16711884953) (lf 3178789))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 869299194305052832) (lf 127558517031076)) (node (node (lf 25840603766799) (lf 117658213859356) (lf 25840603766799) (lf 25840603766799)) (lf 128104984289447) (lf 8560262138234951729288) (lf 13503584176538449985582)) (node (node (lf 47830433718291) (lf 139650057355316) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783057) (lf 14027432081) (lf 70927023841401)) (node (node (lf 981886983952629915) (lf 15772467302) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810909) (lf 1843405) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517413531813) (lf 13758963909) (lf 1071984270166999238)) (node (node (lf 6493974569610265067656) (lf 117658348077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1925307) (lf 5436448837) (lf 15906513073)) (node (node (lf 100615985504407) (lf 117660629778496) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 14564237461) (lf 3293443)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 53332690001951) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (lf 53328528793629) (lf 106115691372719) (lf 122609976598687)) (node (node (lf 110511187370119) (lf 139647641436176) (lf 110511187370119) (lf 110511187370119)) (lf 88859811084653856798556166) (lf 118210990497927) (lf 2040041)) (node (node (lf 15944596496403) (lf 16912449571) (lf 15944596496403) (lf 15944596496403)) (lf 3288719375) (lf 14027448519) (lf 2040040)) (node (node (lf 1261025489527685140) (lf 16643981379) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396149973036613654) (lf 14564384921) (lf 3408153))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 53330676293649) (lf 9371806279240076607646) (lf 15101272225)) (node (node (lf 24740957921293) (lf 136349643374616) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663433) (lf 12101532526851584983048) (lf 1941709)) (node (node (lf 10537345173) (lf 100067638165556) (lf 10537345173) (lf 10537345173)) (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 2089087)) (node (node (lf 1269787) (lf 14362173526) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 136903761928345) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3473785) (lf 2617434119) (lf 2617434119)) (lf 123708011454617) (lf 106115624206496) (lf 61029942616135)) (node (node (lf 87420906365063) (lf 15771861020) (lf 87420906365063) (lf 87420906365063)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 17114718415)) (node (node (lf 30238247673863) (lf 109963377180726) (lf 30238247673863) (lf 30238247673863)) (lf 97318390276241) (lf 15101206673) (lf 70927023808577)) (node (node (lf 85835946946058649289785356) (lf 16643981419) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472891) (lf 16980385949) (lf 3309873))) (node (node (node (lf 40133852209159) (lf 85771570872336) (lf 40133852209159) (lf 40133852209159)) (lf 12148088997) (lf 13490495621) (lf 1071983720075411622)) (node (node (lf 7674638256168252850312) (lf 15771877406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094042157) (lf 1712333) (lf 130857723101360)) (node (node (lf 118209782161559) (lf 15772155968) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 52232641372183) (lf 3482023)) (node (lf 86441664369572614550765582) (lf 35738356244535) (lf 69825364451415) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (lf 35736342749201) (lf 140200686117039) (lf 8265145767599913156766)) (node (node (lf 110510650499205) (lf 92369177608216) (lf 110510650499205) (lf 110510650499205)) (lf 100616656707719) (lf 127007486173319) (lf 16712016073)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 4228243471) (lf 14966972615) (lf 17114833147)) (node (node (lf 88520954929301) (lf 17046683715) (lf 88520954929301) (lf 88520954929301)) (lf 104465887019158) (lf 136903762043081) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 88521357598865) (lf 11806492703664705601568) (lf 15638225061)) (node (node (lf 95117487743109) (lf 10469269532) (lf 95117487743109) (lf 95117487743109)) (lf 10920688686960707141640) (lf 119310502125765) (lf 15906480301)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 15101206735) (lf 1720445434923434046)) (node (node (lf 10404369013426501148690) (lf 139652339056726) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311931) (lf 2056411) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 8265006124671624773776) (lf 581699) (lf 1612349146718330918)) (node (node (lf 113810124972175) (lf 10603487262) (lf 113810124972175) (lf 113810124972175)) (lf 1044931881915941000) (lf 1925325) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 12214689846) (lf 47832447049751) (lf 47832447049751)) (lf 11879686289) (lf 1728659) (lf 70926889394241)) (node (node (lf 10478020867438799912972) (lf 17046683755) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 106115557138589) (lf 16980222109) (lf 3359031))) (node (node (node (lf 40133852209157) (lf 98965710602256) (lf 40133852209157) (lf 40133852209157)) (lf 11611185285) (lf 47834058006599) (lf 57731273269289)) (node (node (lf 1812111379) (lf 11274616867) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 13758931085) (lf 2056403)) (node (node (lf 100615985488007) (lf 13422362691) (lf 100615985488007) (lf 100615985488007)) (lf 103366241173668) (lf 1540282755446259734) (lf 3490055)) (node (lf 122606218043535) (lf 35738356211743) (lf 140202833862875) (lf 3227973)))) (node (node (node (node (lf 106662426886276) (lf 3375457) (lf 106662426886276) (lf 106662426886276)) (lf 35736342732825) (lf 140200551866527) (lf 1843297)) (node (node (lf 92919001391241) (lf 10201096216) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 8486430125394151096454) (lf 909419)) (node (node (lf 86321931657363) (lf 117659019165736) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 14966972559) (lf 17114816699)) (node (node (lf 119307817394325) (lf 126457259802696) (lf 119307817394325) (lf 119307817394325)) (lf 12819341499) (lf 16711950553) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 123705863954577) (lf 106115691421873) (lf 15637979301)) (node (node (lf 918828892453732493) (lf 105563585773596) (lf 918828892453732493) (lf 918828892453732493)) (lf 10920940892388331913224) (lf 119311039013001) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 12080472116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11215908654132681342992) (lf 14027432137) (lf 140204511707326)) (node (node (lf 102815008776339) (lf 136354475212896) (lf 102815008776339) (lf 102815008776339)) (lf 35738221912093) (lf 1843419) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 1351717) (lf 1859779) (lf 131407277777095)) (node (node (lf 113811198828687) (lf 105563719991326) (lf 113811198828687) (lf 113811198828687)) (lf 1532077) (lf 1794243) (lf 16040960233)) (node (node (lf 87421443301523) (lf 139650191573046) (lf 87421443301523) (lf 87421443301523)) (lf 12953460881) (lf 1777875) (lf 3195139)) (node (node (lf 10537361549) (lf 139654889193596) (lf 10537361549) (lf 10537361549)) (lf 139101174472861) (lf 69825498701915) (lf 3506487))) (node (node (node (lf 40134926082057) (lf 13087408144) (lf 40134926082057) (lf 40134926082057)) (lf 30239724216359) (lf 56629748359175) (lf 15638257865)) (node (node (lf 12013707411) (lf 548899) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 1695823) (lf 1728691)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 999917878962176198) (lf 3211535)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 123710025162911) (lf 3375433))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (lf 18144022470681) (lf 106115691405495) (lf 122610245099679)) (node (node (lf 92918464454791) (lf 15771762704) (lf 92918464454791) (lf 92918464454791)) (lf 56628540203047) (lf 127007486189767) (lf 136904835915977)) (node (node (lf 14161240211) (lf 15435874339) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 7449731143) (lf 2039929)) (node (node (lf 13745439023113) (lf 1925187) (lf 13745439023113) (lf 13745439023113)) (lf 170428463505430) (lf 15101272279) (lf 3227927))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (lf 35736342700049) (lf 7084410014100092207262) (lf 12987084341976450596896)) (node (node (lf 7379454313395251101828) (lf 126454038577176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1035923583082487942) (lf 57729796874249) (lf 1941613)) (node (node (lf 12147925139) (lf 136350717116456) (lf 12147925139) (lf 12147925139)) (lf 12819226767) (lf 53331750395977) (lf 139105067180221)) (node (node (lf 972861642219094152) (lf 139651399532616) (lf 972861642219094152) (lf 972861642219094152)) (lf 16845889723) (lf 136904298930377) (lf 3309861))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (lf 123708011454621) (lf 106115624304816) (lf 129757540286628)) (node (node (lf 43432789811215) (lf 123155772080156) (lf 43432789811215) (lf 43432789811215)) (lf 97318121808009) (lf 8560262142083443769480) (lf 17114718439)) (node (node (lf 17044108140551) (lf 105565330604086) (lf 17044108140551) (lf 17044108140551)) (lf 12953460911) (lf 15101206729) (lf 70927023841377)) (node (node (lf 981886983818403986) (lf 136354877866086) (lf 981886983818403986) (lf 981886983818403986)) (lf 95509714816837451367415836) (lf 2072801) (lf 3457327))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 13758963909) (lf 1071984270166999206)) (node (node (lf 7674566190327676371080) (lf 123155906297886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 128655344124076) (lf 7315529805) (lf 130857723298000)) (node (node (lf 118208171548823) (lf 123158187999296) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 1613973) (lf 3326211)) (node (lf 1302559) (lf 9298023808194401632412) (lf 69825498701903) (lf 3408193)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 18144022437905) (lf 106115691372703) (lf 140202699579551)) (node (node (lf 110512261111943) (lf 85772107743256) (lf 110512261111943) (lf 110512261111943)) (lf 100617059377319) (lf 127007083520135) (lf 1908937)) (node (node (lf 29138736029715) (lf 17046683683) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 14966989007) (lf 2040024)) (node (node (lf 1261021641035644936) (lf 16644595832) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 100617327796375) (lf 123709622509769) (lf 3424537))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (lf 88521357631641) (lf 1581121) (lf 1013431976446263456)) (node (node (lf 42333143965709) (lf 138548666662936) (lf 42333143965709) (lf 42333143965709)) (lf 57727649128487) (lf 12101532530700077023240) (lf 1941677)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 123709085573321) (lf 70927023726655)) (node (node (lf 17044376608787) (lf 15772336214) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 9150593986187843141784) (lf 3375401))) (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (lf 123708011454609) (lf 106115489988768) (lf 61029942616103)) (node (node (lf 96216999387271) (lf 136349911810076) (lf 96216999387271) (lf 96216999387271)) (lf 8560081976655523119240) (lf 1695949) (lf 17114718383)) (node (node (lf 47830433718279) (lf 117659958689846) (lf 47830433718279) (lf 47830433718279)) (lf 11879686313) (lf 8265082710607389065360) (lf 70927023611969)) (node (node (lf 10477894764999764770828) (lf 16644923512) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 103916399665309) (lf 2072781) (lf 3391797))) (node (node (node (lf 40134925950983) (lf 86871082516496) (lf 40134925950983) (lf 40134925950983)) (lf 11342749829) (lf 1679557) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 136350046027806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702989) (lf 15906513101) (lf 130857454665904)) (node (node (lf 100615985488019) (lf 136352327729216) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674136010772) (lf 188022797295686) (lf 3514795)) (node (lf 88521357615255) (lf 35738356244511) (lf 69825364418639) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (lf 53328528793617) (lf 140200686117023) (lf 9371954918371161194654)) (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 127008023044231) (lf 16712016041)) (node (node (lf 29138736029701) (lf 11274838056) (lf 29138736029701) (lf 29138736029701)) (lf 7449600047) (lf 16040714439) (lf 16980599003)) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (lf 100617260679318) (lf 119311441666201) (lf 3326235))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (lf 106113677910169) (lf 96718788228421268288176160) (lf 15906660517)) (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929636) (lf 119311039013063) (lf 16980484301)) (node (node (lf 10537312389) (lf 117659824472116) (lf 10537312389) (lf 10537312389)) (lf 35737416605713) (lf 123709085573265) (lf 1720445434923302974)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 1794203) (lf 3506473))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (lf 8265006124671490523280) (lf 1614019) (lf 1612345848116068390)) (node (node (lf 113811198713999) (lf 92369580261406) (lf 113811198713999) (lf 113811198713999)) (lf 385059) (lf 1695939) (lf 131407143362735)) (node (node (lf 47832446984199) (lf 15772074038) (lf 47832446984199) (lf 47832446984199)) (lf 106114751733905) (lf 14698602707) (lf 70926620958785)) (node (node (lf 88521223397517) (lf 17047576702) (lf 88521223397517) (lf 88521223397517)) (lf 139101174472885) (lf 1135030266031079580) (lf 3408183))) (node (node (node (lf 22541666230281) (lf 100065222246416) (lf 22541666230281) (lf 22541666230281)) (lf 12148056197) (lf 56630151028807) (lf 66527500509225)) (node (node (lf 1812127763) (lf 12080021539) (lf 1812127763) (lf 1812127763)) (lf 11879686285) (lf 1941709) (lf 2056371)) (node (node (lf 118208171532423) (lf 13423370312) (lf 118208171532423) (lf 118208171532423)) (lf 103366241173652) (lf 1540282755446259734) (lf 3178761)) (node (lf 122608365592727) (lf 69823350956087) (lf 123710025195679) (lf 3293509)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 53328528777241) (lf 105015642808479) (lf 53332689952801)) (node (node (lf 110511187435657) (lf 13087473688) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427527) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 99516071190675) (lf 123156577386536) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 16040714383) (lf 16846119099)) (node (node (lf 119307817394313) (lf 13422649416) (lf 119307817394313) (lf 119307817394313)) (lf 12685107379) (lf 15101272217) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 123708011454623) (lf 106115691421857) (lf 15906414757)) (node (node (lf 918828892453707908) (lf 10469531676) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318121824421) (lf 8560262142083443769540) (lf 69826438291535)) (node (node (lf 1237015) (lf 15772057652) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 114912724066449) (lf 140204511576254)) (node (node (lf 120407194820755) (lf 138553498501216) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311917) (lf 16980386011) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 29140078370853) (lf 1613893) (lf 131407277777063)) (node (node (lf 927837191354310790) (lf 10603749406) (lf 927837191354310790) (lf 927837191354310790)) (lf 1925293) (lf 1925339) (lf 16040960209)) (node (node (lf 100615582834835) (lf 12885450816) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 14564352197) (lf 3227907)) (node (lf 12684861595) (lf 103915996946589) (lf 53332690034719) (lf 3522871))) (node (node (node (lf 79790579942186610048679940) (lf 109960827043856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628003282983) (lf 56630687948871) (lf 15638257833)) (node (node (lf 10403111059) (lf 1597475) (lf 10403111059) (lf 10403111059)) (lf 12684992653) (lf 5436465223) (lf 137454121795762)) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 999917878962176150) (lf 3293455)) (node (lf 8191210140627843104910) (lf 69823216705591) (lf 140202833862863) (lf 3424585))))) (node (node (node (node (node (lf 286727) (lf 3244363) (lf 286727) (lf 286727)) (lf 18144022470673) (lf 106115691405471) (lf 140202699612319)) (node (node (lf 110510650499207) (lf 136349106503696) (lf 110510650499207) (lf 110510650499207)) (lf 56628540137479) (lf 113812943986823) (lf 136904835915945)) (node (node (lf 7748434236364146507923) (lf 1925155) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 5302181903) (lf 206716776947816)) (node (node (lf 10330320810210796666888) (lf 1597547) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170427993604118) (lf 14564384969) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (lf 53328528744465) (lf 9371810785588751548590) (lf 1585337444088807456)) (node (node (lf 7379454317793297612932) (lf 10201423896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1035927981531652230) (lf 12101532530700077023300) (lf 1639370194860736556)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 53331750395921) (lf 16980484285)) (node (node (lf 972865490711134344) (lf 123159664394326) (lf 972865490711134344) (lf 972865490711134344)) (lf 12550824091) (lf 123709622395033) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (lf 106113677861009) (lf 106115624304800) (lf 129757942939812)) (node (node (lf 9961593105863934074886) (lf 126454307012636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 128104984289417) (lf 8560262142083443753096) (lf 16040911055)) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (lf 11879702673) (lf 123709085524113) (lf 70927023841345)) (node (node (lf 981886983952621714) (lf 138553901154406) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187765) (lf 1843357) (lf 3178801))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 13745036271623) (lf 13745036271623)) (lf 11611218085) (lf 1646789) (lf 1044962122311188646)) (node (node (lf 7674638247921714299016) (lf 126454441230366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1417261) (lf 5436448781) (lf 130857723297968)) (node (node (lf 100615582834823) (lf 126456722931776) (lf 100615582834823) (lf 100615582834823)) (lf 12282388627) (lf 118761350267028) (lf 3350935)) (node (lf 86441664369572614550798358) (lf 9298010295745849426076) (lf 53332689936415) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (lf 35736342749209) (lf 140200686117047) (lf 140202699514015)) (node (node (lf 84122371432581) (lf 86871619387416) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196615) (lf 127008023109831) (lf 1908905)) (node (node (lf 29139004465171) (lf 98967321215016) (lf 29139004465171) (lf 29139004465171)) (lf 3154436111) (lf 16040730831) (lf 16712007896)) (node (node (lf 1261025489527685128) (lf 16912449603) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015642742935) (lf 136904298930391) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 88521357631633) (lf 11806208975238779502624) (lf 1892579)) (node (node (lf 9887797121270329483268) (lf 139648178307096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727112241161) (lf 12101532530700077006856) (lf 16980484301)) (node (node (lf 10268876933) (lf 12080144436) (lf 10268876933) (lf 10268876933)) (lf 35737416622121) (lf 14027448521) (lf 70927023595583)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 1827035) (lf 3408169))) (node (node (node (lf 79187223900077411688054791) (lf 3539321) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7084274890716363292816) (lf 1597507) (lf 61029808136231)) (node (node (lf 113809185431687) (lf 138548935098396) (lf 113809185431687) (lf 113809185431687)) (lf 1044928033423917192) (lf 1679555) (lf 16040714415)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 1761491) (lf 70926889590881)) (node (node (lf 10478020867438799962132) (lf 16912449643) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139100906021045) (lf 1679517) (lf 3424565))) (node (node (node (lf 13745036271621) (lf 9663963152) (lf 13745036271621) (lf 13745036271621)) (lf 99517413499013) (lf 1613957) (lf 66527500755017)) (node (node (lf 1204243) (lf 138549069316126) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 14027432077) (lf 129757943038128)) (node (node (lf 118208171532435) (lf 138551351017536) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995749) (lf 188022797295638) (lf 3547567)) (node (lf 105014166282391) (lf 69823350956091) (lf 69825364418591) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (lf 53330676293663) (lf 105015911309471) (lf 9371954918371161129118)) (node (node (lf 110511187370117) (lf 100065759117336) (lf 110511187370117) (lf 110511187370117)) (lf 127004935774343) (lf 8486466157489772093634) (lf 15638012073)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (lf 91277957943850287122137102) (lf 13893165199) (lf 16980598971)) (node (node (lf 119307817394327) (lf 117661166649416) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 136903762043033) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (lf 123705863954585) (lf 11806492703664705503264) (lf 15906709701)) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 10920940888539839889416) (lf 119310502125705) (lf 16980484269)) (node (node (lf 12147990677) (lf 123157382692916) (lf 12147990677) (lf 12147990677)) (lf 35737416572945) (lf 14027448465) (lf 14093889002892771967038)) (node (node (lf 102815008792731) (lf 15033262176) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 16846151899) (lf 3522857))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (lf 303139) (lf 1630403) (lf 13208364209916567142438)) (node (node (lf 96217938911367) (lf 98966650126366) (lf 96217938911367) (lf 96217938911367)) (lf 10994736881380318609442) (lf 1794255) (lf 140203773255855)) (node (node (lf 84023517438318590189256710) (lf 136351656640566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460905) (lf 14430134419) (lf 3162371)) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (lf 106115557073053) (lf 1826911) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 105562780467216) (lf 40133852274697) (lf 40133852274697)) (lf 810742502202318980) (lf 56630687899719) (lf 1908967)) (node (node (lf 10134659219) (lf 12214255651) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 1679501) (lf 1859795)) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (lf 99517749035156) (lf 122610110881943) (lf 3211529)) (node (lf 7010483411371519295630) (lf 35738356146207) (lf 123710025162959) (lf 3342661)))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (lf 35736342732817) (lf 140200551833775) (lf 1585337444088922192)) (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298439) (lf 1646665) (lf 1958123)) (node (node (lf 10268876947) (lf 126455112319016) (lf 10268876947) (lf 10268876947)) (lf 12819226791) (lf 8781650092566125265038) (lf 9372081034554964132026)) (node (node (lf 720660063086346376) (lf 15772221512) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685107355) (lf 16711885001) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 88521223381137) (lf 106115691323553) (lf 129757943185604)) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (lf 92919941079177) (lf 7969930299079227113608) (lf 69826438291503)) (node (node (lf 17044108140563) (lf 136351522422836) (lf 17044108140563) (lf 17044108140563)) (lf 97318524493969) (lf 15101206733) (lf 140203706269886)) (node (node (lf 120409073901723) (lf 139653010145376) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311901) (lf 2072795) (lf 3260715))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 29139809902597) (lf 42336097181701) (lf 128108608413863)) (node (node (lf 44533509398543) (lf 13087522846) (lf 44533509398543) (lf 44533509398543)) (lf 1532079) (lf 1053962173398220994) (lf 16040960177)) (node (node (lf 118207768879251) (lf 13087801408) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 1777861) (lf 3252619)) (node (lf 12684894365) (lf 139100905971885) (lf 53332690001999) (lf 3277117))) (node (node (node (lf 79791760533807327459983364) (lf 117657408552976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239321546759) (lf 56630687883271) (lf 16712016103)) (node (node (lf 12013723795) (lf 13422362659) (lf 12013723795) (lf 12013723795)) (lf 15906349229) (lf 6376005711) (lf 1024121)) (node (node (lf 7896026205551422750854) (lf 15435874371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 972895731106496662) (lf 3522833)) (node (lf 8191210140627843072142) (lf 69823216672815) (lf 123710025097375) (lf 3457353))))) (node (node (node (node (node (lf 548871) (lf 3293515) (lf 548871) (lf 548871)) (lf 35736342749213) (lf 140200686117051) (lf 140202699579599)) (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 88858040197222780681601030) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 7449862223) (lf 16712007896)) (node (node (lf 10330320810210796666888) (lf 1925315) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036613654) (lf 16711885015) (lf 3375385))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (lf 53330676293657) (lf 9371810785588751483038) (lf 15101321377)) (node (node (lf 1155085) (lf 15771828248) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 12101424440460528091144) (lf 2072813)) (node (node (lf 99516339658901) (lf 139649252048936) (lf 99516339658901) (lf 99516339658901)) (lf 16040452239) (lf 53331750363153) (lf 139105000063164)) (node (node (lf 972865490711117960) (lf 126458199326806) (lf 972865490711117960) (lf 972865490711117960)) (lf 16845856923) (lf 136904298930329) (lf 3227943))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (lf 123705863905425) (lf 869299194305052832) (lf 1892455)) (node (node (lf 9961593105864873598982) (lf 10469859356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 792726454291169416) (lf 647235) (lf 16040911023)) (node (node (lf 47830836387863) (lf 13087719478) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 14027399313) (lf 70927023808609)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 16980385997) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 83572547584016) (lf 22541666164743) (lf 22541666164743)) (lf 99517145063557) (lf 13490495621) (lf 1071984270166769830)) (node (node (lf 7674638256168252850316) (lf 10604077086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703013) (lf 7315497029) (lf 1071986469257216176)) (node (node (lf 118207768879239) (lf 12885778496) (lf 118207768879239) (lf 118207768879239)) (lf 837769598330101906) (lf 1761367) (lf 3449251)) (node (lf 86441664369572614550798350) (lf 1564735) (lf 69825498701855) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (lf 53328528793625) (lf 106115691307167) (lf 9371954918371161194702)) (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 118211393151111) (lf 15638012073)) (node (node (lf 15944596496389) (lf 100066832859176) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 14027448463) (lf 16712007896)) (node (node (lf 1261025489527668744) (lf 16913031292) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104465887019174) (lf 123709622509721) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 106113677910173) (lf 11806492703664705601584) (lf 15638225093)) (node (node (lf 86321394720901) (lf 86871887822876) (lf 86321394720901) (lf 86321394720901)) (lf 57727649128457) (lf 114912455614661) (lf 16980484269)) (node (node (lf 12147957909) (lf 13087703092) (lf 12147957909) (lf 12147957909)) (lf 35737416622097) (lf 114912858284177) (lf 1720445434923434078)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026781) (lf 1794259) (lf 3424553))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 8264866511433774596240) (lf 565315) (lf 1612349146718330950)) (node (node (lf 96217938927759) (lf 139648446742556) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915957384) (lf 1794253) (lf 140203773452495)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 12953460909) (lf 1794259) (lf 70926889590849)) (node (node (lf 10478020867438799962124) (lf 16913358972) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 106115557138605) (lf 2072733) (lf 3522869))) (node (node (node (lf 22541666164741) (lf 92368640737296) (lf 22541666164741) (lf 22541666164741)) (lf 12148121765) (lf 1630279) (lf 66527500754985)) (node (node (lf 1543675923) (lf 139648580960286) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 1679557) (lf 2056419)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 188022327394326) (lf 3383707)) (node (lf 105014032031887) (lf 35738356211759) (lf 123710025195735) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 18143888220177) (lf 140200551866551) (lf 9371954918370892693662)) (node (node (lf 110512261111941) (lf 105563317338136) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360903) (lf 7896134315035445444742) (lf 893035)) (node (node (lf 10182836931262867980292) (lf 109962437656616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879702695) (lf 16040845519) (lf 17114816731)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 855784546461073558) (lf 15101272265) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 106113677910161) (lf 11806492703664571285536) (lf 15906709669)) (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331929608) (lf 119311039013061) (lf 15906480301)) (node (node (lf 12147925125) (lf 126455917625396) (lf 12147925125) (lf 12147925125)) (lf 11215841098488869093392) (lf 123709085556937) (lf 140204511707358)) (node (node (lf 120407194837147) (lf 15772418144) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 14967070875) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (lf 319523) (lf 1728707) (lf 1612349146650951718)) (node (node (lf 113810124955783) (lf 100066161770526) (lf 113810124955783) (lf 113810124955783)) (lf 1433773) (lf 1925327) (lf 9372022478413690945710)) (node (node (lf 84023517546408279781031942) (lf 138550679928886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879653521) (lf 14698569875) (lf 3187075)) (node (node (lf 103914386186381) (lf 139654620758136) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472877) (lf 53332690034775) (lf 3473719))) (node (node (node (lf 40134926016521) (lf 9664225296) (lf 40134926016521) (lf 40134926016521)) (lf 1368103) (lf 47833655336967) (lf 16712016103)) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 15906480269) (lf 1859763)) (node (node (lf 118209782145159) (lf 14362894422) (lf 118209782145159) (lf 118209782145159)) (lf 846776247694688404) (lf 119311441649815) (lf 3178765)) (node (lf 8191075032088930599054) (lf 69823350956079) (lf 140202833862871) (lf 3293511)))) (node (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (lf 53328528777233) (lf 140200551833759) (lf 1585320401457250336)) (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 819750800968704134) (lf 57729796874311) (lf 1925347)) (node (node (lf 99516339626131) (lf 11275165736) (lf 99516339626131) (lf 99516339626131)) (lf 11745419407) (lf 1712209) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 136352864600136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16845873339) (lf 14564270233) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677893785) (lf 106115557105825) (lf 129757943185572)) (node (node (lf 17043571204103) (lf 109961632350236) (lf 17043571204103) (lf 17043571204103)) (lf 97318121824393) (lf 8560226109437932765320) (lf 13503516619794991923246)) (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 11879702697) (lf 123709085556881) (lf 1148555359906676926)) (node (node (lf 981871590655615122) (lf 15435915366) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661785629) (lf 1794205) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 10773132750418740527108) (lf 1459208065340948484) (lf 131407143297191)) (node (node (lf 82209907356971112272592904) (lf 109961766567966) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1925295) (lf 1679437) (lf 15906709681)) (node (node (lf 87421443301511) (lf 109964048269376) (lf 87421443301511) (lf 87421443301511)) (lf 12550840499) (lf 1777813) (lf 3260675)) (node (lf 10537312397) (lf 139100905971869) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 123154966773776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540153895) (lf 98531217785703672605851654) (lf 15638257865)) (node (node (lf 14161207443) (lf 14362001443) (lf 14161207443) (lf 14161207443)) (lf 15906218125) (lf 7449747535) (lf 991285)) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (lf 1396149973036613654) (lf 999917878962077846) (lf 3227925)) (node (lf 8191210140077751713934) (lf 69823216672799) (lf 140202833862815) (lf 3490121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x81c4edc3f10861 0x277e23a856a93bb 0x20724f0c5cf1195 0x18844f1c78b108e) (w 0x9b41ed837893cb 0xd741c8426d8262 0x4c4133837893cf 0x27ae1ff873293d3)) (q (w 0x101e203841105c5 0x1e1c3b7880d0ae1 0x27be2f089ed831a 0xdca4f8c5e10ae1) (w 0x181c2bc49f387a2 0x27de42f880c93eb 0x12a42b889f98ff2 0x194a4fdc4750ce2))) (q (q (w 0x1da640887691056 0x11d4338827f0ae2 0x27fe42f87d093fb 0x280e1c18a018f0e) (w 0x1d0c4f54a058312 0x215c42a49eb8bce 0xff413c838090ab 0x281e37b866284f3)) (q (w 0x392504c14d0311 0x33626e80bb019a 0x1e1a505c6f10e6d 0x283e2b68a0d93ee) (w 0x1cca508c075031a 0x1d9e407876710c2 0x2172509c1510705 0x57c00c4a1590be)))) (q (q (q (w 0x5442b74a1782b2 0x286e3b3856c9433 0x15fa50ec1510bda 0x159250fc5f50902) (w 0x27c2510c13708ce 0x1a9c49f49f1828e 0x28961e987269447 0x26ec4b6823b11d9)) (q (w 0x101420782e2944f 0x28ae11981a49453 0x28b64b5859d12bd 0x28be2d0859f133d) (w 0x28bc454859d1139 0x119413486449463 0x1e5e42b87969467 0x217451ac85f1031))) (q (q (w 0x188a51cc623146f 0x1d243994a3b8ea6 0x1f3642387cc947b 0x182c51fc4130e75) (w 0x20ac41e88109483 0x291620f83909487 0x18f2523c8190c3d 0x292e2328a498d4e)) (q (w 0x2032526c59f12bd 0x293e2b58a35946a 0x1fa4410c8231041 0x294e243857c94a3) (w 0x1c9a52ac76b10c5 0x12242bf4a578e22 0x296e2cf894894b3 0x1f8252ec3f30e65))))) (q (q (q (q (w 0x27fc3f04a5f90be 0x7d2531c38114c3 0x1a443874a658456 0x29a609788b494cf) (w 0xe02535c34705c5 0x112a186c311061a 0x1f441c0431186aa 0x29be097893c94db)) (q (w 0x2502538c6f30e4d 0x205c4034a73825e 0x29d616a84c90f7e 0x267a53bc6cb05c5) (w 0xa441c94a798e16 0x29f61b0837294f7 0xd542214a7f8246 0x2a0e24480189503))) (q (q (w 0x2a1611984130891 0x1f0616a87650f81 0x2a1e20582910729 0xf4c13084070885) (w 0x1e0e41f87829513 0x10d2534c12914d1 0xb8a545c62314a2 0x215c3e54a8d85de)) (q (w 0x262e4c58018951f 0xdca548c3650031 0x2a5609a8a9387be 0xb8a54bc28b0729) (w 0x297c42e4417882e 0x1154541485d886a 0x2116423884494bf 0x217c4134a838fca)))) (q (q (q (w 0x2a6e37c83929533 0xb5254ec6a70dc9 0x17fc31547bf8f7e 0x144c36b4a9f846a) (w 0x122c54883929543 0x9a41654a918526 0x1abc1a586ec9547 0x1dbc406856c954b)) (q (w 0x188c553c819101b 0x8fc09381a69553 0x237646e80189557 0x2ab60b1816702ba) (w 0x2ab44bb8a1711c1 0x2abe1ae8a92942f 0xb3a554c5df1551 0x112a558c69506aa))) (q (q (w 0x10c2559c23f07b2 0x11b42b24ab594c2 0xdfe530837e956f 0xe0255cc3f30701) (w 0x1f9255dc3f3156a 0x183a55ec7af108e 0x119432045b78b6e 0x2b0638d86fa957f)) (q (w 0x2232561c59d0e19 0x204c2b54ac5842a 0xe04563c7d90ed6 0x203a564c3f30bbe) (w 0x2b2e430880f908e 0x854566c3f90869 0x1fee42387fa959f 0x2b4e2558ad1903a)))))) (q (q (q (q (q (w 0x1c4439b4ad58c46 0x218442387d495af 0x2b6639983810fab 0xb8a56dc07710cd) (w 0x211c3d74add87ba 0x2b761e68adc8f5f 0x1c2256fc35d06e9 0x177c2b5465d8cba)) (q (w 0x1ace359863c95c3 0x1cca571c3f30869 0xe842124ae5946e 0x1d8a212c1fd03ee) (w 0xd8408247638eca 0x1ddc42788028ecb 0xbdc17147778992 0x279c1ba8373082a))) (q (q (w 0x208c4094ae786ba 0x29f2575c7d915d3 0xd8c1714a7d823e 0x2bbe201844495db) (w 0x204c3b587d90701 0x188452884308ed7 0x293e527862095e3 0x18f2579c7510c41)) (q (w 0x1ac426e4af58d52 0x115437586e50a12 0x1bac17a86e295ef 0x2bee51a862095f3) (w 0xb8a57ec5870e0d 0x2bac1c24aff8e32 0x2c0e28486ea9603 0x18824f7c14713dd)))) (q (q (q (w 0x208c3ff4b059032 0xadc25587b30fff 0x1e463b68790960f 0x112c22483d51451) (w 0x4ec0c64b09845e 0x2c3628f86249617 0x1d6e3ae875b0015 0x110a3aec76f14d9)) (q (w 0x1b8a536c31d062e 0x27940c74b0f8a96 0x2c460da81f893cb 0x2b02589c0730319) (w 0x2bb41c84b158aa6 0xd741b84b178532 0x1ed63b687b49633 0xe043edc76d0fb5))) (q (q (w 0x189456884a69637 0x2c7e14782e2963b 0x2c623b6c76d0f9d 0x2b4431247cf84de) (w 0x2c762938b1c9643 0x12a23ddc7bb05a9 0x20142644b2380f2 0x2c961e282e2900b)) (q (w 0x2c9e1ed83cb05c5 0x1e22594c6a70c7d 0x9d23e5c7cb10ae 0xbdc1b9485785ee) (w 0x1ff641e87fc9657 0x4041b34b2d8f1a 0x1e403a886e965f 0x2cce4f186249663))))) (q (q (q (q (w 0x1ad431f4b35831e 0x2ce60a28386966f 0x2cee113821b1171 0x2a59eca010319) (w 0x2ce23aac7570eaa 0x2c042b7475787fe 0x1ec641e87b0967f 0x28342b74b418f1a)) (q (w 0x204c52a872e9687 0x2d1610d86209027 0x188257fc6a115fd 0x1cc43e4b478baa) (w 0x2d2e0a4818c9693 0x27ba5a6c2370881 0x211c3c549ef841e 0xe1a5a7c7e50f17))) (q (q (w 0x2bec5704b5187e2 0x1c4439c4b538bbe 0x2d5e0a388d696ab 0x19025acc071031d) (w 0x18ec3734b5b88da 0x2d7e03c818c96bb 0x2d8617e839f07c5 0x63a5b1c41f0e7d)) (q (w 0x1f441c24b658226 0x2cc073476f8ede 0x15c451a862296cf 0x2cb6596818c96d3) (w 0x7f25b5c35101cd 0xcac3734b6d8816 0x2dc60d9810496df 0x15441b28b738242)))) (q (q (q (w 0x2dde20c873e96eb 0x1c325bcca510c49 0x217c3d54b7b8b42 0x28723e8c7d110bf) (w 0x3dc0fb4a1d87fe 0x2dfe1f8838096fb 0x1bea5c0c54d0af5 0x3825c1c3a7074a)) (q (w 0x1c645bb4b85863e 0x2e1e19a843696ef 0xf8a592c3cf1649 0xdfc21a4b8985ee) (w 0x2e2e2c6870686ff 0x10da5c6c54d0ac9 0x1cca5c7c3bd0432 0x1b925c8c5ed07f2))) (q (q (w 0x2ce2275c6eb09d6 0x36a59cc145167a 0x2d040c740db863e 0x2e5603c82b69727) (w 0x2e5e23a85ed0ae1 0x112422283411649 0x2e6e34487089733 0x1114225834d080d)) (q (w 0x2e7e1a18448973b 0x29d25d0c0cf01d1 0x1c2a5d1c1ad035e 0x29543994ba58b32) (w 0x19f43844a558f1e 0x3c006817a974f 0x2eae36882e29753 0x2e325d6c5f50af1))))))) (q (q (q (q (q (q (w 0x15542be4baf8b06 0x5bc4c54bb182de 0x112c17783789767 0x10342fb873a976b) (w 0x1e4039887a976f 0xf4c4e78b249773 0xf1c1ea82e29777 0x2efe2ff873a977b)) (q (w 0x112a5e0c34f05c5 0x17c1c94bc3869e 0x1af453a4bc580ba 0x168c5334bc78d76) (w 0x2f2633e870e8b47 0xa8a4fcc9f90951 0x1be454d8391063a 0x2f362d981c29797))) (q (q (w 0xdd25e7c0530349 0x2f4609581a7005e 0x112422584091779 0xb8c5de8aee97a7) (w 0x2bbe5e9834f0686 0x2f0a5dec3431649 0xd3c5144bc3879e 0x20aa5e9c4450896)) (q (w 0x14c4315482b907a 0x2f5e2fc862a97ab 0x2f6629885f50c55 0xa8a413c85f104d) (w 0xe3c1c8831702ca 0x2f6e237866890bf 0xf9c3994bdd8d72 0x1ce432d838e97bf)))) (q (q (q (w 0x17b4476465b881a 0x2e225f0c9af13b2 0x2e261ba83730732 0x28a45f1c3170891) (w 0x28a25f2c3cf164a 0x2f9e222844b069a 0xd045f4c0cf0651 0xf3c5928be51452)) (q (w 0x10245e04be597ce 0x2f06222844b0806 0x194a5f5c299071d 0x6d41d44bed88de) (w 0x2b2e565856c97df 0x3a25f8c40d071d 0x2e025f9c24b069a 0xbc1bc4bf58b06))) (q (q (w 0x19bc4cc4bf7805a 0x1a9c3934bf98ce6 0x2a3618c8a8c97f7 0x2ed25fec0550cc9) (w 0xd7c5464bb5879e 0x2ffe225837306f2 0x1ce2600c12f0ac9 0x101c5cf4c038dde)) (q (w 0x301e37b8370980b 0xdd2604c6c30e6d 0x15346004c0b8dee 0x303e18d8738981b) (w 0x304634585430dd5 0x2a609c4f70175 0x2a45d147638ec6 0x2a610281cd03a2))))) (q (q (q (q (w 0x1992102c27f1385 0x12b25d1c62d0cea 0x2f8c1c74c1580ee 0x14c1c94c178812) (w 0x306e14e83929833 0x112c22484091649 0x307e06781fc983b 0xa8a213c399084d)) (q (w 0x1ce41c786cb0d86 0x105e20e84169843 0xdd2611c2dd07c5 0xc841c74c2584e6) (w 0x1c4420e8739184f 0x279c18e83929853 0x279c2138c2b86ba 0x2cae5958374884f))) (q (q (w 0x5f2616c5f70af5 0x1faa617c00f001a 0x105c4f347eb8fda 0x30ce23a86529863) (w 0x30d62f68acb1721 0x2b9c2134c378e8a 0x109e1ae83731856 0x2b7261cc40d13cd)) (q (w 0x1ce2614c35d1852 0x11942b24c3b95fe 0x14c02b80e0987b 0x8ec5148448987f) (w 0x310e02d838e9883 0x2e7a414c8471051 0xf5c1e482e30812 0xf5c1e482e2908f)))) (q (q (q (w 0xb5c16e83e4973f 0x2e7c18d8b54988b 0x31263798738988f 0x1592625c62d0cc1) (w 0x102c1ca4c4d8062 0x1e7e3f6879e989f 0x1cf439d86cb15fd 0x2e441fc885c98a3)) (q (w 0xd740b08a4490bb 0x23b40a8895698a7 0x30745de8bc098ab 0x30763778642977b) (w 0x2bfc17184190e75 0x1bcc34d872698af 0xf4c222837317fe 0xd741b0817c97ff))) (q (q (w 0x316e2f6873298b3 0x1c7206dc05701b5 0x1a7436b471d8d42 0x126e22a849a8daf) (w 0x126224ac4550929 0x115424b449988aa 0x287e2c58a1e892f 0x2cba550c69d1541)) (q (w 0x1c8c5b04b2f874a 0x2d862c48c0c8e47 0x1a924f9c12713e5 0x95c14346a58d2e) (w 0xa2612b8288850f 0x11fa22fc44f08bd 0x1a64360447f88a2 0x1afe34c86be8d83)))))) (q (q (q (q (q (w 0x2a1a12fc25504bd 0x51c5cb4a8782e2 0x30360a88b50972f 0x2f9a57bc2db15ed) (w 0x11545484be7846e 0x31763a28aba9523 0x2f925e3c699178d 0x30ac5734be5846e)) (q (w 0x33600a80cc95cf 0x2a3b0c7610015 0x1d7c00547598eb2 0x1363b8804c8017) (w 0xb523afc7b705a9 0x1ef416a47718f72 0xc563e1831485ab 0x13223dbc8030991))) (q (q (w 0x202426447b9900e 0xc5641e83148993 0x1e723c7c8230f1d 0x208c026479d9046) (w 0x1e6e3f6879a809b 0x20ca3bec7ed0ef9 0x213c3af47bd909e 0x1ede42787b68ebf)) (q (w 0x1dc23acc8510eb1 0x20fc3bf477190a2 0x1e9e41f87a68eff 0x2a3e1c83f0fe1) (w 0x20dc16a400b906e 0x1dee40b877a85ab 0x1fda3f6c8170fe5 0x205c3b047f1902e)))) (q (q (q (w 0x1ee640b87b88ec3 0x1e4a3d2c7df0f49 0x261c00c47938fbe 0x134e26980188fbf) (w 0x6222bc4570031 0x23ec00c445388a6 0x1fde4c280188fe7 0x62226c44d0031)) (q (w 0x116400c445588aa 0x1336266801888b3 0x6226cc4d90031 0x25cc00c4803922a) (w 0x20264ae8018900f 0x6240bc98f0031 0x25dc00c48239326 0x20de4a380189067))) (q (q (w 0x6241ec97f0031 0x25ec00c483f9136 0x21464978018909f 0x6243cc8790031) (w 0x5c26e4019917a 0x4600884dc802f 0x2e4200ac01509b9 0x2c5c1ca44dd8e8a)) (q (w 0x22f621c8c469137 0x33242ec74510b9 0x119426240cd801a 0x24562a188fb8d16) (w 0x4400a80171315 0x11a4262492f9396 0x114a4a3c68b0a86 0x262a4aec16502b6))))) (q (q (q (q (w 0x284a4b9c16502b6 0xa4c332497787e2 0x25fe3ed838292f7 0x1d0450e498590ca) (w 0xd7c35583e2930f 0x302c1bc83750c7e 0x1b8a4c7c68d04d2 0xdca4c9c6a90a7a)) (q (w 0x1bcc38c8b2b07c6 0x9a41b08374962f 0x317e20b8390988f 0x24da630ca830861) (w 0x1b92631c93108ea 0x108a632c6810d86 0x1c4456b873b064a 0x31a6133837498cf))) (q (q (w 0x1d244ec4c6b86ba 0xa4422b4c6d8e9e 0x10442244c6f9536 0x112245ecb9f117a) (w 0x22f42224c718812 0x5dc61f8392917b 0x31ce2c28564987f 0x31d618c832301c1)) (q (w 0x12b263bc03906e1 0x161c3854b219642 0x31ee388873a98f3 0xd361a6834105c5) (w 0x1cca63ec13f0eb5 0x43c0c74c7f8bb2 0x320e2ed86209903 0xada5f7c35f17dd)))) (q (q (q (w 0xaca1bec18d06fa 0x412642c25704aa 0x32262aa8c8782da 0x322e08f81b306c2) (w 0xdf63da879106f9 0x55e0ab800b0f09 0xe0a646ca370c41 0x102c1c84c8f827e)) (q (w 0x324e1ae81751923 0x188264ac7b11091 0x182c63d4c978bb2 0x326e20988ea9933) (w 0x1f7264ec601125d 0x31ea16ac3c305aa 0x1f7630583c38826 0x2ea3c0c00b0f01))) (q (q (w 0x5140c644f189e2 0x328613f8652993f 0x328e09181370899 0x295c27985bd125d) (w 0x1824301892e994b 0x32a60848760994f 0x4400a80171011 0x32b605780ea9957)) (q (w 0x274c00880151045 0x32c62098446995f 0x32ce06480b301c1 0xe0a63ec14918f9) (w 0x5cc52c4cb5828a 0x32de3cf81e494b3 0x15fa65cca150e65 0x5cc4c54cbb8c12)))))))) (q (q (q (q (q (q (q (w 0x5dc5d94cbd82da 0xc1c18587309767 0x33061178cb0997f 0xce4661c75f0f89) (w 0x202e3db880a998b 0x15e2663c3fb0701 0xd741b94cc9890e 0x2fa620d8be89997)) (q (w 0x3142666c41f18f5 0x333e2068443079e 0x33460bb816f102d 0x45a658c2371961) (w 0x12c32947818f02 0x1404283864e99a7 0xf4c1e888cc8a03 0x33561e98cca8a0f))) (q (q (w 0x2132669c04919a5 0x182c4764cd78f22 0x1b0c3754cd993b2 0x337603c82b499b7) (w 0x110a66fc3d31631 0x1abc5144ce1881a 0x339634c872e99c7 0x339e183830903d1)) (q (w 0x1cf2674ccd70e09 0x151c3734ceb8d86 0x1e42554ced8cfe 0x33c61f6843099df) (w 0x114a679c0ef0f01 0xfac2184cf5807a 0x149c2564cf78762 0x2d2e0338b4a99f3)))) (q (q (q (w 0x1cfa67dc0250569 0x16145294cfd8d86 0x4dc40b4cff8a9a 0x1ec442487049a03) (w 0x1c1464a82b89a07 0x63c5a082b89a0b 0x34263ff884a9a0f 0x1c12685c6c30ccd)) (q (w 0x2a0e3a984371506 0x15fa686c175072d 0x32aa687c13b0baa 0x1d344b64cab92d2) (w 0x336451f4d118ea6 0xe1251fc9d911da 0x173c4574d13828a 0x159427785d29a2b))) (q (q (w 0x34663648ad69a2f 0x295a68dc82b1091 0x347e1ee8d1d8d5e 0x14d40fb81d901cd) (w 0x5cc06480150c12 0x34429a80e69a43 0x21a42e788869a47 0x349e00b84549a4b)) (q (w 0x8bc628834f088d 0x20c43524d298826 0x20ec35f4d2b8f72 0x1cfc1c685809a5b) (w 0x34c64f1818c9a5f 0x338c3764d338c42 0xec46784ce3888e 0xcb419887be99e3))))) (q (q (q (q (w 0x1b1c14c86629a6b 0x333c1a78c509a6f 0x544194ccf881a 0x34e64d580170022) (w 0x110a69dc4090885 0x32e43f04d3d8816 0x10d455e82b69973 0x3506377873e9a7f)) (q (w 0x30f26a1c3bd1195 0x105c39d4d458246 0x10c26a3c7111a3e 0x15342c04d498fd6) (w 0x2b4e56986249a97 0x29726a6ccb90861 0x2d3c0c74d4f942a 0x354650a8734969f))) (q (q (w 0x31426a9c9ff0705 0x101c61d4d55880e 0x1cf261dc34f0686 0x4d46654d578826) (w 0x209c15a4d5987a2 0x356e2e5892e904f 0x1afa6aec27f0569 0x2cf41c34d5f9072)) (q (w 0x209e4138652967b 0x338a5a6c3591699 0x338e1ac8547046e 0x33262c2854d1991) (w 0x1d5a6b0c4810af1 0x24ba6b1c18d1402 0x5146b14d658d8a 0x14b429c892e9ac7)))) (q (q (q (w 0x1d5c3ea89ea9acf 0x174c11680e293d7 0x35a626a80d10a6a 0x1cca6b5c7150e4d) (w 0xc9462b4c8d991a 0x35b668f8c7b15ae 0x27626b7c8210c41 0x6326b8c8ed0bce)) (q (w 0x2d0415a4a5594aa 0x2b7435787269ae7 0x116c2544d7585c6 0x35e600a8cf49aef) (w 0x1cca6bdc3f30705 0x20b26bec74b0bce 0x10846284d7f8fb6 0x178c2ec87b89b03))) (q (q (w 0x178c2ec88049b07 0xadc55e842c8bb3 0x274c00b8cae9b0b 0x1b142468666995f) (w 0x35466a888189b0f 0x188259cc3f11671 0x182c46d4d8994a2 0x207c30f4d8b9322)) (q (w 0xadc5a0818c903f 0x3636289873e9683 0x2f945cc83251649 0xb8a5f2c23717ce) (w 0x101a6c7c34f0686 0x1bcc1ba4d919a3e 0x365623785809b27 0x278c3114d978276)))))) (q (q (q (q (q (w 0x124c2be4d99831e 0x4d409b80189b37 0x12042448d269b3b 0x367e1a280e69a4f) (w 0x11526d0cd530fc1 0x15345104da38246 0x369e41286249b4b 0x354a6cec1231b39)) (q (w 0xc8414f4da987e6 0x12ea6d5c6650cc2 0x15926d6c4c30062 0x9fc69f4daf8246) (w 0x31de63b83729b63 0x12f26d9c4f314ad 0x16445334db580a2 0x36de2d8871c8b23))) (q (q (w 0x36e624481770afd 0x1cba6ddc55508ad 0x1ce251bc621146e 0x33c0734dbd8d96) (w 0x108439c4dbf868a 0x2c9c1b94dc18d96 0x9dc6b94dc3826a 0x37163488ac29ae7)) (q (w 0x23826e3c56306ed 0x1d467c4dc9828a 0x5141f8838299f3 0x373623784a69b97) (w 0xcda280c5010c45 0xa0c1c04cc39986 0xa141c24dcf87de 0x1efc3dd876118fa)))) (q (q (q (w 0x13fc27d864e9ba3 0x39a27fc50109f7 0x10da280c0e90056 0x179431143338666) (w 0x374e145838e8bcb 0x2d426eac6010af1 0x19743314b51828a 0x16543854dd78cc2)) (q (w 0x376e410884a9bb3 0x188a6eec82f0d49 0x2ea6efc2250a4e 0xae07380e90056) (w 0x18aa6f0c13b0729 0x2ea6f1c5fd0a56 0xbcc01984f503be 0x126a019c0e301d2))) (q (q (w 0x4ac0d341df8a22 0x2ed42034de5812a 0x22f620688bc9bcf 0x30ea423c8471781) (w 0x14c5fe4bc18d86 0x30ee23a8ad497fb 0x37a61c980530345 0x295a6f5caa70c41)) (q (w 0x1b2c5cf84430dba 0x2340d346dd96aa 0x2b63bb80ac9bdb 0x12623bbc08908ad) (w 0x15f42bd8def8a22 0x37ce0af81a49be3 0x37d65e184070889 0x37de48b866d1239))))) (q (q (q (q (w 0x69a6fcc68916f5 0x19026fdc1a100a2 0x2cc0754dfd9816 0x380637f890c9bff) (w 0x380e355826f0c7d 0x18fa702c74b16a5 0x2340ce4e078c5a 0x18b431e4e09824a)) (q (w 0x382706c6771c17 0x309a707c0cf062e 0x15342be4c27864a 0xd7462189e69c23) (w 0x384e28f86e89887 0x2fc270ac4750ae1 0x312614c86d11892 0xe5270bc05b0545))) (q (q (w 0xd345844e1984ee 0xbd422143c7878e 0x15c4521864e85eb 0xf1e1e38be69487) (w 0x1cf439d8c2715fd 0xd40704b09882e 0x38764fb856e9c37 0xa8a70fc4031519)) (q (w 0x388e1ca8e21862e 0x1bb270fce1f1631 0xf6c3e74e258a86 0x38a60988c249c4f) (w 0x37aa715c1771c21 0x150c3154e2d8bae 0x38c612b83809c5f 0x2102719c14d0add)))) (q (q (q (w 0x18b437d4e3593fe 0x38e62c3857a9c6f 0x33d271dc21b0c49 0x38f61bc837306c2) (w 0x86c71fc1110311 0x390e11381889c83 0x244a722c0f70899 0x19f4349897d1942)) (q (w 0x391e41584510cd6 0x1c044964e498e12 0x39362288e329c97 0x3912727c6cb0e79) (w 0x1bf44c64e45825a 0x394e37f892c9ca3 0x167c4ba8e331131 0x286272ac4510b0a))) (q (q (w 0x9cc1bb4a1988a2 0xe941ce86ff125a 0x35d272bc00f0386 0x396638889831c9e) (w 0x1b3c72dc4830cc1 0x1bfc72c892c9cbb 0xf9c72b844d0372 0x173c1f989911c8a)) (q (w 0x5a72bc6fd131a 0x39864c18e5f8b96 0x884731c5cf1175 0x395c2ea8a4f1ccb) (w 0x1d4c22886fd131a 0xd7c1b081c29caf 0xed44968e6786e6 0x10c41d585cf1176))))))) (q (q (q (q (q (q (w 0x39143a9884d0fd6 0x39ae13483789cd3 0x1c443378c0912f9 0xe741ef81c29cdb) (w 0x39b44898e6b188e 0x39a437f8705125a 0x1d9a734ce450ea6 0x39b62288ae10bbe)) (q (w 0x114473485d5149d 0x1d4c72b8e6d1322 0x25142d9895b1cca 0x32dc40a4e579ca2) (w 0x286650c85e102a2 0x395c46d83f1042a 0x32de4ad89450352 0x19ac13b82690591))) (q (q (w 0x1bfc3828381125a 0x74c1d788ba9caf 0x1de407280e90ee2 0x37443b80c50132) (w 0x212c41086230a3e 0x260447c84c71cae 0xba419587db000e 0x79c18480bd0862)) (q (w 0x1fac21a81a90f3e 0x2f610a83f10ea6 0x1c1406ecd6f1095 0x244c1c082ab03a7) (w 0x1fac3ed8435017a 0x2f610a83f10ea6 0x1d4c05e88250c41 0x39a44c640bd842a)))) (q (q (q (w 0x17542f389910dfa 0x236c1f88215017a 0x1eea05ec95b12f2 0xba41d781550f06) (w 0x10c421a83831b9e 0x1c1442687eb0fb6 0x15fc246897d0cda 0x11344b880170c12)) (q (w 0x13bc23684651176 0x24b42c48b610b9e 0x260c37e86ff131a 0x24003898111f2) (w 0x58c0f1875302fe 0x16240cf400792ea 0x6cc2268125011a 0x88411488bb10ee))) (q (q (w 0x2632004c1630402 0x26446c586fd18f6 0x2400383e707e6 0x256c4bc80bd03c6) (w 0x25144bc8cb712ea 0x342425440078b66 0x2f62fd873c8013 0x5c1d081e78d92)) (q (w 0x17242e381bf0382 0x5c008844c837f 0xc262e18e508557 0xf440e14007800e) (w 0x9cc1bc44c7873a 0x131e722844d098e 0x4041b983d31ca1 0x2c82263ce45098e))))) (q (q (q (q (w 0x19cc25445c98a4e 0x36aa3c1c44f08a2 0x25c44be84870c5a 0x244c33586730cde) (w 0x35be17c8274996f 0x68a6c5c2330341 0x6cc45d4dcf813e 0x39962288ca09caf)) (q (w 0x1c37f84c71259 0xd8422640078b66 0x131e1bc837304e6 0x19cc3c18d090e09) (w 0xab4382478380f2 0x1e444208385031a 0x20544fb814d0fb6 0x15942c28e5512ea))) (q (q (w 0x86c3c1897108ca 0xc242e789791176 0x295a684c6fd131a 0x1d1c4c88e698d4e) (w 0x39bc18489789cdf 0x9cc22681031a12 0xf4c6518e6b1226 0x70a684c6fd131a)) (q (w 0xddc1af83610b9e 0x26341e98ca31a12 0x1c44c85b30dfa 0x183439e4d09928a) (w 0xf5c3934e6f8d92 0x39ce35a87111ce3 0x39d607b81330899 0x2d6a684cd091ca5)))) (q (q (q (w 0x3dc5494e778d1a 0x108472c4a938202 0x6fc0dc85ff1aea 0x1d4c4c889790e22) (w 0xdca0dfc9830e92 0x40407b81c1073a 0x10c41d583729cf3 0x396273ec95b1cf7)) (q (w 0xfcc4c88e610c1a 0x19120dcc1b907ce 0x25f272cc97108ca 0x119431689710cda) (w 0x9a435386450c7e 0x1c144ba866b196e 0x1f944fb88451c66 0x39e40dc8e7d0fc2))) (q (q (w 0x2a4c45d8219037e 0x1c44c85b308a2 0x3944684895b128a 0x236a003c10101ee) (w 0x1c72941b99cae 0x6fe6518372800f 0x70c1d2839d1ca6 0x398c00385b3038e)) (q (w 0xfc450c40079ca2 0xe96100822b11b6 0x264450cc7111b81 0x2c72684c74b1527) (w 0x395e227845100ea 0x622730c5330c55 0xe9c5fd4a0d941a 0x16cc2e781c3073a)))))) (q (q (q (q (q (w 0x15ec288857c874f 0x39e612481a09cc7 0x86c73eca0d0add 0x170c4bc4e7f88a2) (w 0x5340888e7f1d03 0x85411081b89cff 0x15ce50685728373 0x1c245708e471021)) (q (w 0x1c444c88e8108a2 0x3a063048e5e941b 0x25d42c389830af6 0x3ec08181c1141a) (w 0x28365fd85cf0e2a 0x16a41a6833b0145 0x8cc0d08449033a 0xf5c5cf81c11452))) (q (q (w 0x3a0e1ce898307b2 0x3a1611880990339 0x25e40dc84511c09 0x18bc2b241b98b86) (w 0x1c4437d85a116f6 0x40c07b81b91322 0x397a0dcc95b0202 0x18be2bd857d0a22)) (q (w 0x3a0c0dc89750b2a 0x40c07b800f1306 0x18ba07bca0d01f6 0x161c07d81031306) (w 0x10c41f98a928373 0x2b7449645959a12 0x1e4472181110b2a 0x5341d589830fd6)))) (q (q (q (w 0x25e471988150432 0x114445d81c10b86 0x6e44ba81db073a 0x25d47408e388373) (w 0x22ec0e0892d1cfe 0x6e44ad83d907a6 0x28341ce80f71132 0x260c1d3810301f6)) (q (w 0x1c4c485b3128a 0x6e6277856481ef 0x16562a685871a2d 0x244c43b8357059d) (w 0x18c723807900ea 0x9cc01f462f831a 0x345c081845708ce 0x9dc31789710b3a))) (q (q (w 0x1e440c680631022 0x1e6c0e780a7029a 0x25d42288e33102a 0x1c044968ca30b2a) (w 0x25e410d898d0352 0x11440a68b3f1176 0x24b4651859512ea 0x399a2cac98d0e02)) (q (w 0x24b465185950756 0x1b9a2cac98d0e02 0x2c7443b462f8d8e 0x18c04a808d12e2) (w 0x392a506c44f08a2 0x70c1ce8a9386e6 0x168468b86f90206 0x26342ca88991c8a))))) (q (q (q (q (w 0x283411488768207 0xe940d34595811a 0x113473a81a90b2a 0x25d400389890b42) (w 0x392a1d2c9450a9a 0xe922cac6f913e6 0x26342ca895b0ea2 0x26242d08ab701ee)) (q (w 0xe962268e75000e 0x40c2268e75156d 0x16cc003898901ee 0x391c3864595928a) (w 0x25d42288e331022 0xe9444c85950a9a 0x1c4c480f70206 0x16564bc89450b66))) (q (q (w 0x131e38084c71259 0x131e26383d11c95 0xb341688317164d 0x392c4c1826713d2) (w 0x63403180791226 0x391c263895b044e 0x38cc40a88110f22 0x16744ba8971029a)) (q (w 0xe9444c85950b0e 0x25e44c68451089a 0x262407b81031cea 0xe964a285b3000e) (w 0x2a4a263ce491021 0x39d41d2810103b6 0x26242d989450206 0x3de07b898d000e)))) (q (q (q (w 0x10c2080c6c90e79 0xcd421a41039b42 0x16563f089dc874b 0x284a4f4c74514b9) (w 0x2622506c3f1158e 0x3dc0038a93974a 0x3de3448706800f 0x15ea563c67d12f9)) (q (w 0x2b1a58ec57900ba 0x12a43fc8a991cca 0x3426247857e958f 0x161c58e4e0582e6) (w 0x1e743ec4e458a9a 0x5146e583f103ca 0x39260b985809c8f 0x199a725c05b0af9))) (q (q (w 0x1d40c64e5f8d72 0x39d6232863c9ccf 0x2cfa73fc27f1591 0xd5c3754e8184fe) (w 0x149c35c88771d07 0x1144252864f0a3e 0x177c4f44877889e 0x11942a68c729d0f)) (q (w 0x3a26247858098e7 0x4c37e83a71319 0x1e5cd8989000e 0x18821d3c8410e09) (w 0x8347234e8b841e 0x3a362fc8a589c8f 0x25f424982951745 0x8342184e8f8cda))))))))) (q (q (q (q (q (q (q (q (w 0x1bb2749c3f11d23 0x15540824e9586aa 0x3a5e0ae811b06c2 0xaaa74cc7151b1d) (w 0xc7422442ab802a 0x35aa74dc33f0592 0x260c1554d6b8d4e 0x3a7618c86e88557)) (q (w 0x30f2684c1671a11 0x18b43204e9f8aa2 0x142c286873c9d43 0x3a9624184ba9d47) (w 0x2c72753c6930e1d 0x4742264ea98aa6 0xc261848a929d57 0x294a549ca990ca5))) (q (q (w 0x28e439a4ead8aaa 0xfcc3a587669473 0x177c4ef47678bbe 0x25142638e4c9d5f) (w 0x3aa263cdf91132 0x25d205ac541016a 0x2b1a263c4c715fa 0x114403c84c70cd6)) (q (w 0x37e444c8945089e 0x131a563cdc512e2 0x131e56389130d26 0x25c2563c52d0dd5) (w 0x1a3434589130f06 0x3ace28686e49d63 0xaac7588eb58dda 0x35ac38985cb1b1e)))) (q (q (q (w 0x26443a386a717f6 0xc244bc89831cd2 0x394a75bc4c71312 0x26244c68eb707a6) (w 0x369275bc95b098e 0x3ada75cc9451caa 0x3ade26389890dfa 0x262275dc46d0c89)) (q (w 0x3afe2638ebd8dfa 0x1a9c382866b1d75 0xfcc21887e5108a 0x263456e8a191322) (w 0x260c0df83ab1d7e 0x1e0c4898267044e 0x25c44a28eb70ea6 0xc244bc89f71d72))) (q (q (w 0x1c120dfc4c71312 0x19ac5ad4ebf8cd6 0x262475b87530e0a 0x3b061848979098e) (w 0x32fc4c088f91985 0xba42e788bb075e 0x25141f98431086a 0x89c26389890ea6)) (q (w 0x22ee18489791d6e 0x175445d8d6d1321 0x89c4c186211cae 0x25e475b87530f06) (w 0x394426389890612 0x213442587eb1042 0x28540df86f71d82 0x25c43c1891304ce))))) (q (q (q (q (w 0x3adc3a989f71d72 0x131c4c4830912f2 0x6fc6e588da837f 0x6fe75b894513fe) (w 0x263413386a71d75 0x1c1437e866b196e 0x3adc3a981bf1082 0xc244bc84c71312)) (q (w 0x32dc1348376837f 0x210474987050756 0x26243a989450fc2 0x22ee1848979098e) (w 0x236c45d89ff1b95 0x6fc2268361190e 0x3adc4a280071946 0x395452941bf8a9a))) (q (q (w 0x130a45dc97112fa 0x122434a808b161a 0x251418489791caa 0x39545a38a588987) (w 0x1d4c4a2878312e2 0x3adc11384c71312 0x25f247cc30912f2 0x25c43168e8f10ee)) (q (w 0x244c13484c30c7e 0x236c3538eb111f2 0x208437e8dcb131a 0x1d4c4a2884b0ffe) (w 0x3adc11384c71312 0x27fc0df830912f2 0x3962261ca9913ee 0x21de33582691d1e)))) (q (q (q (w 0x244c3c1866f1175 0x236c353817310ee 0x1c1437e8dcb131a 0x25144ff89f70986) (w 0x131c4c48eb70ea6 0x6fc2a6830912f2 0x25f42328e0a8987 0x244c3c1866f12e2)) (q (w 0x19ac4c686a710ee 0x130c42087050dfa 0x262475b8753037e 0x6fe1848979098e) (w 0x2b74489833f1545 0x1c145fd8063055a 0x1c4413b8eb1031a 0x2cfc4c687911082))) (q (q (w 0x1bf440a89f71322 0x25d4726814d0ece 0x25144c18451037e 0x89c26389890ea6) (w 0x394c18489791d6e 0x12ea0dfc4c71312 0x1204296868b08ca 0x26245b08e52855b)) (q (w 0x130e0df8899098e 0x15f243bc6cd0dc9 0x24b474b84d302ce 0x131c4c480070dfe) (w 0x3992003c1bf1132 0x244c4be88411532 0x19ac34686750e0a 0x22ee2638989128a)))))) (q (q (q (q (q (w 0x23e628985090dc5 0x130c23688bb000e 0x6fc44c85890d4e 0x172c2de82ab0a9a) (w 0x147c36486e2800f 0x1ffc57084a51322 0x1c14420884b13ee 0xc244bc844f08a2)) (q (w 0x113e35384c71312 0x18b431f82691ca5 0x19cc336891312fa 0x131c4c486a7089e) (w 0x3aac61e444f9176 0x131437a8485005e 0x119431e86450976 0x25c429686a70b3e))) (q (q (w 0x6fc44c88bb089e 0x113e1108430837f 0xaac00381bf12e9 0x2ada003c5cb0b7a) (w 0x1c72841bf825a 0x1882003c4c71312 0x12642bc44c38bc2 0x251675186e89177)) (q (w 0x1c945cf83430822 0xaac73486c91306 0x26444c685bd0b96 0x1d4c3a3874d12b6) (w 0xc244bc80070557 0x198a003c4c71312 0x8cc2224309853e 0x26062a9857a898f)))) (q (q (q (w 0x18f252cc6f50c79 0x1bd4551c6411ade 0x264462988da990f 0x328e00385df0bc2) (w 0x69265bc11d1d3d 0x2962661c1650112 0x4bc1b98c010e4a 0x1bfc4c6892d06ba)) (q (w 0x26226b7c0070dfa 0x37a26b7cd6f0e1a 0x1a246b74de982ca 0x2a6c0298bca9c17) (w 0x1c0978c010346 0x35bc34686751ca6 0x309254dce0b1312 0x24b45e5c12d06ba))) (q (q (w 0x56c22680070dfe 0x1c54d8d6f82ca 0x2a0a54dce0b1312 0x35bc0034e0b8452) (w 0x39365cd89889adf 0x105c44d4d6f9ade 0x1912728c0071306 0x166c4bc4e558d56)) (q (w 0x328e6518e529caf 0x18b437e8a491319 0xbe43204e598cea 0x262433b8e0d1ca2) (w 0x19de3168d6f1cb2 0xaac736858912e9 0x262433b89911536 0x226c1f38e57174e))))) (q (q (q (q (w 0x1c6b78a9b1306 0x18b431e864105f2 0x27dc1d346778cea 0x35bc651856a9adf) (w 0x25d4155866d08a2 0xaae2cd858912f2 0x2a6c155859f12e1 0xaae726867712fa)) (q (w 0x1312228cdf91311 0xa4c1c94677813e 0x25f6097837492f3 0x109a54dcdf91d79) (w 0xd740978b2b1862 0x1c4c186ff125a 0x4bc66a4ca38856 0x328c4ad8e531adf))) (q (q (w 0x256e0038a9b131a 0x114217ac2f514ad 0x11b44ae445192b6 0xaae155800708a2) (w 0x1146134811b06e9 0x2b7a4adc5f70e6d 0x1e0c44c4a9b84d2 0x158432047838556)) (q (w 0x2fbe20c8bee9947 0xd141718aff164e 0x124c6dd4e4d86a2 0xdc26ddc57f0af6) (w 0x29aa728c26906be 0xff453a4a6b8676 0xf413a4e5387f6 0x396631e82f71caf)))) (q (q (q (w 0xb32732c3df1171 0xdbc736c2d1062e 0xc3c1434e8f95ba 0x25ea143c64f0ca6) (w 0x89c5624eab8c5a 0x5400b883e958b 0x1d92758c8a70022 0x2df275bc5510246)) (q (w 0xe840e14b7d81ea 0x14ac29b80148743 0x3aee20b8b549d73 0x27fc75ec14d0705) (w 0x3b0e3a986209d83 0xb1a762c2031c7d 0x3752763c039005a 0xe840fb4dd58aa6))) (q (q (w 0x27c2cf81a69d93 0x149c10986229d97 0x98c1a482ca9d9b 0x1adc3214ecf811e) (w 0x3aae33d8eaa8d6f 0x15b2768c5df0ad9 0x544769c7d915d2 0x309276bca131dab)) (q (w 0x5940ad87f30256 0x11d44f74ed986ba 0x9bc1b84edb80f2 0x3b7e2048dd29dbb) (w 0x30ca770c5e70c41 0x16846004ee384ae 0x95412b8cdc9dcb 0x337434688f099bb))))))) (q (q (q (q (q (q (w 0x1ed4335868b11fa 0x4dc6344ee7909a 0x3ba60bb8a7a98d3 0x3bae5cd86fd120d) (w 0x1dca6d2c5851b49 0x140c03e86c10f7a 0x1f63288653066a 0xfe44688161084d)) (q (w 0x1c1442687eb0862 0x23dc1b982210756 0x2a546b7812f1162 0xd7448287290e8e) (w 0x24243358b9b120e 0x2fea3dec88f1dd6 0x22c638889051852 0x24243de8a959216))) (q (q (w 0x22c448447bd9dd6 0x3b9c38248b19dd6 0x1ef4458890b0e8e 0x1ef63358b9b120e) (w 0x240477585c31211 0x31a43f947bd8f7a 0xe4c14881231163 0xb41664ee786ba)) (q (w 0x1d2461a4eed84ce 0x105c47b890b186b 0x23441b782611c3e 0x5c447f82cd059e) (w 0x3bb43f9817700a2 0x2e6c4838905071a 0x1fce07a813b0f7a 0x1fcc1c7805b1161)))) (q (q (q (w 0x1fce1ae8ee701ea 0x30d2458c6fd1211 0x1fcc54d4c35828e 0xa4407d817a8fe7) (w 0xad4771807c9c3f 0x340c66e407d990a 0x3b9e35388b099bb 0x292e37e8a4b1211)) (q (w 0x19bc481862d0f7a 0x1fcc478867311fa 0x3a2776cb9b120e 0x23da777c549048e) (w 0x39ee10082451cf6 0x242c4688c5b11fd 0x23f461c840b0b26 0x21b419a807711ee))) (q (q (w 0x4bc0d1819d1cf6 0x1fac1ae89e707ce 0x18c6428841142a 0x1c1442687b5056a) (w 0x95412b8b9b120e 0x3b643f988f11dda 0x1ef42a386ec98b7 0x337447e8c850656)) (q (w 0x316c447807310da 0x1c1442687b5056a 0x23c4776825504ae 0x1ef65cd89070fe6) (w 0x1ef23f9c5df0e5d 0x1ef65cd89071dce 0x2a5262dc12f06e5 0x1ef45cd89070e8e))))) (q (q (q (q (w 0x1ef42e189008f7b 0x2a56039818e8f7b 0x2e6c48387bd1161 0x22c60978bfe8f7b) (w 0x1f4455c4bff8492 0x9a43538e068fa3 0x3216335866d1206 0x33763eb882b0ca1)) (q (w 0x3a3a73dc6f906e9 0x23f46058c07013e 0x24143538c850c7e 0x19cc4784e8f84d2) (w 0x1a4c3844c85990a 0x2c06580856c9db3 0x292a776c26f166d 0x23f44818a4b8c5a))) (q (q (w 0x1c143358c850cde 0x3bce3618b549de3 0xc12b866f00f9 0x1ed41698255000a) (w 0xe4208a99109a 0x151c51d822910d9 0x3b9c37140058a3e 0x15a447e8695000a)) (q (w 0x19443298ee30d72 0x20844208a9904ae 0x19ac74740059096 0x223c00188f1000a) (w 0x234464c88ff029a 0x242c2e1890107e2 0x21343ed838507ce 0x1ef447a8b9b120e)))) (q (q (q (w 0xf4c5fd400384ae 0x23c451988fc800b 0x3bc43358c851dce 0xc3a9807d8e0a) (w 0x170c480800511ee 0x242c3888b9b120e 0x95638880048007 0xb4e03e8e351c61)) (q (w 0x170c48087530006 0x241c485825511ee 0xe3de88f51736 0x19ac6428a4b11f9) (w 0x38c44ff88410e0a 0xc4818ef307ce 0x242c12a88f70ea6 0x2e6c48385c31202))) (q (q (w 0x2ae2001c7bd11ea 0x3a64221425584ae 0x95e1e98905000a 0x1f64ff884100f9) (w 0x23d412b83e705a5 0x240400187470f7a 0x95e5cd89070b86 0x95c47b807d04a9)) (q (w 0x1ef447a80030e8e 0x2e6c48385c31202 0x1f62ea873c8007 0x9561f987d50e61) (w 0x95e39f86f10b01 0x1892169cc950569 0x15446a247bd8a4e 0x21b61e28e508fab)))))) (q (q (q (q (q (w 0x37d45e18c051649 0xc7758908911f 0x198c28984968007 0x83c26148d192f6) (w 0x23d63648ac691e3 0x383247bc67d16f5 0x2e7a47ec6a70aba 0xcf45d048ff8d96)) (q (w 0x1d241fc8430867b 0x177c1138ec29203 0x241628f8a3a9207 0x23cc5cd86ff120d) (w 0x57475640038006 0x1bb428686d691e7 0x164c52949078dca 0x242e2a4862a9213))) (q (q (w 0x1c7437d4a33848e 0x1c765c18b2f036e 0x38e2155c2ab1131 0x162c74648998a9a) (w 0x292e2cf8cb69477 0x2452479c59311e5 0xd6465849158b2e 0xab62c282ac94a7)) (q (w 0x33c2563c711162d 0x1d0c3f94b178e8a 0x2cbe2658d688fe7 0x185a602c22d1a41) (w 0x1142309c61309aa 0x1074624445186c2 0x248c045898a883b 0x2ec4637857c8c2f)))) (q (q (q (w 0x31be1308cde9893 0x3216001810f1951 0x37da64ac0171af1 0x2b6c44e4c9997f2) (w 0x19c15a4adb9772 0x9fc1c24bb98502 0x32c60a0856e9953 0x283c0c44cb788ea)) (q (w 0x33c61858650941f 0x33f2690c14d0315 0x314c4764d458e22 0x24fc455895713b2) (w 0x59c0ae88229ad3 0x37d623a856e9af3 0xe126d1c1371b45 0xb9c12f4df7829e))) (q (q (w 0x37b60958dec9c1b 0x38c62cd8249034d 0x157401f84f50171 0x38e637e89ca9c6b) (w 0x4bc1338c0b1ced 0x133426c85d29cef 0x179c2f089b09d1b 0x23842ef88ee9d1f)) (q (w 0x38e45dd4e8f9d1e 0xb1c19d8a6b1d33 0x11441348e8d00b6 0xf4c2d08e77032e) (w 0x2c92756c3d1078a 0x10fc163828d1d32 0x9a47468087033a 0x168473b812f08a2))))) (q (q (q (q (w 0x3a6675683d107a6 0xc9c366849500c1 0xc9e2d6861080c3 0x174a24ac5b30381) (w 0x15c2756c4cb09aa 0x3a647354a35946a 0x17b42b64e99825e 0xa341634ee382a2)) (q (w 0xa2c0ca83949dcf 0x1bf44dd4eeb8812 0x29ac77382e29de3 0x345c74684db010e) (w 0xf141e886f906c2 0xde41ba83cf07a6 0x9a474c8e77025e 0x3a3637e89ae9cef))) (q (q (w 0x3a66435821f115d 0x3a64104821310d1 0x19a434e8baa8427 0xcce11183329757) (w 0xe0c1c0804902a9 0x3a660918c4682ab 0x3b9e02d805f0afd 0x3bd602880550afd)) (q (w 0x3bde1ff8151070d 0x3be60a3820d0319 0x2f1a054c0030151 0xc3aa4bc78006) (w 0x2e001800a8eab 0x1d8a3acc0030eb1 0xc3ad47638006 0x1d8600187608eb7)))) (q (q (q (w 0x1f023dfc0030f7d 0xc3dd47c18006 0x1d7e001875e8f77 0x55a3b8c0030ee1) (w 0xc53a41578006 0x34d60018d3494eb 0xb52662c0031989 0xc3c042d58006)) (q (w 0x33ce0018cf28f03 0x374263ec00318f9 0xc7294dd18006 0xcac28f86ec8007) (w 0x3a461fc8e909ca7 0x3bee45485891359 0x3bf62c385a1113d 0xfe46be4efb9df6))) (q (q (w 0x1bd43458abe9afb 0x3bc07881e49dff 0xa4c33d86629e03 0x149c4434f038c5a) (w 0x35244324f059342 0x35f61fc8d7d1a93 0x1b9a783c2150e96 0x1dca784c2f905de)) (q (w 0x1e8a3b9c07f0eaa 0x177c39a4f0b8ec2 0x4400a884e9e1b 0x1322787c9b7002e) (w 0xfa469a4f118ec6 0x1882789c431086e 0x145c7584f158442 0x13cc6aa8b550b5a)))))))) (q (q (q (q (q (q (q (w 0x229c6c883d314ae 0x90422344f39a3e 0x15540b7857a9e2f 0x23fe47f8b549e33) (w 0x3c6e167802f0591 0x3c761058217115d 0x283a78fc1691701 0x1992790c20d028e)) (q (w 0x2012791c2950926 0x2bb2792c5dd0bae 0x2bb61ca8c5f0516 0x277205cc2ff0171) (w 0xfc41c18f2794c2 0x3cae37f89ca9e53 0x1c9a796c29f0cd1 0x39d2797c69b0d42))) (q (q (w 0x3cc634f869b0cf2 0x198a799c055092d 0x1bf44e74f358cea 0x300279ccf2f1e6f) (w 0x37ec1b98e3d0df2 0x17c3304f3b825e 0x3cf634f869d0cc6 0x2132724c4931c91)) (q (w 0x1bfc49d4b1b9636 0x69407a81a69e7f 0x3d0e13f83809e83 0x134434e8359161d) (w 0x39d2268c69b09ae 0x1342587c69f0d36 0x1b8c38784b70b32 0x1a6c34e86890c7a)))) (q (q (q (w 0x289449d44b78d3e 0x1a8437e86ff139e 0x82c0c644d18d36 0x12dc26889ca944b) (w 0x39142a688ba896f 0x3d16151838e9ceb 0x254c13f83ff070d 0x4ec0b1816911d2)) (q (w 0x3d2613f82b69e8f 0x385e1c78e170721 0x310e621835d1e89 0xb7c4e78bbb1e5d) (w 0x3d2e3c78ec49e8b 0x1a7c350854d0df5 0x4441b54f4d86ba 0x3d460a6876e9e9f))) (q (q (w 0x2322696c7c11a59 0x18f27a9c9cf0b9e 0xb6c72bc63f1cae 0x6727aac69f0d36) (w 0x53c2b64f57824a 0x2f3e02d8bce9eb3 0x26dc7adc5490dc5 0x1a7c34e8dd69ebb)) (q (w 0x1a6c34e8f5a9ebf 0xb7c16d835b1eb7 0x16244534f61896e 0x21343da82b700f2) (w 0x121c4ce86730e0a 0x125c258863c9ec7 0x3d8c34f869b09ae 0x26dc3a989210656))))) (q (q (q (q (w 0x25a47af89cb1ec2 0x198c79e8277096e 0x23a2258c69d0d3e 0x1b8a7b1c435042a) (w 0x8b40e14f658a8e 0x19827b3c1fd03fe 0x15c27b4c69f0d3a 0x198a7b5c5df0ece)) (q (w 0x1a7c34e8ac904ee 0x11bc4b48f61136e 0x12dc4a989d31ed2 0x26ac24983089593) (w 0x1a7c16f869d1592 0x8c40d243099ed2 0x229c0b48acf11d2 0x1ed415b806300f2))) (q (q (w 0x19cc382884d0fd6 0x24841958487133a 0x272c7b089b70ea6 0xb7c16d835b1ebe) (w 0x3da425884b712d2 0xc24331827713a6 0x28f2184c69d0d3e 0x2b2621a87e1142a)) (q (w 0xc247b6cf65092d 0x1a6c26b869d1e7a 0x12dc16f82db06b6 0x159c7b643099ed2) (w 0x1a7479e869b09ae 0x49408c84549edb 0x273a08cc23d033e 0x10dc1f38ef3077a)))) (q (q (q (w 0x4644648221086a 0x18c03c88a702d2 0x21343f587b5056e 0x121c4ce86730e0a) (w 0x9dc14f8f6d1356 0x12c418486631e7a 0x3d844db87531ed2 0x1a7c34e8f5f1396)) (q (w 0xd6c49089690656 0x19d416f84b705b6 0x220a092c6810233 0x18fa184c22906ae) (w 0x12c634f869b04d2 0x46479ec6ff1276 0x1a740928dd71396 0xfcc58d41198d3e))) (q (q (w 0x21044fb8e32824b 0xed41db8f529baf 0x274c305873e9ea7 0x1a842fb873e9ebf) (w 0xc2421a4f618d3a 0xfcc7af88e88613 0x1a7435083e707e2 0x3da6587899c9ebf)) (q (w 0x1a844ad4f6d8cda 0x1c244e5495b8d3a 0x1f027b8cf3d1edf 0x277a7b9c3ad0766) (w 0x3dde3f08f7593ee 0x34fe11380791a7d 0x26aa61dc5df1875 0x89c3a58c3b15fa)))))) (q (q (q (q (q (w 0x270433884b712d2 0x229c4ce80790232 0x147c3714c3b8b42 0x248434d869d1876) (w 0x1a747b28f710e0e 0x12dc16d835b0d36 0x1a747ae8f7105be 0xb6c7b8835b0d36)) (q (w 0x2ae261dc2df096e 0x21343ed8f6584fe 0x3dee1dd8a749ef3 0x1a747ae4f7d8762) (w 0xb7c16d835b0d36 0x3b427aec4b71ee2 0xf9c7b34f7f8276 0x3bc01281569ecf))) (q (q (w 0xae40c6818f0502 0x89c03c8f49056e 0xd747aa40258cde 0x3e061ae8f3e9eab) (w 0x229c7a38f550725 0x1fac5678567004a 0x260c19587910f6a 0x2674382884d0fb6)) (q (w 0x24843378f5d161e 0x30ec4e587491ee2 0x4644e084b712d2 0x947b28952804b) (w 0x19bc382884d0fb6 0x3dc408c89c11242 0x25a461d89cb0e92 0x3abc4d54025896e)))) (q (q (q (w 0x1c1442089f7004a 0x1d247ae8b0f133a 0x25a461d89cb0cde 0x248408c89c1096e) (w 0x107c7b140259ee2 0x12dc4b4832b07ce 0x1fac61dc7391307 0x1a843a98705109a)) (q (w 0x19bc25b89690d3a 0x4644e08f711242 0xe02757c02513a6 0x3d8a7a3c95307ce) (w 0x277c4d5860b1ebe 0x27dc7a3873f0baa 0x210413f87eb0fb6 0x3abc3828953109a))) (q (q (w 0x19bc195869d0d42 0x1d4c08c89c11242 0x944e98f5b136e 0xb7c16d8f7106b6) (w 0x15ba757c4b712d2 0x3da27aac47d02a6 0x294430f4eaf9d5e 0x1a6c52b83ab085a)) (q (w 0xf9c25b89690656 0x1a8439b85d50e72 0x1d445454f5d8d3a 0x229c1138f5d139e) (w 0xf9c2ea851f16f6 0x272c39c87370dc6 0x274c7ad89b71d5e 0xb6c7b8835b004a))))) (q (q (q (q (w 0x1a6c16f869d0d42 0x9625b89690656 0x9fc7a34a8b8d12 0x4644e0898312a6) (w 0x1c1442687db0fd6 0x260e25b89690ea6 0x3abe34e86a10e71 0x3aba7a3c2270869)) (q (w 0x19ac54589cb1306 0x1a2c4ce4983804a 0x3abc1f383089eb7 0x1d4c382884d0fd6) (w 0x19ac25b89690656 0xc2601289831242 0x248418486931395 0x2efa184c0251306))) (q (q (w 0x5444fe4983883e 0x273e2e189ce977f 0x3abe42087050e9e 0x1cdc2ea856b13ee) (w 0x12dc4b4869d0d42 0x27044ad89ab08ea 0x19ac345899d0232 0x256e18489b7004a)) (q (w 0x3d76106814713d9 0x26dc4ad8ba51395 0x1a3401243098612 0x19ac092870492b7) (w 0xc244e98749004a 0x12dc4b48a8b1396 0x27044ad892104fe 0x1e415c41258232)))) (q (q (q (w 0x1bfc7a6893a9ec7 0x272c09289531e9b 0x37d47ad41259516 0xeac79c4f5b8276) (w 0x3d6c1cb83e7085e 0x1fac08c89c10656 0x1c1442089f7109a 0x9433581251356)) (q (w 0x25a454589cb0e92 0x49618489d3096e 0x1c12217c3e71bc1 0x256c4908de19ef2) (w 0x94335812512a6 0x272c3a481191382 0x274c25b89691516 0x3e044a941258612))) (q (q (w 0x19ac49087051ef2 0x1d2408c89c1004a 0x12dc4b48a8b1396 0x1a34092830913a6) (w 0xafc1514025804a 0x17c715412580a6 0x392a15fc2a30542 0xe34152430980be)) (q (w 0x3d842c18c2d1dce 0x9408c82df0bee 0x3d4c541438d8a9a 0xe2c6348ac51276) (w 0x15f43ef860b02d2 0xa9424c8bb11a5e 0x1a7435082bf0612 0x25a419584d705be))))))) (q (q (q (q (q (q (w 0x26743368025096e 0x26dc2a681191382 0xd744a9438b871a 0x24ec21a8f5f0df6) (w 0x2a0c4268f530fd6 0x162445382270e0a 0xe344db87530716 0xcac34f86a10a9a)) (q (w 0x267433684b712d2 0x21021c5c1191382 0x25a43a987051526 0x19b40128277096e) (w 0xe3608c89c108ea 0x19b401282771525 0x3abc08c89c108ea 0xe2c4d5838d136e))) (q (q (w 0x267433684b712d2 0x30ca1c5c1191382 0x210454c802504ee 0xe2c4e987490e0a) (w 0x267433684b712d2 0x254a1c6c1191382 0x25a401282771572 0x3d3442687db096e)) (q (w 0x12dc4b487490e0a 0x4644e0899d0cda 0xe344d5838b13a6 0xafe2c282be8717) (w 0x151c09284650979 0xa8c02f82db06b6 0x12dc01282df0716 0x3d9c564438d8232)))) (q (q (q (w 0x177c567822711d2 0x167c4db860f114e 0xb84394838d0b2e 0xd6c19584db09ae) (w 0x4c25b896905b6 0x26ac151805700b6 0xb7c012838b057e 0x19bc382884d0fd6)) (q (w 0xafe08c89c11242 0x46401281251229 0x26da092c2df0716 0xafc4e981251876) (w 0x1a84382884d0fd6 0x248433782a10d3a 0xb7c08c80251382 0x1d4c09289b68233))) (q (q (w 0x46625b89690232 0x4641608b0f0715 0x17c24c4025804a 0x1a240128f6e8233) (w 0x3af2012c0251396 0x1a743724125956a 0x1cd2150c0250d36 0x177c0a683f3130a)) (q (w 0xb064fb8df4857f 0x177c7b5864d15b1 0xafe0a683f3057e 0x1fcc430880f13bd) (w 0x1a2415042db8bbe 0xb7e2ef861c8543 0x10da170cd89086d 0x26144f4438b969e))))) (q (q (q (q (w 0x36c21c6c3f3029a 0x2af415c44b787e6 0x136e02c849889af 0x25a234fcc7d0f75) (w 0x134615089cb09a2 0x38e2258c4b11241 0x1aec39746a18542 0x9c67947df8bc6)) (q (w 0x1d8c3fa845e8fe7 0x254e2378cee91d3 0x14a2417c75f105d 0x5ac5b945299016) (w 0x220a405c55106ca 0x89c11189b70a92 0x26ae291862492b7 0x1892350c6a1139d))) (q (q (w 0x273e382884b1042 0x256c35089b70ea6 0x1b94374866b0a3e 0x1344012869b0d3a) (w 0x134615089cb114e 0x1c403487590f8d 0x52c3b148a7866e 0x3afc79e495b8282)) (q (w 0x27a602e849693a7 0x1160a680450709 0x1efa545c3e70861 0x1122549c3f707da) (w 0x3cc44ce4ab58816 0x2c3e1508f2a959f 0x12c2350c6a1136d 0x19ac15089cb0ce6)))) (q (q (q (w 0x3cdc38f8f448963 0x2c3e587893a936f 0x18925b9c0931ead 0x147c1ef88c90442) (w 0x1a6c34e86e91e5e 0x212c410893b004a 0xa844e587530e0a 0x1a7467648c98d42)) (q (w 0x3cda5d8c0250d36 0x232615089cb1192 0x30ce2ee85d714e9 0x24ec4db88c912d1) (w 0x1f2464c2a11396 0x1bfc464407d87ce 0x1c12464c2a11396 0x4b40d1493b98c2))) (q (q (w 0x5540058784936f 0x5562c98dce8017 0xe923c2c51f0979 0x1640fb4c3b8452) (w 0x27043398ace98c3 0x19ac15089cb1eda 0x8a43124acf9192 0x1b9c5d8851f1106)) (q (w 0x2084012869b0d3a 0x27043a989d31096 0x1a84464866b1eda 0xa844e58acf1242) (w 0x26742588b0e804b 0x3cfa012c8c9004a 0x134401289691cee 0x2b3c49086a10c32)))))) (q (q (q (q (q (w 0x3332012c2a11396 0x32424d42a18bfe 0x12c625f80e90a2a 0x3512268c3d31cc9) (w 0x313c476469b8826 0x383415b469d92ae 0x19341c346a1856a 0x34a41ea8c509107)) (q (w 0x11fc3f88d5e9193 0x19fc2a184ba88ff 0x248604488168fe3 0x22b24b4c127155d) (w 0x13ce44988ab09e6 0x255a4cec40d0721 0x19924e0c9d91872 0x2f7c1c849cb853a))) (q (q (w 0x100c20482e293a7 0x33ea557c0250722 0xd741c94acf803e 0x2ec634584ba961f) (w 0x2f7e3a4874112d9 0x33b633a86c31895 0x33be45b83d91285 0x105a67dc0251d75)) (q (w 0x1a2c3224417804a 0xfd43dd4d298d4e 0xebc2184d2f87d6 0x357e39286429a8b) (w 0x27644a08cd512b1 0x2b5c1cc8a769b13 0x2fec69482f718a2 0x38ba53bc0250e22)))) (q (q (q (w 0x103463d4db18b4a 0x96c1df836a9b9f 0x53e0a7856e877f 0x3cd2715c6c30e71) (w 0x1952717c62d0d86 0x59440b4e3984fe 0x2cac618815b1c97 0x255c4ec835d184a)) (q (w 0x3996012893f1156 0x25044948dcf1255 0x24a466688d49b9f 0x314c46c4eaf9282) (w 0x18f275dc89712de 0x38bc4e24ebf8cea 0x9d2773c27704fe 0x18b475f4f2b8d6a))) (q (q (w 0x3cbe49b8a231d7f 0xb8a203c025080d 0x9406642e3804a 0x28a60128a28819b) (w 0x226a544c0251511 0x94573489b804a 0x2c9e0128b2695cf 0x2f4a592c0251649)) (q (w 0x945de4bd3804a 0x2a360128a8c977b 0x31025f3c02517cd 0x945cf4c41804a) (w 0x2b760128adc973f 0x109a62bc02518ad 0x946144427804a 0x30c60128c309853))))) (q (q (q (q (w 0x317a5ccc0251731 0x940084c5f804a 0x2e760128b9c8023 0x521a6c0250699) (w 0x9400b4015804a 0x338e0128ce2802f 0x35b26a3c0251a8d 0x946ba4d6d804a)) (q (w 0x30160128c049aeb 0x370a6aac0251aa9 0x946f34dc3804a 0x1b7601286dc9bcf) (w 0x363a5f2c02517c9 0x944474d8f804a 0x36460128d90911f 0x211a5e0c0251781))) (q (q (w 0x9445e4847804a 0x2bbe0128aee917b 0x2c22693c0251a4d 0x941e34b09804a) (w 0x29ae0128a6a878f 0x3ae2726c0251c99 0x9464a4eb9804a 0x2c7e0128b1e992b)) (q (w 0x2bb247fc02511fd 0x1a6c49b4025804a 0x1a6e46a892b1282 0x250a576c159102d) (w 0x386415a4ebb9d76 0x3cc619584409c33 0xe5279ac01110a1 0x314c4674f3782e2)))) (q (q (q (w 0x1efa79cc8b7115e 0x1b1c5f44f3d87de 0x3cfe00b881697d3 0x14dc2958eb90022) (w 0x5c00a883c8a6f 0xd5455a4eb98022 0x242e125890a956b 0x37f27a2c6811a15)) (q (w 0x2c927a6c2690d1a 0x5479a4f538516 0xd1c2034f35802e 0x6827abc4450896) (w 0x99472a4f5b8276 0x105c6284e558d1a 0x2a241af8a6a9ebf 0x2a261e9837906e6))) (q (q (w 0x2a147ab83c914d5 0x2a027b0c8d50466 0x200a7b2c3d31b22 0x11227b3c011002e) (w 0xf242038f6994d6 0x29aa7abcf5707ae 0x3dae22584450806 0xf245cf8a6b18e1)) (q (w 0x370462b4c719ed6 0x3dae2108e4e9b83 0x10841714f6d95ba 0x30a66148cca9edf) (w 0x315a7b8c35f18cd 0xde47b882611432 0x7f2614cc2906e6 0x57c06b8ec99d92)))))))))) (q (q (q (q (q (q (w 0xe3c0f58e1e81af 0x9417183630752 0x7ae057803e804b 0x37f6134868f1bf9) (w 0x3cfa70fc67b1d41 0x1efa750c011002a 0x2b721d6c3ad0766 0x88c4344f3f8d96)) (q (w 0x1a3435386449ee3 0x3e06210873c9ef3 0x3e0e115823110d1 0x3e0c457823d10d5) (w 0x3e161348e1e9f07 0x6326e9c4171ba5 0xd2c171406580ca 0x1a541658f87867e))) (q (q (w 0x3e2e666888c9f13 0x2c627c6c1b505c5 0x10541714f8f84d2 0x3aac4e34f918836) (w 0x3e5627988969f27 0x110c19d83470049 0x18c3c24025881a 0x24fa3c2c18f0c46)) (q (w 0x145c3084f979382 0x32aa7cccc7b16aa 0x627cdc6050c1a 0x3e760088017002a) (w 0x222c08f8131107d 0x29ee1ae8a7a823f 0x255a7cfc36510a1 0xd2c3724e4b9c96)))) (q (q (q (w 0x3d9a7d0c6810d86 0x100c1714f67802a 0x1bdc340897a9f47 0xd744bc4fa592f2) (w 0x25e437b897a9f4f 0x5ac404497b8d0e 0xa2c20d839502e2 0x3ea66358ccb15ba)) (q (w 0xb4279bc2911e6d 0x9a4436868f14d6 0x112c1a38a289f57 0x10247d14347898e) (w 0xa3404382c6898f 0x3eb634686e49f47 0x5c44274faf9446 0x9847c84fb182d6))) (q (q (w 0x19ec1664fb39632 0x2b747d94fb5852a 0xc4e18986be9f67 0xb8a35fc227031d) (w 0x1112588cf911622 0x27e42b54fb7973e 0x289c55a49f988ea 0x25ea55ac61911da)) (q (w 0x147c311497b9522 0x2bbe1218aee9523 0x3ee60b082350341 0x3eee0b8816b1315) (w 0x30c2631cc630ad5 0x2abc2134fbd92e6 0x2c927dfc35d1656 0x51c61b4edf9dbe))))) (q (q (q (q (w 0x3b7e1ae8ede9f83 0x1c22799cf33059d 0x99459b46858d0a 0x5640af898a9f87) (w 0x3f1e36386629f8b 0x2fba7e4c0630951 0x2bfa5f7c2e315fe 0x8a43de4fcb95f2)) (q (w 0x39b634a8e6c8f7b 0x37aa3b4c7691c65 0x3f360a885e1042a 0x1ba27e7c5fd125d) (w 0x1c9419f8fd18d9a 0x18144974fd395ba 0x177c3b3856c9fab 0x3f5e029898a8ecf))) (q (q (w 0x18fa659c0831965 0xb8a7ecc6a70d1a 0x2b747288c07166e 0x2cde16682d1062e) (w 0x20da728cf6d06f1 0x21c40b4f6d82b2 0x2c9c1bc4fdb8126 0x17c1524fdd824e)) (q (w 0xf4c7288c669fbf 0x2cda728c379079a 0x9841714b3784d2 0x3f861b9837906be) (w 0xd246594fe3964e 0x32ce1078dea8693 0x114a3b3c14d0ecd 0x112a623cdfd188e)))) (q (q (q (w 0x37f611d8c4105ee 0x24aa659c5e11965 0x31827f2c8b507b2 0x199c4e14c6180ba) (w 0x1b5636a873e9fcf 0x315a7f4c7fd0955 0xb043c34d819b02 0x24c04384588583)) (q (w 0x11443468b371fb2 0x118c3224feb84d2 0x17ec4974fed8d52 0x28444424fef8be2) (w 0x3fce3168fd89fe3 0x3f527faca031411 0xc7439e4fd58c1a 0x2b747c386cb059e))) (q (q (w 0x3e1a614cc29079a 0x9a47ec4ff78832 0x16ec2e38f349ff3 0x144c7c38f329ff7) (w 0x25e47d28363140e 0x57c57649798526 0x1314284849a95db 0x11a43224f338982)) (q (w 0x3db27d2c68f04d6 0x294421b4f6d82be 0x2f1422a4ffd8c4a 0x2dce1158b72978b) (w 0x205a7ffc2770709 0x3b5a800c16b02e2 0x1a92801c5e107e2 0x83c477482f905e)))))) (q (q (q (q (w 0x401e298892ea00b 0x10c2697c75b1a5d 0x8340c44b4f969e 0x18c23784bea013) (w 0x397e2378e5ea017 0x3cf2806c0d101d1 0x28a47b44f3d87d2 0x8cc1a383d70792)) (q (w 0x3da67e382e2868f 0x3e441cb86f706c6 0x1abc2638442a01f 0x1c44012501186aa) (w 0x149c255402598e2 0x12c604e84b0a027 0x299a804c1472011 0x149c60a45a98b52))) (q (q (w 0x4056739840694cf 0x1c4439c851718f5 0x2c4e1128b12a02f 0xdaa54ac2251529) (w 0x80c50750198756 0x3fea80dc1470bda 0x29b470b4de39bc6 0x1b143334ffb871e)) (q (w 0x407e3578406a03b 0x28a219ec09d0679 0x408639384430d5e 0x408e779901f14ad) (w 0xb8a812c6c50dd5 0x16b449740d581aa 0x40a618b8666a04f 0x3cae31e8f2b0c81)))) (q (q (q (w 0x1b0c779901f0dc9 0x9cc320502b9782 0x16c332446988d2 0x40be35c86e4a05b) (w 0x118c64a852d0dd9 0x18fc31e87131b1e 0x40ce53582cea063 0x2fec6b586ef2061)) (q (w 0x1b445aa50318d4e 0x3fce1348ff2a06b 0xd545cf86c71539 0x40e6818889ca06f) (w 0x2a281dd03111bd 0x23aa054c1d10156 0x131c1c740ab828e 0xf5c2039034a07b))) (q (w 0x1a2c8185035973e 0x337666e8384a063 0x265a637cc6f098d 0x54403503fa062) (w 0x286a820c0170022 0x40c44d15043829a 0x1f2e3e5836aa08b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,139104999710901),(3,1491011),(4,13909313446075121041416),(5,51509329287318229683830175380585627652),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(18,631425892489710327135999434904),(21,515044718053547161499015979150),(25,7674566192526900969608),(34,11437373169105750794247),(38,129659876868988179732037639),(48,4848065412375731341483195644313735),(50,10330320810210796642311),(62,140203705229375),(84,386578382675321619935310031556661039235089),(85,9150296695277598482455),(86,2150158270771006118234128973406212),(90,7563957791726800871560),(92,1067465272343003277),(94,1148548761964372158),(102,4422080338314117699579800034803847),(106,837764099362381959),(107,4503234736435614099234905578946695),(109,113260906135695),(110,1697927434773184544),(123,2040024),(128,140202632405182),(129,38688024583653881769361430),(140,1035941177416278183),(143,6678405983748827086872),(146,316938946591989954306904424473),(167,1540278906014588947),(170,7933005268139210096788),(171,212945636025492529259076435972),(220,118761350340756),(223,118761349914757),(233,4722911475605672017952),(239,1035950524204638342),(243,140202833731774),(245,59243416400319521383055493),(258,9150620954448621805607),(265,711654512695975969),(298,11474451344426015399991),(299,77077802650529023699435670),(303,1315079681447600132),(310,99517413433477),(316,1396185707164590121),(323,886453928013460628651850924038),(324,10847144907794660253702),(336,1148557008301383839),(341,548888),(342,14430101705),(351,316951037252296291031613628441),(352,1265568125979009046),(361,13909313428480787251208),(362,307041168527758110209454997532),(365,38388006954235494054682697),(367,12987084358469326397520),(368,38689205319392536371265568),(369,12483674284),(378,9408978994413220364461),(388,972895731106242695),(390,170427993677839),(392,106115489931424),(393,1648378493358686271),(394,128452426897000134244352014),(403,1008928926440472734),(409,96718788228420167769726993),(414,62871558999301202585575569),(419,1139516819939516569),(420,52292277418492987725455495),(422,106115355779217),(446,8782540868951955669640180626825224),(447,316932297389270077608584019990),(453,316932297315451567319388684296),(454,38388006882169101775986713),(464,981889732597473426),(466,96718788228421267012976657),(467,226507986247784),(470,14905446628856040955950),(479,11363433064927097757716),(481,1148557008100139167),(483,106113543676049),(515,140200686117036),(523,140200551833772),(526,1148544911525994671),(530,5152281742740121736583994464714894),(531,9371810781190369230996),(535,100616454529047),(550,80273342496835),(551,96718788372538105765789725),(552,99517144965267),(553,108311694327940),(554,109411205955716),(555,116008275722372),(556,124804368744580),(559,178125984538628),(564,1044959371854258309),(575,33551454981417354465230854),(586,102265185861787),(587,963883583378350214),(588,1035941177416278150),(589,1035945575865442438),(600,315820256148460409418912161107197832716433),(603,21270224056100978138143382098443239432),(609,12987084341975980441631),(611,106115691372716),(612,15053020595190753755202),(614,112709740839044),(616,1139514621720789020),(617,113809252466820),(619,11843278096073809494024),(620,120406322233476),(621,1035941177416278159),(622,14093884498192089227295),(629,130857454641328),(632,887303695062114436),(633,7121127828872801714200),(637,1612345848116158543),(639,886471458323293278057397870624),(640,7674638256168252850309),(643,869298644079050780),(660,262472305868950137102397882384),(667,9298172442926567202940),(697,28412966809682178847457300),(712,16711868617),(714,124524082079556639459106845),(721,16711950537),(724,16711753881),(731,9371954918370892693659),(740,316944085707364481190712188936),(748,119688342092277903713206338),(754,106390194929463386641268767),(777,1144037465621446814),(779,74960817064825511073480744),(791,8707908164912011411631),(813,77078245421935184387170482),(814,136904701436071),(827,70125667467947571225632921),(834,16711999657),(845,626464761902786407186028724254),(846,76169447826614099730939934),(847,2150098843603716468584700197396484),(848,732948758678933967724783665156),(850,200118431744044),(857,1139538264241840324),(859,1017926228882333860),(863,10330613566177009631240),(864,1648386740299874350),(874,9408965499558397722799),(875,1144045712428351662),(878,140204712665278),(910,5152356029419381379832756267360411),(913,1130533811484336284),(938,1751936540138848260),(939,11437553313091718209561),(940,1769950938648330244),(941,1787965337157812228),(942,227053312335910),(943,1751958533056086060),(944,1823994134176776196),(945,1842008532686258180),(946,7748447747163028619411),(947,4685909891719199383577),(948,31435871731111196889497625),(949,188570405363750),(950,3547445),(951,227052842434582),(952,1769972931565568044),(953,178283314408939000453610389508),(955,7785431306752970793092),(957,3318031),(958,3547409),(959,3252501),(960,19949194611137382822494212),(961,576527277656399913),(962,3925312307085574264795925594679528632835317780),(965,3449113),(967,3514649),(968,3547417),(969,3350811),(971,3416349),(973,3547421),(974,3514655),(975,3547423),(978,3350821),(979,3252519),(983,3449129),(984,3481897),(986,3547433),(987,14352044320389790793794),(988,14942340130748496445506),(989,1783483730447679532),(990,12987084341975041187857),(991,1819512527466643500),(992,1842030525603495980),(993,3252549),(997,1265544484197007380),(998,3449141),(999,103366375415981),(1000,1337638912679927846),(1002,118760746164371),(1005,3547447),(1006,1148557007630377119),(1007,14093889002892302229583),(1013,3547457),(1014,3318085),(1016,8523409190730717511876),(1017,20856405592772658254225414),(1019,80273342496875),(1021,3449161),(1022,3481929),(1023,3514697),(1025,756685010740740136),(1026,14610298737421724516418),(1027,900800198816596040),(1028,864771401797632064),(1029,100615985537171),(1030,227055460081686),(1031,3449175),(1033,1544805049455984734),(1035,1134987379439861884),(1039,1909579574627926048),(1040,3514721),(1041,1143994578694602878),(1043,31435871654534059164729352),(1044,3449191),(1045,3481959),(1047,4021867631414518071340),(1049,963850593599782998),(1051,819735405523927094),(1054,1035908187637710950),(1055,684627416702812184),(1058,3449209),(1059,139101174423712),(1063,1008886589873487968),(1064,810728206269186100),(1066,3416445),(1067,851279296895164548),(1070,38388006850631808615448607),(1071,69520245214845787398537369),(1078,106115422920873),(1083,1062977069301235887),(1084,657604719426961424),(1089,93695846661227923003334678),(1095,140200686035104),(1100,136904097587350),(1101,1040435979809554582),(1107,12130544221903226470881691335905116169),(1112,1139516820744831129),(1117,569519521424225367597751271558),(1118,1148557006153900192),(1124,9408839382824771641501),(1128,4706091024657542299553403883536518),(1134,711649014467035166),(1140,2804215883863232135172),(1144,12987084341975980433433),(1145,1040449724912705683),(1146,1148545462221480112),(1147,16711999641),(1148,129757943029959),(1149,118761216090248),(1150,139104932913369),(1151,1148557006153957565),(1152,96718751587136349269131295),(1153,106390158144070976665034777),(1154,106393183410099065501261856),(1155,9372008966515296960686),(1156,8523364151435908554902),(1157,1013431976446140561),(1162,15101141128),(1168,76169742915970285777748092),(1175,1117012568181407864),(1181,38690090808144070837764128),(1186,9408911464059450671280),(1187,1013428676904157317),(1193,99139259480959275338375193),(1197,15089828501747556081668),(1198,887309742174822532),(1204,1139511323186667673),(1209,9150409303414520447096),(1211,1396163717603188767),(1212,70126220897290829648175254),(1213,8523301086195570884740),(1214,99517749035161),(1215,238048428613654),(1216,999919528296767638),(1217,1148555359033942175),(1218,210560637919254),(1219,4686036011201939824671),(1221,1116972980930379896),(1223,9298023803795214139540),(1225,130857454805197),(1230,1148524020133937302),(1237,12987084341975309688864),(1243,972861642218995845),(1248,76169447894168094276288566),(1253,8560329705973257527431),(1255,4722911475605671903264),(1257,115459168083251269515337822),(1261,96718788228420168440872991),(1262,96718788228420168440864797),(1263,1540287703718486089),(1264,139104864895004),(1265,2892057),(1266,38689205319374392080367624),(1267,104465887043734),(1268,963883583378350231),(1269,38388006895662306659917849),(1270,28412966809682178847457288),(1271,3579060201952221798408),(1272,12618009843414641926169),(1273,869294245831483545),(1274,9408812373322977894598),(1275,3383639),(1276,31435871762645741338132488),(1277,255044061059611549399232200712),(1278,31133308234815862091358230),(1279,3383607),(1280,2547993),(1281,154485544902678),(1282,2287643980713353723924),(1283,1071984270166614182),(1284,10330568524683647590420),(1285,140203706269907),(1286,3468379737512246435871),(1287,3468379716618840883220),(1288,28412966823192977729568785),(1289,1396163717401862175),(1290,3383679),(1291,689133764974657566),(1292,140204712517791),(1293,4722938491705206751254),(1294,576530577130709023),(1295,1013428127551529110),(1296,972892981723308165),(1297,130304208502836),(1298,10330316306611169271816),(1299,9297884160865784561694),(1300,106115691282591),(1301,7969862721992052097160),(1302,977386680309317696),(1303,119307280253000),(1304,119305065267224),(1305,1013431976445812881),(1306,1589822351347335190),(1307,4722938500501971124256),(1308,316951037510550711912844738592),(1309,1013428127148531847),(1310,14093884495993535733822),(1311,76171550976138523995766814),(1312,1148555358362935455),(1313,33249297426092078395867158),(1314,1148518522240098454),(1315,1855536379099480096),(1316,139103792021700),(1317,13490135187),(1318,977386682523910208),(1319,4722803383716385701920),(1320,2892097),(1321,1148524020469325969),(1322,316951036920097241478629343240),(1323,140204713017532),(1324,129757943062724),(1325,977381184965771318),(1326,14093889002891697987639),(1327,968384434159108228),(1328,2629943),(1329,176475777458214),(1330,57429843203460139597349006),(1331,99135754568056224505733137),(1332,84122639171612),(1333,106115355779241),(1334,106115489980583),(1335,1116976830227611700),(1336,139104060145843),(1337,1143998427991883828),(1338,262470492037476332793191841836),(1339,1148557008100204740),(1340,118760678555720),(1341,824258248953741447),(1342,103366241001619),(1343,12617949331),(1344,106115624304809),(1345,36573843402994766131363872),(1346,1148524019664019609),(1347,869295344739147911),(1348,9408978994412616229012),(1349,11806776465076047544352),(1350,105015844151461),(1351,3416373),(1352,12987449150588899278880),(1353,14905541226988472623148),(1354,10330613552982870097937),(1355,855784546259771542),(1356,3383655),(1357,100617462030484),(1358,139104194724016),(1359,9408852906269245431961),(1360,1144045712428294318),(1361,8560307171481238175876),(1362,1139538263033618601),(1363,194070111248406),(1364,38690312137559853796425750),(1365,7969862734086948462728),(1366,968358042658701342),(1367,869295345343234198),(1368,905329639316308104),(1369,1139516820409262233),(1370,623989788998452445540986126366),(1371,118761349873797),(1372,1396185707835744294),(1373,38690311993429820635922464),(1374,2629929),(1375,127558517072036),(1376,1017933926403367090),(1377,16712007881),(1378,711652310518341665),(1379,9408969986663605567636),(1380,316951037916365554791446085664),(1381,210562785665046),(1382,96718788507646093647151135),(1383,10920940888539839766533),(1384,2892105),(1385,316944085707396009139433111560),(1386,2596405950115504647231149126713352),(1387,140204713033950),(1388,4722938491703528972326),(1389,900803498021822473),(1390,139100905971886),(1391,100617461989524),(1392,1540300898059345990),(1393,96718788507646094117044256),(1394,1589841045729558590),(1395,824258248282652820),(1396,3514711),(1397,2810167),(1398,9297875169613139968124),(1399,123708011634845),(1400,38689205319392536505581600),(1401,12987070831177568362528),(1402,127558517104836),(1403,8781695134059420057773),(1404,130857454665901),(1405,1544805047442587680),(1406,16712007895),(1407,140204578291884),(1408,423386197419933718),(1409,1071984268556165296),(1410,1855553421731151904),(1411,257515709381291302889053274120),(1412,1148539963052540076),(1413,1261090910939324424),(1414,1585381976390246432),(1415,100617462005910),(1416,549700692219197856098387468438),(1417,10330613552982870114321),(1418,1017933926738911410),(1419,11806488233050628382752),(1420,103366375415972),(1421,207262103035942),(1422,999917878962176135),(1423,1040433780048076967),(1424,316944085707396009139298893832),(1425,99135754459968184181399577),(1426,106115557138606),(1427,103915996954781),(1428,139103792021668),(1429,99517749108884),(1430,1481701871268839432),(1431,76170591709399203657646216),(1432,756683907134595081),(1433,1265581870545502240),(1434,38689205256323997297180680),(1435,1139538261221646472),(1436,19647073881740212246355976),(1437,864776896871931929),(1438,18740379517029239962648584),(1439,391851654179504150),(1440,257506036793998641153001570312),(1441,154487222747158),(1442,12987084341976450179097),(1443,1585389672971640864),(1444,7895855029175781105673),(1445,10330424401798990340103),(1446,869299194304913553),(1447,316932297389292586809755336712),(1448,11437274089914821238809),(1449,4722938493354474258464),(1450,140204713033918),(1451,6715326459403781218327),(1452,10330505461644010881029),(1453,127558516768901),(1454,8781695128561727701157),(1455,10330505466592283009046),(1456,118210654806169),(1457,9408965508355497320607),(1458,10330415389651463372805),(1459,62870636653085369849487502),(1460,316941969976562748141802356758),(1461,7674624745369370738828),(1462,67102504256071074493677710),(1463,1071986469257216049),(1464,63475173286816934754680979),(1465,6235715655576512020613),(1466,824246153520529555),(1467,1148548761762881695),(1468,1445725855640322080),(1469,16712007833),(1470,8191075032088595030158),(1471,1396151622304055327),(1472,122060287959190),(1473,124258908332187),(1474,53199193175658590463164552),(1475,96718788228420167501348881),(1476,76169411045732989051043988),(1477,136904768757975),(1478,118761685811348),(1479,96718788498638894392385561),(1480,14093889002891228225567),(1481,1337586683192967176),(1482,89464347903039054343880729),(1483,103367843513964111937658905),(1484,869299193835159697),(1485,249),(1486,1148524020469334161),(1487,139101174472878),(1488,62870636662092569238446216),(1489,15503769766),(1490,2040033),(1491,2040039),(1492,963857191877664901),(1493,77077544414117043620905126),(1494,8302007728900404797638),(1495,123709488136340),(1496,972891882211819716),(1497,9150553435095270719608),(1498,869294245495963796),(1499,9408965501208202059959),(1500,89464348038143194538647559),(1501,869298644079460476),(1502,106115154485408),(1503,31133308234815862091358239),(1504,140203236270257),(1505,106115020202144),(1506,896316943107244164),(1507,314470321470415540720478142508),(1508,16711999704),(1509,100617461899397),(1510,102265051635858),(1511,972869339471618183),(1512,7969808689242353901701),(1513,106115489857695),(1514,1013431976446255264),(1515,8302007728900270194847),(1516,1013428677844263072),(1517,1071983720075149383),(1518,1040455769877504071),(1519,1135012667871715449),(1520,9372081014208897974367),(1521,869299193432563872),(1522,106115020087441),(1523,106115489849489),(1524,69822218383805565361184913),(1525,1040435979809603759),(1526,1612398074985766950),(1527,77075957791451526288629917),(1528,1148524020133937318),(1529,68009752068147399820951688),(1530,123709958054038),(1531,103366240837765),(1532,1035937873579024425),(1533,16980590780),(1534,1044962122310688903),(1535,1139534413736353945),(1536,972892981387763865),(1537,140203706310846),(1538,539806844418294389203784573063),(1539,124807187701924),(1540,140204511650014),(1541,124806717800596),(1542,11437373174605322436639),(1543,1148555356685082799),(1544,130856984846512),(1545,1067447680156934276),(1546,99135754491495030840434705),(1547,869295345343258784),(1548,824256598411124871),(1549,1040432131183132807),(1550,138004548583588),(1551,67102393539577835217404049),(1552,77078245228254011124416646),(1553,9298023808193663434908),(1554,99517748904069),(1555,131403921899695),(1556,5172640916716943117333512808726664),(1557,100617462079638),(1558,9408852906269715611798),(1559,963870386419851397),(1560,1148518522441531542),(1561,2150175607069896720337866884235308),(1562,4686017978110256078873),(1563,4686035992508765560854),(1564,1148524020133961878),(1565,96718788372538105765634065),(1566,118761350307988),(1567,532369531816794499237045960839),(1568,1013416030843011231),(1569,8486358058453056209064),(1570,1135011022027219100),(1571,7416406362082459566212),(1572,65289927250955013417255044),(1573,130857454854342),(1574,972892978166177925),(1575,869295344537821334),(1576,140202632265900),(1577,1148518522441425049),(1578,9297978755151536250903),(1579,1148539962448511135),(1580,7896021713497137275014),(1581,103366241173657),(1582,38388006751549868504039456),(1583,1148518522240204950),(1584,8191250673024489439367),(1585,103371643980143588660666420),(1586,1148547662855143593),(1587,77078356052838589796892830),(1588,99517749076101),(1589,824258248953725061),(1590,1144052852475240513),(1591,9334921801040758481065),(1592,1139516820879122592),(1593,14430052500),(1594,7047444454062500708488),(1595,103366241173637),(1596,2040023),(1597,140204712902846),(1598,14647012062339038109700),(1599,14093889002891899527230),(1600,10330320812410021150725),(1601,12987084341976248877087),(1602,14942159953224739758086),(1603,8560239617486827618436),(1604,7932901679850289528979),(1605,968373436358566035),(1606,4722938493354943954976),(1607,1396149973036507155),(1608,869295345343127702),(1609,968380035039142047),(1610,981897982156251301),(1611,12987084358469326430240),(1612,1035937876733272169),(1613,9408956476415150063646),(1614,77078171589914098054824056),(1615,10330424396851120906248),(1616,13208337187766832390185),(1617,1044959372927860885),(1618,9408979024650863870072),(1619,9150589481488032718968),(1620,1396172513025007638),(1621,981897982156210240),(1622,62870636594536924620849285),(1623,1144034165945630846),(1624,1540278906014343187),(1625,4722803379864336539670),(1626,1396149973036556313),(1627,12618036865012607426579),(1628,1445725857653702718),(1629,7969961827575153287318),(1630,9150553421901131186296),(1631,1720445434922934319),(1632,9408708775685859303581),(1633,7969898763983680381063),(1634,32038895664264827462058000),(1635,1396185707433091110),(1636,127008492937417),(1637,103366375415956),(1638,1148557008100057247),(1639,1148539963723669685),(1640,9298127387684947132540),(1641,1612345848115683335),(1642,1139516820879220884),(1643,3088665),(1644,9298163434072474353694),(1645,1148545463832150192),(1646,4058752127205888016406),(1647,1139516820879220900),(1648,1148524020469522608),(1649,76473118285205137123434641),(1650,1720445434923409502),(1651,86441664311034065799340054),(1652,154489974628456),(1653,140203236507838),(1654,17114652870),(1655,9334903781686459678748),(1656,13208337187765423038502),(1657,19949194611138482535448580),(1658,108312969494662),(1659,96718788498638895130607647),(1660,99135754568056224505602065),(1661,1148557009173799084),(1662,1148555359436914878),(1663,127008023060630),(1664,9297974246605583335548),(1665,163286067650664),(1666,38690090808134723579445256),(1667,257506036793989633953746812936),(1668,8191327264457945718919),(1669,1148545463832068262),(1670,7932955736241568268447),(1671,972895730300346391),(1672,1135012667871666273),(1673,1396146123605008409),(1674,139098824359964),(1675,76170591758970140002320532),(1676,140204712902863),(1677,3088743),(1678,140204712624301),(1679,140204712566957),(1680,10330568524683177787400),(1681,7637744768021773295756),(1682,79173158928400),(1683,8043748802220925706372),(1684,139101711401124),(1685,32947139699609123953328172),(1686,33551602663459632861003820),(1687,2150098845719631791801134055735300),(1688,1589788262325731336),(1689,38689205319374392080384008),(1690,14905446628855839596585),(1691,1044962122311065775),(1692,981902380337037398),(1693,869298094457880751),(1694,869298094457880735),(1695,21269757543339866656112722941657268249),(1696,1148548762098712766),(1697,9150287690829337731133),(1698,96718788228421268220936221),(1699,1148557008100057269),(1700,14130782456952109105184),(1701,122060220711062),(1702,38690312124036959078678560),(1703,15237587135461690187831),(1704,13023977846617617973310),(1705,227053312335894),(1706,140202632290476),(1707,1148548761762930847),(1708,106115154485405),(1709,1139547059797999736),(1710,89464348038150891455676424),(1711,1139534963693559972),(1712,8191327264458147487945),(1713,38385424085766964454301704),(1714,9150661547879103561848),(1715,1117012568382709880),(1716,76166975773704256911294488),(1717,16980082875),(1718,1148557008100040863),(1719,1139516820879220889),(1720,9372080983420290474079),(1721,10367822327739895283720),(1722,1139548157161939118),(1723,12101951378659562012680),(1724,9371914347487110922366),(1725,1396185707835744278),(1726,38690312137547757826342943),(1727,2941239),(1728,140202632118431),(1729,122408425186410819356295234),(1730,2109531549725444853037173026586632),(1731,1044962121573064870),(1732,76773910655343426886090804),(1733,7969862721992052097172),(1734,9408965499558397796542),(1735,12953534641),(1736,1148557006153965749),(1737,138000857333908),(1738,999917328870326343),(1739,999917328869679127),(1740,316941969976531196553111699464),(1741,8523368657784918950023),(1742,99515802632220),(1743,7674633752568625479820),(1744,176475777458198),(1745,109413554888838),(1746,118210990350469),(1747,1945625414278447136),(1748,1860056469454905366),(1749,70126220951332925597876358),(1750,8560262142083443769477),(1751,972892981387763859),(1752,1013431975439237273),(1753,140204712763580),(1754,65289669010057028514799751),(1755,139654890217658),(1756,8191327264457543311495),(1757,8523395679932774531204),(1758,140204511314095),(1759,7674633752569565028492),(1760,1148555358832525471),(1761,99517749117085),(1762,2040009),(1763,887312492833161380),(1764,7895918079571503816727),(1765,1396151622303997977),(1766,12101960372664677203976),(1767,76472749255711228795732020),(1768,421967749342159459622661945971799740268548),(1769,9408663734191960457385),(1770,1148538315999994054),(1771,1697904892972556313),(1772,16711868569),(1773,3088737),(1774,213312571277356),(1775,106390194929471082819952657),(1776,316951037916410611678642102313),(1777,626465669925654504324447068212),(1778,7969898762884168753285),(1779,9408708777335462297748),(1780,7969817696441138839687),(1781,4722803383716385390614),(1782,7969808679346279424133),(1783,1035950523265114246),(1784,69521204589670402100478086),(1785,7969714103204348756103),(1786,1540287703248609302),(1787,1396163716931960851),(1788,2039961),(1789,972865490711117959),(1790,1013416030842953887),(1791,62870636653085369849487496),(1792,98967321780264),(1793,127558516908205),(1794,8191327264457945768071),(1795,129757943226532),(1796,5903665252851260727429),(1797,36573843402994766131363857),(1798,1315079681783144452),(1799,52896666541324006669254792),(1800,118761685827734),(1801,130857722839121),(1802,12618036868861838041110),(1803,8486358058452854882472),(1804,732917933985560745725237952520),(1805,53198824209243672341971077),(1806,227054990180374),(1807,127006747730084),(1808,1035925232349929606),(1809,69520245214845237038596230),(1810,1062977070509400240),(1811,100617462063261),(1812,99517748977797),(1813,140204511649982),(1814,4722803382067117948950),(1815,17114652838),(1816,1013416029299310728),(1817,1540278906014588953),(1818,537317966911333167452860252293),(1819,137454457340082),(1820,108202919607636518030991401),(1821,12987084341975510655001),(1822,887312492832915590),(1823,10330415389651731947542),(1824,10330613559580208341014),(1825,10330613566177009647636),(1826,136904097587335),(1827,3468280650071825137689),(1828,8523395679382683246727),(1829,76167972019532010070442038),(1830,9408654726441876037777),(1831,140202632265903),(1832,77078356052833091903062164),(1833,129757941997617),(1834,13154754729),(1835,8707908162161353261224),(1836,71335183664430754255143077),(1837,8781695141208057831625),(1838,9408884439714182586569),(1839,1044962118283944007),(1840,8302034751047723122833),(1841,972895731106570390),(1842,76167787439489182427676696),(1843,10330505461644010897425),(1844,17114833084),(1845,103366241099924),(1846,905319743711641736),(1847,140201625632927),(1848,1139548160517480621),(1849,140204712665261),(1850,75264118773202451481346248),(1851,1008912431551160473),(1852,8302007716801951219860),(1853,116010624778388),(1854,3210048738393241862164),(1855,314467903397401868480129982505),(1856,3800421130838347161622),(1857,1071984268623028369),(1858,6235715653377287422097),(1859,115457101809195093984813111),(1860,8191322758109539254407),(1861,12987084341976450195481),(1862,138552827387990),(1863,1144031963700273247),(1864,96718788507646094452449305),(1865,96718788228420168440864793),(1866,1062977069368484009),(1867,968373436022988947),(1868,12148088979),(1869,8560158541147924627616),(1870,1071986467646464175),(1871,118760745894035),(1872,1135026966690889852),(1873,140201759989950),(1874,70126220906302428560302276),(1875,16711876777),(1876,999919528296767623),(1877,127006882062505),(1878,138553499181212),(1879,76472749255711228124626974),(1880,981897982155882520),(1881,1062977069435707568),(1882,129757943029936),(1883,99516138307731),(1884,1035947774888738918),(1885,58035117630345624288477208),(1886,1396163717401862169),(1887,15839584452),(1888,1860034479021023257),(1889,12987052816779058880544),(1890,10330415389101976133654),(1891,792726454291046533),(1892,549711269803552101045015560334),(1893,905316444572688532),(1894,106390194929471082820001809),(1895,8560068465856640852101),(1896,1540300898059345942),(1897,170980367065110),(1898,1400671166997651487),(1899,423386197889835039),(1900,2039977),(1901,31133418915280303409061913),(1902,103366241173677),(1903,869298644213735593),(1904,12987084358469325946911),(1905,1540300897387995167),(1906,1121511769090990233),(1907,9408974452871380934695),(1908,968374537145360519),(1909,65591346981561035033682073),(1910,1139538264241643693),(1911,8301827550826086908040),(1912,138553498476640),(1913,140204712976574),(1914,999917878961578119),(1915,11437553330685045162015),(1916,10330568530181138620424),(1917,119305065381912),(1918,136903760986136),(1919,14161617060),(1920,86441664369572614550757395),(1921,130857387352233),(1922,9298059812248247607377),(1923,572010483352567839),(1924,1071984268623061157),(1925,1319590975911280644),(1926,115457138711697588155506750),(1927,1008926177124515936),(1928,262470492037476332790507159556),(1929,8194885800189954724829349793832992),(1930,12987084341976450474013),(1931,7121298999746992775313),(1932,999917878961954963),(1933,1044931881915957381),(1934,711654505246302225),(1935,999917878961954969),(1936,3468379734761185419284),(1937,8560329705974398263431),(1938,119687567288493311217205314),(1939,93998705134287252797775901),(1940,38688024574643932124913686),(1941,76473118397796776538341508),(1942,589329282504743889796995547270),(1943,882804491333451828),(1944,869299194304921649),(1945,574473699433001609407595872390),(1946,981897982156111924),(1947,855784545857036423),(1948,54709649410832983379918876),(1949,972880885753053337),(1950,14905446628856175190060),(1951,1148557009240957109),(1952,972865490711109768),(1953,1396172513494884393),(1954,1148544911861424294),(1955,96718788372538105765691417),(1956,89464348038150891925479432),(1957,15827545123067422515222),(1958,107764287611028),(1959,11363464594522200317977),(1960,1860034478551121945),(1961,7121294493398921978023),(1962,1540287703248461831),(1963,1148557006153785504),(1964,1540282755446136851),(1965,972865490711117847),(1966,28412966809700321191993352),(1967,140202632208556),(1968,631425891714888518797667762206),(1969,89464347903039054343864345),(1970,1148557006153883817),(1971,981897982156013608),(1972,8560329705972452130982),(1973,140202632143007),(1974,6715330999293802741814),(1975,1148522920823586975),(1976,5756032705080064180249),(1977,15089914069593136472110),(1978,1860043277261791305),(1979,1445712111543705673),(1980,139101375635620),(1981,20771337592410081520240230993746149422),(1982,2535563670948496279326200072478766),(1983,1540314094212227159),(1984,1148548761762783391),(1985,725163654659670032),(1986,127006747828393),(1987,12483698857),(1988,7416428880081804624008),(1989,77078356052833639711621144),(1990,783720903834050715),(1991,103366375415977),(1992,105015642783903),(1993,9371837802787327950950),(1994,5608377720134768689176),(1995,76169447754543311553478708),(1996,77078356061860084581908638),(1997,9408843892471847182400),(1998,981897982155915292),(1999,6752319077325906935860),(2000,1148547662855119017),(2001,6494042136800291659911),(2002,129755862343813),(2003,1040432131384615062),(2004,626455695070067496728996773952),(2005,905329640121639048),(2006,130857722839209),(2007,8781460923787038916660),(2008,8264965591174996852832),(2009,76471605571119701638324383),(2010,1040424433662099591),(2011,1139516821348925600),(2012,8302007711304795758740),(2013,9150409306713055330424),(2014,631424380188683624285903814776),(2015,1144014922813980820),(2016,4686035992508765560857),(2017,1139538264241578153),(2018,9150301217023463555192),(2019,1044962122311000230),(2020,12101681162681919782980),(2021,9408970011955795984558),(2022,4722803379866618486815),(2023,74961702855362755492569208),(2024,1062963875161702575),(2025,9334989363831664713897),(2026,9408956492908697215096),(2027,9150337241971252297848),(2028,139103388901540),(2029,9297920205609078169724),(2030,815247201072816281),(2031,1035937327917416615),(2032,846776247426293908),(2033,815247201408360596),(2034,9334903780586948034588),(2035,74962182511230070920511590),(2036,15680200880999730036744),(2037,139100369002649),(2038,127557107785892),(2039,9408956494009484279928),(2040,5030394144708171422836123806933014),(2041,139103724544169),(2042,26296424220598897903583252),(2043,1148522920219582623),(2044,139103388999849),(2045,69520355926840925008314536),(2046,38689205256342141588078624),(2047,170435509936150),(2048,9297983259302731743356),(2049,436896996973273119),(2050,9371657627461319139353),(2051,9150598490336890814584),(2052,10330568530181138620436),(2053,8560226109437797523465),(2054,62871780364728738858016904),(2055,70126220757663846895968406),(2056,9335119960524209971369),(2057,99135754568056224639754248),(2058,140204712665279),(2059,140204712779966),(2060,1387212592636002324),(2061,4685864824934183936020),(2062,1044962121036120230),(2063,1148557009106772159),(2064,9335178507319365730463),(2065,1148557008704118972),(2066,1044962121103302832),(2067,1117015316960477304),(2068,8781695141206178537647),(2069,1148557008771539137),(2070,8560329705973257265287),(2071,129757942775919),(2072,139101711376572),(2073,8560158547195238596744),(2074,1148557008704118973),(2075,9335097463417129640105),(2076,76473118249173588908769304),(2077,76473118249173589311422494),(2078,869295345343234214),(2079,9335061413729053442120),(2080,981897982156275784),(2081,38690312124049053706543129),(2082,9372085506265666535496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540566,get4 s2540566 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540566 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32aa823cd6b1b1d 0x2fec37287130d8a 0x18f417b82ef09de 0x1a9c316863f1cae) (w 0x19ac153866f12ca 0x4076241901ca093 0x1aca7d0c6af1f41 0x14b481246b388c6)) (q (w 0x1b1c29686e2a04b 0x35ac38982e31956 0x40a2825c6a717f6 0x1b1c37186e5095e) (w 0x18f4231904b15ba 0x257c4b2862d1dda 0x1a9c33586730cde 0x40a636382e2895f))) (q (q (w 0x412e36186c5195d 0x267a826c41905c5 0x1b92827c67d0cfe 0x2e82828c6af05e2) (w 0x1b1472d4ba1868a 0x414e18b86e49cb7 0x1b8a82ac52d1e69 0xc8482950578d9a)) (q (w 0x17b476a8ef6a0a7 0x1b24813873a9dab 0x1abc3568cfb082e 0x333277bc71114ae) (w 0x8644614ccd9faa 0x395c177863ea04f 0x397e13b8e5e9caf 0x39fa7b7c4191edd)))) (q (q (q (w 0x9dc3334e7f88ea 0x11bc55c86b920b3 0x27dc50a8ae10e6a 0x1c5469b82e2a0b7) (w 0x3e440fe505d8dde 0x381e33a8e06a0bf 0x418603982231a0d 0x632831c6051ecd)) (q (w 0xe641f0506580ce 0x1e410c838a87c3 0x419e76087868717 0x262a035c06b056d) (w 0xdc27850698102 0x2e627b80b8806f 0x3c7a278c35d18d1 0x5847b644f78b12))) (q (q (w 0x3db63458fec9e3f 0x396a7f6c67f2039 0x182c6b64e5b8cfe 0x3d263378f48a03b) (w 0x3c5273ac5871ce9 0x1c7c7974f158ea2 0x2fbe5938bee9e5f 0x35a7d4ccd51f51)) (q (w 0x10ac55a40d78026 0x38d62af8e34956b 0x33c2030c6c700c1 0x1d245644cf18506) (w 0x274e37989d29593 0x25e2464c4131191 0x12bc82449798d02 0xd261168348895f))))) (q (q (q (q (w 0x18206bc4d501ad 0x1d2c15f40618642 0x32ce0a38cb2857f 0x1e1a824c0791a41) (w 0x10646ba506b8ede 0x41be2848660a0db 0x1baa838ca032091 0x63a839c52d0d9a)) (q (w 0xe5a83ac22300ea 0x17cc7e750778de6 0x23d47fb873c8be7 0x144c4f44fcf8d92) (w 0x25e67818eab12f2 0x3eea4f4c68b1491 0x307c58850799e36 0x35fc3294b119f22))) (q (q (w 0x33ea6bfc27f0702 0x3cfe68f8ef71e7e 0x7e283dc2190311 0x89c445507d836e) (w 0x18c25f507f8442 0x3f547c05081831a 0x108436a4f8197de 0xc7471746d58c1a)) (q (w 0x2cac7de50839de6 0x3b527dec35d1796 0x3b043f04ed584fe 0x151c19e50859e8e) (w 0x421e1f98a1a867b 0x26ca844cadd1fc1 0x271a845c91b0cde 0x1c9a846c9270cde)))) (q (q (q (w 0x1b0c20b86af20a2 0x1cd2828c7111de6 0x177c5708b1b1cbe 0x397e4208a1513ee) (w 0x1bdc1c8508f87e6 0x18b472c8e06a123 0x3bcc7d084169cb3 0xe5c1f387349f43)) (q (w 0x199433386f70d72 0x2b842b6846f0276 0x424e2ef89f7142a 0x381c71782bb18c9) (w 0x25ec4bc42bb8d4e 0x5c4411495d92ba 0x335e66b818892f7 0x5400b801108b1))) (q (q (w 0x9a43928644a12b 0x173c46150979f1e 0x426e0a08a0ea133 0x21425b8c55116e1) (w 0x2f2284ec17102d6 0x170c4dc48fd91fa 0x16f42e58f66a13f 0x428e2e78b3aa143)) (q (w 0x1a6a852c40d202d 0x1a6e2ea85df0bc2 0x622341c6831585 0x17840a3862313c6) (w 0x16f42358d649587 0x1a9c31e8e570dca 0x2e9c6b2c62d0cea 0x33a6674818e9caf)))))) (q (q (q (q (q (w 0x24a2853c0790ce6 0x1bfc49550a98dfe 0x3cbc2328930a157 0x429c32390ad8dfe) (w 0x42be72b8e011cae 0x111c5cf829917d1 0x102c38f8d2506b2 0x83c10090a31a2a)) (q (w 0x2f9a5f4c21b044a 0x250c46b887319de 0x83c112821b17d2 0x42b25f3d0af044e) (w 0x222a5f4c7050ce6 0x1bfc4494cef8b9e 0x2f9e72b8be72147 0x380272bc6ff1cad))) (q (q (w 0x170c49a4be997d2 0x2f9e5f38e57215f 0x17f472bc0d103f9 0x18b433c8abea163) (w 0x7f428580e8a167 0x1bfc49a50b581a2 0x378e2cb8de2a16f 0x23aa85cc5bd1ab5)) (q (w 0xa4c09d8147201e 0x3aac7e1846f1cfa 0x25ac113862d0cf6 0xb8a73ecbe71db2) (w 0x3b644dc50bb8632 0x255273ecbe71cfa 0x2f9c73e90bd8d0a 0x234614988d09cfb)))) (q (q (q (w 0x39f27f4cfe90f19 0x33d41634e7d8b86 0x1a1c2d585650062 0xd8c5358f1b1d8e) (w 0xe3c0b58fbb0df2 0xa4c543840b189e 0xd5480886ec8d0f 0x275c554851f1d8f)) (q (w 0x2aa63428567004a 0x274041862d11a1 0xf641e4824f2066 0x26e41498c711552) (w 0x1a042b386850d0e 0x1a1c4758147041e 0x170c34285671372 0x2765f38e7d217a))) (q (q (w 0x23462de85cb1f39 0x240c4674aa98b9e 0x206273ec5cf1186 0x24d44a089032126) (w 0x42ac7d082930dfe 0x18b41358b5a9e37 0x2f9c78d809c9f43 0x75c0704f1b8b86)) (q (w 0xebc1dc87be83af 0x2f9c3408f1aa17b 0x9681a80249e37 0x11bc35c881315c1) (w 0x1a6c4a08eab1e06 0x10ac32386ff126a 0x1747cf48138b86 0x3e842638395071e))))) (q (q (q (q (w 0xa4c3168eab1f86 0x3c6c01288129d57 0x42a404e8be70ace 0x2768518025813a) (w 0x9404e8ed91151 0x390c857402597ce 0xfcc7608787013b 0x204e0a686ff1256)) (q (w 0x250204ec14d0139 0x9440986ff0576 0x2f9e34d856c9027 0x16f464a4f03926a) (w 0x11ac1aa8faf0d8a 0x1c7c797862d1fb2 0x204c37f8f1b8c8e 0x23546f18f029027))) (q (q (w 0x27dc0c48ee30402 0x191c42688410f22 0x21426f1c42b029a 0x378c4984ee38242) (w 0x2e726f1c6ff1256 0x24ac6f18941206a 0x41240398871013a 0x62410086ff121a)) (q (w 0x2fa442687911a42 0x940a686471026 0x204e0a6880c813b 0x3af41f38ef313ad) (w 0xdac1738436973b 0x35ec5ce4de38766 0x204a5cec78713fe 0x86c4f04f038bbe)))) (q (q (q (w 0x170c4dc814d0312 0x3e7e78187869e5f 0x3cbe2e189b91e5e 0x405c10d83e71fe9) (w 0x232c2e190b91372 0x1a1479789d70b9e 0x1a16012809d029a 0x170c4dc8b9d1c85)) (q (w 0x945d3814d12d6 0xf246c74b9d813a 0x3ebe80b90b89e5f 0x3af41f38ed113ae) (w 0x5343c389ff13ee 0x232c1e388ea9feb 0x2c4c10d820f110a 0x170c4dc8ff50312))) (q (q (w 0x1a1404e814d1246 0x408a012cb9d004a 0x23f4012409da06a 0xf1e2e788be804b) (w 0x22a2342c681211d 0x945cec8930dfe 0x1bfc4dc402591fa 0x408e19a82b89feb)) (q (w 0x11ac00a801708a5 0xa4c849503588da 0x424e2e788b6a11f 0x42a608886ff13c1) (w 0x89c49d50bf804a 0x423e340908ea183 0x11de034847713d9 0x423e84788191205))))))) (q (q (q (q (q (q (w 0x240e42588211205 0x24a4323908f17d2 0x24ac2e18935127a 0x52c832508fa17e) (w 0x430e0a58476a0cb 0x3aaa548c8191521 0x1a6c5a24eab8d02 0x22d234dc6470856)) (q (w 0x24d434d90c58b9e 0x2fa442588210b86 0x24f4494908f1d56 0x3b4234dc647217e) (w 0x9f43c04eab829a 0x2ba475590ae84fb 0xfcc0a683830fb2 0x36a66d48840a11f))) (q (q (w 0x94854908f1255 0x5345f3508f8d36 0x210485789f70856 0x42fc49e8f1b17d2) (w 0x1a6e323869b211e 0x1152582c5df1609 0x173c45c4be78aa2 0x1a6e47e869a97d3)) (q (w 0x2f2278dc2231ccd 0xfb469a508f8b32 0x2d5a854c4370862 0x173c4674b57829a) (w 0x94088869b218f 0x414633e9050a193 0x2aa4367860d15ad 0x1e746734aa98222)))) (q (q (q (w 0x421409287d9075a 0x40ac1f388b91426 0x11dc3b0867d1de6 0x22dc45f820f0bc2) (w 0x1c46388c3115e 0x414455485cf16ae 0x44484790c90d06 0x42fc012810b0226)) (q (w 0x44e2e58f34804b 0x1c4460486050c1a 0x496012869b1282 0x23542e18cb31269) (w 0x44a092c025024a 0x4945ce41138b7a 0x177c4ff905a88ef 0x23f423b467d87e6))) (q (q (w 0x1cd45ee856a88ef 0xfe41038ac88d07 0x131c44d469b8bda 0x42bc2e18ff4918f) (w 0x284e81290b891fb 0xed44f04aa986aa 0x112c18e8b9e973b 0x41cc85c4bdd8892)) (q (w 0x68c02d82a519cf 0x2a41d59030a04b 0x3040619025020e 0x1f643cb879d03d2) (w 0xffc0a883890fa6 0xd1c47589c912aa 0x221455988cb04ee 0x1a541678bdd048a))))) (q (q (q (q (w 0x359a054c355013e 0x404476387270e26 0xb3c054828b173e 0x248c34a8355013e) (w 0x2a64b588a90556 0xf246c78ce7173d 0x3f42060c68b2062 0x30e5cf8725087e)) (q (w 0x40c23e9d0151f5d 0x296461e4ce787a6 0x296635384650d16 0x1dba763c60d2171) (w 0x41ac0c4501184fe 0x291a812c14d04fe 0x15c4293902b93ee 0x42e282dc88520a3))) (q (q (w 0x4062098ec70202 0x3b1e77b840d11fd 0x1b92790c1111e41 0x42e4364873d1fee) (w 0x172c7ea86a70d1a 0x1f4c4b5900311d6 0x1ba429a88849fef 0x295c21682f1066a)) (q (w 0xb8c4ff86af0fc2 0xf9c21084191e86 0x248c85c86c90e7a 0x3f545ce82211fee) (w 0x25ac4e1900311d6 0x1f4e4f085cb0fa6 0x3e625cec50b0dd1 0x172c6668ff78b7a)))) (q (q (q (w 0x1b245ce8ad6a007 0x105c35782f12172 0x25548018b9d9dee 0x1f4e30c85670fa6) (w 0x175477983e71dad 0x1c446048fd511d6 0x2e744aa4ef78b96 0x1f4c7798ef72007)) (q (w 0x234436486e48fa7 0x3ac277bc6a70d1a 0x407c22150738b7a 0x39bc850501f94ae) (w 0x384c30f50858826 0x19ac54e4e138e4a 0x1c944a28610a11f 0x1f4a308c73d0b7a))) (q (q (w 0x3b4c75e47d38dfe 0x11d451a4ed382a2 0x2a4366899f1c26 0x2a64e185df2172) (w 0x290a857c09f1561 0xc84857899f08ea 0xa9c0544a438d72 0xffc76981510856)) (q (w 0xf246c78b9f0bbe 0x23ac1ec88cb0412 0x42fe060899e8153 0x2a4864c92313fa) (w 0x23ac0a889c30bbe 0x432e76a89228153 0x2a63e980a913ad 0x42bc4cf847520a1)))))) (q (q (q (q (q (w 0x112c122888514da 0x35ac2144a6d86aa 0x8240548a8114da 0x432c1aa8ab31196) (w 0xffc0a88ed31152 0x270c4eb85df11d6 0x283a054c7d306f6 0x53410d8a0f8222)) (q (w 0x1ba428581fc94db 0x42e439286cd01b2 0x8cc1a390c90276 0x28a46c78a6d1152) (w 0xf5c1e48b9f1196 0x3b4e4eb85df07b2 0x177c1178a6d1195 0x232c3c38e40a0a3))) (q (q (w 0x111c1f385cf1d82 0xd54454814d20a2 0x41445e94e41868e 0x277c4cf50519152) (w 0x3d0c3ec8ae90182 0x8cc823844707ce 0x3b4c720892320a2 0x1f4c4eb85df0152)) (q (w 0x3dd44cf40a99386 0x384c2968e419032 0x2e7c85c86cd0186 0x1fe2061c3c91b1e) (w 0x149c769c4ab1eea 0x11d43388f4380ee 0x2a963468aa4a0a3 0x147c2968e410c3d)))) (q (q (q (w 0x110c85c84c7154a 0x177c1aa8c710402 0x27dc5cb90be954b 0x22a40a38ec50f0e) (w 0x149c7ba8a46972f 0x91444280c1133e 0x232c1048b97108e 0x275c2ef88eb0b9e)) (q (w 0x8040614a479386 0x3dd43c34b9798e2 0x86c0888079031e 0xf6446588a9217e) (w 0x8cc4234e419246 0x3b145cb8e409d8b 0x187c29390be972f 0x248c54a8791104a))) (q (q (w 0x173c465821b0222 0x2e5c5528b4d110a 0x291c2058ec51152 0x177c4e180a912aa) (w 0x3b5a054c7d313ae 0x2e5e2ef8a4787fe 0x1a1c4548a6d12a9 0x1a1e30c8567068e)) (q (w 0x1a1c6b2c3691ac9 0x1a9c33a8e588d0f 0x42e43628a9c9daf 0x1b9254ec3550d02) (w 0x42fe85c86c50cea 0x255422184c70d5e 0x3592865c5df148e 0x35c7964a9d953a))))) (q (q (q (q (w 0x1ba4377850b0a12 0x28a420786af0e4e 0x1b147628233088e 0x2a654e80a881af) (w 0x2a254ec1512021 0x1d2c4b540a98dfe 0x1d1c4b74f2d93ae 0x2a4796cf2d0ea6)) (q (w 0x30c80f40a98fa6 0x232c2f082091eae 0xd5404e89c30b9e 0x23ac2f081512192) (w 0x2744aa89c30202 0x3d2c3ec40c39d8e 0x2552080c1511d7a 0x86c81247d3977e))) (q (q (w 0x30e37f80c2977f 0x211c1228f431109 0x28bc23a86710fa6 0x1f4c06085aa8fa7) (w 0x177c30c85671246 0x1f4e7758c708183 0x177c52186a71f59 0xc943724a4386aa)) (q (w 0x40cc0cd86a70892 0xe2413b8a430cd6 0x5442b888150fb6 0x2e7c3e9895507fe) (w 0x11d41aa85df0792 0x54482d4389945e 0x2a942258955048a 0x11d446582090712)))) (q (q (q (w 0xd542ef8a2f1566 0x283c46543898182 0x22a4107814707b2 0x4044f047d391d6) (w 0x1f4c552895507fe 0x177c06083891152 0x65444d40c191d6 0x291c4aa88470812)) (q (w 0x270c2ef83d7173e 0xd3c21e889a8203 0x255442381952196 0x30408089c3172e) (w 0x3592080c9d711d6 0x4042d5867f1552 0x18642b380c11386 0x16dc0fe40c193ae))) (q (q (w 0x40606790b503ea 0xf245148d8f0891 0x304119838987ae 0xf9c3b589de8b6f) (w 0x177c823827f088e 0x270c82380d68ed7 0x16dc2e790b90ed6 0x28bc762892312aa)) (q (w 0x3044eb8233068e 0x1a5483c8c4e81af 0x270c4aa8e410516 0x232c6c7868714da) (w 0x22a41ec83c9173e 0x30406b85ab2062 0x30c37f89d70bbe 0x30605486190ace)))))))) (q (q (q (q (q (q (q (w 0x28344aa8b9d1fed 0x25ac2b389c308ea 0x420c21140c391d6 0xe648018ef306f6) (w 0x3c844f040d79de6 0x25ac06b80c31462 0x23ac2f08bfb11d6 0x42e2061c7110c32)) (q (w 0x30c2e58fd51a32 0x2a40608f2d0dfe 0xb8c36586108153 0xf5c1e484071b1e) (w 0x16f42038f988183 0x18640608a570d5e 0x27f482240c18ace 0x41c73540c382a2))) (q (q (w 0xf9c76087870312 0x249c73b8a81115a 0x30e0a883d30186 0x35ac3728eed2051) (w 0x1a9c3168675208e 0xf4c30c80c3138e 0x25042e788cf0412 0x110c13784c68187)) (q (w 0x35bc06bc24f06b2 0x30c4ac8cdf177a 0x3a3c47785cf07a6 0x18642b380c11282) (w 0x257a2dbc7470152 0x1b8c488868b13fa 0x159c3088ea3067e 0x1a9c36588d902a2)))) (q (q (q (w 0x18462e585bd1956 0x1a2c4fb8e1512bd 0xc6470986e51032 0x178430c86a70c22) (w 0x5442e788b90412 0x24ac56e86cb11b2 0x184484189648c23 0x1c445fd892b15ba)) (q (w 0x250c20b8ff68c23 0x24ac7968d1f0c22 0x2a430c85670b6e 0x18147b545b78ea6) (w 0xf5c1e48f3505c6 0x39a42098e6f07a6 0x53458946878b96 0x1f4e13083708ed7))) (q (q (w 0x9bc4f0cdc70c85 0x1bcc2218a29141b 0x1a9c5fd90470dde 0x1f4a507c94107a6) (w 0x2a048108a290de6 0x283a3e9c3d306aa 0x1d1c0548a0f8d0e 0x10647374a438b6e)) (q (w 0x16f46ba8cab0833 0x172c523cf9b1ed6 0x290c4958f2d0e22 0x16de05487530b6e) (w 0x36441e990171949 0x3143bd8d349487 0x15c40d68505008e 0x2ba419a81e503d2))))) (q (q (q (q (w 0x1f843ec842d0f3a 0x54413f8a9d181a 0x27fc4bb404787e2 0x3bcc18c8e12818b) (w 0xc0c36580471386 0x17844e483ab15ba 0x20642e788cb0412 0x25544b58923018a)) (q (w 0x1c445fd88eb1e7e 0x38544cf4047927a 0x3f4c40c852d13ee 0x8242f090b91c26) (w 0xf347c385cf1196 0x221403a899e835b 0x25540a881ac83cb 0x23ac02386cb1e7e))) (q (q (w 0x31920d6c93d15ba 0x3e1c0d689c30e4a 0x39a4023893d079a 0x16dc054893d1486) (w 0xdcc3798bfa808f 0x2ef20d6c3d3025e 0x3b544aa8cdf01ae 0x248c1e988eb0b9e)) (q (w 0x267c8278a1281af 0x634442807906b2 0xffc76087871626 0x51c2e788cb0412) (w 0x14d436286e883d3 0x110c26390b90d5e 0x25545de824f06b2 0x22a406b89c303d2)))) (q (q (q (w 0x23ac30c8923035a 0x33206bc3d30b9e 0x99c28e898b00aa 0xb5c192832306c2) (w 0x132c7f0837306f2 0xb6421441ad89aa 0x262c04180cd05ae 0x14d40d68123026e)) (q (w 0x31bc85c84cb09aa 0xd541888a81049e 0x275c1e980d71cee 0x159c0238f2d0c26) (w 0x16dc49e85cf0c32 0x106417140478152 0x347c7ea8f6b2172 0x2a42db893d0b96))) (q (q (w 0x8cc45840cd808e 0x8dc1ac900c81af 0x2c4c0c6888500c6 0x1dbc4cf87871ace) (w 0x13540a6827f13fa 0xf4c8238d3c835b 0x1e44412861e83d3 0x14b429a8adb031a)) (q (w 0x3fc2188c14d0a3e 0x1abc8278a29169a 0x106610d86e90dd6 0x1b7c23790590edd) (w 0x2c4c39389ed0f0e 0x363c442871500e6 0x1b14188841906b2 0x25540a681ad1386)))))) (q (q (q (q (q (w 0x35c454821b03d2 0xf4c85c85df1246 0x33479689d70fa6 0x24f42e788cb008e) (w 0x23fa023c0a90b6e 0x1ba2054c3d7080e 0x11a066c6af05e2 0x142c06640479736)) (q (w 0x3c472340cd95ae 0xb5c16c842281e3 0x7a67f4818e835b 0x12aa188c7cb031d) (w 0x3ffc3324419965a 0x10a623a8e808847 0x2502282cff51269 0x145c37445b78dfe))) (q (q (w 0x2e7c6c78fd08c27 0x11c47e43c98792 0x1b240668cfa8dbf 0x1dee2f88c08819b) (w 0x2d323cec0791df1 0x85c471887f1452 0x11d420c47cb8406 0x53433a851f1366)) (q (w 0x1b344a686e50dd2 0x9bc3e582e31a76 0x316c450807913c2 0x1bcc38985cb1e1e) (w 0x411c6b586730dde 0x230c1e9903f17f6 0x3daa3e5c6a70b9e 0x14d443f48b18c1a)))) (q (q (q (w 0x23f619583350dd2 0x30344ff87e1085a 0x22c4471820707e2 0x3344d9894d04fe) (w 0x2b7478786cb2106 0x172c52b85bd0756 0x1f2c4b18749137a 0x26e448d88c30d4e)) (q (w 0x170c36f85cf008e 0x1b7e2098e6e885b 0x23fe2de85cb1e1d 0x3f0c7c3887705c5) (w 0x1a3435386ef0e2a 0xd5443b8b9e9427 0x3a8c1cc8f8690ef 0x26f436486e30dca))) (q (q (w 0x2fec43b89630e92 0x1a9c34688ff1426 0x11e21680471372 0x632216c2171ccd) (w 0x170c0234a439686 0x29b613f8768808f 0x2a7613f84750ed1 0x1b4c14d84910cd1)) (q (w 0x1b4e1458b9e8cd3 0x11a552c46f1c65 0x5422b40479736 0xfc483390089553) (w 0xe261c48bd2965b 0x9244234b978466 0xd540548ce0981b 0x199c4fb8aa4989f))))) (q (q (q (q (w 0x2cf40c682770f0e 0x17b47ae4aa5829a 0x2a763388a9c98cb 0x4132343c6870181) (w 0x211a637ce6f1162 0x1ee469a4c71848a 0x3a3c06188ee994b 0xaa061c567141e)) (q (w 0x346616b8a0f868a 0x34f6462821b1145 0x3c4a6b2c21b116d 0xcb421a4dc7a17a) (w 0x371e6e383ef1c27 0x3512720c0772045 0x42140604d4587da 0x1842060c911124e))) (q (q (w 0x1a1c2e58711148e 0x1bfc343461186d2 0xffc0a88a1a948f 0x39bc458906c9437) (w 0x234c8508e478e22 0x130a740c927121a 0x140c23f44c3842a 0xe04570864d061e)) (q (w 0x3b441f981530e6a 0x3142ca41538bbe 0x27dc50a8152861f 0xfdc709447f93fe) (w 0x28dc823902e8a07 0x1c14486866b07a6 0x188440e88450dfe 0x35c70045958d4e)))) (q (q (q (w 0x86c104889111a6 0x22cc06085df0b2a 0x30602389110b9e 0x1bfc49586871281) (w 0x32ac066894281af 0xda4343861114ae 0x34ec13782e28b2b 0x25646b5904719be)) (q (w 0x16544b780c307a6 0x172c06b86a706d2 0xbec01545958b7a 0xf2479a402b81ce) (w 0x411c3744e0187a6 0x1a9c700872f0d72 0xb8a700c5cb0b7a 0x35ac37786f3141a))) (q (q (w 0x34468c8add17f6 0x87c104887511b2 0x380449588b91956 0x1874100851f0dfe) (w 0x173c2de85cb0c42 0x21044258a151042 0x177c35380470e0a 0x396449b45958b2a)) (q (w 0x1b92506c6a707a6 0x411c64c90410d8a 0x172c37f8a0d2062 0x19bc33984af0b7a) (w 0x1a9c06085950cd6 0x18841f38ae48183 0x208448286e8895f 0x1c14541884b0656))))))) (q (q (q (q (q (q (w 0x243c06288188b2b 0x3a0485080cd0986 0x2512482c047124e 0x2a0c49d832b07ce) (w 0x3b5c36489370cde 0xeac35389411e6a 0x24ec03e8594928b 0x2b7431e86cb0cd6)) (q (w 0x54008801708b2 0x1a9c0239035195e 0x1b3456e407d8756 0x208458686e88b2b) (w 0x1c14541884b0656 0x3a8c333908c941b 0x2b7418c83170a12 0x283433586e50dc6))) (q (q (w 0x11c4a2807d0b2a 0xeac2e585bd0d4e 0x22ba03ec6ff120a 0x233c45a88d11c8e) (w 0x16562e782150442 0x1b8c291868b1345 0x18942eb851f14ea 0xee41d788211d86)) (q (w 0x27443828a0d1096 0x3fb44d149059322 0x19ac339908d20a6 0xb8c18186cd120a) (w 0x25044f084f904de 0x1bcc49388cf195e 0x2fec6b58a570dde 0x1a9c023859500fa)))) (q (q (q (w 0x1bfc2e585bd0b9e 0x19ac817872e80fb 0xcac50a88450e0a 0x3b0c1708819103a) (w 0xd1401542e18bbe 0x349456e80d90a6a 0x8a445a88d1115e 0xb8410082150442)) (q (w 0x173c023871f0756 0x198464c42e18b96 0x2d4c31e846f08ca 0x1ae442287050cd6) (w 0x177c7618a37103a 0x9bc68c82e28b2b 0x34944f0853501a2 0x8a445a88d1115e))) (q (q (w 0x165410082150442 0x2fec6b586ef0de6 0x172c37f807d05c2 0x11c38f80c10b9e) (w 0x1f2c282407d8d4e 0x30603e891b0e06 0x11c723830f11c5 0x42dc066894d0756)) (q (w 0x295c2e788ff1186 0x1f406089630d4e 0xc3e1a282e285c3 0x19cc371852d132d) (w 0x14d468c45058cd6 0x10dc100821d10fe 0x1414382884d0fd6 0x23f434d88e301b2))))) (q (q (q (q (w 0x230c85b8add0d9a 0xeac2e785cb11fe 0x258c48d86a7008e 0x1f417089bd0182) (w 0x422c36285048b2b 0x3ec41cb45059236 0x1a6e1f383f3129a 0x87443f8535141d)) (q (w 0x36434d84350402 0x2e4415988e304ee 0x1fac3da8a1511fa 0xb8c42688410d9a) (w 0x964139826f0e0a 0x141437f893513c2 0x173c2e588ff1186 0x2fec6b586ef0de6))) (q (q (w 0x258c17089bd0b2a 0x1a9c03e891b0182 0x82446940c1808e 0x86c50442e18c42) (w 0x222c10f88668a0b 0x13462688fe48b2b 0x40d400b84591abd 0x172c2de80150022)) (q (w 0x1f2e06881fa8d37 0x26e2cf809b0989 0x24ea47ec2450891 0x167c61e49058ce6) (w 0x4bc0b08fbe928b 0x63c00e81c8941b 0x763cd8791021e 0x256a0e4c0810339)))) (q (q (q (w 0x1bc6404a0f80de 0x1be0378b649903 0x34625b2cce513a1 0xcc421b4ce5819e) (w 0x177c7ba4d5f8772 0xc4e189872e9c03 0x1fba04dc4650135 0x175c7614e138eaa)) (q (w 0x396637f89309c8f 0x3a0623785692101 0x112275ec3450201 0x1a1c0614ec78402) (w 0x2352343c6ff0187 0x2e7c2204ed5868e 0x3bae20087349daf 0xd4c04c81011dad))) (q (q (w 0x6940968f1e9daf 0x82404f8ecb11ae 0x80445b894914b6 0x235e02381d2834b) (w 0x3bb64b78221218d 0x2022789c0470c41 0x3b2c6618f41025a 0x257c5268943013e)) (q (w 0x22bc0b08e849987 0x3b5278fc8b710d2 0x3c8603e8feb0dfe 0x3cfe03e8feb2156) (w 0x3d0646b82090442 0x85450d868717d1 0x235c79f8687808e 0x1b247414f3f9e82)))))) (q (q (q (q (q (w 0x234469288cf0a6a 0x2346346871f0b9e 0xfcc37f8e5f18c5 0x3fac79f822911a2) (w 0x21044fb807d0d1a 0x3d0424e80470e0a 0x25e449b48d191ae 0x159c4ef86ff1252)) (q (w 0x11c382884113ee 0x234403e8feb093a 0x25e67c9895891a3 0x257c52684650ced) (w 0x19de34686a71d2a 0x167c04f868f0989 0xd5c77b4c6388ca 0x54c86385cf1a4a))) (q (q (w 0x1a1c7908be90452 0x3d04789807d0e3e 0x2854425882111a2 0x21343ed884113ee) (w 0x318a0a9c0470e0a 0x173c30e88bf0a3e 0x16f42978f9c8d0f 0x22fc4348c630a76)) (q (w 0x102c0b08ed68a5f 0x147c63188df10f6 0x87c0d288bd0c3a 0x11c2b381c70412) (w 0x1a1c1008cc30c32 0x88434341a5808e 0x23440a988d7034a 0x11c382884b1042)))) (q (q (q (w 0x39dc76a415380fa 0x25020d2cfeb1256 0x236229dce771ec2 0x394c541461d9ada) (w 0x1c445fd83ab0c4a 0x8422f46878d4e 0x1c1245ec4ab094a 0x1a1e34388d19bb6)) (q (w 0x1a347f581a51282 0x4bc72841a58c32 0x2a0e495896f04d2 0x1f402386ff0349) (w 0x6960a985e10bbe 0x373a343c68d0d0d 0x173c4624cc39d76 0x373e4b282211a4b))) (q (q (w 0x1ec3ba814f0eb1 0x11bc2b4842280f7 0x1c446048dce829f 0x12ac010807a8847) (w 0xaac23a8f55094a 0x212c4fb87ff0846 0x2a0c11487051082 0x186402386ff0a76)) (q (w 0x17540bf807d054e 0x69430d85e10bbe 0x3bb2010c37b02a6 0x186401086ff0a76) (w 0x54c2f085df00fa 0x173c78f4021834a 0x330c110822914d2 0x69401086ff0a76))))) (q (q (q (q (w 0x17540bf807d0c32 0x860a985e10bbe 0x1bfc29d861d1255 0x177c2ea807d0c32) (w 0x30a203dc1530bc2 0x235404f8695025e 0x35b449841a591be 0x30a47e78f348847)) (q (w 0x13142b18695013e 0x1a542de86250a3e 0x694211859f013e 0x1f421580470b96) (w 0x840a985e10baa 0x1ec382884b1042 0xf1a0d2c6ff008e 0x8041108a691d96))) (q (q (w 0x1f403d86ff034a 0x99c736407b8042 0x68c0ac815f1046 0x1bfc4a08a732112) (w 0x3a3c4d1859f013e 0x177c03e856700f6 0x3452010c02102a6 0x38fa03dc88d0436)) (q (w 0x12842b84153829a 0x2a2449c41a58c46 0x3c940d2442392ce 0x149431241a59356) (w 0x69403f86211e4a 0x4243ad87590eea 0x2a24862407f803e 0x114211807f17d2)))) (q (q (q (w 0x11c0c4818d020e 0x5341bd8007054e 0x111c1a988688847 0x1ec5f484130b9e) (w 0x86c107822509a2 0x27dc41084230402 0x210442587db0f22 0x1bfc7ca8705109a)) (q (w 0x8403e80470e3e 0x1a1c03e407b8e52 0x33ba211c07b008e 0x1ec21182270442) (w 0x1f4c449407b8042 0x11c50d888d0dfe 0x22b42ef889700fa 0x431a211c02100f6))) (q (q (w 0x15b42ef89d100fe 0x20840c4818d008a 0x212c3ed879113ee 0x534382884d1082) (w 0x1f415380470846 0x149603d837b000e 0x165419e8b9f19c5 0x14ee10086950b9e)) (q (w 0x15a638288131081 0x431a30dc0470846 0x108c10d861b0bbe 0x228a211c07b0a4a) (w 0x1cd42b5864d0d0a 0x22b42ef83f31636 0x28544fb807b00fa 0x8421187051082))))))))) (q (q (q (q (q (q (q (q (w 0x1fc73e4525808e 0x3aac0c689d1008a 0x1494113814d1c86 0x1f6c3c889f71042) (w 0x1c1442688411096 0xdec003807b0846 0x1f41538619008e 0x224c1e98f8e80f7)) (q (w 0x1ec44a807d112e 0x12fa03fc6ff0042 0x2b72211c68f08ca 0x3e3c1ae83dd1ba6) (w 0x8444a807d0a4b 0x27e444e456b80f6 0x2cdc22d846500c6 0x224c134868d1ef2))) (q (q (w 0x186e010807d0dfe 0x4ec1f38acb1479 0x228c7d38293071e 0xd7403e807f0c36) (w 0x15ac456807b112a 0x1fe01086ff1126 0x22542ea85e11f15 0x1fc2ef88ad00f6)) (q (w 0x1bfc49b40218042 0x15ae0088aa880ff 0x175403d86ff1d5d 0x186e46b85e10bbe) (w 0x149430ecf651285 0xf9c54b8adc8a4b 0x208a342c3ab2182 0x13c47d48a870246)))) (q (q (q (w 0x1494747895912de 0x186c2ef86870a4b 0x1ec023856700fa 0x1cd63478abe8d0f) (w 0x25ea343c68711ad 0x3e4479b475982d6 0x32bc091826109a6 0x16f42e58ccb1632)) (q (w 0x256427887590d0a 0x177c29286871d1e 0x1f4023856711ae 0x149630d802100f6) (w 0x149410d807b2125 0x804423407b8042 0x149410d822717d2 0x286a010c07b0042))) (q (q (w 0xc847ef407b808e 0x119404f8ab10982 0x19ac4a48a5b211e 0x14961aa866d0c8e) (w 0x2e7c04f90531561 0x1ec81d88df0d4e 0x19ac03e83470a4a 0x41ca03dc0210cda)) (q (w 0x1a9c74a88770a72 0x19ac03d889d2072 0x16dc03e80210cda 0x16f400a407b948e) (w 0x14b429c88090c37 0x296433b8a4b025a 0x1ec44b8a4d12be 0x1ee010866d00fa))))) (q (q (q (q (w 0x1ee03d85df01ad 0x35e02384771145 0x253c4728a1b138d 0x284c2e58c948cef) (w 0x2fec7ec863d0b7a 0x19ac81b862d0d4e 0x159c1a38e8f0cee 0x1f406b8021008e)) (q (w 0x1ee855807b148e 0x21dc29c85bd1e69 0x288c49890311d2a 0x1bfc336866b0e3e) (w 0x49403f802100fa 0x42ac03d817f008e 0x1894729843680f7 0x1c443538bfb0756))) (q (q (w 0x212c410884d0fd6 0x16f482a8c6281af 0x19b403e86ff1262 0xd1e85185cb0042) (w 0xd1c03e82bb00fd 0x11fc5488c628577 0x24a44a089310bbe 0x1ec03e80470dfe)) (q (w 0xaec85180210cda 0x203c24f8ae0868f 0x297440c88610c46 0x24dc2ef90ad0cfa) (w 0x11c37f89291282 0xaec03d80210cd6 0xf8480b42bb868e 0x173c2de8e551e6a)))) (q (q (q (w 0x1bfc4988bfb08ca 0x10ac03e87110b96 0xd1e010866d00f6 0x1bfc49482bf1281) (w 0x1fc15d807b068e 0x11c15d817f024a 0x1f4308861c80f7 0x225c1e98c068577)) (q (w 0xd1e7f582691ff2 0x9a444e84651a51 0x84336807d1fd6 0x177c50d903a87c3) (w 0x257c4d183d30fa6 0x11c1348f7908ca 0x11fe010866b00fa 0x11fc4a18ce71291))) (q (q (w 0x127e010866d0576 0x3f4c364850b15ad 0x1c441348bfb0d36 0x268a30ec07d0c23) (w 0x9a47bc8465057e 0x127c010866d00fa 0x19de03d861d07c2 0x252413484651ef1)) (q (w 0x8403e866d0cee 0xd1c03e467780f6 0x286c472467d80f6 0x25944e387d30bbe) (w 0x128c23f4685808e 0x1e1c40c818d0c46 0x8402385df1e06 0x30c4b7447f829a)))))) (q (q (q (q (q (w 0x37aa061c36908fe 0x25643e985df16ae 0xaec33e80c31286 0x30e03d807d008e) (w 0x228a23fc0c51081 0x1f47f9867d9fd6 0x421a343c67700f6 0x11c30e89c70bbe)) (q (w 0x187603e8ff3029a 0x1a1c30e8ff3129d 0x1ec03e86770186 0xd545ee90ae80f7) (w 0x843368e588187 0x16f42968caa8c3b 0x30e63180c30b96 0x3a542e785470425))) (q (q (w 0x187406188970a76 0x1a9c010866b00fe 0x34f2061c07d0402 0x151c434453b8b9e) (w 0x12c230ece950b9e 0x236443a83570a8e 0x19b41e384650c3a 0x86c10782250a76)) (q (w 0x159c35380c302fe 0x804010866b00fa 0xaec24f86848187 0x30e03d807d0186) (w 0x149444a85cf1ac9 0x1f40618943129e 0x112a061c07b0042 0x19ac8558355206e)))) (q (q (q (w 0x8403d83470402 0x49215dc0c300fa 0x30c15d817f1fe6 0x14ba061c07d008e) (w 0x19b4851807d0b9e 0x89c114822100fe 0x1fe061802100f6 0x1f403f83e10cf9)) (q (w 0x1fe03d80c3044e 0x30c11086ff2189 0x1f403f8ff300f6 0x126c2e5801480f7) (w 0x318c2de84c10a12 0x1fe232859f013e 0x30e4b2866d12bd 0x4400a84590c79))) (q (q (w 0x13a42868017206a 0xd5474a86e50b7a 0x19ac06181258d4e 0xe3c36990308577) (w 0x18f437b90ab098e 0xaec2328e55212e 0x84335807d0d4e 0x257423b42bb80f6)) (q (w 0x18b47d08ff30c7a 0x159c15d83478d4e 0x84335807d008e 0x19b44d142bb80f6) (w 0x19b449843e1938e 0x19b444e449f926e 0x1bfc24f44b19146 0x5422c45258042))))) (q (q (q (q (w 0x172c2de80cd002e 0x4242297c6a714ae 0x30d446a8f91213a 0x14bc2db86ff1126) (w 0x1fc7d28e550c7a 0x19ac2b3852508ca 0x1a9c15d807b0042 0xa2c164407f80fa)) (q (w 0x3e3c1e68add1f0e 0x19ac03e807f04d2 0x159c1a3807b0042 0x84335807d008e) (w 0x170c060402180f6 0x1f623a8b2280f7 0x1c1203fc021216d 0x1fd215dce391a36))) (q (q (w 0x321485e434792b6 0x131402a84ba8a4b 0x14ee53988ac8a5f 0x20fa30ec171072d) (w 0x220c3984677826e 0x1f6c0a683f31bae 0x19f64208a15109a 0x213c54b81232111)) (q (w 0x1a162788f371f62 0x1a1e29685390021 0x1a16342841b1f65 0x24d234dc0270951) (w 0x1ec37f88a11fd6 0x23fa369c5c30042 0x1a9c1aa8e951d66 0x1d6601089630d1a)))) (q (q (q (w 0x8437f86111269 0x238c342894c8eeb 0x1dd44de8c350cfa 0x1d6438286ff126a) (w 0x42da33ec021008e 0x265c2328f7904d2 0x19f6010867d0cda 0x19f2342cdd70e09)) (q (w 0x1ee03d86d30b86 0x1ec01085c31365 0x51c101818c8043 0x19f61f98ec080f7) (w 0x1b4e6428b590ec1 0x840608ff300fd 0x9cc23686428043 0x862e1802080ff))) (q (q (w 0x2ff4503831b0595 0xd7c2298b1f05c6 0x405436e40c186c2 0xcdc3af87c48597) (w 0x19c23e89ec8637 0x11d45a940678296 0xfb453a447d844e 0x1d6614b898a8dbb)) (q (w 0x34dc3308af705c5 0x1ce437787170e32 0x1dd620686c31782 0x24e23e9c6fd1399) (w 0x2544db48138dfe 0x220e09b8c2490ef 0x1fdc37f893906ba 0x26a44a8816f02ee))))))) (q (q (q (q (q (q (w 0x1bec1ee8c0691af 0x15341ae8c3104de 0x1bfc4e689390e22 0x254446b89d10dfa) (w 0x31e44e448d79352 0x1fda46bc9a911ae 0x256e00a8011002e 0x15e24aec6fd1391)) (q (w 0x204a4bdc54d0b06 0x13024dbc16913ce 0x55404f8c490076 0x19b448f899b0b26) (w 0x1944237866b0cde 0xee0b486990cae 0x5561c9835d1025 0xee0b4803b04ee))) (q (q (w 0x154c3fb8e5b0021 0x2424479862d0d66 0x5a433586731336 0xa4c14e891f0e0a) (w 0x20a401d89bf02aa 0xf9c3988861108a 0x1f4c0b48699136e 0x259c60689b48077)) (q (w 0x1f4c01d87490e8e 0xee6ec89c912a2 0x5564e685c31369 0x31e44e487410e8e) (w 0x1ace3628c4a8b27 0xd746d18c250fed 0x1c0449c897b1c8a 0x1f4c4e4858d1e32)))) (q (q (q (w 0x25444d485c3139a 0x16ec2e3895a8b1b 0x2734385895c8fa7 0x16342fa85830fa6) (w 0x5dc3fb458d9352 0x5d41c847d382de 0x1cc42f383e711ce 0xe46394869916ca)) (q (w 0x2b9c4b381070d7d 0x3efa35fc1751926 0x63c0c681070276 0x1e4435f88e7041e) (w 0x266c03c839110ca 0x26a476c891f0b22 0x26fa35fc35d0e52 0x19cc336891f1fe6))) (q (q (w 0x1f4c693857c9053 0x36942e585850b7a 0x28541c847d38a9a 0x266c41487051082) (w 0x272437e89cd0fa6 0x26d41ae89a90d7e 0x204c45289a90b26 0x26a446b803b0b1a)) (q (w 0x83c699439192a2 0x4ec0ba85d511ce 0x15342c3857d0af2 0x3b644e4891f00f2) (w 0x5d444c46bf9392 0x1f4e2ea85e711ce 0x1f4e3e98699146d 0xd3428a85090a01))))) (q (q (q (q (w 0x197402f81190fee 0x32441ca836506c6 0x22044b381750816 0x83c112822711ce) (w 0x266c35f87d30402 0xe444e485911392 0x22942c9858d136a 0x25444d488d70076)) (q (w 0x26ec48a89a08077 0x16361a882e28723 0xa7a2c8c2290c45 0x164e331866100be) (w 0x310432ec3c51b1d 0x2f8a35fcbc317a6 0x844b047d3863a 0x21166cb84aa9027))) (q (q (w 0x212c3c887ff031a 0x11c23b4861909a 0x23bc4ed895888ef 0x834435488192de) (w 0x82c43a48998446 0xe5a105c89911b2 0x144c374489980be 0x17d42c58d6091af)) (q (w 0x3c646d6845691cf 0x14ac24088e71b72 0x2892295c5f50b16 0x5424c48f380e6) (w 0x17d473049098a12 0x11c3a189d492a3 0x1b3c246866092b7 0x5dc0b7845292bb)))) (q (q (q (w 0x63400f8188936b 0xfcc3a28102803f 0x15942d785d2936f 0x33b402f8e2e8b5f) (w 0x9cc6058b5a93b7 0x281e1ce83e293f3 0x5bc08241db83b6 0xe02082c55506ca)) (q (w 0x115c2bc4a13860a 0x3fcc4014a1b88aa 0x19b43398817107a 0x1bfc38286fd10a2) (w 0x6540cc8fbe944b 0x28de1da8f068333 0xb8c57f839b0cb5 0x1074224844505e2))) (q (q (w 0x28c0ce441d881a 0x28f61db8f068cb7 0x1124523c3631b1d 0x149c56a4a4d9c2e) (w 0x5ee07a817a94af 0x277a52dc2ef0885 0xb0483d4a5d8bd2 0x2c947f042c18222)) (q (w 0x181c3008f349507 0x2a260108932950f 0x381a548c6891545 0x85449d4a978d4e) (w 0x2aa61f987309547 0x5a427b8def0af9 0x1292558c5890a9a 0x95a239c4fb08e6)))))) (q (q (q (q (q (w 0x95e0fe85150a36 0x126228dc6ff1315 0x360c5494acb8a12 0x2bde1fd873095cf) (w 0x2fd258dccd70e09 0x5d45884b238bee 0x1114546844a966f 0x2d961ae86fa96b3)) (q (w 0x2c725e9c5f51639 0x1fcc0c74be38bde 0xa4416347f3831a 0x2ff637e88aa97d3) (w 0x5145894c0d8042 0x30d609685649853 0x2c740ae81bf08b1 0x6fe37a85890af6))) (q (q (w 0xd7461c805b17e1 0x29ee0b28a7a9883 0x31260ad81651065 0x318e04380931065) (w 0x1592648c8550e41 0x330e1bc86398c72 0x10da5c3c229170d 0x1c3266bc3350422)) (q (w 0x275a386c6f91986 0x12343594ce39736 0xbbc17c89068d67 0x1c341b942ef85ae) (w 0x241e2328c868e1b 0x904075850f01c1 0x143e4838c3c81d7 0x2e1a483c6031301)))) (q (q (q (w 0x13125bcc52716f2 0x170c4de46878d0e 0x17742908b689a2b 0xa14835818c9a37) (w 0x5cc4114d3380d2 0x239c6574d3d82da 0x35862a685c10b72 0x19cc3168f23124d)) (q (w 0x35964d1866b07c2 0x35b637e85c313b1 0x3594493826b1045 0x27626b2c9a30ce6) (w 0x9a42db4d978dfa 0x19cc6e7c9271b73 0xab46574dd39346 0x37be4ec85bd0b96))) (q (q (w 0x338c3828dd30dfa 0x1e1468781889c73 0x1bfc29d47858436 0x1e1229dcc7319c6) (w 0x48c46788230912 0x26f437f8941026a 0x1e44410853b1ac2 0x338c71c884d1096)) (q (w 0xe408384650b0a 0x1d346f7453b98e6 0x338c6b089bd0a76 0xae45148f308a77) (w 0x8643da88ef12de 0x429c42682010406 0x1e467182591c72 0x23ba687c53b1346))))) (q (q (q (q (w 0x80410184451452 0x256465a88ee9ac3 0x110c1f384c71452 0x341c3c3832b13fe) (w 0x31b2683cd61031e 0x341c4b78f2d1a2a 0x233c6b280791a1e 0x4d4091836f124e)) (q (w 0x1c0c12c826904de 0x338c29d89a3020e 0xdbe67188ad0b6e 0x18ac2dc85c11211) (w 0xdbc37f8a729a0f 0x35b4671436f99c6 0x1d3409289d894e7 0x1fec6e68ba29a1f))) (q (q (w 0x1894590881d07c2 0x18c4d182bd1a1e 0x1ff42ea881e857b 0x28c3398c151dea) (w 0x222429382bd124e 0x80412281a31346 0x35e422d86390342 0x15342c48565007a)) (q (w 0x10d46788a74857b 0xfc41d783b90bb6 0x271c1f088ef119e 0x8c411e89591102) (w 0x175444484f71b76 0x188427e85270a46 0x1fac54c88210c4a 0x38e442688411096)))) (q (q (q (w 0x26444e8819f0402 0x16242b2803d1af2 0x3cb44b789a30a9a 0x1c0c29d836f057a) (w 0x13f653989bd19c6 0x15fc28b85ad1929 0xcac28f846f0dce 0x1ffc15c84ad0952)) (q (w 0x38e4426884b0f6a 0x18e40dc8259124e 0xf46bc863b08b6 0x268c2a685890aca) (w 0x14ec1b782bd1e5a 0x29cc4de8ce30e06 0x1722256c4fd00c6 0x2640d088890402))) (q (q (w 0xf46bc845b095a 0x268c2a685890aca 0x14ec1b782bd1e5a 0x29cc4de8ce30e06) (w 0x40d215ec4fd00c6 0x36ec2be85ad0a22 0x35e415e83e1095b 0x338c2c48565007a)) (q (w 0xf61b7853b0a9a 0x1b8a15ec54d0959 0x18ec31c850b0a2e 0x15e42a6836f0aca) (w 0x1bf467144ad8a9a 0x40d447c84ac89fb 0x18ec27e89d90b7a 0xdbc2a685650c72)))))))) (q (q (q (q (q (q (w 0x144c28b857e895b 0x15e603c8d5c89fb 0x1a403880ed0eb5 0x20766ca84a88b93) (w 0xf644a08f4f119d 0x12b240fc3ab07a6 0x1a9c6cb48818aba 0x1240c648f999c6)) (q (w 0xc94550404980d2 0x175428f85810dce 0x212c41086210c4a 0xe5c2638f2d1c72) (w 0x9dc13f832b12b2 0x1c0c12c82b51ec6 0x249c03c86f70a9a 0x18f475f89c71b72))) (q (q (w 0x26f44408dd311f2 0x268c67184ad0b06 0x274601e88ad0a76 0x1d344ec881f17f5) (w 0x2a3c4248e391e5a 0x1c0c12c87ad0f62 0x26f4671803d115a 0x27423d6c4ad0b06)) (q (w 0xe5c1778f91200a 0xad413b827f12b2 0x36e449380790f5a 0x3afc37786f7138e) (w 0x268c12c88f90c7a 0x160c4de88811ba6 0x14ec01e88ad095a 0x172c6cb42ef99c6)))) (q (q (q (w 0x102c137871c8f5b 0x3440fe81f71452 0x17342df8caf0c12 0x23bc444896f0b9e) (w 0x83c1128227119e 0x22b42a682010436 0x12b42c189bd007a 0x249a318c2ef0c62)) (q (w 0x21343da85790d1a 0x14242c0471d8cd6 0xb8c36686e90a16 0xf4c8238d6b195e) (w 0x25044ec826f0b7a 0x38e437f8f2d0e9a 0x26f4671854d0e06 0xbbc31b84ad0b06))) (q (q (w 0x1d3437f8d88903f 0x23a2440c7031e5a 0x12a40c6802701de 0x11bc03c90a71772) (w 0x17543468581124e 0x220431286210a46 0x1e443da87ff1042 0x207c426884b0e3a)) (q (w 0x268c2a682591322 0x338c01e88ad0a76 0x19ac2568583137a 0x18c6318836f05de) (w 0x18c238ec07910c1 0xbbc33a89c70f5a 0x9cc2db42ef99c6 0x362479645b79a7a))))) (q (q (q (q (w 0x1ec442585791c72 0x1e343c786fd0dfe 0x1c0c12c8079031a 0x83c336813b06de) (w 0x268c17785b711de 0x160c4de8ce30a76 0x373c01e88ad095a 0x1d3471c436f99c6)) (q (w 0x27fc38a884113b2 0x2c7c07e83850df6 0x3c8c332882304ee 0x9ac132867b12f2) (w 0x160c4de8ce30a9a 0x12b417785770276 0x9961b789c70c5a 0x19d42dbd02d1b55))) (q (q (w 0x35cc33246318c5a 0x23bc1078675031a 0x19cc03c863102ea 0x271c3168265124e) (w 0xbbc09d857706de 0x22b42568583137a 0x96429d89a3007a 0x16fc008403d99c6)) (q (w 0x12345d642658b9a 0xdbe2dc801085df 0x3ee07a80fb03c1 0x36ba0e2c5b30389) (w 0x21425f44ad8aa2 0x371a29dc5470916 0x19419b4631990a 0x1dc43b087c70296)))) (q (q (q (w 0x10dc21883070f7e 0x26c40108d9680cb 0x363a01ecce3007a 0x27cc183c44106be) (w 0x138422f470387a2 0xef410e843689c3 0x1eb62f789808e2b 0xb223e3c6032069)) (q (w 0x119c61a481f86aa 0x222623681ea9103 0x15f21d2c2110749 0x1204008457d82ba) (w 0x13a479a44819a4e 0x3cd2474c5ad0a16 0x24fa29fc53f0a66 0x57442848f98b86))) (q (q (w 0x2064478497982ce 0xc9417149819d82 0x264669186d6864b 0x27462938b3320e9) (w 0x2aea539c00d0271 0x80c6b14b1f84fe 0x2eb61018c9e9667 0xc92566c20d1599)) (q (w 0xe6437686eb05fa 0x32560ba8bf4864b 0x170c64fc6fd127d 0x187c5688c14995f) (w 0x3056751862a95a3 0x110a464c60b1191 0x2e6c49e4a47948e 0x26164c2873299c7)))))) (q (q (q (q (q (w 0x410a0dbc1b71e69 0x2a2464f4d0f8bbe 0xd0c5cf90469a2b 0x35762e08f349a4f) (w 0x3e42bd85b50df5 0x3f437d40f981ea 0x3e42b285b1057a 0x3afa07cc62d0a9a)) (q (w 0xaf681a80fd8d52 0x214407c86b31e6a 0x18b44868f231f42 0x19ac498849f0ce6) (w 0x35860898c9e8b6b 0x29522dac5b5055a 0x358252ac3ff028a 0x127c3358d658d66))) (q (q (w 0x3e22dac5b50b0a 0x19d46b240f9801e 0x375475484989acb 0x26d465489289adb) (w 0x83c0e94d738276 0x11bc6b9857e9b13 0x212c3ed87ff0952 0x16d43a38705109a)) (q (w 0x35826b9c07908b6 0x16244bc8d619cc6 0x2dba6cac46d0a9a 0xfe437e8ac91446) (w 0x24d44a088d5158a 0x2a1c30485170a16 0x1602543c5d50bea 0x2aa44944ac982ea)))) (q (q (q (w 0x1cbc2f388d51592 0x14d437386b90a26 0x250467c887106ae 0x212c06b8a150ffe) (w 0x89c3a987051082 0x116c2a685c3126a 0x11944988893150e 0x16d4235868d1b2a)) (q (w 0x2a1e034875a81af 0x36ae4308d9580e2 0x1d344a08ad7127d 0x312c24f4daf8e8e) (w 0x153461a449f8cd6 0x15fc4bc8c3588da 0x312e2848a8911d2 0x312a6dcc21b139d))) (q (q (w 0x36bc6dc88930b12 0x173c2e188b5126a 0x1434284852d093e 0x44c54488e90a3e) (w 0x33b44ed8496893f 0x2a2650589f491d3 0x2a2224fc49f193d 0x338a544c50d0a12)) (q (w 0x8c0c7449f893e 0x3afa011c06d01be 0x182479a40df8d56 0x5b44284c4b8c06) (w 0x8dc067802a9b5f 0x83c3114dbb8682 0x2543bb4dcd8bce 0x373e1ac8f168eef))))) (q (q (q (q (w 0x374e364860715ad 0x1cca359c6750d65 0x234431143138626 0x2cde1168b369bab) (w 0x3452656c08f1959 0x39cc6aa4def8ace 0x35c092892a9c73 0x3a2a06bca230d1a)) (q (w 0x288e3a381258bce 0x108e04584850845 0x29d2626c12d1899 0x153455b4e3f8bb6) (w 0x25e40968589156f 0x16242a68d6092f3 0x149c4e7497992f2 0x25e64bc8ce29ac3))) (q (q (w 0x2352671c1331dc5 0x1d1c0dc8c4b1b12 0x16d44bc88930a9a 0x36262ea8b9b127a) (w 0x362449a85f51ab9 0x5cc6d74d5d8b5a 0x35cc06b890c9b13 0x11b408989371262)) (q (w 0x1bf449f8d6508ca 0x2e6c49e89791126 0x15342b28d5d126a 0x35e5cd893d195e) (w 0x2e6c49e85cb193d 0x35762df8f34995f 0x312c0b9857f091e 0x35c6718a2311aa)))) (q (q (q (w 0x1c144258821195e 0x16d44bc88930e8e 0x29ca6b2cb9b127a 0x4ec5c04a738026) (w 0x224c45a821b1636 0x24f43a381070b6a 0x25e406b8d651736 0x359445a821b168e)) (q (w 0x1d1c382884b1042 0x24f42da89791126 0x17d479a4b819736 0x4ec5fa4d658bde) (w 0x224c1018b1b1ae7 0x25e4083893d0b6a 0x14fc06880329b5f 0x80410b806310e2))) (q (q (w 0x25e44498b1b0316 0x1c144268791020e 0x8e4019453f8b6a 0x1424031807510e2) (w 0x2df476440338a2a 0x24c4019818f0402 0x4ec2bf8a1f0a2a 0x1c1442687910a7e)) (w 0x25e44498daf11aa 0x71c083893d0b6a 0x67 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,139104999710901),(3,1491011),(4,13909313446075121041416),(5,51509329287318229683830175380585627652),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,130868433726703586047631365),(15,1261025489527685125),(16,16979533911),(17,693328631907169929454030012421),(18,626467481985997647987178119193),(21,515044718533180521813973803150),(25,2765598695638525097347642012039493287141605405),(27,108313439338637),(29,7181353014),(30,17047003262),(34,11437373169105750794247),(35,16979599447),(36,10330505465492771381255),(38,129659876868988179732037639),(48,72241213829253783685759111),(50,1961803824876260653513014481622999430490919507541960572932),(51,31133308234798268361678855),(53,89464347903039054343880711),(55,10330415394599735599109),(61,10330568511489306730504),(62,812120101642940573180854870041),(63,129757540163717),(77,1044949476249378961),(78,140204712976577),(84,140204712665277),(85,9150296695277598482455),(86,2150158270771006118234128973406212),(90,7563957791726800871560),(92,130302598054029),(94,1148548761964372158),(96,38552297673989447882213834889935224964),(97,8486403099393105141824),(98,1860034479222349855),(102,1148557007093473463),(106,837764099362381959),(107,7969961812728390606900),(109,113260906135695),(110,1697927434773184544),(111,15503753389),(117,62569032400989367489888392),(120,28412155085388391460806675),(123,2040024),(124,1040451924943102099),(125,6936696433976968110220),(126,15503827140),(128,345764107516461582118808967110381446242440),(129,38688024583653881769361430),(130,968374535534575763),(137,139102046814260),(140,1035941177416278183),(143,6678405983748827086872),(146,12987084358469325938713),(167,767592950577887046731829927991),(169,84628017354219986402648089),(170,8322375776),(171,212945636025492529259076435972),(189,7895918115861831000198),(204,9371923371181053583513),(210,4416026723708781294087657619572197503367561225),(214,864796144030818462),(219,62267206792470830632886324),(220,118761350340756),(223,124809469681817),(226,102265185853586),(228,5903647236803349586055),(233,4722911475605672017952),(235,467994533489602041545992814728),(237,1135012671898615963),(239,1035950524204638342),(242,9150485859658302169097),(243,140202833731774),(244,257515709381291294091886362632),(245,59243416400319521383055493),(258,9150620954448621805607),(261,864777999537676313),(265,711654512695975969),(298,11474451344426015399991),(299,631416523351564853400065794198),(303,1315079681447600132),(306,13825712261),(310,99517413433477),(316,1396185707164590121),(318,1338775222962880103470760982626308),(323,886453928013460628651850924038),(324,10847144907794660253702),(336,1148557008301383839),(341,548888),(342,14430101705),(349,316949224121852820113605451817),(350,127008224428237),(351,38387195238940657437827097),(352,255041944922882352690147565590),(357,17114833089),(361,13909313428480787251208),(362,307041168527758110209454997532),(365,38388006954235494054682697),(367,12987084358469326397520),(368,871560568371079169331465355293),(369,12483674284),(375,8523409190731657134287),(378,9408978994413220364461),(387,7121298999747328499872),(388,972895731106242695),(390,170427993677839),(391,102266461061265),(392,18135842811238431282331656),(393,115465919366389619713884238),(394,128452426897000134244352014),(397,32038674262801896899411984),(402,1044949475578585264),(403,1008928926440472734),(409,96718788228420167769726993),(414,7416379340485500854417),(419,11990775497364351410180),(420,6383334645262242160775),(422,106115355779217),(439,123708884222085),(446,8782540868951955669640180626825224),(447,316932297389270077608584019990),(452,139101174235295),(453,2596329188160407874007276720431124),(454,38388006882169101775986713),(456,1134981881210339400),(464,981889732597473426),(466,96718788228421267012968465),(467,226507986247784),(470,14905446628856040955950),(479,11363433064927097757716),(481,1148557008100139167),(483,139101643276316),(484,9335115465172194959549),(496,9371981927318366920809),(515,140200686117036),(523,140200551833772),(524,257515709381291294091886379016),(526,9408888943311595167904),(529,936862535436804231),(530,5152281742740121736583994464714894),(531,9371810781190369230996),(532,3800421132487614603286),(534,10330505459994743455761),(535,100616454529047),(550,80273342496835),(551,96718788372538105765789725),(552,99517144965267),(553,108311694327940),(554,109411205955716),(555,116008275722372),(556,124804368744580),(559,178125984538628),(564,1044959371854258309),(569,108210962388052655999623236),(571,1139537711398584407),(574,316951037252296291032150581273),(575,1697904892637011999),(576,981902929958609095),(586,102265185861787),(587,963883583378350214),(588,1035941177416278150),(589,1035945575865442438),(591,14027227188),(598,118760410620051),(599,7047232766734850834464),(600,8486403077402872586264),(603,21270224056100978138143382098443239432),(609,12987084341975980711967),(611,106115691372716),(612,15053020595190753755202),(614,112709740839044),(616,1139514613868953628),(617,113809252466820),(619,11843278096073809494024),(620,120406322233476),(621,1035941177416278159),(622,14093884498192089227295),(624,178126320082948),(629,130857454641328),(632,100617462030469),(633,7121127828872801714200),(635,122060220588185),(637,1612345848116158543),(638,1076479072627450006),(639,886471458323293278057397870624),(640,7674638256168252850309),(641,96718788507646093580116000),(642,84628386433217747979804692),(643,869298644079050780),(647,70125667436410827082727556),(653,1116972980930379829),(658,2150098845719558013830939430526982),(660,262472305868950137102397882384),(661,8560302678328783478967),(663,8560262142083443753095),(667,9298172442926567202940),(669,8560329692229227651207),(692,38690090808160015434047513),(693,981900731069595794),(697,28412966809682178847457300),(700,732891939128613175295111102489),(702,7969961829224420679827),(710,102266461077649),(712,106390194929471083290042385),(713,71939646596776408078729384),(714,5756068777312087449624),(721,16711950537),(724,16711753881),(727,76170591749956342738288788),(730,968372884052189236),(731,70126220951332925597876375),(740,14647376863807211249673),(748,119688342092277903713206338),(754,106390194929463386641268767),(761,9150598493085333971064),(776,140204712566953),(777,1062972121566273712),(779,74960817064825511073480744),(781,139102047010951),(782,7010587004609114660999),(791,8707908164912011411631),(792,3568293473950372967271813847542449038474518534),(796,1049457474527338644),(813,4056897916946212136454856104788100),(814,106115557138609),(820,1040455772629491847),(827,6678405983749633261592),(830,15237582609869884022809),(833,63477573954810790385991253689264431166),(834,38690090808156166002499609),(835,70125741290952663082532997),(845,99135754459968181027012613),(846,76169447826614099730939934),(847,2150098843603716468584700197396484),(848,732948758678933967724783665156),(850,200118431744044),(857,15503909071),(859,1017926228882333860),(863,1013416031178457247),(864,1648386740299874350),(873,8215069157966257656968425051930630),(874,1148555357825917087),(875,1144045712428351662),(878,21103644591356310488466182758950354988),(879,140201625657503),(897,7121298995897628336281),(902,1121515067089002644),(906,96718788498638894392385553),(910,62644372528673860516952405680494739481),(913,1130533811484336284),(922,124258304204964),(938,1751936540138848260),(939,11437553313091718209561),(940,74960153112659740337406072),(941,1787965337157812228),(942,227053312335910),(943,1751958533056086060),(944,1823994134176776196),(945,1842008532686258180),(946,7748447747163028619411),(947,4685909891719199383577),(948,31435871731111196889497625),(949,84628386433217748785111057),(950,3547445),(951,227052842434582),(952,1769972931565568044),(953,178283314408939000453610389508),(954,1148545463832027319),(955,950370032562618505),(957,1148555359436939483),(958,3547409),(959,3252501),(960,19949194611137382822494212),(961,576527277656399913),(962,3925312307085858225958623925584360120349040660),(965,3449113),(967,3514649),(968,3547417),(969,3350811),(971,3416349),(973,3547421),(974,84628017435291377369079833),(975,3547423),(978,3350821),(979,3252519),(982,1013430327178879126),(983,3449129),(984,3481897),(986,3547433),(987,14352044320389790793794),(988,14942340130748496445506),(989,1783483730447679532),(990,12987084341975041187857),(991,1819512527466643500),(992,1842030525603495980),(993,3252549),(995,1004420928229646495),(997,67103020796430335752749201),(998,3449141),(999,103366375415981),(1000,1337638912679927846),(1001,106114617499808),(1002,118760746164371),(1005,3547447),(1006,1148557007630377119),(1007,14093889002892302229583),(1013,3547457),(1014,3318085),(1016,8523409190730717511876),(1017,5679245544697083730338796531679238),(1019,80273342496875),(1021,3449161),(1022,3481929),(1023,3514697),(1025,756685010740740136),(1026,14610298737421724516418),(1027,900800198816596040),(1028,864771401797632064),(1029,100615985537171),(1030,227055460081686),(1031,3449175),(1033,1139528366354800704),(1035,1134987379439861884),(1038,6653180060362701720291153394827272),(1039,1044941227764793508),(1040,3514721),(1041,1143994578694602878),(1043,31435871654534059164729352),(1044,9334867719357222166601),(1045,3481959),(1047,4021867631414518071340),(1049,963850593599782998),(1051,819735405523927094),(1054,1035908187637710950),(1055,684627416702812184),(1058,6653180060362701513112376395882504),(1059,139101174423712),(1063,1008886589873487968),(1064,810728206269186100),(1066,3416445),(1067,851279296895164548),(1070,38388006850631808615448607),(1071,69520245214845787398537369),(1072,62644372528673860516952405679890702344),(1078,106115422920873),(1083,972888030699503749),(1084,657604719426961424),(1088,972892981723078789),(1089,12148162693),(1092,6051239202691822452869),(1095,140200686035104),(1100,7342659925882862485639),(1101,1040435979809554582),(1107,12130544221903226470881691335905116169),(1112,140201625510047),(1117,569519521424225367597751271558),(1118,99143871166977702927867974),(1123,1040437629076996246),(1124,1148536115432775837),(1128,194072393228392),(1131,1062963875161890992),(1134,711649014467035166),(1139,1013428127752904905),(1140,1148544912935469256),(1144,12987084341975980433433),(1145,10330361345906179227665),(1146,1148545462221480112),(1147,16711999641),(1148,123707138736180),(1149,118761216090248),(1150,869299193499558033),(1151,139103254986848),(1152,96718751587136349269131295),(1153,113945944516662409006948377),(1154,316949222756618095732971610144),(1155,986407080079646870),(1156,8486484173537817460935),(1157,1013431976446140561),(1162,15101141128),(1168,76169742915970285777748092),(1175,1117012568181407864),(1181,38690090808144070837764128),(1186,115462211051668),(1187,1013428676904157317),(1192,8302007728900203085969),(1193,99139259480959275338375193),(1197,9150166094738910617687),(1198,9408884439714182652111),(1204,1139511323186667673),(1209,9150409303414520447096),(1211,1396163717603188767),(1212,118209580834868),(1213,123709958054086),(1214,99517749035161),(1215,238048428613654),(1216,38689205287865689376546841),(1217,1148555359033942175),(1218,4722938491703528972310),(1219,4686036011201939824671),(1221,1116972980930379896),(1223,9298023803795214139540),(1224,5152323844186031364923433679986828),(1225,130857454805197),(1230,1148524020133937302),(1237,12987084341975309688864),(1242,968382234062151812),(1243,38388006751549868503990294),(1248,76169447894168094276288566),(1253,8560329705973257527431),(1255,4722911475605671903264),(1256,316941969201700391462899974161),(1257,115461676862963292151210078),(1261,17114652807),(1262,96718788228420168440864797),(1263,1540287703718486089),(1264,8707881119672935268516),(1265,2892057),(1266,38689205319374392080367624),(1267,104465887043734),(1268,139103389163716),(1269,38388006895662306659917849),(1270,28412966809682178847457288),(1271,3579060201952221798408),(1272,12618009843414641926169),(1273,869294245831483545),(1274,9408812373322977894598),(1275,3383639),(1276,127555496738949),(1277,255044061059611549399232200712),(1278,31133308234815862091358230),(1279,3383607),(1280,2547993),(1281,154485544902678),(1282,2287643980713353723924),(1283,9298023808193461977243),(1284,10330568524683647590420),(1285,140203706269907),(1286,1144014922814054553),(1287,123615875086324775648419849),(1288,28412966823192977729568785),(1289,1396149973036703791),(1290,3383679),(1291,689133764974657566),(1292,140204712517791),(1293,8191327264453851922564),(1294,576530577130709023),(1296,972892981723308165),(1297,12987079851571163684889),(1298,113644414096599592037457993),(1299,9297884160865784561694),(1300,106115691282591),(1301,7969862721992052097160),(1302,977386680309317696),(1303,119307280253000),(1304,119305065267224),(1305,1013431976445812881),(1306,1589822351347335190),(1307,4685909879623765975069),(1308,316951037510550711912844738592),(1309,1013428127148531847),(1310,4686035998006323879967),(1311,76171550976138523995766814),(1312,1148555358362935455),(1313,3210048738393241862152),(1314,1148518522240098454),(1315,869299194305110195),(1316,139103792021700),(1317,13490135187),(1318,69520355926838175625183392),(1319,4722803383716385701920),(1320,2892097),(1321,1148524020469325969),(1322,316951036920065716281640427528),(1323,2596405950115504615704299917418504),(1324,139102718075028),(1325,869299194305028261),(1326,12618144960200965808201),(1327,968384434159108228),(1328,2629943),(1329,176475777458214),(1330,57429843203460139597349006),(1331,99135754568056224505733137),(1332,84122639171612),(1333,106115355779241),(1334,31435871731111196889522201),(1335,1116976830227611700),(1336,139104060145843),(1337,810733705035423879),(1338,262470492037476332793191841836),(1339,1148557008100204740),(1340,118760678555720),(1341,824258248953766023),(1342,103366241001619),(1343,12617949331),(1344,106115624304809),(1345,869294245563146388),(1346,1148524019664019609),(1347,119988581118638027693957124),(1348,9408839395470833492175),(1349,11806776465076047544352),(1350,105015844151461),(1351,3416373),(1352,9187496469987362930820),(1353,14905541226988472623148),(1354,10330613552982870097937),(1355,16980435108),(1356,3383655),(1357,100617462030484),(1358,3800421132487614603289),(1359,9408852906269245431961),(1360,1144045712428294318),(1361,316949223900460345140441481247),(1362,4827787959666002072814074915397640),(1363,194070111248406),(1364,14093889002892771729463),(1365,7969862734086948462728),(1366,968358042658701342),(1367,869295345343234198),(1368,8486470657789723353222),(1369,1139516820409262233),(1370,76170628539850152043577374),(1371,118761685418117),(1372,1396185707835744294),(1373,38690311993429820635922464),(1374,2629929),(1375,127558517072036),(1376,1017933926403367090),(1377,316941969718276779521580670996),(1378,711652310518341665),(1379,9408969986663605567636),(1380,8191322758108935544991),(1381,1035942826683719814),(1382,96718788507646093647142937),(1383,10920940888539839766533),(1384,2109610787560103656659582642814993),(1385,316944085707396009139433111560),(1386,2596405950115504647231149126713352),(1387,140204713033950),(1388,4722938491703528972326),(1389,900803498021822473),(1390,139100905971886),(1391,100617461989524),(1392,1540300898059345990),(1393,96718788507646094117044256),(1394,1589841045729558590),(1395,2576128492272046993798201755557932),(1396,3514711),(1397,2810167),(1398,9297875169613139968124),(1399,123708011634845),(1400,38689205319392536505581600),(1401,12987070831177568362528),(1402,127558517104836),(1403,14093889002892771680311),(1404,130857454665901),(1405,1544805047442587680),(1406,16712007895),(1407,140204578291884),(1408,423386197419933718),(1409,1071984268556165296),(1410,15200693647314472591392),(1411,257515709381291302889053274120),(1412,1148539963052540076),(1413,1261090910939324424),(1414,1585381976390246432),(1415,100617462005910),(1416,549700692145356836058130727057),(1417,10330613552982870114321),(1418,1017933926738911410),(1419,11806488233050628382752),(1420,103366375415972),(1421,38690090808125926412566548),(1422,999917878962176135),(1423,316951037252152160999459594272),(1424,316944085707396009139298893832),(1425,140202833797270),(1426,106115557138606),(1427,103915996954781),(1428,139103792021668),(1429,99517749108884),(1430,3210026233039891406868),(1431,76170591709399203657646216),(1432,756683907134595081),(1433,38385424085766414564270088),(1434,38689205256323997297180680),(1435,67103315912816914783772817),(1436,19647073881740212246355976),(1437,864776896871931929),(1438,18740379517029239962648584),(1439,391851654179504150),(1440,257506036793998641153001570312),(1441,154487222747158),(1442,12987084341976450179097),(1443,1585389672971640864),(1444,7895855029175781105673),(1445,10330424401798990340103),(1446,869299194304913553),(1447,316932297389292586809755336712),(1448,11437274089914821238809),(1449,4722938493354474258464),(1450,140204713033918),(1451,819741999438700567),(1452,869298094659117216),(1453,127558516768901),(1454,8781695128561727701157),(1455,10330505466592283009046),(1456,118210654806169),(1457,9408965508355497320607),(1458,1126024165750923445),(1459,62870636653085369849487502),(1460,316941969976562748141802356758),(1461,7674624745369370738828),(1462,67102504256071074493677710),(1463,1071986469257216049),(1464,6567757048903082606739),(1465,6235715655576512020613),(1466,824246153520529555),(1467,1148548761762881695),(1468,316941969201700406857136603153),(1469,16712007833),(1471,1396151622304055327),(1472,7969961812726981074996),(1473,124258908332187),(1474,53199193175658590463164552),(1475,96718788372538105631416337),(1476,76169411045732989051043988),(1477,136904768757975),(1478,118761685811348),(1479,96718788498638894392385561),(1480,14093889002891228225567),(1481,1337586683192967176),(1482,89464347903039054343880729),(1483,139101174227097),(1484,869299193835159697),(1485,249),(1486,9408979024649857196152),(1487,139101174472878),(1488,7674633752569565028488),(1489,15503769766),(1490,2040033),(1491,2040039),(1492,963857191877664901),(1493,77077544414117043620905126),(1494,10330424396301230874632),(1495,123709488136340),(1496,972891882211819716),(1497,9150553435095270719608),(1498,869294245495963796),(1499,9408965501208202059959),(1500,89464348038143194538647559),(1501,869298644079460476),(1502,106115154485408),(1503,255044967753895180733608304660),(1504,140203236270257),(1505,106115020202144),(1506,896316943107244164),(1507,314470321470415540720478142508),(1508,16711999704),(1509,100617461899397),(1510,102265051635858),(1511,972869339471618183),(1512,7969808689242353901701),(1513,8302007728900404797575),(1514,1013431976446255264),(1515,8302007728900270194847),(1516,1013428677844263072),(1517,1071983720075149383),(1518,1139516820409344160),(1519,1135012667871715449),(1520,9372081014208897974367),(1521,8302021240249378291847),(1522,106115020087441),(1523,116011832492164),(1524,6752301057431852613767),(1525,1040435979809603759),(1526,1612398074985766950),(1527,9408654724793481027741),(1528,1148524020133937318),(1529,68009752068147399820951688),(1530,123709958054038),(1531,103366240837765),(1532,1035937873579024425),(1533,16980590780),(1534,138548666638360),(1535,1139534413736353945),(1536,972892981387763865),(1537,140203706310846),(1538,539806844418294389203784573063),(1539,124807187701924),(1540,140204511650014),(1541,124806717800596),(1542,83571004596248),(1543,1148555356685082799),(1544,130856984846512),(1545,1067447680156934276),(1546,77077323035183657610887328),(1547,869295345343258784),(1548,824256598411124871),(1549,1040432131183132807),(1550,138004548583588),(1551,67102393539577835217404049),(1552,77078245228254011124416646),(1553,9298023808193663434908),(1554,99517748904069),(1555,131403921899695),(1556,84628386289094863456772113),(1557,100617462079638),(1558,9408852906269715611798),(1559,963870386419851397),(1560,1148518522441531542),(1561,2150175607069896720337866884235308),(1562,118761685459077),(1563,4686035992508765560854),(1564,1148524020133961878),(1565,96718788372538105765634065),(1566,118761350307988),(1567,532369531816794499237045960839),(1568,1148524020133961863),(1569,8486358058453056209064),(1570,1135011022027219100),(1571,7416406362082459566212),(1572,7896030706402270937174),(1573,8228216242956611608628),(1574,972892978501722245),(1575,1148557006153900201),(1576,140202632265900),(1577,1148518522441425049),(1578,9297978755151536250903),(1579,1148539962448511135),(1580,7896021713497137275014),(1581,103366241173657),(1582,38388006751549868504039456),(1583,1148518522240204950),(1584,8191250673024489439367),(1585,7895967656007152246870),(1586,38386604821521011883319304),(1587,77078356052838589796892830),(1588,99517749076101),(1589,824258248953725061),(1590,1144052852475240513),(1591,140201625485471),(1592,1139516820878991505),(1593,14430052500),(1594,7047444454062500708488),(1595,103366241173637),(1596,2040023),(1597,140204712902846),(1598,14647012062339038109700),(1599,14093889002891899527230),(1600,10330361346456203501573),(1601,12987084341976248877087),(1602,14942159953224739758086),(1603,8560239617486827618436),(1604,7932901679850289528979),(1605,968373436358566035),(1606,4722938493354943954976),(1607,1396149973036507155),(1608,1878071421747167292),(1609,968380035039142047),(1610,1013431976378949791),(1611,12987084358469326430240),(1612,1035937876733272169),(1613,9408956476415150063646),(1614,77078171589914098054824056),(1615,138550545686580),(1616,13208337187766832390185),(1617,1044959372927860885),(1618,2150158270771006118245676664365097),(1619,9150589481488032718968),(1620,1396172513025007638),(1621,981897982156210240),(1622,62870636635070971340005509),(1623,13758791732),(1624,1540278906014343187),(1625,576514084456095769),(1626,1396149973036556313),(1627,12618036865012607426579),(1628,1445725857653702718),(1629,7969961827575153287318),(1630,9150553421901131186296),(1631,1720445434922934319),(1632,9408708775685859303581),(1633,8597155631329501946004),(1634,32038895664264827462058000),(1635,1396185707433091110),(1636,127008492937417),(1637,103366375415956),(1638,77078356169938776976777336),(1639,1148539963723669685),(1640,9298127387684947132540),(1641,1612345848115683335),(1642,1139516820879220884),(1643,96718788228420167501340689),(1644,9298163434072474353694),(1645,1148545463832150192),(1646,4058752127205888016406),(1647,1139516820879220900),(1648,1148524020469522608),(1649,810734254589788212),(1650,62871669679760696973426833),(1651,139101711376565),(1652,38690090808125926412550152),(1653,140203236507838),(1654,17114652870),(1655,139098421690392),(1656,13208337187765825708079),(1657,19949194611138482535448580),(1658,108312969494662),(1659,96718788498638895130607647),(1660,99135754568056224505602065),(1661,1148557009173799084),(1662,1148555359436914878),(1663,127008023060630),(1664,9297974246605583335548),(1665,163286067650664),(1666,38690090808134723579445256),(1667,69521536662592224799285408),(1668,8191327264457945718919),(1669,1148545463832068262),(1670,7932955736241568268447),(1671,38690312137559852588654617),(1672,1135012667871666273),(1673,1396146123605008409),(1674,117659824758836),(1675,76170591758970140002320532),(1676,62871669679760696772010126),(1677,316941969718272298464558972950),(1678,140204712624301),(1679,140204712566957),(1680,10330568524683177787400),(1681,7637744768021773295756),(1682,139103656787996),(1683,16980123825),(1684,139101711401124),(1685,32947139699609123953328172),(1686,33551602663459632861003820),(1687,2150098845719631791801134055735300),(1688,1589788262325731336),(1689,31132533327427036212543495),(1690,14905446628855839596585),(1691,1044962122311065775),(1692,981902380337037398),(1693,869298094457880751),(1694,9371914350785645805694),(1695,21269757543339866656112722941657268249),(1696,1148548762098712766),(1697,9150287690829337731133),(1698,96718788507646094385348637),(1699,1148557008100057269),(1700,14130782456952109105184),(1701,122060220711062),(1702,38690312124036959078678560),(1703,15237587135461690187831),(1704,13023977846617617973310),(1705,227053312335894),(1706,140202632290476),(1707,1148548761762930847),(1708,106115154485405),(1709,1139547059797999736),(1710,927853685505237044),(1711,96718788228411921164140573),(1712,38690090808161663761776657),(1713,38385424085766964454301704),(1714,8302039254097393516596),(1715,1117012568382709880),(1716,76166975773704256911294488),(1717,16980082875),(1718,631418941461512557183219908808),(1719,1139516820879220889),(1720,9372080983420290474079),(1721,123709958053911),(1722,1139548157161939118),(1723,12101951378659562012680),(1724,9371914347487110922366),(1725,1396185707835744278),(1726,38690312137547757826342943),(1727,3837386676580274069545),(1728,140202632118431),(1729,122408425186410819356295234),(1730,2109531549725444853037173026586632),(1731,1044962121573064870),(1732,7932910687049342812212),(1733,7969862721992052097172),(1734,9408965499558397796542),(1735,12953534641),(1736,1148557006153965749),(1737,138000857333908),(1738,14647043593583743614985),(1739,139654889193593),(1740,316941969976531196553111699464),(1741,8523368657784918950023),(1742,99515802632220),(1743,7674633752568625479820),(1744,176475777458198),(1745,109413554888838),(1746,118210990350469),(1747,1945625414278447136),(1748,1697926882869567510),(1749,4427211104608083589860194951228048115738288146),(1750,8560262142083443769477),(1752,1013431975439237273),(1753,140204712763580),(1754,65289669010057028514799751),(1755,139654890217658),(1756,38690090808161664231514137),(1757,515044718680813029445344657553),(1758,140204511314095),(1759,7674633752569565028492),(1760,1148555358832525471),(1761,99517749117085),(1762,2040009),(1763,8194885800189954724826600075165725),(1764,7895918079571503816727),(1765,1396151622303997977),(1766,106390195064580721378320409),(1767,869299194304897169),(1768,421967749342159459622661945971799740268548),(1769,140204712845519),(1770,38690090808161665171456032),(1771,1697904892972556313),(1772,16711868569),(1773,3088737),(1774,213312571277356),(1775,106390194929471082819952657),(1776,316951037916410611678642102313),(1777,792374717153412948367394471956),(1778,7969898762884168753285),(1779,9408708777335462297748),(1780,7969817696441138839687),(1781,4722803383716385390614),(1782,7969808679346279424133),(1783,98964167385140),(1784,69521204589670402100478086),(1785,7969714103204348756103),(1786,1540287703248609302),(1787,1396163716931960851),(1788,2039961),(1789,972865490711117959),(1790,1013416030842953887),(1791,62870636653085369849487496),(1792,15237582618668124790857),(1793,127558516908205),(1794,8191327264457945768071),(1795,15839584420),(1796,5903665252851260727429),(1797,36573843402994766131363857),(1798,1315079681783144452),(1799,52896666541324006669254792),(1800,118761685827734),(1801,1463706163987136516),(1802,12618036868861838041110),(1803,8486358058452854882472),(1804,732917933985560745725237952520),(1805,53198824209243672341971077),(1806,227054990180374),(1807,127006747730084),(1808,1035925232349929606),(1809,69520245214845237038596230),(1810,1062977070509400240),(1811,100617462063261),(1812,99517748977797),(1813,140204511649982),(1814,4722803382067117948950),(1815,17114652838),(1816,1013416029299310728),(1817,1540278906014588953),(1818,65590572132731099274084485),(1819,137454457340082),(1820,140204712902849),(1821,12987084341975510655001),(1822,887312492832915590),(1823,17614238573113873849913672600012554271),(1824,89464347903048400192700433),(1825,10330613566177009647636),(1827,106389936675052402558640160),(1828,8523395679382683246727),(1829,76167972019532010070442038),(1830,9408654726441876037777),(1831,140202632265903),(1834,13154754729),(1835,67103020796430335752716433),(1837,127008761307337),(1838,9408884439714182586569),(1841,972895731106570390),(1842,76167787439489182427676696),(1843,10330505461644010897425),(1844,17114833084),(1845,103366241099924),(1847,140201625632927),(1848,1139548160517480621),(1850,9187514498681872695496),(1851,1008912431551160473),(1852,8302007716801951219860),(1853,116010624778388),(1855,314467903397401870129397424169),(1856,46527685886543914835876999038440308761),(1858,6235715653377287422097),(1859,115457101809195093984813111),(1860,8191322758109539254407),(1862,138552827387990),(1863,1144031963700273247),(1864,96718788507646094452449305),(1865,96718788228420168440864793),(1866,1062977069368484009),(1867,968373436022988947),(1868,12148088979),(1869,8560158541147924627616),(1870,1071986467646464175),(1871,118760745894035),(1872,1135026966690889852),(1873,140201759989950),(1874,70126220906302428560302276),(1875,16711876777),(1876,999919528296767623),(1878,138553499181212),(1880,981897982155882520),(1882,129757943029936),(1883,99516138307731),(1884,1035947774888738918),(1886,42207532655818064186526380050776989832),(1887,15839584452),(1889,12987052816779058880544),(1890,1139516820879040665),(1891,106115624206369),(1894,106390194929471082820001809),(1895,8560068465856640852101),(1896,1540300898059345942),(1897,257522661479593916890608091144),(1900,2039977),(1901,31133418915280303409061913),(1902,103366241173677),(1903,869298644213735593),(1904,12987084358469325946911),(1906,1121511769090990233),(1907,9408974452871380934695),(1908,968374537145360519),(1909,115457138711697587953852447),(1911,8301827550826086908040),(1912,138553498476640),(1913,140204712976574),(1914,999917878961578119),(1916,10330568530181138620424),(1917,119305065381912),(1918,136903760986136),(1919,14161617060),(1920,86441664369572614550757395),(1921,15237582615368918556697),(1922,9298059812248247607377),(1923,572010483352567839),(1924,1071984268623061157),(1925,1319590975911280644),(1926,115457138711697588155506750),(1927,1008926177124515936),(1928,262470492037476332790507159556),(1930,12987070831177568362525),(1933,10330505479785952755729),(1934,711654505246302225),(1939,93998705134287252797775901),(1940,38688024574643932124913686),(1941,76473118397796776538341508),(1942,1144050657679908961),(1943,139101174472881),(1945,574473699433001609407595872390),(1946,981897982156111924),(1947,855784545857036423),(1948,54709649410832983379918876),(1949,972880885753053337),(1950,14905446628856175190060),(1954,1148544911861424294),(1955,96718788372538105765691417),(1956,89464975227449398050234376),(1958,107764287611028),(1960,1860034478551121945),(1961,7121294493398921978023),(1964,1540282755446136851),(1965,972865490711117847),(1967,140202632208556),(1970,1148557006153883817),(1971,981897982156013608),(1972,8560329705972452130982),(1974,13758963876),(1975,140200551743647),(1976,5756032705080064180249),(1977,15089914069593136472110),(1978,1860043277261791305),(1979,1445712111543705673),(1981,20771337592410081520240230993746149422),(1982,2535563670948496279326200072478766),(1983,1540314094212227159),(1984,5172628539129274860621509661270136),(1985,725163654659670032),(1986,127006747828393),(1988,7416428880081804624008),(1990,783720903834050715),(1991,103366375415977),(1992,105015642783903),(1995,76169447754543311553478708),(1998,981897982155915292),(1999,10367642179909596930073),(2001,6494042136800291659911),(2005,905329640121639048),(2007,1148557009844945016),(2008,8264965591174996852832),(2010,1040424433662099591),(2011,1139516821348925600),(2012,8302007711304795758740),(2013,9150409306713055330424),(2014,77078171409751417705103480),(2015,1144014922813980820),(2016,4686035992508765560857),(2018,9150301217023463555192),(2019,1044962122311000230),(2020,12101681162681919782980),(2021,9408970011955795984558),(2022,4722803379866618486815),(2024,1062963875161702575),(2027,9150337241971252297848),(2029,9297920205609078169724),(2030,815247201072816281),(2033,815247201408360596),(2035,74962182511230070920511590),(2038,127007486189734),(2039,9408956494009484279928),(2044,139103388999849),(2045,69520355926840925008314536),(2046,38689205256342141588078624),(2047,170435509936150),(2048,9297983259302731743356),(2051,9150598490336890814584),(2053,8560226109437797523465),(2055,70126220757663846895968406),(2057,99135754568056224639754248),(2060,1387212592636002324),(2061,4685864824934183936020),(2062,1148557007630278815),(2067,8264843959344669401113),(2069,1544788004810915872),(2072,139101711376572),(2074,14631420101),(2078,869295345343234214),(2080,981897982156275784),(2084,84628017435285879810891796),(2085,1076487319165960318),(2088,31133418946813199529615377),(2091,1062977069368598703),(2094,9335183032362355581100),(2095,67102135271650004401569934),(2096,257511174986999933356833144849),(2097,77077249176143169047486504),(2098,10330568516987066195975),(2099,1265559328208117785),(2100,74959046177398833338679416),(2101,154485075001366),(2103,8781695141208057848015),(2104,215423632019508120476042051604),(2107,1130507972356915350),(2109,10330469431197724491796),(2110,67103463518288104782012566),(2111,702645111263600673),(2112,5679649156072255238051612384763926),(2113,140204712976559),(2117,8486511172590022500448),(2121,139100435169308),(2122,124809201172684),(2124,139103254085660),(2125,3468379716618840866835),(2127,139104864895072),(2128,139102046715944),(2130,1148557007093506231),(2131,38690090668519286236192788),(2132,8194885800190729672730779431804960),(2136,68009715161141307633746065),(2137,15503794340),(2140,139104865599608),(2141,105015844151468),(2142,14905446628856040898589),(2143,9335169523762496667768),(2144,316949223900460345140441481241),(2145,3468379739159299039239),(2147,139654956302364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540566 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cd4019874111f1 0x359406b8b9b127a 0x16e46578b81126a 0x22d2019cb81126a) (w 0x2e0449a80330b8a 0x1d1c1f990c08067 0x224c2da8db881af 0x161c49e874712f2)) (q (w 0x14fe0198583126a 0x338c4288263007d 0x5d45ba83490166 0x127c0714263966e) (w 0x18c2df8f3501a2 0x24c403a8871045a 0x20846e688d50b0a 0x224c2da87051096))) (q (q (w 0x161c49e874712f2 0x22d40198583126a 0x7640fb43498a7e 0x2bc6c4822d01a2) (w 0x1614498807510e2 0x35744bc88930066 0x20846e688d50692 0x224c2da87051096)) (q (w 0x161c49e874712f2 0x22d40198583126a 0x21140c541d98a7e 0x1614498854d03b2) (w 0x212c3ff884d0f22 0x25e444985b50e0a 0x24d42c3893d0e8e 0x38a0ecc0330b06)))) (q (q (q (w 0x36240c580af00c6 0x16321a4c22d0276 0x214405785011b7e 0x16040d981b5091e) (w 0x1534068834903ee 0x21343c889791126 0x160c49a87470e0a 0xcc2c3893d0b6a)) (q (w 0x21c428f8d5d045a 0x160c49a81d90a4e 0xd2601985851262 0xa4c3408ecf201d) (w 0x34442884990a7f 0x29c0e5458d8192 0x24a4564858d01ca 0x1d6c63e80ed01e6))) (q (q (w 0x10c031807106ae 0x63c402890d0276 0x86c64b90a71636 0x24e44968349116a) (w 0x1e444bc88930a9a 0x212c410884d0f36 0x24f42da87470e0a 0x1484291851f0b0e)) (q (w 0x24d40ec852710e2 0xcc2c289310b06 0x29c09288d4814f 0x224c382884b1042) (w 0x24d43a385b512f2 0xcc2c3893d0b06 0x212c4108124814f 0x7663a381cb8e0a))))) (q (q (q (q (w 0x325c0c68a871009 0x32b445a821b0212 0x24b428f85230a42 0x17621a4c01b1272) (w 0x4244d586231b56 0x163642588210436 0x2bc2df80eb1e69 0x8dc1a4858d116a)) (q (w 0x153449c892d06a6 0x212c410884d0f22 0x23c09d87470e0a 0x29c0ec88d51b12) (w 0x24c42c189350b6a 0xcc2c3893d0b0a 0x10d2075c9791126 0x36a438242e985d2))) (q (q (w 0x399a1a9c7470693 0x323c13e458d844a 0xd34691427d870e 0x9f41f381fb036a) (w 0x2bc2df8f3501a2 0x24345af821b116a 0x163443880eb046e 0x24a400d83531256)) (q (w 0x76446a8ac91b12 0x1534496813b0aee 0x161449889791126 0x1c1442687910fb6) (w 0x160c49a8747014e 0xcc2c3893d0b6a 0x7e406881b681d7 0x127c07341b783fa)))) (q (q (q (w 0x2cc1ea81e103de 0x6dc2028a29069a 0x86c49588d5116a 0x7661008227041e) (w 0x323c494855d04c5 0x24343ed81b707ce 0x1e0445a806316be 0x7c0c68069125a)) (q (w 0x24c42c6887103b2 0x1e4408380eb0b0a 0x24d43a38705109a 0x161c49e85b50b06) (w 0x29c4bc88930066 0x7bc51188d483df 0x1d1c382884b1042 0x24f42da8583126a))) (q (q (w 0x25e444980330b0e 0x179c1fc8f0083df 0x8b412088d51256 0x24b445a878103de) (w 0x634034801f0f3e 0x3ac2c6887103b2 0x1c144268791020e 0x160c49a8747014e)) (q (w 0x24c42c3893d0b6a 0x25e444980330b0a 0x98e2ec862083df 0x7bc08489ab0eb6) (w 0x76400f818d00d2 0x24e4496858d10e2 0x161449889791126 0x20844268791020e)))))) (q (q (q (q (q (w 0x1d1c05387051096 0x24f42da8583126a 0x76607580330b0e 0x12a20f7c1bb1911) (w 0x12c13ec4ab09c2 0x24b42ec87c30eb6 0x60c4d580ef1272 0x25e444981d90302)) (q (w 0x1c1442587ff1042 0x160c49a8747014e 0x24c42c3893d0b6a 0x18821eac0330b0a) (w 0x24f42c189350e8e 0x43c1ea80330b0e 0x25e444981d90302 0x29c382884b1042))) (q (q (w 0x16d42c189350e8e 0xf560198587127a 0x33e4255804b0fe5 0x31fc40244058a4e) (w 0x8b40db852107ce 0x45c46a84ab0efe 0x24b400081430096 0x22d407781831272)) (q (w 0x43f9881c8003 0x26ac1ea840510e2 0x3ac0ec81830302 0x1e4450a87ff1042) (w 0x1c1442688411096 0x224c2a6892d014e 0x16d42c2893112f2 0x24f42c189350e8e)))) (q (q (q (w 0x22d2000c0330b0e 0x3ae00080a78b9a 0x634025845f0951 0x98c3e1875b00d2) (w 0x3ac10d8109021e 0x212c3c887ff1042 0x24e44968705109a 0x161449889791126)) (q (w 0x160c49a87470b6a 0x137c0198587127a 0x33a444940eb8002 0x24d43a385b512f2) (w 0xcc2c3893d0b06 0x24b42ec8d95022f 0x24c44bc88931272 0xcc2c189350b0a))) (q (q (w 0x23420c0c00109be 0x160c49a87470b6a 0x6de0198587127a 0x4f44108d9504c5) (w 0x23543828b1b1096 0x16144988939125a 0x161c49e87470b6a 0x86c08b800109be)) (q (w 0x224c0198583126a 0x18820ecc0eb12f2 0x24f43a38181036e 0x160c49a821b0b0e) (w 0x3ac4bc88930066 0x24b40db82628303 0x161c49e87471272 0x24d410d800109be))))) (q (q (q (q (w 0x25e444980330b06 0x16d4143893687ab 0x11bc0198587127a 0x124c29f8850880b) (w 0x2a644948ac9080a 0x2c6c420813b027e 0x3b41ea87a70e0a 0x45c03481d90302)) (q (w 0x153410d90a7121a 0x161449889791126 0x160c49a87470b6a 0x3ac0198587127a) (w 0x3582000c001014e 0x224c0008871044a 0x16d42c2893112f2 0x24f42c189350e8e))) (q (q (w 0x224a000c0330b0e 0x24d449e81b71446 0x25e401985870b06 0x24fc2e888b4814f) (w 0x224c31086fd0436 0x160c49a874712f2 0x17540198587127a 0x29c46a8c4b036e)) (q (w 0x25fc42640018002 0x3dea053c7050067 0x33dc7a3843707ea 0x1792075c751044e) (w 0xfcc61d41178a42 0xe6417890ba8303 0x1c120ecc2c7036f 0xfc473243d58ce6)))) (q (q (q (w 0x4bc1b4817f07f2 0x25dc5c88e64880b 0x127e3f089ff142a 0x138624b85111b19) (w 0xcc409e81431a5d 0x1fac3c88437031a 0x8341ea893b109a 0x122c4e5413d8ce6)) (q (w 0x19e43168e028a7f 0xb8c2ab8ac08aef 0x1aa472d8d371d42 0x14fc234881706ba) (w 0x155e2bb86790c5a 0x1bec1cf81231995 0xe7e1ae862d0aa2 0x18b414c8e0305c5))) (q (q (w 0x3d41c94299873e 0xdda07ac29906ba 0x3da4137863f05fa 0x18b41cf829901ea) (w 0x1bf44c540f586ba 0x521cfc8170533 0x1bec2a7903515ea 0x125c02e83970746)) (q (w 0x380c171835d0cbe 0xe8e362862d1a6e 0xe7e14e8273073d 0x15de3208b5b08a5) (w 0x15dc3538709073d 0x3d41d18665053a 0x15dc67a863d0c5a 0x18b41d18665053a))))))) (q (q (q (q (q (q (w 0x9cc2bb439f81ea 0x198c330829d08aa 0xa621d1c0f50c5a 0x18f435385570e12) (w 0xe7c29f846908ca 0xe7e07a862d0746 0x33b40ba87f10c29 0x161466484d909a6)) (q (w 0x11a4243846519fe 0xe7c07a862d0a7e 0x19cc1698a248747 0x1e4384898b0e82) (w 0x412c40b883f04ee 0x41745b08ba30cc2 0x115440384cd09b2 0x9cc1378cf51006))) (q (q (w 0x3d42bb825904d2 0xd741cf854d0df6 0xf5207ac3a30c5a 0x2603c86730012) (w 0xe7c07a84931395 0xdda07ac6750c5a 0x2eaa169c26f07ba 0x9bc35b439f8e32)) (q (w 0x131c59287ce8747 0x14fe10688ae87bb 0x109a2abc1771835 0x15de1ae8b2b18be) (w 0x27522c3d0350c79 0x16fc53945b58e02 0x134a2e8c54f0aca 0x24922f2c11d025a)))) (q (q (q (w 0xd8c546465f8dfa 0x19de09186768ccb 0x2832340c3350e29 0x167c43b46b798a6) (w 0x37e23280de8e2b 0x183a3bfc24b12a1 0x1d6a3cfc4cb099e 0x7223e7cc8120ca)) (q (w 0x170449747f382be 0x170c47f481d8b72 0x21460b48c48908b 0x19da438c5f91929) (w 0x8e48584677825e 0x224e09b89f890ef 0x14ea45ac55317c5 0x15542be453b8cfe))) (q (q (w 0x23463038a888afb 0x2ad21eec40907b9 0x11c01248d58b86 0x95e3068256804b) (w 0x1f2099c1331111 0x6dc192407d8ce2 0xe7e377839e864b 0x2c42444c6991a59)) (q (w 0x19bc15d48f9845a 0x23fe2388d1a8577 0x41822bcc6710af1 0x83c561490d866a) (w 0x24ae3a990c09253 0x2a8a496c3fd1425 0x8944e849358ea6 0x24e60a48d32926f))))) (q (q (q (q (w 0x4f24a8c22916f1 0x19b44e2413d80f2 0x19b44a749779342 0x19f44ec49799292) (w 0x272e1248db08cfb 0x1dea07ec46301f9 0xeec199477b8e2e 0x27e6636896e93a3)) (q (w 0x1bbc57f83170cc5 0x3ae43369040941b 0x268433989249427 0x252407a8930943f) (w 0x288e16b8c229263 0x2896113814d1bd5 0x2c72543cc1d17f5 0x296c1b84a898bee))) (q (q (w 0x1b44379839f164a 0x196639e873b0cb2 0x367a368c4e917ad 0x16f45094a5b8a92) (w 0x3a54372850d0b96 0x32641aa866b0d4e 0x2a8e01089249427 0x2ad638b80fd1d41)) (q (w 0x18aa348c6911715 0xa8c5f84ac191a2 0x10760b2841d182e 0x221a561ce1304f9) (w 0x11b45d74af580e6 0x28841398efe95ff 0x2c4623284ad102e 0x2c445bac6ff127d)))) (q (q (q (w 0x27542cb891500aa 0x14dc5d84b11974a 0x165c58884650b72 0x1c146ab8d109623) (w 0x178442089d911da 0x1ae44ff85d50bbe 0x2de666e83851602 0xb2240fc81f1a21)) (q (w 0x1cec4ec4a6b94d6 0x15b41f385d50bbe 0x21043ed89f70706 0x1bbc40f8705109a) (w 0x2494134868f0e6a 0x24fc5bc827704fe 0x29aa40fc9bb0dfe 0x221a535c26910da))) (q (q (w 0x9a449f4b79844a 0x1a345354b7d8dfe 0x3e225c0c6ff127e 0x9fc4d0892504d2) (w 0x9dc42089f7196e 0x1c1442687db1bee 0x27141cf8cfc9717 0x9dc2ea846f1716)) (q (w 0x37dc7ac82dd0ade 0x24fc466878117de 0x263417283b30772 0x21343ed896d029a) (w 0xe7e382884113ee 0x1d84642810b05a9 0x26344e6839f0f7e 0x23b41f483ef07ce)))))) (q (q (q (q (q (w 0x26821cfc96d07e2 0xaa41448cb7103e 0x1eec3b087a71bee 0x10dc1f483ef0f7e) (w 0x27dc3ed8045073e 0x7c0c680631082 0x2c6c1a989d90f22 0x27344c6814d014e)) (q (w 0x1c1442687eb0c32 0xaa64b68d11044e 0x271419e8cb71341 0x11bc7a28bef045a) (w 0x15bc13b88cd127e 0x5346fb81090216 0x1d6c0d28772867b 0xccc4928887067a))) (q (q (w 0x10dc15482e50662 0x7c0318045073e 0x27dc41088ed031a 0xfc43f587db0f22) (w 0x276442688411096 0xd4c38280a71636 0x27344b68d11044e 0x3f6a022c14d131a)) (q (w 0x8d40d340a79d32 0x9cc49f41a58b36 0xbc417d80e08553 0x138467e8bab03e2) (w 0x10a413b83e7138a 0x1bcc1af83850706 0x27642cf897d1342 0x4ec0b189af1da2)))) (q (q (q (w 0x221c11881a7033a 0x302c1bc83ab170e 0x10ac68889250552 0x27dc42687db0fd6) (w 0x4ac1b4800d1082 0x221c1d58b868257 0x2494095808d17ee 0x21343f5842b1a22)) (q (w 0x4ec0a68f968257 0xaa613582d083e3 0x147c2a38af51b31 0x25604a89208667) (w 0xd7461c81950839 0x1cea19ec7090e16 0x392a1cfc7170c0a 0x29c71843b382b6))) (q (q (w 0x281a20ec98f1cee 0xd843b28a7f1656 0x166c73c44298aa2 0x27f436389c48e13) (w 0x2684194895718aa 0x14c044804f072a 0x28a3b9c8ed0bc2 0x10ec3b988171496)) (q (w 0xdcc4418bbb087e 0x68c38489bb124a 0x1dce0d08233048a 0x268450f8f0515a1) (w 0x300440b845b0112 0x1dcc37c8361189a 0x8cc44388ed0bc2 0x6840d18201048a))))) (q (q (q (q (w 0x1dce38489bb124a 0x273c3a389db13b1 0x255c62a89fd138a 0x1e9e47685e106ba) (w 0xa6c33380590651 0x11d4769429b8cea 0x2714030829a9243 0x2eec21f843b1242)) (q (w 0x159c40b87a706e6 0x3c140cd8201143e 0x2494122888700ee 0x17843b9859f1342) (w 0x1c244dd823311da 0xfc05c864280c3 0x66c23682730c5a 0xfe20e8773048a))) (q (q (w 0x1d9453f839d0929 0x271401f80610aa2 0x23b403b85e11242 0x91411988871e0a) (w 0x268438489bb124a 0x10743b9859f143e 0x27643a38dd4807f 0x223c4ec4061911e)) (q (w 0x87c03085df0173 0x66e50f88871e0a 0x147c68c84f501cd 0xc7c7ba87f90956) (w 0x177c4e2839508ea 0x255c7cb80f507ba 0x18c50f89a106d2 0x205c53f8bbb0682)))) (q (q (q (w 0x6740cd8081011a 0x26ec3b9859f007e 0x12ae466841d0e12 0x28a4067879f03f9) (w 0x1d1c50e88ed1b76 0x159c28f888f13b2 0x23b227acbbb1376 0x186030820917ca)) (q (w 0x17844768a29183d 0x12ac27a80610baa 0xd8453f8b2b1776 0x66c0468081102e) (w 0x167c50f803f033a 0x233438489bb0ee6 0x37e44ea403f883a 0x126a01fc03f0337))) (q (q (w 0x12f4262805d0cfe 0x11942d784cb09d2 0xfc0ca81930ace 0x40ac2b641958492) (w 0x23b42f081951e0a 0x92412282331376 0x65601f813b0402 0xd04030851f0c5d)) (q (w 0x14cc06980e680c3 0x2712255c5b9206a 0x26ec2f0806113f6 0x116c01b863b0956) (w 0x154425683410c72 0xdd45e888170146 0x23342b381e318b2 0x287c01f813b124a)))))))) (q (q (q (q (q (q (q (w 0x2eec6fd89a1083a 0x69c0318f3b079e 0x1be45e84037832a 0x12ae5768061989a) (w 0xfc0d3803711da 0x1d1c05c4037832a 0x3c1410f89cf0173 0x2f9450f88cd110e)) (q (w 0x342b38c591376 0xfc20e81951106 0x255a27ac0370b36 0x1d1c50e43b38766) (w 0x23b41d9888f13b2 0x166c4dd84f515da 0xde0ca803f006e 0x1f546f28dfb102d))) (q (q (w 0xdc0cd44f58b3e 0x40d201bc19509ea 0x26ec51985b90bf6 0x81c49d893518da) (w 0x28c47683f1095a 0x2bb41d983ab102e 0x68479d81a71bf6 0x37e44ea8a1f119a)) (q (w 0x3c144e74195883a 0x88450f88170102 0x25b4466841d0852 0x8a44e7462f9a22) (w 0x18ee50f88871e0a 0x6cc47684051269 0x154453e87650756 0x287c31d8081102e)))) (q (q (q (w 0x29c3178d1112da 0x2340408816880b 0x9dc7f68ea08c5f 0x86c4668b010b7e) (w 0x177c7818787031a 0x26ec676814d13b2 0x165c25a8957135e 0x48c74f80f518e6)) (q (w 0x18c048881704ea 0x14ec07e80df2166 0x19bc4e28a1f08ca 0xd8471b4091924a) (w 0x18b423488170b62 0x3dbc67e44b58a9e 0x17842ef88ed13b2 0x23b47c8889a8c77))) (q (q (w 0x4ec0a6814712ae 0x86c088863b0ae6 0x16fc2d885ad119a 0x26bc75084b5127e) (w 0x12fc2c2846f0906 0x14ec04884c50722 0x19ac23280df01fa 0x151c33789c50ce6)) (q (w 0x26c4558925143e 0x24650f866b0a8e 0x205c2a780391879 0x1304296848b1d42) (w 0x167c5258095098a 0x26e07e84652166 0x276408887470665 0x16b467688cd0c76))))) (q (q (q (q (w 0x24fc25985bf0b62 0x42cc01c82730aca 0x150c4dd80df08ca 0x3f42968ea10a9e) (w 0x276455a87388667 0x2a943c383e71e06 0x9d407a89570ed6 0x1b6c4dd82250666)) (q (w 0x37c85985430a5a 0x221c03984651d7e 0x271404d88ab0122 0x19ac50f89250cde) (w 0x2ddc5b183668667 0x38dc476800f0c0a 0x12d42a789ef04ea 0x1b0c55a8ea108de))) (q (q (w 0x18b472e89db19da 0x1cc07e80df2166 0x26c4558091110e 0x287c492866f138a) (w 0x3e7c3b5400f8cd6 0x1c6c2a78e3686cf 0x396c1718ea106c6 0x3f406f862d1a6e)) (q (w 0x3c1b389d881bf 0x26c4558091110e 0x19bc4e280df12ae 0x3e3358a1f124a) (w 0x16e42cb8ea51d41 0x3f4199800f1376 0x271450f866b08ca 0x16da007c9250cde)))) (q (q (q (w 0x121c3168cff01be 0x3c4d7866b0123 0x287c492866f138a 0x1dbc3d582b4801f) (w 0x9dc25f80630667 0xe9a1b3cfed0a5a 0x16e44dd87471e06 0x22ac0a683671d42)) (q (w 0x119404d80fd04b2 0x255c04889af2166 0x249467689d901be 0x12d45ba4091801e) (w 0x120c24580fd1d42 0x2eec58c40918122 0x59c0ae88168137 0x2754007870481bf))) (q (q (w 0x21044ee83ab0e1a 0xfc41c389ff0fc2 0x1c121b3c1c7083a 0x27541d3c00f08fe) (w 0xd9c13f89c51792 0x249457688ed0276 0x71c06f89af083a 0xc641ad43678766)) (q (w 0x1ba431a86ea8633 0x282c0d685650632 0x17ec3648a330e7a 0x37a0d6c5310b36) (w 0x35fc237857f15fe 0xdec0d64319938a 0x16e42e08ea1025e 0x2e2461041ad83c6)))))) (q (q (q (q (q (w 0x255c2bb835d02ca 0x17140978ac7035a 0x12ac0d041ad9376 0x166c0978235034a) (w 0x379c60a41a59376 0x4bc2fd81ad0492 0x16e42e08ea10b36 0x6b60d288ed1376)) (q (w 0x26bc01b819512d9 0x69c27a806101be 0x17142cd812f0342 0xc644ab41959376) (w 0x26bc27b854d05de 0x221c1fc83a5093e 0x91c313896d17be 0x6b44ec81950492))) (q (q (w 0xda40bf8925001e 0x2e944ea859b025e 0x26ec2dc85c11d42 0x263a0cac1a511da) (w 0x29c0d341a58492 0x17140ca81a5014f 0x65609789bb0b36 0x24d2053c12f014d)) (q (w 0x27cc01b41a587e2 0x275400781a512da 0x116c4fd89c51792 0x316425688ed0bc2) (w 0x205c1d98aed135e 0x1844d083ab01be 0x13d479d813b00c6 0x4bc0d08dfb034e)))) (q (q (q (w 0x29e0538925032a 0x4bc0d187d50129 0x18bc61d8886812b 0xeac4268a7f0fd6) (w 0x65450f81a50e0a 0x18ba0d6c3f1124a 0x10c444383ab14fe 0x10a218cc1951876)) (q (w 0x330a1adca7f03ba 0x26bc57e854d03ba 0xd6c3178251018a 0x6b44ea83190fc2) (w 0x65430c842b07e2 0x23b404a80a70402 0x6b609781a3124a 0x345c05185ad1de9))) (q (q (w 0x26bc5b0854d0062 0x1864122823f007e 0x4bc0d180a7032a 0x654688819a807f) (w 0xfc4b681ad04a3 0x3f6c0d141ad812a 0x15da18cc12f1d32 0xc640d68957007e)) (q (w 0xeca01fc12f012a 0x6b601f89571796 0x2d840b383ab1c79 0xe9c6d089af0862) (w 0xfc4128813b025e 0x23dc73a431992da 0x7747568d170b5a 0x59c06f84671c7a))))) (q (q (q (q (w 0x18640978b610a9a 0xd6e053803f032a 0x9fc443833506fd 0x2f2446689c5047a) (w 0x27541ad8c2f06ce 0x25b412883f10632 0x4ec4768201025e 0x6b41bd80a7007e)) (q (w 0x11b406f4319924a 0xdc4d780df96c2 0x64c09783191556 0x26ba18cc0a7007e) (w 0xfc68880df1f9a 0x186418c8e7712da 0x66c0d688ed032a 0x3c0958704807f))) (q (q (w 0x10741288df913aa 0x4bc576816112ae 0x8cc4b6822b032a 0x101206fc0a7007e) (w 0x25b412883d50256 0x8ac20e89250466 0x4bc0d180a7007e 0x65406f80951342)) (q (w 0x31340178e7a812b 0x1c2c4ea40a7825e 0x391c53a4095812a 0x25435b895681bf) (w 0x148406f403f807e 0x10d41d789cf065a 0x8842278d5f1356 0x212c410884d0fd6)))) (q (q (q (w 0x884761409587aa 0x66e202819c81bf 0x23b4095822b15da 0x4bc49283a707aa) (w 0x16244d7859f1342 0x27540ca87530856 0x66a0d6c03f0b42 0x167c0ca812f16e6)) (q (w 0x8ac01f85a113aa 0x37c6af8c328337 0xfbc1f487eb1042 0xf5404a884d1096) (w 0x10741108925001e 0x273426f85cd119a 0x167c4d0812f131a 0x6543a98589135e))) (q (q (w 0x25601f85a113aa 0x6744e782311e09 0x23b40958aed080a 0x249400783a707aa) (w 0x4bc466841d0442 0x16244d7859f1342 0x27540ca87530856 0x3a8206fc03f0b42)) (q (w 0x276437985bf0daa 0x4ec5768ed118d2 0x27dc06288ed0336 0x10ac2c489af032a) (w 0x6b47f18095007e 0x30204ac0df025e 0x18b470f83751126 0x1c145be866b12ee))))))) (q (q (q (q (q (q (w 0x3f8c16b80951082 0x4bc3a980df035a 0x16844ea859f032a 0x8fc4474095807e) (w 0x4bc2c489af006e 0x30601f809512da 0x1ae45708bdb1389 0xe047868f7504ee)) (q (w 0x276438185df07ce 0x1f6c4fb8a150182 0x2e41ea884d1082 0x24944f9823f0dee) (w 0x2544b68e77006e 0x26840ca8619025e 0x26bc2d089d50b3e 0x240204ac03f0b12))) (q (q (w 0x1adc4768215093e 0x26bc097836902fe 0xd7462d83ab0b12 0x34444b6809512ae) (w 0xfc2d089d5032a 0x1ca473240b993b2 0xda40bf89f30172 0x4bc04a895706ba)) (q (w 0x21042f0880c8183 0x317c3828d690276 0x344405c800f0e52 0x2cac0608037083a) (w 0x26bc04a895706ba 0xfc2d0858913aa 0xda40bf812f032a 0xfe11887f2806f)))) (q (q (q (w 0x163c0ae85551859 0x2e63a38704812b 0x3a84060c46b0745 0x1b7c1cf86ef1aaa) (w 0x27644768a3f19b2 0x321409f8b1a818b 0x32043f58dc70ec2 0x864382884d0f22)) (q (w 0x33a4036833681bf 0x1d7c3b08c850f8a 0x1f6c571892d217a 0xee40a4813f0fd6) (w 0x35c1a9884d075e 0x2afa036c2270e0a 0x37c03640d796fa 0x1c1a981490ea6))) (q (q (w 0xf5c17a406d86f6 0x4ae03c89e481bf 0x6560c48a0f031d 0x40a0cdc5df0719) (w 0x309c70b41ad8762 0xbd61a8830e84a3 0xc3e0a38b431df1 0xfe410a85e71919)) (q (w 0x21943f581808633 0x321c0178abe8303 0xef47fe43378dea 0x3a1a1a9c7510442) (w 0x130a0c0c7510302 0x113a1adc5e1146a 0x11c456a436787e6 0x175c527437f8a42))))) (q (q (q (q (w 0x1ee441c8312871b 0xec60598b6a874f 0x1cfa1d9cf0b0d41 0x345449e43d7a0ee) (w 0x19d43ba44059736 0x10a62908622883b 0x101212fc25f1771 0x374c08940018002)) (q (w 0xc1418586548227 0x1ae413b83d6860b 0x24f2185c64f0ca6 0xaa21ebcb9b1bde) (w 0x51c2b842a9812e 0x11fe1f7875e880b 0x24cc00081131281 0x2e6c49e8c9f07ae))) (q (q (w 0x44e17f8c128003 0x210217fc0530549 0x145426d43d79ea2 0xea638d83a88917) (w 0x31d407484ed0175 0xf3c0db8323093f 0xd0424f44ab964a 0x1974224434185ae)) (q (w 0x804257449f888a 0x112c1198e8f1362 0x110c6c88bff134a 0x1c2a259c3d31a4e) (w 0x1d1c25ac9ad1dfa 0x26944d8817f0966 0x349c2218d9117fe 0x21444f344b387a6)))) (q (q (q (w 0x1d2406e44db9796 0x17ec5ea40dd842a 0x104c65a88e089bf 0x1bfc00044ed87ce) (w 0x1cf40db86e889eb 0x34e42fd86c90a62 0x1a9c5fd85bb0b8e 0x223c000453b8e22)) (q (w 0x18b433a85928aab 0x2d247a445938d86 0x22dbc32b06b2 0x14ec74645d7964a) (w 0x1c4400284f48a77 0x1d4c3a68961135e 0x26ba002c53b134a 0x1d1c3a089a50b86))) (q (q (w 0x2002c0051362 0xf4c000453b90da 0x17c42fd8d3887a7 0x2a0c53f8d008be3) (w 0x845c04627964a 0xa5414786268c5f 0x9dc59f8475138a 0xdc455814d0c5e)) (q (w 0x48c22c42958042 0x1a3c06b82a9188e 0xcec14682951342 0x268206bc62f0042) (w 0x189c02982951f56 0x35e317802101ae 0x255c14582910c4d 0x35e010862f01ae)))))) (q (q (q (q (q (w 0xa5603c8475104d 0x165c2dc85370979 0x177c10d81d2897b 0x119425e89bb0e8e) (w 0x356446682951342 0xdc4558925001e 0x31044ec809b04b2 0x2714029805f04ee)) (q (w 0xd7463b8817053a 0x1a7204dcb2514fe 0x74e4ab88ed2002 0x31044ec809b2036) (w 0x332c63b8107102e 0x23341ae8b2514fe 0xdc45589571ab2 0x1e43a383908137))) (q (q (w 0x210403d870500c6 0x15b440a89f70f22 0x4ec44181d30bda 0xd745f8839513b2) (w 0x22ac4ab8d59119a 0x28444d041d3806e 0x92c60885ed110e 0x11244dd8201144e)) (q (w 0xe4214ac42b0e8e 0xad47688df500c6 0x213442087b513ee 0x26ea14ac2950e0a) (w 0x212438287471bfa 0x60c47682b50f62 0xa5612c8295028e 0x194441a847b0d81)))) (q (q (q (w 0x1e4441587cf0ca6 0x17542b688151022 0x400447682031612 0xa544ec81f11382) (w 0x9dc4c683691106 0xdc455810903a6 0x41c1ba8d59119a 0x386a0f8c95706ba)) (q (w 0xa768008295846e 0xc5c190830303e1 0xd745f589c503a6 0x3c16b89570812) (w 0x4020f8c09b124a 0x221c3ea82370b2e 0x249403c80731342 0x1f4a080c0371156))) (q (q (w 0x1ecc3c7818f0402 0x4021c8c277056a 0x18c20488172002 0x40414a88868203) (w 0x9641c8806300e6 0x3c01b88ab124a 0x40618b831f052e 0x30e214ac1231a01)) (q (w 0xc5c18f8101053a 0xe44039888700c6 0xa5c14a837504b2 0xdc455800f06ba) (w 0xc9c6aa4101924a 0x205c3ea85971d5a 0x27644e08ba91ab2 0x268408088ed2036))))) (q (q (q (q (w 0xdd412c839100f2 0x74c14b81f1052a 0x3c04d82d70812 0xd7401b88ab124a) (w 0x159c4ab8d59119a 0x26c5cd89d48137 0xd744418cd08137 0xf744f34101935e)) (q (w 0x26e4ab809b0202 0x1e1c4ec8ee70eb9 0x1e4853818f0e8e 0x16144dd89a10436) (w 0x41c01b88ab0b06 0x1412080c135119a 0x26820e9c14d1406 0x74c4dd859720e2))) (q (q (w 0x22ac08089af029a 0x4d44668107006e 0x15145f98a288203 0x268444388ed0192) (w 0x412410b820300c6 0x26ec5018a091a42 0x74e1f3814d03a6 0x26844dd8a3b11d9)) (q (w 0x62403c821b0406 0x2c9476e418b8316 0x28120f8c40f1452 0x7c447681450406) (w 0x233401b88ab07ce 0x12aa0f8c107026a 0x221c0318c75006a 0xf9c50188f3031a)))) (q (q (q (w 0x51421d8bbb07a2 0xdc45585070406 0xdd45958a2911da 0xd604d892506e6) (w 0xd214eca030315 0x5201ac09b03e2 0x23b451489070182 0xa7409d81451cc6)) (q (w 0xdc45581070202 0x9bc1bc40c187ce 0x4062078a29164a 0x63403c8c731341) (w 0x7c60a282031406 0x7c41c8c10111d9 0xf9c01b88ab0182 0x1d1c1078a548183))) (q (q (w 0x1e44ec8d7111da 0x9bc4d084071452 0x4d44dd837918e6 0x30428388cd0b8a) (w 0x2ed2060c0371156 0x101c4dd88870496 0x23b45f085e111e6 0x26bc01b88ab0202)) (q (w 0x4d40e988cc8877 0x2ba42b6843b020e 0x5341c18a030fb2 0xdc45580c1135e) (w 0x32d41c840c187ce 0x74e1f380371156 0x7c4002843b0ad9 0xde44768507028a))))))))) (q (q (q (q (q (q (q (q (w 0x210438282730202 0x1f644ff878f15d2 0x30414a881703a6 0xd437b86f906c2) (w 0xdc455892507ce 0x26ea01ac09b001e 0x1ce431489d90172 0x2eec1a186d90892)) (q (w 0x224c03f83790aca 0x224a05cc27308da 0xe0413f89c50cea 0xfec09f8dd08183) (w 0x3d244ec838505ce 0x1ce403c827f0af2 0x19d436c89a1138a 0xde45dd83030d16))) (q (q (w 0x304139889300fe 0x2e442687db0f6a 0x1be41b088170036 0x26344e686f30dee) (w 0x2e614a80371156 0x19e404840c19106 0x24440f89c48123 0x165c63989af029a)) (q (w 0x3c01b88ab0faa 0x276466c873c83a7 0xe0432886b90e56 0x2a6442487051a26) (w 0x1eac3d889af13fe 0x7c613f8579153a 0x22ac6898cd91aa9 0x1eac4ff8729006e)))) (q (q (q (w 0x38dc6db8ee7056a 0x9641b983c51656 0x22ac4d0807906ea 0x2e644434391806e) (w 0xdc4558201042e 0x1cb4501443b8a0e 0x1c142378bab13b2 0x27dc4258e330ada)) (q (w 0x10ec0c687870f1e 0x26bc0a6833304ee 0x7c44e2862d0722 0x15440e989a100f2) (w 0xdc45580c1102e 0xdd412c83c51656 0x3c01a80b906e6 0x2e614a89250136))) (q (q (w 0x30645a8bd30029 0x41c0a283ff0539 0x3042fc81b911da 0x2a2446689d9163a) (w 0x22ac49285830b8a 0x153405c809b006e 0x276477383848183 0x1e1c3a389ff03a7)) (q (w 0x62e10d818b1636 0x11943c888210f09 0x213442584890b0a 0x1d1c85387051342) (w 0x86c0c58145018a 0x26ec0838135119a 0x31214ec0371156 0xdc45590a70e8e))))) (q (q (q (q (w 0x26ac13140c59376 0x1d1c382884b1042 0x9fc3da86a08723 0x124c13e89c51002) (w 0xe4466c858108de 0x31f43b187a30fea 0x86c062810f190a 0x1044c689cd06d2)) (q (w 0x31cc4d080790a9a 0x51409d89bb053a 0x31601b88ab027e 0xc1a21dcd8f0881) (w 0x141c4668373045e 0xa740a288ed018a 0x2e8a062c0371156 0xccc4e282770926))) (q (q (w 0x1e41bc825903e2 0x74a0f8c0371156 0x1e1c3ad89ff0722 0x62c5af8109021e) (w 0x3140f885070436 0x26ec14e8c731342 0x24944c689cd0182 0x26c00780371156)) (q (w 0x2e605c8041006a 0x3b4413b8e2f13b1 0x1e1c4ff89f7070a 0x53454e8b5f138a) (w 0x26840a6881e8183 0x3164dd821b0182 0x314048c0911389 0x26ec10d80c11342)))) (q (q (q (w 0xdc455800f124a 0x2e44d78b11018b 0x289c35f418b8136 0x74e30c842b11da) (w 0x9dc2ea8659029d 0xe14719856d13b2 0x280c4ff89f707fe 0x18b40e9807b0f0e)) (q (w 0x268403c8a9d138a 0xd449280c50316 0x26c05c89af029a 0x242062c0371156) (w 0x2684039833304fe 0x80412080c1110e 0x9642e289bb0876 0x4d41b9837906be))) (q (q (w 0x5340628507119a 0x249401a80b9135e 0x26c00780371156 0x2466638cc4806b) (w 0x2e631686751c05 0x2d7a060c7471919 0x2134087879118fa 0x1d1c1c883d5214e)) (q (w 0x2e9c4e240c58436 0x22ac49289a1153a 0x26c01a89d5006e 0x53e01a89d51b8a) (w 0x27540a78c79135d 0x328c1bc414f806a 0x1d44512418b980e 0x7c63038c9c83a7)))))) (q (q (q (q (q (w 0x214ec1671b35 0x64c0304307958e 0xd744be4061832e 0x2ef419e81988327) (w 0x2246f941979db2 0xe14500876a8333 0x177c6f54333829a 0xe460398ce8867b)) (q (w 0x1af41418cf10629 0x12ea186c3fd061a 0x38f45c64315890a 0xffc2f389848877) (w 0x3d4c5354441828a 0x12163048ac888f7 0x7d60fc851903e9 0xaa61aa86950551))) (q (q (w 0x31141f2839b1c2d 0xf965238ffa8737 0x19fc128835d0735 0x170c21f8e250dd2) (w 0x121c6d644938a86 0x1b5c37544878cfe 0x25ea255c5430a56 0x12f636b8aa10bea)) (q (w 0x102421c82fd0dd2 0x293221cc543098e 0x12f221fc343087e 0x150c374849305ae) (w 0x2bbc21c843f0892 0x1cf437982508873 0x10fe20685f7176e 0x9cc4a3802d15bd)))) (q (q (q (w 0xf9421c82fd0736 0x121c21f8aef0b86 0xbf62c582a90a86 0x10246c7868b0955) (w 0xaa421f82fd0806 0xbf62a1858b090e 0x388a1cdc4830fe1 0x8ec5d48c11087a)) (q (w 0x77c28989cb0c56 0xe6c154800d0a86 0x77e2cb846706de 0x165c0ef868b1b59) (w 0x77e17e85c10a86 0x2154c6fd1d41 0x1441ca42fd977a 0x35c27a436f80a6))) (q (q (w 0xe6c04d84f48737 0xe6e2e1837b0dfa 0xe6c201c5c31d19 0x26d422a84ba8737) (w 0x12ea21cc17702de 0x120400a801708a6 0x162c29584390f5a 0x77c1cd85430d16)) (q (w 0xe6e667800083bf 0x26820efc5c103bd 0x170c0ef84398dfa 0x46b7843883bf) (w 0x3564000443f8dfe 0x179c10784ae88cf 0x268c3a3840b11be 0x35d40004481881a))))) (q (q (q (q (w 0x21ec1ec8b4c8907 0x83c11288bf11be 0x3d450943d98436 0x121e37f87050002) (w 0x177c4ca8c9309e9 0x2084092862111be 0xf643a384871096 0xf664cb889d0902)) (q (w 0x3bcc0548c4f07c9 0x265c24083d91346 0x32c19443d9913a 0xf6421c40cb852e) (w 0x3e3a0efc1df087e 0x35c01a43d988f6 0x1a541ec4035935e 0x77c37e837b0136))) (q (q (w 0xdc455409b8002 0x4673809a81af 0x77e37f809b83be 0x26921ecc021134d) (w 0xeb4854443f8042 0x181483e43ad8a06 0x120657d857088f7 0x37a204c40917d5)) (q (w 0x83c5af40df881a 0x782243c9a111da 0x48c1bb41c5838a 0xbb421b449386c2) (w 0x1e3c42a87e90e42 0x6b2255c3bb0f12 0x9a40c541ad87d2 0x12f650a8aa8895f)))) (q (q (q (w 0x2f227ac23703f9 0x10ec00040bd8d9e 0x14660b18cba8877 0x179c1ff82091919) (w 0x73e0d481ce8a57 0x7ea29bc5cf1181 0x2fba0fdc0cf0842 0x7860fd81e10166)) (q (w 0x2c12210c14d1b91 0xef446045459e06 0xbcc05d457192c2 0x3172071c0e901c6) (w 0xdda179c219077a 0x1cdc50586f30c72 0x31e3bc80c68b17 0xea2313c2771a15))) (q (q (w 0x51424343a99706 0x18be3a18d0e8c53 0x18d685e81490da5 0x188231dc7eb1515) (w 0x2b946e646559aa2 0x33aa32cc5e707fe 0x8647b8465d8826 0x5b40b988088cf3)) (q (w 0x11fe1f4847e8cff 0x404a34ec2f50a01 0x235bc86f1662 0x18047b343d187a2) (w 0x374c0548e391b66 0x1b3e630849a8d83 0xdc236cc54d11cd 0x2381c26f079e))))))) (q (q (q (q (q (q (w 0x144c56b47099e76 0x1534850860713ea 0x2e6c49180211232 0x248c493870d8cbe) (w 0x58c6c5471b9736 0x1d3436089248e57 0x2492360cb9b1246 0x1c1437e8c99013a)) (q (w 0x2e6c49185850d82 0x1d7637e8aa28eb7 0x248c3ad875f9232 0x1d7c491475b9736) (w 0x1bf4491476f9736 0x320c40247739736 0x6240c681091b2a 0x1f744698145022e))) (q (q (w 0x86c4d58773124a 0x16143608891122e 0x1e44410876f0b12 0x1c6c3ad884d1096) (w 0x1b06493891f1226 0x22cc38dc5cf0cbd 0x1b063608b9b1246 0x248c32f90a52141)) (q (w 0x418a3adc90f1736 0x31dc000476f8c1a 0x1dd63068e568ee7 0x1d6a3bcc6f10ac9) (w 0x1d7a360c9270d82 0x246c5cd89230b06 0x2e6c491870d0d82 0xab43af46c1924e)))) (q (q (q (w 0x197a386cb9b1246 0x1c345cd89232142 0x112479784448e1b 0x1d7e3598c988eb7) (w 0x2cdc40182d90d39 0x42f23c2c80b045a 0xc162278435060a 0xb7413e85c90385)) (q (w 0x42f415181a9003a 0xf9c1fb839503fe 0x1ee440287ef060a 0x89c4d58c970f6e) (w 0x135448f89131222 0x2a6442687eb09f2 0x212c41087ff1082 0x22cc48e87470e0a))) (q (q (w 0x6a411b8b6c8353 0x142428a86b70f0a 0x2b24237848d091e 0x1c1442587ff02ea) (w 0x6a62a686090e8e 0xc1607485010149 0x2d9c07080551595 0x37228ac48b0166)) (q (w 0x170c32f40dd8bce 0x4d609a80008b93 0x24922e3c5c71ecd 0x197e36085c30e82) (w 0x249c2dd8dd30b8d 0x248c3a78749124a 0x40d475f45bb974a 0x280c21645c78d4e))))) (q (q (q (q (w 0x244235bc14507fe 0x2e9449185bb0cbe 0x197e36089108b77 0x24623c2c74f0e82) (w 0x1e1449280470b76 0x197a2ddcba51246 0x16ec48d87530e8e 0x1b2c74e87388b77)) (q (w 0x1e165cd89228cbf 0x182c6c045bb8b76 0x1e9e2ee84288f3f 0x23e2c8210f79) (w 0x179c65c4127824e 0x23e9ce9107f2 0x18046b647dd93ce 0xd8400047f189aa))) (q (q (w 0x200e20f839e86c3 0x1c1240fc0211399 0x1a121ebc27f07ae 0x378a342c4750cda) (w 0x2413c2190222 0x98400043db87b6 0xdc61b8800084c3 0x21bac3750001)) (q (w 0xdcc000426d84da 0xf161e2800086e7 0x21e7c3cf0001 0xddc000412f825e) (w 0xde61bc800086ef 0x209cc3690271 0x46c00041318262 0x48e09180008237)))) (q (q (q (w 0x209bc1370001 0xd74000426784ce 0xdb61b6800086bb 0x21afc35f0001) (w 0xf3400043cb8796 0x9a61348000879b 0x2137c26f0001 0xda413a427384e6)) (q (w 0xf7e1ef800084eb 0x241acb190001 0x2b7c0004839964e 0x21465e180009093) (w 0x2436cc390001 0x314c000486f97ee 0x223e600800090f7 0x244dcb610001))) (q (q (w 0x2e2400048b59656 0x23ce56e800091cf 0x2213c4270001 0x30ac00048f79862) (w 0x244e6128000920f 0x248ecb990001 0x322c00049219816 0x24f663580009267)) (q (w 0x249fc98f0001 0x337c000494199aa 0x263e6a38000928f 0x24e0cd1f0001) (w 0x2eec00049cba03a 0x1f563ea800093cb 0x24f3ca210001 0x370c00045078a0e)))))) (q (q (q (q (q (w 0x27d66ce800093e7 0x24fdcde50001 0x39ac0004a0b9c4e 0x284671e8000941f) (w 0x2509ce970001 0x25f40004a1f9c52 0x1d963b2800092fb 0x321a510ceb70001)) (q (w 0x36940004a2586d2 0x28ee54d8000946b 0x2228c4510001 0x39dc0004a479c9a) (w 0x29566f68000949b 0x2535ce990001 0x13c40004a7d9b46 0x2a0e621800089e3))) (q (q (w 0x2545cbcb0001 0x2c3c000496992d2 0x2a867df80009537 0x2551cedf0001) (w 0x47c0004aab9f56 0x2ad67c28000823f 0x2563cf4d0001 0x3e3c0004ad197de)) (q (w 0x2b7679c800095af 0x256fcf650001 0xda47954ae59fba 0x2bbe7de800095db) (w 0x257acf810001 0x3fe4000446988d2 0x2bfe62d800095f7 0x2012c3690049)))) (q (q (q (w 0x184400049e193c2 0x1fe03f80008c23 0x2449c8930001 0xda454846bf8d7e) (w 0x20a641480009523 0x223bc36908ed 0x330c0004b0196ca 0x2c267728000960b)) (q (w 0x242bc36910ad 0x12b40004a7b94f6 0x29fe53f8000895b 0x2587cc410001) (w 0xf7400040f581ea 0x15de2bb800087bb 0x21d1c3a30001 0xb4c0004b119c06))) (q (q (w 0x17461b485d085a7 0x29ca33bc6770001 0x220c0004a7386d2 0xde01b80009107) (w 0xcda58ccd930001 0x39ec000433786d2 0x29e0538000964b 0x226dc4db0001)) (q (w 0x35c00041938326 0x127e24f800081af 0x2259c4b30001 0x4040004035806a) (w 0x62e0c580008203 0x2249c4930001 0xa54000406180c2 0x12be2578000852b))))) (q (q (q (q (w 0x21b4c3690a1d 0x53c0004197832e 0x2e605c8000829f 0x20f0c1e10001) (w 0x1c0c000450f8b16 0x162e2c989a68003 0x1c0e0b8816b1065 0x9e61c282790d3d)) (q (w 0x9e21c2ce691361 0x97412d838107f6 0x9e66fd883284b7 0xfee38c835f0df5) (w 0xf2e1af83cb06ed 0x328234fcdbb0bad 0x248432046fb9532 0x8cc691865a964f))) (q (q (w 0x2ec1f1892f0686 0xe740d981bb05c6 0x156c4c58fc50eca 0x3afc14d827308d6) (w 0x1a8c4e186b91c0e 0x285439089df0e5e 0x206c40c885513ee 0x275c3a185df05be)) (q (w 0xf3c2eb85550686 0x1c7c52681010466 0x29bc5188efb0c32 0xeac454859f0e02) (w 0x164c74389d68203 0x255214dc0f512aa 0x328413b813b1536 0x11d433886531bea)))) (q (q (q (w 0x1c04491829b1386 0x27dc54c8a15127e 0x1d4411086251032 0x232c080896b1446) (w 0x29bc5188efb0e3e 0x293a080c7011152 0x88478a8037008e 0xa6e4fb881908ea)) (q (w 0x131c1ca8a8b12e5 0x255413b835d116a 0x248c3388ca10ca6 0x26e414d896b149a) (w 0xa6e408882b08ea 0x7860f081fb1071 0xb7e2d684e9125d 0xb222adc27f18b9))) (q (q (w 0xa4456b8f37036e 0x426a2c9c68d04d2 0x4ec3ee465b8212 0x20644fb856d127f) (w 0x74c4aa841f1e2a 0x36d470841d38e02 0x293637f85b48adb 0x1a4436c82a91039)) (q (w 0xaa62e185b90b82 0x1cda2aac2450aa9 0x1c12348c7170c02 0x40c44dd46d98cda) (w 0x255a595c963132e 0x26ec47689af10e2 0x5d437f87dc9663 0x170c4d288e3129a)))))))) (q (q (q (q (q (q (w 0x1bfc0a74b3f9662 0x25b44dd88d51693 0xff459f802112ae 0xff61f383f70802) (w 0xc12200c5f71581 0x1a2c31e43058a92 0x1c12231c4630d52 0xd5467048d5800a)) (q (w 0x1a3c13486449583 0x3bec5828b7a8d1f 0x2cfe097817f135a 0x2584259c4b31d19) (w 0x4bc1b986f9167e 0x2d866fc89ac967f 0xf4c4d78b638dfa 0x1ee259fc961167e))) (q (q (w 0x189431085230bb6 0x1a1e34586868bb7 0x27764ee8a6116fd 0x1b720cbc1970e15) (w 0x1d2c22785031abe 0x19bc2c546dd8442 0x39a44d7458b9232 0x2382385cb610dfa)) (q (w 0x34e413f88b113ba 0x420c2de8919134e 0xeac47985cb0c22 0x26bc2e788c10e16) (w 0x18465b080050dfa 0x285c385c36116e1 0x2776470812f1066 0x2774139808d0265)))) (q (q (q (w 0x85443e88e10fe6 0x17144d28b3f0452 0x8540814a61825e 0x6742cd813b134a) (w 0xeac63183f1034e 0x28ec50784511296 0x2d8459f812f000a 0x81c53088c096cb)) (q (w 0x24144ca4a61967e 0x2c944a5894507e2 0x2cfc09780050326 0x292c13c490596c2) (w 0x173c74642798b3e 0xf9c26d4b6796c2 0x2d840d289351296 0x136c20189a489b7))) (q (q (w 0x2d8413c89950ce6 0x2d9448c8b3f025e 0x9e4139890484f3 0x9e65308b651232) (w 0xe0c43e813b0391 0x21343f587db074a 0x252c4ca83f107aa 0x9cc1ae859f1066)) (q (w 0xde41b9870914fe 0x2d9448c82790756 0x2d8459f812f000a 0xcd403b8d048393) (w 0xfc4ca887d0ce6 0x9cc37c8833128a 0xde41b98a7f04b2 0x2d8459f812f000a))))) (q (q (q (q (w 0x296407e85ae84f3 0x19bc4ca89a708ca 0x1f943d782b90ce6 0x269443e8b87066a) (w 0x8d4115823100c6 0x4bc00281a10346 0x9e41d58b61167e 0x1844366860e81fb)) (q (w 0x33c4a5832903fa 0x9dc1f382e3072a 0x113c1ce81bb0656 0x15443b282b9056a) (w 0x277441980631182 0x21f411887f3033a 0x21343f587b5170e 0x26944ca867307aa))) (q (q (w 0x285c07e859b0b3e 0x1412c82f704e6 0xeac5b08b3f025e 0x269207ec8e104f2) (w 0x6ee5b0859b1c16 0x80411a8d611349 0x21f419a81bb0342 0x1450b8833007e)) (q (w 0x2d844ca867311c2 0x1fc3928e8c85ef 0xdd44a2836105ee 0xeac07e8921164a) (w 0x2cfc0978b6104f2 0x11b456340fd91c2 0xcac7d188f284f3 0x19b437e81bb135e)))) (q (q (q (w 0x68c7da887d134e 0x9e450b88331d0a 0xeac6318735132a 0x9a450784511242) (w 0x2d8447080fd1232 0x24ea07ecb3f025e 0x26547da89a70cda 0x318c1f887351066)) (q (w 0x252c49083ab04f2 0x28ec1348a0f08a2 0x2d8459f812f000a 0x6ee07e81c90402) (w 0x3f40e482011209 0x335a13cc1bb1232 0x21f419a807709ae 0x19cc26d89a5048e))) (q (q (w 0x7245b08b3f000a 0x9640dd891901fa 0x3ca44a5424784f2 0x4ec5b080051bd2) (w 0x9cc41942f78346 0x7743bb88c105ee 0x26542cf8a4b128a 0xeac13c836d048e)) (q (w 0x3f40e48b3f025e 0xf546ed85da84f3 0x16f44d2903509f2 0x15c485e89af0b86) (w 0x144ba89a91182 0x2cfc5b0888f0856 0xbde0978945132a 0xf544d280dd0709)))))) (q (q (q (q (w 0x15c44d782f70b36 0x2654181824716ce 0x1be41af894505c6 0x9e41bc837304de) (w 0x72410081bb1232 0x4bc59f842b01fa 0xf9207ecb61000a 0x1bfc25941bb9502)) (q (w 0x2d820e4c96116c2 0x2b7c74642478966 0x83c30288e084f3 0x150475186231a72) (w 0x9e217bc5d50a3e 0x1cf213cc9610dfe 0x212c4108005168e 0x13b4763866b11aa))) (q (q (w 0x252c46a884d0fb6 0xca6375866b113e 0x1ba439e86a90be1 0x1f6c2768329134a) (w 0x227c4a588d5109a 0x30a2194c6eb0cd6 0x188c47088250f22 0x21f469c82250c0a)) (q (w 0x175428f85470a72 0xbdc6ef887c86db 0x26541ea884b1042 0x1754751800506da) (w 0x269429e85f085ef 0x235217bc73d05ee 0x1044210858b0066 0x252c17b83e70826)))) (q (q (w 0x16da019c919113e 0x2f042c589a71a06 0x24644a580050686 0xbdc019832885ef) (w 0x1cc1d94033913e 0x804460887d1902 0x175c2238cc114a6 0x1e443da84130dfe)) (q (w 0x21342108149027e 0x162c13f88d519ba 0x1ae436186cb134e 0x9e448c82f70066) (w 0x227c4b089751296 0x338392 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,106114818875444),(1,2576128490155799620174094440783916),(2,117656402206806),(3,1491011),(4,38690090668535231570845721),(5,51509329287318229683830175380585627652),(7,1134999473396588649),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,130868433726703586047631365),(15,1261025489527685125),(16,16979533911),(17,693328631907169929454030012421),(18,9335092916379678318617),(21,515044718533180521813973803150),(25,9408803347975807615040),(26,9298122889581065871412),(27,138548733771828),(29,7181353014),(30,17047003262),(31,716156463324733575),(34,5111642626576471521407304114561049),(35,16979599447),(36,10330505465492771381255),(38,129659876868988179732037639),(48,689133765310586932),(50,1961803824876260653513014481622999430490919507541960572932),(51,31133308234798268361678855),(53,89464347903039054343880711),(54,2576165633193640785307732891901977),(55,10330415394599735599109),(61,10330568511489306730504),(62,99135717629532080812924953),(63,129757539770420),(72,51510160965147787008143367013698682896),(74,1148541614467260563),(77,869295341517209652),(78,140204712976577),(83,972861641346555956),(84,140204712665277),(85,9150296695277598482455),(86,2150158270771006118234128973406212),(90,7563957791726800871560),(92,15503564852),(94,1148544913673674942),(96,4686017983609760628768),(97,8486403099393105141824),(98,172883549119465925126365042250046454865945),(99,14462598659850004193286),(101,71938096854073946101915783),(102,1148557007093473463),(106,837764099362381959),(107,138546787024920),(109,113260906135695),(110,13909417055256641544223),(111,1148557006153900205),(113,515044717463179285298995593348),(117,3568289390562598732611920067987327424508715033),(120,28412155085388391460806675),(122,15503646772),(123,2040024),(124,1040451924943102099),(125,6936696433976968110220),(126,117658012532788),(128,41210469620205779879650607771792572440),(129,38688024583653881769361430),(130,968374535534575763),(137,130302598029444),(139,106390194929462836482801695),(140,1035941177416278183),(141,84122639949876),(143,5608481308422950846488),(145,10000425012),(146,12987084358469325938713),(147,86321931657268),(149,316941969976499676303992234004),(151,10268876852),(152,86321663090740),(153,738676660283441285),(154,10537312308),(155,10000310324),(156,5756068780064155664437),(158,174244678587072917328312570154879308472324),(167,1135013220244750388),(169,84628017354219986402648089),(170,8322375776),(171,212945636025492529259076435972),(189,7895918115861831000198),(192,314474552489409746191140593681),(197,1044954423179378740),(201,100616321048628),(202,1012719580152844817852717539348),(203,1121502422369509428),(204,7969898751339229552775),(205,38388006895679900658098201),(210,36573843402994766131421215),(212,2397611893051350766859521813894647432490582041),(214,38690238206452976041852950),(219,12819341489),(220,118761350340756),(221,1035934029919518903),(223,124809469681817),(226,465521675725584822268471689356),(229,38690312245655591842996249),(231,10478448724796764299276),(233,347129223552439213386492740250982987046937),(235,467994533489602041545992814728),(236,7047507509406495703176),(237,1135012671898615963),(239,106115153993800),(240,5172564142671518223299024740556852),(242,9150485859658302169097),(243,140202833731774),(244,257515709381291294091886362632),(245,59243416400319521383055493),(247,8080642276071874658451),(248,9408956492909435781240),(250,7637807818416556556438),(253,77077212143019243320066193),(258,9150620954448621805607),(261,864777999537676313),(265,711654512695975969),(291,963876433397727284),(296,8818579599613347905704),(298,11474451344426015399991),(299,77076954032733892203765910),(301,51510160965148391471071185977613787161),(303,49187358565168813515078392299078606852),(304,95119098552372),(305,8032705751524030573694388225458208),(306,13825712261),(307,92919806599220),(308,11342749748),(310,95118292983860),(311,11611185204),(313,11074052148),(314,774711505958502453),(318,99143871166973854233985028),(323,886453928013460628651850924038),(324,10847144907794660253702),(330,1134989028707237940),(332,1116972980930379901),(333,3824915398877474896842657701764893557815410717),(334,8523368657784918974599),(336,1148557008301383839),(340,15101255881),(341,548888),(342,14430101705),(349,38690090835186559859744809),(350,127008224428237),(351,38387195238940657437827097),(352,255041944922882352690147565590),(357,17114833089),(361,1139508573870653492),(362,307041168527758110209454997532),(365,38388006954235494054682697),(367,1117015317161820280),(368,871560568371079169331465355293),(369,12483674284),(372,96718788228421268355260448),(375,8523409190731657134287),(377,38388006751547118584045593),(378,12483698833),(382,106115154313268),(383,1035927981531652233),(386,4564037390036274887210054280396934),(387,9408969986661927780404),(388,972895731106242695),(389,7261734054629727131314445500604486),(390,1052357243690982083009507156015),(391,3210048756535586398216),(392,18135842811238431282331656),(393,115465919366389619713884238),(394,70125667467950870096281735),(396,576530577801879583),(397,32038674262801896899411984),(402,127557309030589),(403,1008928926440472734),(409,29319661106844104992694289),(411,70125482968978886080143413),(414,4722938493354473947158),(416,3914977999496187675971710406951044),(419,11990775497364351410180),(420,38690312245655589695709206),(422,106115355779217),(425,4612122911576070422557),(429,38689205287870088094146582),(430,12282388532),(431,12550823988),(432,12013690932),(435,792320315454780923693266034717),(436,70125667436404228670652469),(439,104465886683271),(440,103366039732276),(441,103366039601204),(442,97867541938228),(443,846774597487591476),(444,103365100077108),(446,8782540868951955669640180626825224),(447,2596405950115504678759645254516744),(452,139101174235295),(453,2596329188160407874007276720431124),(454,4722803382067118260256),(456,316949223900208125416883519505),(461,1148539963723669556),(463,140202430939295),(464,981889732597473426),(465,1017926228882333748),(467,63473233261627810621236608759038050370),(468,68312389427991221124948146),(470,8194885800190729672730778962042912),(472,7674624745370176069774),(479,11363433064927097757716),(481,1148557008100139167),(482,106115557187636),(483,139101643276316),(484,9335115465172194959549),(485,842263300809064500),(486,139100906020916),(487,106115557072948),(488,106115556941876),(489,139101174472756),(490,1693423836756254761),(491,316949223900487378832363692057),(492,1139537163924217958),(493,103915459944500),(494,106115691372596),(495,139100905775156),(496,9371981927318366920809),(509,1148542163887808564),(510,4686031507602916499503),(512,9408852906269715587232),(514,12617996332615759814681),(515,140200686117036),(516,1040437629077045423),(523,140200551833772),(524,257515709381291294091886379016),(526,140203236270263),(528,963857185367072791),(529,936862535436804231),(530,5152281742740121736583994464714894),(531,9371810781188288839732),(532,106390194929471083222999072),(534,10330505459994743455761),(535,100616454529047),(540,138551887863880),(541,7969961817126437175348),(543,1139533865389334624),(544,4722938493352326455321),(550,80273342496835),(551,96718788372538105765789725),(553,108311694327940),(554,109411205955716),(555,116008275722372),(556,124804368744580),(559,178125984538628),(561,15168282825),(563,106115154288692),(564,1044959371853865012),(569,108210962388052655999623236),(571,1139537709519003701),(573,77077101530108795473338518),(574,316951037252296291032150581273),(575,14352044306644888641580),(576,38689205319404631670128662),(577,1139548157161881652),(578,7933045821429597528223),(579,5679698671254388260722213331869718),(581,126457260597391),(585,103365100068916),(586,102265185861787),(587,963883583378350214),(588,1035941177416278150),(589,1035945575865442438),(591,106115624075316),(597,10367646698900910612512),(598,118760410341428),(599,1044954423179419700),(600,8486403077402872586264),(602,117655797940248),(603,21270224056100978138143382098443239432),(606,15237587135462763929655),(609,12987084341975980711967),(611,106115691372716),(612,15053020595190753755202),(614,112709740839044),(616,1139514613868953628),(617,113809252466820),(620,120406322233476),(622,14093884498192089227295),(623,1148541614534811808),(624,77078245336349749439611014),(629,130857454641328),(632,100616656429108),(633,7121127828872801714200),(634,67102504287595721525436558),(635,122060220588185),(637,1612345848116158543),(638,1076479072627450006),(639,886471458323293278057397870624),(640,7674638256168252850309),(641,96718788507646093580116000),(642,84628386433217747979804692),(643,869298640253255708),(647,631421359718993666860249153588),(650,569512871704852527901645709457),(652,7969961827575153287321),(653,1116972980930379829),(658,2150098845719558013830939430526982),(660,262472305868950137102397882384),(661,4722938493352326455325),(663,8560262142083443753095),(667,139102582915100),(669,106115422822452),(671,5829873724570430832665),(674,38690312137559852118704153),(682,1148524018120400948),(683,1040449723704950919),(685,314474552710671593135073992736),(692,38690090808160015434047513),(693,981900731069595794),(694,65289927296000907242143879),(697,28412966809682178847457300),(699,864791743836618804),(700,89464311009554755215458329),(702,972895730300821651),(707,1062977070576648398),(710,10330613570575056158737),(712,106390194929471083290042385),(713,824251651212763188),(714,5756068777312087449624),(721,16711950537),(724,16711753881),(730,138555109081141),(733,11275345960),(739,139103724847310),(740,123706333405224),(744,8080646789566636810293),(747,106115557081140),(748,119688342092277903713206338),(754,113809722351750),(761,9150598493085333971064),(777,1062972121566273712),(779,74960817064825511073480744),(781,139102047010951),(782,7010587004609114660999),(787,1148545463832068135),(788,46528091514915948631836379312331939865),(791,38388006895679900456771609),(792,3568293473950372967271813847542449038474518534),(794,25577460692159741781977912399438903222636397125650),(796,1049457474527338644),(797,15975740625734406209568),(810,38690312196112147450150944),(812,38690312137556003827998745),(813,3468379716619109343251),(814,1148544913472233631),(815,1148555359772344495),(818,860288146155643045),(820,1040455772629491847),(827,81922609283096),(828,702640711069343769),(830,1022615248536987143355796742169),(831,7932964730244871258176),(832,96718788498638893922623505),(833,63477573954810790385991253689264431166),(834,38690090803652566576455705),(835,8043753304170949574789),(839,1062960026132750388),(840,140203706245335),(845,99135754459968181027012613),(846,7674683292164526555269),(847,515044718680813020649050218548),(848,732948758678933967724783665156),(850,200118431744044),(857,15503909071),(859,38386088245114261773426705),(863,1013416029769162804),(864,106114147401768),(871,569519521350397852855865434266),(872,8302007728900068868255),(873,8215069157966257656968425051930630),(874,1148555357825917087),(875,1144045712428351662),(876,1693423836756500553),(878,3568292112821534100119627774984186879459794973),(879,140201625657503),(893,15237479035874883067945),(897,7896030709700805820502),(901,5866771763054439981108),(902,13490257960),(906,110511187476613),(909,92369513816104),(910,62644372528673860516952405680494739481),(913,1130533811484336284),(917,7969961819875954598036),(938,1751936540138848260),(939,11437553313091718209561),(940,74960153112659740337406072),(941,139101174481056),(942,92367097618472),(943,7933032306780410945641),(944,1823994134176776196),(945,1842008532686258180),(947,4685909891719199383577),(948,31435871731111196889497625),(949,84628386433217748785111057),(950,3547445),(951,9408843892470236569640),(952,1769972931565568044),(953,103366039478324),(954,77076658808251026444042385),(955,950370032562618505),(956,138003206406292),(957,140203236532443),(958,3547409),(959,8302007728900203356305),(960,19949194611137382822494212),(961,576527277656399913),(962,11275272232),(965,3449113),(967,3514649),(968,3547417),(969,3350811),(971,3416349),(973,3547421),(974,84628017435291377369079833),(975,140202162356383),(978,3350821),(979,106390194929467234932301856),(982,1013430327178879126),(983,3449129),(984,3481897),(986,3547433),(987,14352044320389790793794),(988,14942340130748496445506),(989,1783483730447679532),(990,12987084341975041187857),(991,1819512527466643500),(992,1842030525603495980),(993,3252549),(994,15827882929326312136721),(995,1004420928229646495),(997,67103020796430335752749201),(998,3449141),(999,8052809885368284702762095335383058),(1000,1337638912679927846),(1001,38690312137547757826334745),(1002,118760745885748),(1005,3547447),(1006,104465886789684),(1007,14093889002892302229583),(1013,3547457),(1014,3318085),(1016,9408875425917187055816),(1019,80273342496875),(1021,3449161),(1022,3481929),(1023,3514697),(1025,140202430881951),(1026,14610298737421724516418),(1027,900800198816596040),(1028,864771401797632064),(1029,100615985537171),(1030,227055460081686),(1031,3449175),(1033,1139528366354800704),(1035,1134987379439861884),(1038,136354543026296),(1039,68177841971287),(1040,3514721),(1041,1143994578694602878),(1043,792374717153412948367394447385),(1044,9334597495682864062516),(1045,3481959),(1047,4021867631414518071340),(1049,963850593599782998),(1050,103366375276596),(1051,819735405523927094),(1052,103915527053364),(1054,1035908187637710950),(1055,684627416702812184),(1058,16980230240),(1059,139101174423712),(1060,100616321007668),(1063,1008886589873487968),(1064,106114483224628),(1066,3416445),(1067,851272699623800885),(1070,38388006850631808615448607),(1071,69520245214845787398537369),(1072,62644372528673860516952405679890702344),(1078,1148524020133707828),(1079,103363288014900),(1080,123709488029855),(1083,8301967182756440096913),(1084,657604719426961424),(1085,1148518520964980788),(1088,972892981723078789),(1089,11946467380),(1092,4095636594410358423596),(1095,972892981387534388),(1097,15570346036),(1100,7342659925882862485639),(1101,118210654576692),(1107,12130544221903226470881691335905116169),(1112,140201625510047),(1114,97868145918004),(1117,569519521424225367597751271558),(1118,99143871166977702927867974),(1123,1040437629076996246),(1124,1148536115432775837),(1128,1148536666665394383),(1131,1062963875161890992),(1134,711649014467035166),(1139,76169411045731338307141684),(1140,1148544912935469256),(1144,12987084341975980433433),(1145,139100905914420),(1146,1148545462221480112),(1147,1148518521837371444),(1148,67102135271649454511538321),(1149,118761216090248),(1150,869299193499558033),(1151,38689205287875036433350678),(1152,96718751587136349269131295),(1153,113945944516662409006948377),(1155,100617059221556),(1156,8486484173537817460935),(1157,1013431976446140561),(1158,31434469571377318393446417),(1161,97866468073524),(1162,15101141128),(1166,869299192425750580),(1168,124805576818740),(1172,38689205287875583370534932),(1173,36573843402994766265679897),(1174,1396185707164606511),(1175,1117012568181407864),(1176,1040441469917642804),(1177,968361341596360756),(1179,38689205224816941847445521),(1180,3800358072195683131399),(1181,38690090808144070837764128),(1182,824251650474549300),(1183,104465885986839),(1184,1139516820878950452),(1187,1139516820879081524),(1192,38689205224816944196427793),(1193,99139259480959275338375193),(1197,9150166094738910617687),(1198,9408884439714182652111),(1204,1139511321576022068),(1209,9150409303414520447096),(1211,9298194951023394496617),(1212,8486403093895547002934),(1213,123709958054086),(1214,97867541979188),(1215,238048428613654),(1216,38689205287865689376546841),(1217,1148555359033942175),(1218,4722938491703528972310),(1219,4686036011201939824671),(1221,1116972980930379896),(1223,1148557008100057140),(1224,5152323844186031364923433679986828),(1225,130857454805197),(1230,1148524020133937302),(1237,12987084341975309688864),(1242,968382234062151812),(1243,38388006751549868503990294),(1248,140204712501300),(1253,1148557007630098484),(1255,4722911475605671903264),(1256,96718788498638894191026193),(1257,115461676862963292151210078),(1261,17114652807),(1263,1540287703718486089),(1264,8707881119672733827124),(1265,2892057),(1266,869298643609288756),(1267,972892981722914868),(1268,139103389163716),(1269,38388006895662306659917849),(1270,28412966809682178847457288),(1271,3579060201952221798408),(1272,12618009843414641926169),(1273,97868213100596),(1274,81922609283100),(1275,3383639),(1276,9372081002112323928185),(1277,7969898751338826735668),(1278,31133308234815862091358230),(1279,3383607),(1280,2547993),(1281,154485544902678),(1282,2287643980713353723924),(1283,9298023808193461977243),(1284,10330568524683647590420),(1285,100616925061172),(1286,77078282337941882249027756),(1288,887312490618208308),(1289,968358592548855860),(1290,3383679),(1292,140204712517791),(1293,8191327264453851922564),(1294,576530577130709023),(1295,97867072053300),(1296,84672462872628),(1297,1135012671898640540),(1298,8560239617486022017077),(1299,9297884160865784561694),(1300,106115691282591),(1301,7969862721992052097160),(1302,977386680309317696),(1303,119307280253000),(1304,119305065267224),(1305,1013431976445812881),(1306,118210989957172),(1307,4685909879623765975069),(1308,316951037510550711912844738592),(1309,100616656551988),(1310,4686035998006323879967),(1311,76171550976138523995766814),(1312,1148555358362935455),(1313,3210048738393241862152),(1314,1148518522240098454),(1315,9408636702147627589684),(1316,139103792021700),(1317,13490135187),(1318,16913465397),(1319,4722803383716385701920),(1320,2892097),(1322,7969714099905276977204),(1323,2596405950115504615704299917418504),(1324,139102718075028),(1325,8301823051074750234764),(1326,12618144960200965808201),(1327,968384434159108228),(1329,176475777458214),(1330,57429843203460139597349006),(1331,99135754568056224505733137),(1332,84122639171612),(1333,11342602292),(1334,31435871731111196889522201),(1335,1116976830227611700),(1336,139104060145843),(1337,702645114753835061),(1338,262470492037476332793191841836),(1339,1148557008100204740),(1340,118760678555720),(1341,824251650810110004),(1342,109411407282228),(1343,12617670708),(1345,8486358058452586397748),(1346,1148524019664019609),(1347,1139540461251690660),(1348,9408852906269715611783),(1349,100615582687284),(1350,105015844151461),(1351,3416373),(1352,9187496469986557329461),(1353,14905541226988472623148),(1354,10330613552982870097937),(1355,16980435108),(1356,3383655),(1357,100616455241780),(1358,3800421132487614603289),(1359,9408852906269245431961),(1360,1144014920733589556),(1361,869298644213637172),(1362,4827787959666002072814074915397640),(1363,194070111248406),(1364,14093889002892771729463),(1365,905329639316062260),(1366,968358042658701342),(1367,869295345343234198),(1368,8486470657789723353222),(1369,1139516820409262233),(1370,127006747729972),(1371,118761685418117),(1372,1396185707835744294),(1373,38690311993429820635922464),(1374,2629929),(1375,127558517072036),(1376,1148524020469522601),(1377,6652887863591398307536650763288580),(1378,711652310518341665),(1379,107763482132532),(1380,8191322758108935544991),(1381,1035942826683719814),(1382,96718788507646093647142937),(1383,10920940888539839766533),(1384,9408623198495705374772),(1385,316944085707396009139433111560),(1386,2596405950115504647231149126713352),(1387,103366375317556),(1388,4722938491703528972326),(1389,900803498021822473),(1390,47153752236140336288874524),(1392,1540300898059345990),(1393,96718788507646094117044256),(1394,783716505653289012),(1395,2576128492272046993798201755557932),(1396,3514711),(1397,2810167),(1398,76473118397796775732740149),(1399,77078171409736024206540852),(1400,38689205319392536505581600),(1401,12987070831177568362528),(1402,5172628539129274820081966054834228),(1403,14093889002892771680311),(1404,130857454665901),(1405,139103388901428),(1406,16712007895),(1407,103366039642164),(1408,1126024165750923316),(1409,1071984268556165296),(1410,8597155631329501675572),(1411,257515709381291302889053274120),(1412,1121511769090760756),(1413,1261090910939324424),(1414,1585381976390246432),(1415,1148524020133584948),(1416,127558516842548),(1417,10330613552982870114321),(1418,1017933926738911410),(1419,11806488233050628382752),(1420,137999716352052),(1421,38690090808125926412566548),(1422,999917878962176135),(1423,316951037252152160999459594272),(1424,316944085707396009139298893832),(1425,140202833797270),(1427,1044942876696543284),(1428,139103792021668),(1429,8264988089927988740160),(1430,3210026233039891406868),(1431,76170591709399203657646216),(1432,9297717512285737893918),(1433,38385424085766414564270088),(1434,38689205256323997297180680),(1435,67103315912816914783772817),(1436,19647073881740212246355976),(1437,864776896871931929),(1438,18740379517029239962648584),(1440,257506036793998641153001570312),(1441,154487222747158),(1442,12987084341976450179097),(1444,1135013220244750457),(1445,10330424401798990340103),(1446,869299194304913553),(1447,316932297389292586809755336712),(1448,11437274089914821238809),(1449,4722938493354474258464),(1450,140204713033918),(1451,819741999438700567),(1452,869298094659117216),(1453,127558516768901),(1454,8781695128561727701157),(1455,10330505466592283009046),(1456,117658012811350),(1457,117658012852310),(1460,316941969976562748141802356758),(1463,1071986469257216049),(1467,1148548761762881695),(1468,9297807599672186118169),(1469,16712007833),(1474,53199193175658590463164552),(1475,96718788372538105631416337),(1478,118761685811348),(1479,96718788498638894392385561),(1481,1337586683192967176),(1482,89464347903039054343880729),(1483,139101174227097),(1485,249),(1486,9408979024649857196152),(1487,139101174472878),(1488,7674633752569565028488),(1489,15503769766),(1490,2040033),(1494,10330424396301230874632),(1497,9150553435095270719608),(1500,89464348038143194538647559),(1503,255044967753895180733608304660),(1504,140203236270257),(1506,896316943107244164),(1507,314470321470415540720478142508),(1510,102265051635858),(1511,972869339471618183),(1516,1013428677844263072),(1518,1139516820409344160),(1519,1135012667871715449),(1523,116011832492164),(1524,6752301057431852613767),(1526,1612398074985766950),(1530,123709958054038),(1532,1035937873579024425),(1533,16980590780),(1534,138548666638360),(1537,140203706310846),(1538,539806844418294389203784573063),(1540,140204511650014),(1542,83571004596248),(1543,1148555356685082799),(1548,824256598411124871),(1550,138004548583588),(1562,118761685459077),(1563,4686035992508765560854),(1566,118761350307988),(1567,532369531816794499237045960839),(1576,140202632265900),(1579,1148539962448511135),(1583,1148518522240204950),(1586,38386604821521011883319304),(1587,77078356052838589796892830),(1591,140201625485471),(1592,1139516820878991505),(1593,14430052500),(1596,2040023),(1597,140204712902846),(1598,14647012062339038109700),(1599,14093889002891899527230),(1600,10330361346456203501573),(1601,12987084341976248877087),(1607,1396149973036507155),(1608,1878071421747167292),(1611,12987084358469326430240),(1612,1035937876733272169),(1613,9408956476415150063646),(1618,2150158270771006118245676664365097),(1619,9150589481488032718968),(1620,1396172513025007638),(1621,981897982156210240),(1624,1540278906014343187),(1625,576514084456095769),(1627,12618036865012607426579),(1630,9150553421901131186296),(1631,1720445434922934319),(1638,77078356169938776976777336),(1640,9298127387684947132540),(1641,1612345848115683335),(1644,9298163434072474353694),(1645,1148545463832150192),(1650,62871669679760696973426833),(1652,38690090808125926412550152),(1654,17114652870),(1655,139098421690392),(1656,13208337187765825708079),(1657,19949194611138482535448580),(1659,96718788498638895130607647),(1660,99135754568056224505602065),(1661,1148557009173799084),(1667,69521536662592224799285408),(1668,8191327264457945718919),(1670,7932955736241568268447),(1672,1135012667871666273),(1673,1396146123605008409),(1675,76170591758970140002320532),(1678,140204712624301),(1681,7637744768021773295756),(1682,139103656787996),(1683,16980123825),(1684,139101711401124),(1685,32947139699609123953328172),(1688,1589788262325731336),(1690,14905446628855839596585),(1692,981902380337037398),(1693,869298094457880751),(1694,9371914350785645805694),(1695,21269757543339866656112722941657268249),(1696,1148548762098712766),(1697,9150287690829337731133),(1698,96718788507646094385348637),(1700,14130782456952109105184),(1701,122060220711062),(1702,38690312124036959078678560),(1703,15237587135461690187831),(1705,227053312335894),(1706,140202632290476),(1709,1139547059797999736),(1711,96718788228411921164140573),(1713,38385424085766964454301704),(1715,1117012568382709880),(1717,16980082875),(1721,123709958053911),(1723,12101951378659562012680),(1724,9371914347487110922366),(1725,1396185707835744278),(1726,38690312137547757826342943),(1727,3837386676580274069545),(1729,122408425186410819356295234),(1730,2109531549725444853037173026586632),(1731,1044962121573064870),(1735,12953534641),(1738,14647043593583743614985),(1739,139654889193593),(1740,316941969976531196553111699464),(1747,1945625414278447136),(1753,140204712763580),(1758,140204511314095),(1760,1148555358832525471),(1762,2040009),(1763,8194885800189954724826600075165725),(1765,1396151622303997977),(1767,869299194304897169),(1769,140204712845519),(1771,1697904892972556313),(1772,16711868569),(1774,213312571277356),(1775,106390194929471082819952657),(1776,316951037916410611678642102313),(1781,4722803383716385390614),(1784,69521204589670402100478086),(1786,1540287703248609302),(1788,2039961),(1789,972865490711117959),(1791,62870636653085369849487496),(1792,15237582618668124790857),(1794,8191327264457945768071),(1795,15839584420),(1796,5903665252851260727429),(1798,1315079681783144452),(1799,52896666541324006669254792),(1800,118761685827734),(1802,12618036868861838041110),(1803,8486358058452854882472),(1804,732917933985560745725237952520),(1806,227054990180374),(1808,1035925232349929606),(1813,140204511649982),(1814,4722803382067117948950),(1815,17114652838),(1816,1013416029299310728),(1817,1540278906014588953),(1818,65590572132731099274084485),(1820,140204712902849),(1821,12987084341975510655001),(1823,17614238573113873849913672600012554271),(1824,89464347903048400192700433),(1825,10330613566177009647636),(1828,8523395679382683246727),(1831,140202632265903),(1834,13154754729),(1835,67103020796430335752716433),(1841,972895731106570390),(1844,17114833084),(1847,140201625632927),(1848,1139548160517480621),(1855,314467903397401870129397424169),(1856,46527685886543914835876999038440308761),(1859,115457101809195093984813111),(1860,8191322758109539254407),(1862,138552827387990),(1863,1144031963700273247),(1865,96718788228420168440864793),(1869,8560158541147924627616),(1872,1135026966690889852),(1873,140201759989950),(1875,16711876777),(1876,999919528296767623),(1878,138553499181212),(1880,981897982155882520),(1882,129757943029936),(1886,42207532655818064186526380050776989832),(1887,15839584452),(1889,12987052816779058880544),(1890,1139516820879040665),(1894,106390194929471082820001809),(1901,31133418915280303409061913),(1904,12987084358469325946911),(1907,9408974452871380934695),(1908,968374537145360519),(1909,115457138711697587953852447),(1911,8301827550826086908040),(1912,138553498476640),(1914,999917878961578119),(1917,119305065381912),(1923,572010483352567839),(1924,1071984268623061157),(1927,1008926177124515936),(1928,262470492037476332790507159556),(1930,12987070831177568362525),(1933,10330505479785952755729),(1934,711654505246302225),(1939,93998705134287252797775901),(1942,1144050657679908961),(1945,574473699433001609407595872390),(1950,14905446628856175190060),(1956,89464975227449398050234376),(1960,1860034478551121945),(1965,972865490711117847),(1967,140202632208556),(1971,981897982156013608),(1974,13758963876),(1975,140200551743647),(1977,15089914069593136472110),(1978,1860043277261791305),(1979,1445712111543705673),(1981,20771337592410081520240230993746149422),(1982,2535563670948496279326200072478766),(1983,1540314094212227159),(1985,725163654659670032),(1990,783720903834050715),(1992,105015642783903),(1998,981897982155915292),(2007,1148557009844945016),(2008,8264965591174996852832),(2011,1139516821348925600),(2012,8302007711304795758740),(2013,9150409306713055330424),(2016,4686035992508765560857),(2018,9150301217023463555192),(2019,1044962122311000230),(2020,12101681162681919782980),(2021,9408970011955795984558),(2022,4722803379866618486815),(2024,1062963875161702575),(2027,9150337241971252297848),(2035,74962182511230070920511590),(2039,9408956494009484279928),(2047,170435509936150),(2048,9297983259302731743356),(2051,9150598490336890814584),(2053,8560226109437797523465),(2060,1387212592636002324),(2067,8264843959344669401113),(2074,14631420101),(2078,869295345343234214),(2080,981897982156275784),(2088,31133418946813199529615377),(2091,1062977069368598703),(2095,67102135271650004401569934),(2099,1265559328208117785),(2100,74959046177398833338679416),(2101,154485075001366),(2103,8781695141208057848015),(2109,10330469431197724491796),(2111,702645111263600673),(2112,5679649156072255238051612384763926),(2113,140204712976559),(2117,8486511172590022500448),(2121,139100435169308),(2122,124809201172684),(2124,139103254085660),(2127,139104864895072),(2128,139102046715944),(2131,38690090668519286236192788),(2137,15503794340),(2140,139104865599608),(2142,14905446628856040898589),(2143,9335169523762496667768),(2145,3468379739159299039239),(2147,139654956302364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2540566 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103436186ff1505 0x7245aa8e8c8393 0x33ec74641c9881a 0x25840e482d70d96) (w 0x1bfc55141c98066 0x258401981c91582 0xcc5cd89ac8067 0x72611d86be8067)) (q (w 0x23ea062c6730189 0x9e652587770b3e 0x15aa17bc4e90ba5 0x153c13c84e90a5a) (w 0x22422a42799496 0x2a42044c4c50976 0x262c22c84c1013e 0x11944478a4b08aa))) (q (q (w 0x1a2c2cf82791102 0x16f42d485b48653 0x13a44478329002a 0x220434580890a5a) (w 0x1194525859f04f2 0x80436782128113 0x223c37f80888653 0x226232859f04f2)) (q (w 0x174c84a86a70b0d 0xdb66e285b484f3 0xdb21c2c7071359 0x14b413c85bd0dfe) (w 0x119425d84e90a86 0x16f413c436d8d16 0xab434585cb073b 0xe965ef89f8855b)))) (q (q (q (w 0x25c01683371879 0xb0c13a409788ca 0x1a2c57e85b484eb 0xab637f82a9055a) (w 0x3ccc78482750dcd 0x946b380390a26 0x16f452c86a72172 0xdb43458465149a)) (q (w 0x1bfc4d680891152 0x34a42da4025855a 0x371437f8465004a 0x118c48a85d2804b) (w 0x29641b486f50116 0x3453985d1187a 0x1a2c0448465004a 0x115c2968422804b))) (q (q (w 0x11942a8856b144a 0x14b418a42758d16 0x371428d42ad802a 0xab413a8c3d0242) (w 0x1a2c01285cd0b7e 0x25c343412188ca 0x119401285bf0242 0x11a426940258d16)) (q (w 0x16fc37a856b055a 0x1a2c09a85cd187a 0x25e2328025095a 0x134c25d854304f1) (w 0x12b43458455099a 0x48604b8465004a 0x9d615685390a5d 0xab623486f513cd))))) (q (q (q (q (w 0xab423282750241 0x3a090c68b004a 0xb0e4e782758dfa 0x2f7c367820b1de2) (w 0x1bf401a420b84a6 0x82e5fe820b062b 0x26e44918bbf12a9 0xe1446588a91386)) (q (w 0x22439b803d0416 0x16f42dc84d5012e 0x147c2d885b3020e 0x2f14316852f0a8e) (w 0x2c7437b8c3d0c8a 0x12b434582ad09b2 0x153c23280250b5a 0x2a6432b420b8242))) (q (q (w 0x2554282827f0f0e 0x22a44e189b91246 0xcde04483851196 0x354c01e83e718a1) (w 0x28242b987870bbe 0x1bf44ab4369829a 0x11bc194836906db 0x25348458a6c86d3)) (q (w 0x11bc1b489b31236 0x246415d894a86d3 0xaea1d9c005134e 0x228c44888950e9a) (w 0xecc1b488a11156 0x2f1410586b9066e 0x25c044864504de 0x41c2de85b909aa)))) (q (q (q (w 0x14bc2a385b3187a 0x136458e862d0dee 0x16b4256868b055a 0x4842a78465004a) (w 0xca4161420b88de 0x422c10b83908577 0xaec461887f1236 0x26ec3a089bc8577)) (q (w 0x1d1c3a689d88653 0x2ff415d83298652 0x1d0c5a942bb8a3e 0x27544dc89d70436) (w 0xaec1c288cb1152 0x22410586db0e6e 0x16f42dc84d5012e 0x16c42d98c3d020e))) (q (q (w 0x2c74316852f0a8e 0x12b434582ad09b2 0x153c23280250b5a 0x252a105c46f0242) (w 0xb3a15dcb570842 0x17c105868f0dc2 0x1364297870700aa 0x9409084ad055a)) (q (w 0x3662105c4650d16 0x275c10d87430bbe 0x232c45489d51372 0x21fa19bc089070a) (w 0x8040fb8f1d0426 0x1e446d3908a8427 0x84c1b4c18f19d2 0x22419b8bfd0652)))))) (q (q (q (q (q (w 0x41c2de85b9012e 0x18b42a3851f0b66 0x14bc38385ad163a 0x22c031854f187a) (w 0x82c260804f00a2 0x1a2c156812109b2 0xcde2328025095a 0x34444dd874f12c5)) (q (w 0x1b6c322826f1aaa 0x2ff410983690e6e 0x326c4b543698a3e 0x187c3a885e10e76) (w 0x2a543c888250c4a 0x27544dc88850426 0xda41c286171152 0x22c028804f066e))) (q (q (w 0x1c1c10584c100c6 0x25c044862d163a 0x30f408385bd0b72 0x153c2d885b30b5a) (w 0x136429785470a3e 0x9425682ad0242 0x1cf2027c4650d16 0x1d4401e896b080e)) (q (w 0x22a40398b3512b6 0x122477a84c08417 0x26b410d820a8427 0x27544dc88851246) (w 0x2492105c8cb1152 0x25b4443800f121a 0x96437e814f01ae 0x1b6c6e282130416)))) (q (q (q (w 0x2afc31e8b1104d2 0x14bc28f8547009e 0x136461e81070b5a 0x4842dc854f0b7a) (w 0x942568097055a 0x96345808908ca 0x1bfc3a6814f1a21 0x16fc2ca404f8586)) (q (w 0x221a04bc0891d62 0x13c04b82250dfa 0x14b429c85470a3e 0x842de8d38809f) (w 0x14e40128585009e 0x2de4455404f8a5a 0x4862e7839c812f 0x8444f822510f9))) (q (q (w 0x1bfc3474097812e 0x82e23286a7029f 0x151c37e80971619 0x84e04480250b0a) (w 0xca468885ad1aa9 0x13c72a80250b2e 0x14e42968ea108ca 0x164c14a42ad8dfa)) (q (w 0x24a44768a0912ae 0x1e4437f8ac7020e 0x22ac1568213104a 0x13c28f8465135e) (w 0x16142a386fd012e 0x13c1058089004a 0x15442a7856a809f 0x82e21f8ef0812f))))) (q (q (q (q (w 0x165c02782138b0a 0x165c109404f804a 0x1441cb4213804a 0xb8a156c4bf00a6) (w 0x183428e8b7701b2 0x17444c40d98d92 0x1aac137864480bb 0x1bf400785688587)) (q (w 0x2ff42ef86a70e8e 0xcde04486a70426 0x942c286a71d19 0x161419b8e8c86d3) (w 0x25b219bc6a7004a 0x2ad44e282bf006a 0xda437e88ab0dfe 0x22423286a7066e))) (q (q (w 0xcde10980250b0a 0x194a0a7c465029e 0x1ed454c82b52016 0x9fc382884d1082) (w 0xda648c89a70cde 0x27121c2c66f07ad 0x1c343a383850dfa 0xda40108bfd0042)) (q (w 0x3afc3228259029e 0x2242328747066e 0x13c01285850d16 0x1dbc6e0414f8426) (w 0x11219bc92711a6 0x2ff437e800f1692 0x11601082130112 0x29dc37185170241)))) (q (q (q (w 0x1a2c23286a70b96 0x3a341b4c0250b2e 0x16140a789b1009e 0x1160228385804a) (w 0x300a1c8c6fd11d9 0x1bfc257439d8d92 0x1a2c0278025064a 0x2ff21cec39d008a)) (q (w 0x3dbc68883911302 0xece01083e7080e 0x16b47e68d5512d9 0x11472a80210dfa) (w 0x3db41ce909508ca 0x14ea1ebc213070a 0x1ce436582e30dfe 0xecc01083d71a22))) (q (q (w 0x1bbc10980451caa 0xe44044838508ca 0x3db41ce9095073e 0x39541c283b30042) (w 0x11940448213008a 0xe7637f82688723 0x53c6cb80450722 0x2afa1c2c3850042)) (q (w 0xe14022868b073a 0x252c010836c808b 0xe1601280450b0a 0x3c4b689030e09) (w 0x365c37e88ab135e 0x1ae45b743919e5a 0xe5413b86510566 0x2a6447087031f22))))))) (q (q (q (q (q (q (w 0x213442080dd0f6a 0xf448c866f0e0a 0x204c1ec825904e6 0xe443538d290042) (w 0x3d404d8a3b1e5a 0x1614044849d070a 0x157c109804f0b3a 0x1a2c37f82c3004a)) (q (w 0x17440b42b388ca 0x23b4750880b01b2 0x11a42d885d30dfa 0x942ac85971602) (w 0x1a2c161841706ba 0xacc1b486ff08ca 0x78206cc6a9009e 0x3b0c2e985d503ba))) (q (q (w 0x23b44438227073e 0x76c3908b871156 0x18cc19b83790756 0x165c26180d90dde) (w 0x21343f58d110e52 0x212c410884310aa 0xb0c20b809b1d1a 0x13c1b4855f1476)) (q (w 0x161410986ff0566 0x1194044868b004a 0x36635486a3093a 0x3640f0c6fd12d9) (w 0xacc02783690136 0x425206cc49d0dfe 0x2b442e685bf0daa 0x3a0418543378dde)))) (q (q (q (w 0x23b476190010baa 0x25b44e288f1044e 0x9cc37e88ab001e 0x208474680d90c8a) (w 0x210442587911532 0x1a2c1618417109a 0x28ec2c280f508ca 0x26c68880890abe)) (q (w 0xda410986ff093a 0x3e012804f0566 0x344400782750e09 0x84c24e809b1476) (w 0xda437f80250abe 0xdb2007c04f0566 0x114007804f06d2 0x174156400f8566))) (q (q (w 0xf47478732808b 0x13e1f384171f22 0x275c5168fc111d5 0x11420b84c71f22) (w 0x1194161849d1462 0x16742c2800f135a 0x1a2c55f86f7004a 0x3660458aaa8137)) (q (w 0x39407482410225 0xd6404284bf00b2 0x248c13f8333110a 0x26e424e8a3101b2) (w 0x19142c289ad0b2e 0x42cc4e1868b08ca 0x942ce8955001a 0x32443c44085801e))))) (q (q (q (q (w 0x62c08383ab1c86 0x1d4432286a3164e 0x25540a68085145a 0x26e424e8a310136) (w 0x167400789ad0b2e 0x1a2c23280250b0a 0x3eec26188ea810b 0x76c42c8a211042)) (q (w 0x262c24983ab0e42 0x5ea04dc7510e3e 0x1f7442488931f76 0x48c1ba40d987ba) (w 0x262a0c5c6f702f7 0x3c042818b1126 0x1a2c55f80250b3a 0x62e1328e34810b))) (q (q (w 0x1cdc4eb895b0679 0x25540a686ef05be 0x191436d8585135a 0x12745188885044a) (w 0x165c2ce800f1372 0x2afc04285470a5a 0x76e01284650d16 0x1ccc1f3893f0319)) (q (w 0x209440c8791142a 0x1cc11285df0c46 0x105c39c42139462 0x2fa410989228483) (w 0x26c516421392b6 0x9044eb821301b2 0x1b6c442818b03b6 0x151c29684b90dc2)))) (q (q (q (w 0x1bbc35180850a3e 0x22424e8abf0c8a 0x3c4d685971372 0xb0c01285850b3a) (w 0x2882042c4650d16 0x9cc4c585b31efe 0x20644fb8d67010a 0x151c44282250c46)) (q (w 0x1274518851f12b6 0x26b42cb89b90bbe 0x94007859d0b0a 0x2a0c14b903c8137) (w 0x192c15840d986ba 0x36451683350572 0x2854027872f0136 0x188c41288190f6a))) (q (q (w 0x1a2c161895b0bbe 0x3d44e1825908ca 0x89428f8585135a 0x221403985971372) (w 0x21413489230a8e 0x940078a310b3a 0xb7c7af409b893a 0x1a2c161809b13ae)) (q (w 0x1674007852d08ca 0x16c4580409b804a 0x202c65988ea81b3 0x285402780451316) (w 0x1d441ae89ad1032 0x2b443ac8396809f 0x275c7c88fbb1016 0x188426185df11d6)))))) (q (q (q (q (q (w 0x28b43a88227009e 0x156406c85d308ce 0x165c4dc849d1462 0x1c7c2c2859d135a) (w 0x9cc04d846306ba 0x9400782c3010a 0x1b9a027c4650d16 0xf7454182510686)) (q (w 0x1b9a06cc35d01ea 0x114128838f1c42 0x18cc1ae80f508ca 0x214134809b009e) (w 0xcac42e40458d16 0x3e444eb88eb0dda 0x28b41138045082e 0x26c027863301b2))) (q (q (w 0x165c4dc849d1462 0x1a2c1618585135a 0x1674042826908ca 0x3f32022c00f004a) (w 0x28b4475804f8ea2 0x18bc4eb84071ede 0x2bd204dca3107ce 0x23ac56886cb08c6)) (q (w 0x119434582c3009e 0x1144aa819b13ae 0x12745188585135a 0x942ce85971372) (w 0x1a2c1618337001e 0x23ac0cd89d708ca 0x26b40228955009e 0x28c42cb89b90b0a)))) (q (q (q (w 0x3c012859d093a 0x1c84271862481b3 0xfbc42a882514ea 0x2cf43c487910956) (w 0x62e1138751031a 0xabc41687eb171d 0x12fc2378a6d0cae 0x1ae413f818b00c6)) (q (w 0x26243168d411386 0x89c71681ad1392 0x66c4eb814d0ea2 0x32c43b0418b877a) (w 0x371c5a5801f1d02 0x214c3f5879113ee 0x18f4351872110b6 0xef42ea85dd0316))) (q (q (w 0x23ac06c88cb03a6 0x89c0cd89d7009e 0x5344e489890ea2 0x9a4491809b1462) (w 0xb0c0228955010a 0x16144d684650d16 0x167400785971372 0x275a06cc49d004a)) (q (w 0xb0c2ea85df1aaa 0x16144d684650d16 0x167400785971372 0x1e44840418b804a) (w 0x1884240882508de 0x16408980e483a7 0x336c37688f50936 0x22140318359097e))))) (q (q (q (q (w 0x26b40a6876b031a 0x9fc71789c28227 0x44c3c38f5104ee 0x86c0e9895b13ae) (w 0x26b40a6868b038e 0x3d4467682048227 0x2c4c4f6878708de 0x275c442822500e6)) (q (w 0x1ce0a6895b1b9e 0xf44039814d03a5 0x62c13981131196 0xb0c04d80d912d6) (w 0x1144aa84650d16 0x26b404282691246 0x28c42cb89b90b0a 0x942ce800f093a))) (q (q (w 0x9dc13f8fe680e7 0x8946e7888483a7 0x44c46583d100e6 0x9cc06c896b0316) (w 0x9a4491809b1462 0xb0c0228955010a 0x16144d684650d16 0x167400785971372)) (q (w 0x28b2039c49d004a 0x187c312818b0ea2 0x1e4441282250a3e 0x1cc2a388851626) (w 0x53404282691246 0x16144d6804512aa 0x28c42cb859d1372 0x116012849d001e)))) (q (q (q (w 0x14b45fd905711e5 0x1a9c31e86ef2172 0x1a2c232804513aa 0x116012859d001e) (w 0x20943b6901917f5 0x4444eb85df0c42 0x232c37783690436 0x173c31e82590a5a)) (q (w 0x1a9c69480472172 0x1274518868b08ca 0x3c4d685971372 0x11401285850b3a) (w 0x942ce800f0b6a 0x4240ca4025808a 0xaf47b340458f9e 0xdda039cc990ebe))) (q (q (w 0x149c2c8408584de 0x291c0578d228137 0x1d74039891881b3 0x147c7e882e280e7) (w 0x428403989cf04de 0x1bbc379871313c2 0x1a9c6938bfb1ad6 0xf4c2e4891b0b76)) (q (w 0x86c37f86fd124a 0x172448d871b1166 0x62e6e990a08227 0x62c48c4195924e) (w 0x62e37e89250eba 0x1bf449285bd00e5 0x234c0d490a080e7 0x1c1403680dd121e)))))))) (q (q (q (q (q (q (q (w 0x24440c5892700e6 0x24642dd891f0226 0x245c37e89250eba 0x1c6c45985c91236) (w 0x153473190a08227 0x58c2c486fd124a 0x16ec38280dd11a6 0x44c44885c91236)) (q (w 0x24640ca875d1232 0x62e37e89250eba 0x16ec2ea860905c1 0x6a61048ee0832b) (w 0x14640cf846f1f91 0x6a446981630466 0x34242f28b8d08b6 0x208436090a1032a))) (q (q (w 0x62c42589110ffe 0x22442c480730e0a 0x245c38d88b30226 0x24642e4891b0b76) (w 0x9437e89250eba 0x13741fc8d4880e7 0x1ce03987848227 0x113a0b1c2e91275)) (q (w 0x19cc035418b9526 0x1ad41378a8680d7 0x26b20cac3d31452 0x24ba0cfc99f1c2a) (w 0x143483741db8bde 0x84e6a787e0840b 0x83c0a283ff1409 0x1bc3b083ac8483)))) (q (q (q (w 0x23c041898a80df 0x1ea4143425180e6 0x7660ec838e84eb 0x201429487c31179) (w 0x62e85e818a850f 0x8245cd80c11151 0x33bc2e188a10bce 0x223420688ad07ce)) (q (w 0xb45c640c18816 0xab637e88a88413 0x30606088ab1736 0x38fa157cad700e5) (w 0x1d52158c621022e 0x26b2159c13f0292 0x55a170c58f186e 0x2ee4037404b8096))) (q (q (w 0x1be3f587910f6a 0xba603c8b930af1 0x26ac0388c7d04c5 0x1e3c410818f0312) (w 0xc2e3a5836684c7 0x284a199c0331361 0x114c1e883c5092a 0x1624395889b1422)) (q (w 0x1547084337825e 0x4bc0b381a300ab 0x11b419b43438b12 0x91e123889b0686) (w 0xde2168c2d100e5 0x2c6439c433787a2 0xd9e37e80368687 0x1bdc1b9436987a6))))) (q (q (q (q (w 0xd561aa807286db 0xdd21c2c26900e5 0xe7608d839186c2 0x2a321d6c3dd0fb9) (w 0xece225844506be 0x5760ae81671315 0x2e845238dff15a1 0x8cc48e888487af)) (q (w 0x3d6c6f543e59452 0x5fc4cf85270202 0x232c10f895b0bbe 0x6644fd898a8203) (w 0x29bc080859f0faa 0x27541e882470466 0xf3c1f289d707a6 0x66637983728203))) (q (q (w 0x101c1718c0f0885 0xd7c1bc819904de 0x1684582419986e6 0x87e57f86f916f6) (w 0x26e21f2cea700e5 0x100e471894d130e 0xece1bc83b315fd 0x2554475852b1195)) (q (w 0x100c37e84218e86 0xecc119823f007a 0xde41ae82470332 0x23ac0a8833c847f) (w 0xf401089551372 0xd7411f8037008e 0xecc119820106f2 0x6661b982470332)))) (q (q (q (w 0x8fe4dc842113ad 0xdca0ccc21f0331 0x6641248b5906be 0x1f540be419986f2) (w 0x7242d282470ace 0x16941248dfb0342 0x40d4299802a843f 0xc8c2dc85650372)) (q (w 0x3fc2eb834d123a 0xf44123856702fa 0x6846fd8199078a 0x7cc22440ff8492) (w 0x68407f890b06b2 0x28a07fc59b0492 0x38c42cd80a71bf6 0x28e10f80ff0492))) (q (q (w 0x5f2053ce9b0bad 0x28a4123856714d6 0x9a405382c50892 0xf3c6fd81a70342) (w 0x166c0cc80a30492 0x3a8c012854a8147 0x155436584eb0dd6 0x6641e785d7080e)) (q (w 0x6641e28d8f0146 0x3fe7518326814f 0x3fc37486370685 0x175c20386cb1c9e) (w 0x6641e782470ace 0x363c54280a70146 0x26e2053c199078a 0x28a424f40ff8202)))))) (q (q (q (q (q (w 0x4061198199079e 0x26f44a6814f132d 0x5f61b48198829f 0xf4c01b83d1047e) (w 0x40405380a30332 0x29e0cb80a39bf2 0x29c0be8089133d 0x3a3c14d8ae08203)) (q (w 0x159c577803d01fe 0x11d41e888cb0326 0x175c20480a71386 0x5f4051835d0332) (w 0x29c4dc82470202 0x92417e40a782fa 0x28e09780a3014e 0x1ca043c08700e5))) (q (q (w 0x9fc58340a78d26 0x406044894881ff 0x1ca0bec6ab0dd1 0x1bfc0514193859a) (w 0x6662e5861a832f 0x1b0c4748bc11605 0x198a0f9c67519da 0x189a10fc14d1ffe)) (q (w 0xf9c6eb838708de 0x1b0c0a6821f1a82 0x3c3a11fc84d0fb6 0x1f02123c6090c06) (w 0x10c421b83ed0662 0xc02124c5031ee6 0x1abc7384269869e 0x23cc14581d88537)))) (q (q (q (w 0xd7449e8773005a 0xa2c41c402d84ce 0x3820ecc35d071e 0xc7c46e80af011a) (w 0x217c1c7816502b6 0x20e420b88f703b2 0xdcc43d835d07b6 0x49c43d886b06ba)) (q (w 0x386394837b15ba 0x11ec3ba85cd1d61 0x36413241d9883e 0x5c40b5883f04cb) (w 0x2b14433907f03b2 0x88410a822901c2 0x2e9415640e18402 0x38445082a101ae))) (q (q (w 0x81c2e2888a83b3 0x38445081d9111a 0x2cc07d81c483b3 0x25f207dc2d907b6) (w 0x3bba0e2c35d04c2 0x213c269835701b6 0xe3c0ad84f10132 0xd740e2841711ee)) (q (w 0x76453d887b01c2 0x21e410888dc81b7 0x56c08d8576838b 0x21ec21584f1038a) (w 0x36e0ec80db14f6 0x2a6c151859b179d 0x166c52a411b920e 0x46c0b2815b11ba))))) (q (q (q (q (w 0x87410388e310d6 0x76443d80e10402 0x2a2c46e41c581b6 0x238c08d816502b6) (w 0x171400c411b90f6 0x186030815b02ca 0x7142cd8a69034e 0x385a150c1d90402)) (q (w 0x105c42f838f170a 0x49c05780fb011a 0xa84461887f109e 0x21ec1ae816502b6) (w 0x36c0e2811b0422 0x38610080e103b2 0xa8c029812f0339 0x36c07089071536))) (q (q (w 0x1f7206dc20103b2 0x86410688af083e 0x3c3a070c5c501b6 0x107c23d87750b9a) (w 0x384461887f11c6 0x83411382230402 0x287a070c0db0432 0x230c4718fb106ba)) (q (w 0x86407085c501f7 0x46e06d8227041a 0x1f2a0e2c5ff18ad 0x17042dc8f9d0386) (w 0x2f340fd41d985b2 0x7640e241fb85ba 0x5ac20f85ff03f6 0x3ec08d8679115e)))) (q (q (q (w 0x89c106821901c2 0x36e07a820101b6 0x38610c82071119 0x386070853f1115) (w 0x2b14471820d1141 0x41fc81388a081f7 0x874046886a8237 0x21a20e2c8af11ba)) (q (w 0x81c1088019011a 0x37ec0d3815b038a 0x166c09782010342 0x9647c88e188343) (w 0x7161ae8849116a 0x6840b0812f0aed 0x25a41b341a18856 0x5842bb41d98342))) (q (q (w 0x7ee0d081270856 0x36c2158127084d 0x6840e380610342 0x23ac17089d680c3) (w 0x69c09d85a703b2 0xdc0fd8061033a 0x8040d08969024e 0x85446e406181b6)) (q (w 0x5940ad8a8b109e 0x2a82030c06102c2 0x186097806101b6 0x21fa0adcc0d113d) (w 0x22820b2c867044e 0x30fa0d0c2230452 0xd7441f81d986a2 0x89c0ec884e83f7))))))) (q (q (q (q (q (q (w 0x3e4413680b303f6 0xd740ba89330fba 0x6840b280fb0402 0x82a0ecc0610b8a) (w 0x1840ec815b044e 0x282c7c841d98b8a 0x7ee03080fb0fba 0x20e40178e0f071d)) (q (w 0xdcc1ba80af1f22 0x47c41f802f916a 0xba10ac1c706ba 0x8541138fb10262) (w 0x5940fd817102d6 0x8041ae80fb0342 0x2bc52d402f80c2 0x168c18240fb819e))) (q (q (w 0xa2c18b80fb1f76 0x106c1c780cf02e2 0xd744f940fb86ba 0x83445440fb81f6) (w 0x3ec5d2813191d6 0x80403081d9005e 0x47c489883e81f7 0x844446817102d6)) (q (w 0x71c030835d10ce 0x2e94442411f81f6 0x76407d811f0446 0x4d4550402f805e) (w 0x22a2017c02f01b6 0x20d206dc8cb0432 0x3e7405b80e7151a 0x4c1d081f70bfa)))) (q (q (q (w 0x32420a8f9102e2 0x133c60c80e2816f 0x5c4006835d016e 0xbec073400d8192) (w 0x3242a4800d05e2 0x46c10082190cf2 0x18401780e11f22 0x2de438815a801b)) (q (w 0xbc070811b001a 0x2e9406d400d80c2 0x184017811b001a 0xbc07081710fba) (w 0x84460400d80c2 0x38c0ba87dc81c7 0xbc07086fd119a 0x239a073c21900c2))) (q (q (w 0x39c43880e313ea 0x384215835d0432 0x34030802f0236 0xbc08d80e1016e) (w 0x2e9408d400d80c2 0x184017800d01b6 0xbe37e80d6801b 0x1cc33780f511c9)) (q (w 0x429c00788de80c3 0x2d7c6698156801f 0x3204084802511be 0x1e4454c85cf115e) (w 0x1c14472884d1082 0x170c471875301ea 0x8446d800d06f6 0x2e6c475806100e6))))) (q (q (q (q (w 0x3e3a9800e80c3 0x18400785c311c5 0x2e6c475800d00e6 0x23cc56b400f91da) (w 0xb446e816f120e 0x84470800f1dd2 0xd744768b9b11d6 0x429c087813c801f)) (q (w 0x1863c18970805b 0x292205bc0211295 0x37e428d40e18d1a 0x39e165881681c7) (w 0x3ee1e98d270885 0x157c50d411f902e 0x185422088371282 0x1bfc08f819511ba))) (q (q (w 0x1d1c26c84d308a6 0x39c41185c3109e 0x39e40b80211066 0x13640738b9b125d) (w 0x28a073c4cd09a6 0x134c0738eb101c6 0x146a071c4cd09b2 0x114c22c80e11522)) (q (w 0x844c540e7902e 0x39c44d8b091066 0x39e22b881708a6 0x173c2cc868904f1) (w 0x134c26c8021125e 0x24bc07b8817099a 0x136426688170042 0x173c09c411f89a6)))) (q (q (q (w 0x429c4f490408273 0x1ca09ec753044e 0x41c09ec13d15f6 0x13642698459171a) (w 0x20fc63c898b099a 0x20242e1884f01ce 0x20cc40b845301c6 0x11542c0415b823e)) (q (w 0x116409e416588ae 0x262c26684d909a6 0x213c073883f18f2 0x114c07188090b86) (w 0x4f608f8833102e 0x263c1fd89cb18cd 0x6346ca85d91046 0x18842ea81650276))) (q (q (w 0x212c29187911042 0x1fdc38289cf109a 0x1d4c113844d08b2 0x170c4278c791316) (w 0x161440380e31012 0x39c41f810902b6 0x47c41985cf0032 0x6622b8817027a)) (q (w 0x134c00c866b0241 0x6640b85c3099a 0x42c426806f1045 0x429c1ea883d1cd2) (w 0x3afc12c88570cd6 0x1a9c3218aed00e6 0x113422c87f701c2 0x262c3a9822708a6)))))) (q (q (q (q (q (w 0x20cc2e1884f18f2 0x640718809023e 0x1be40b80e7107e 0x41042c281391719) (w 0x47c419801900de 0x134c40b845301ce 0x1ca00cc4cd09b2 0x28c279406f8d2a)) (q (w 0x38e3a3895a81c3 0xb7a073c6091c09 0x17e4123410b8a16 0x48611e8e08823f) (w 0xaf209cc7470881 0x10446de413d8996 0x5961ae903c82b7 0xc620b5c697105d))) (q (q (w 0x1a5c69541718e96 0x6862ee837e832b 0x44a0ecc3230681 0xf4434f41138e8a) (w 0x7ee3a4825483ef 0x1ca108c34b00e5 0xcec039421584c2 0x91e34680728447)) (q (w 0x1ca12ac67b00e5 0xcfc039426186ae 0x26604c807284db 0x1ca04fc09f00e5) (w 0x23c03940938126 0x20e0418072811f 0x1ca045c08b00e5 0xa2c039426784ce)))) (q (q (q (w 0xa2e146807284f3 0x1ca146c28f00e5 0x9ac039428f8526 0xa46148807284d7) (w 0x1ca149c2c900e5 0xb3c03942a1858e 0xa7e153829e80e7 0x292151c2a70545)) (q (w 0x1bf400c40a5854e 0xaf63058d4a854f 0xa6600c86890531 0x62162c3850c81) (w 0x2bf44c542c78e02 0x1ca14cc299054e 0x10340dd42c986aa 0xa7e18e829e8377))) (q (q (w 0xb12166c35d15fd 0x16844c542c5848e 0x1c3c4c542cf854e 0x262c34482cf054e) (w 0x2e6c4c542a7854e 0x29e0538afc859f 0x6600c86fd059d 0x268216cccbf0635)) (q (w 0x2f7c1a442df804a 0x1bfc01a42e192da 0xe92170c2e105e3 0x91c37342fb9006) (w 0x84413682e28603 0x26b423a8404860b 0x17d40ed4319933e 0x1aa4235864483b7))))) (q (q (q (q (w 0x11d40a38e1c8637 0xa040148ac28647 0x1ebc65b8b950572 0x1f403c8475101e) (w 0x2ac4f640298ff6 0x23e2055c5d50bfe 0x37d44aa85d50276 0xae623a8e3313be)) (q (w 0x22aa193c135066d 0x1bdc34143318042 0x4ec1ca839307ce 0x28544fb828f101a) (w 0x57c0ac8018866f 0x18b41358b5a82b3 0x11b444d415f84aa 0xcf62a68df08677))) (q (q (w 0x152018c0310411 0xe141ba405580a2 0x944cb420986c2 0xe4c3328072867f) (w 0x9e41714341872a 0x317c20b8363072a 0x6d406a82ce8687 0x3560fc81fd0366)) (q (w 0x82a0d9c3851091 0x82e6fc89b90ace 0x1ce147825500e5 0x64a1a4ca210031) (w 0x6dc14943418682 0x1af4398434b871e 0x19b419f434d87ee 0x1e41c243579366)))) (q (q (q (w 0x1bcc10189e1031a 0x1a9c5fd88c30dde 0x280c38f8b2b0b9e 0xf4c21583ff028a) (w 0xd9e28488d686c7 0x5cc0b6c16d0531 0xd9c377858100fe 0x1a9c6938bfb108a)) (q (w 0x15341b188e307a6 0x172c08f4299887e 0xd8c471843f0532 0x47e16589bd0dfe) (w 0x110a14cc6130b01 0xb2e1e98d2707ba 0x47e08f894d0dfe 0x22821b1c3551565))) (q (q (w 0x59208fc11f032e 0x5961e785d704f2 0x197a08fc11f1de1 0x1ab46d988f309d2) (w 0xe6473441978e22 0x180463d898f18ce 0x1bfc4e581971e1e 0x26ec4de843f1ba6)) (q (w 0x47c4b1874f0e92 0x32ac3658690823f 0x2a46e9819711e6 0x11c0028e690dfe) (w 0x101a1b4c11f0ea6 0x1bfc070437f842a 0x1bc14882c8871f 0x854168408b8116))))))))) (q (q (q (q (q (q (q (q (w 0xb26145805305c6 0xe1416880530525 0xe6668886ff06aa 0x352c0e1805903fd) (w 0x23241cf81730e32 0x23b451f8cd90826 0x91c1cc40138026 0x70e37f8b0e80b3)) (q (w 0x70c4ab8a9d071d 0x4c01980251342 0x1d3468887530e8e 0x41ac243403380b2) (w 0x2c3c4ab827f028a 0x941c781e30dfe 0x271401989db138a 0x1d343a3805913b6))) (q (q (w 0xce08f83691a22 0x1d341b482f11a21 0x78c3144059823e 0x1bcc1e783768387) (w 0x78c3cf8a3f04de 0x344c50081c283c7 0x1bfc14a81e311da 0xe3c4e2849d04fe)) (q (w 0x18042ba8d1683c7 0xa541cd87dd08ce 0x255c206854d0dfe 0x3b9c68941e383c6) (w 0xbc60e1878713fe 0xe664768cd90cb9 0xe641c7849d05e1 0xb7c0f1841d12ae)))) (q (q (q (w 0x1d343a3805903c7 0xcc08f83691a22 0x1b2446886ea80b3 0xe3e012897685e3) (w 0xdfe221837f06f1 0x70413385750691 0x56c3008b191a2e 0xf3c4f2879f1aaa)) (q (w 0x15341bf83c507a2 0x1d3437f8295006a 0x344402c83550066 0x431a019c11f06d2) (w 0x1bcc4f040598436 0x2fec353815b8dde 0x1d4c4b786ff07a6 0x1d1c019803d0652))) (q (q (w 0x1541504033823e 0x64241828b0abe 0xdc409b86f306be 0xd541e9849306f2) (w 0x47e1b3829880ab 0x70612a828d1f8d 0xca14cc3d30e4d 0x84437643298b86)) (q (w 0x1912108c2470d56 0x22ea1a4c247070a 0xda1b4c5f71512 0x621ccc74f0dfe) (w 0x2a2404a8191156e 0x160c2008b230a9a 0x29f4391850e812b 0xbd437f86eb06ce))))) (q (q (q (q (w 0x171438c8095049a 0x144c0f3873703da 0x2a241b484010a12 0x160c1548b2312f6) (w 0xe9401985f70a9a 0xca41cc40958652 0x40d20c8c32903c2 0x107c4c18c1d1cde)) (q (w 0xca41d2803305f6 0x8442a4888683db 0x23b4187807900ea 0x3d7c13786ab03da) (w 0x1423a83a50066 0xca43a789c5012a 0xf9c4bf41ed8dfe 0x3a842b781e7102a))) (q (q (w 0xcc0a685b90b82 0x2540028475074a 0x846194874f138a 0xca410881ed12ad) (w 0x1bfc0d941ed8e9e 0xc3c2b98079020e 0x17fc476820d028e 0x8444ab81ed0baa)) (q (w 0x27144d0833108ea 0xca41d280330e9e 0x25604a80050322 0x64681a86a90691) (w 0x94194809503c1 0x1acc4c98ea0812b 0xc747e541ed8cea 0x38bc0f684970a12)))) (q (q (q (w 0x1dec33a89db19da 0x1d3c361873d1812 0xca401983a5012a 0x17dc2fd88e883db) (w 0xcc1d2809503da 0x264a04ac0250652 0x2be450641ed8cea 0x782106c6c319b6)) (q (w 0x255a04ac329012a 0xda20f0c9c5153a 0x160c4bd873d0a26 0x282108c5f70a9a) (w 0x10f40be424d90de 0x341c2038acb0d92 0x25ec1088a8906d2 0xcc2fb854d0b06))) (q (q (w 0xa2c0504211812a 0xc3e164829285f7 0x25419486ff0629 0x4400c42118422) (w 0x1ba2008c017002a 0x4200ac53d0d62 0x1dec05e80178b82 0xbe43798370862b)) (q (w 0x17ec1e786e91812 0x5400886ff0a62 0x1b0c18a8407069e 0x25401982110ef6) (w 0x268c3a089a0802b 0x22b2108c0150652 0xbe619488ab0e82 0x4218ac5b90021)))))) (q (q (q (q (q (w 0x8ec36885b917b2 0x1d044ac431d8b06 0x221a198c32912ae 0x276447685070d6e) (w 0x28c17c82110652 0x92c37e8015012a 0xd5422184490476 0x23b211dc0950066)) (q (w 0x171418e88cd1666 0x27140f0827f000a 0xcc4194803313b2 0x28c17c821100f2) (w 0x1bf400a80950dfe 0x6e43bf8314869f 0x6242168107110e 0x23340a282031406))) (q (q (w 0x15342c185c511da 0xca401980350392 0x5405182f90422 0x1bf411d83e7012a) (w 0x5419886ff069e 0x2f642dc80168407 0x220c668423b8b06 0xcf21a7c35d062b)) (q (w 0x160c1a78a9b0612 0xca401980350a9a 0x1bf404a86ff0406 0x175c31681c08407) (w 0x932184c3550896 0xd740b280730aae 0x233444386b712ae 0x23b418482430496)))) (q (q (q (w 0xcc4ec80350392 0x28c17c82110652 0x2541aa8203002a 0xb82039c6fd0dfe) (w 0x1cc3398005029a 0x1bfc05182f90422 0x5419489d9012a 0xcc17e83310476)) (q (w 0x1600a80950dfe 0x160c2eb82950875 0xd7401a84090aae 0x25437f80330406) (w 0x1adc19840738652 0x289c466888700e6 0x276400282430496 0xbe421583290c32))) (q (q (w 0x5404a86ff0146 0x9437e82110066 0x21c04982c6800b 0xdd2019c365002b) (w 0x5dc54d407384ce 0x82c4d240878522 0x59628a8f6e812b 0x1e7a101c0b50021)) (q (w 0x62108c2470586 0x9b418782d10126 0x91c0938ae50796 0x42049c385073a) (w 0x42093c1e7073e 0x2084261424381a2 0x254450424d9096 0x257429e80108587))))) (q (q (q (q (w 0x17dc60486ef041a 0x1a4400842c78ef6 0x1aa0cbcdd3032e 0xc7c151406b8502) (w 0xb861fd82e28503 0x2c52042c3db0109 0x26ac15842f986be 0x60c3d086a08563)) (q (w 0xa02159cacf0566 0x103447e405780ae 0x38bc4ed829e8503 0x1cec38b8010853f) (w 0x23ca184c5f703ce 0x65e73481970d96 0x36606c808d0405 0x1b0c3bd81ed0021))) (q (q (w 0x80e0b98e8883db 0x11bc2508b0b1a95 0xcc603a88a68653 0x4219eccf12179) (w 0x172c6e9834f8b7a 0x77401881a686cb 0x13bc2e9843b0032 0x4bc3f88b1d0412)) (q (w 0xc62a685891136 0xe6637f8365005d 0x1fc21d0c46d0421 0x24cc1f143a58aba) (w 0xc0400c86ab0926 0x1b24101853516ee 0x221c13083a50022 0x11b418d845b19f2)))) (q (q (q (w 0x23b41c282470422 0x212c3ed87ff1b96 0x255c4d08705109a 0x1bfc2a68005071e) (w 0x16021d2c39906ca 0xa8208cc11900b6 0x16c02883b3870a 0x1a6a028c48f0b02)) (q (w 0x33a44308cf30652 0x1e442a68005031a 0x16e42587ff109a 0x3bc21d2c6fd0749) (w 0xe961d283c586ca 0xe92099c26b0265 0x1bf41b2896d004a 0x1b2408c82a084d7))) (q (q (w 0x1bcc00c87370106 0xc9c1b8824f026e 0x8544288a7f06fe 0x9ac1aa8d55079e) (w 0xd9401280310a9a 0xf3c22140318dfe 0x9ac1aa8d550826 0xb82018c6ff0062)) (q (w 0x38bc31680b9051a 0x153401886ff042b 0xdd41338cd08063 0x21c1ae82950aee) (w 0x15dc53e8580849f 0x4dc03942678a9a 0x21c133816f0032 0xc437f839b06ba))))))) (q (q (q (q (q (q (w 0xc1412382f08063 0xda436487370e32 0x1ce2c182a90a9a 0xc40398255058d) (w 0x1ce28a8ac88063 0x429c5a5863100b5 0x1e443f58673044e 0x1e400283d5109a)) (q (w 0x27344b689570062 0x1c37f836501ae 0x16c1b289a080b7 0x1ac7068bb880b7) (w 0x1fbc3fa87550f4a 0x3bc004802708be 0x1e443da818d0652 0x429c38e884d0a46))) (q (q (w 0x3d400683d5138a 0x35c4c6896d00f2 0x1534002867306ca 0x263c4d0406b8062) (w 0x16e37f805b00d6 0x1e440e1801303c5 0x38e44d083d5109a 0xc439480e1000a)) (q (w 0x255a009c6ff00b6 0x16c71c80130736 0xb82009c0250dfe 0x40d4008862d0746) (w 0x7f412b848b019e 0x99202dc54d0b02 0x59402d406b845a 0x6472481730b02)))) (q (q (q (w 0x1534523822d00d6 0x4a02dc5bf1266 0xba009c3c50dfa 0x170c5c6845b0012) (w 0xc400286ff14fa 0x11bc2c1854d1512 0xaa421c801312f6 0xa9a009c0130b86)) (q (w 0x644008402f825a 0x1bfc00986070c02 0x1ae11e80b48063 0x15342c4812f0371) (w 0x83c2e688ae819f 0x208431080110436 0x141cc87051096 0x182c30086070baa))) (q (q (w 0xc433980d78026 0x442e58ef081c3 0x17dc07086070c02 0x4f45fc40e18026) (w 0x1804008803101ae 0x62018c0130c0e 0x4d417b8a5f0ada 0x172c23081b9095a)) (q (w 0x1bfc0188585146a 0x180400885f70a9a 0x38419f80130c0e 0x3a2009c0130bee) (w 0xc611680b50486 0xc406bc5350021 0xea05ac261016a 0x2e7a070c6991552))))) (q (q (q (q (w 0x182482f416584f2 0x5d429a80d10762 0x3bac53a4173845a 0x6d40fa4191978e) (w 0x2d611680b48373 0x178c29086bb1471 0x209441684fe8387 0x206450a87de83c7)) (q (w 0x8f629085e30c46 0x88418582630fd1 0x95e35383008487 0x84e1da82130615) (w 0x4f6359813d125d 0x62132c6090f8d 0x2cda133c03f0242 0x8b42a9860300e6))) (q (q (w 0x9ae32c88ea80e7 0xa366ca8c7d0319 0x267c44281e514ad 0xb1e2e185b4854f) (w 0x42e2170c15d1cc5 0x91c35382f19d6a 0xc062da82f786aa 0x5961ca81650885)) (q (w 0xca62e685bf0021 0x22140f285271669 0x1734008433f933e 0xd961b285b486e3) (w 0x2724121837f93ae 0x4444b583b51312 0x42e21ccc8a91196 0x3cb44ea839b9ba6)))) (q (q (q (w 0x25ac1cc83a58ea2 0x18844d58ae68733 0x1fa44128827089e 0x1e243c78791151e) (w 0xb621e2c3b5044e 0x209c227843707da 0x1e5c50a87cd0fc6 0x3cc0e687950f32)) (q (w 0x63c021807102ae 0x89c51b83c520f6 0xdfc0888937076a 0xe944c489c90ace) (w 0xc04465839912d6 0x10e4cf89b91152 0x1fa42ec88211355 0x40c2188af118fa))) (q (q (w 0x2752079c3f3044e 0xc0638082d98b9e 0xe22021c0250086 0xf14475896b046e) (w 0x20944eb89d5024a 0x63c3c883650e02 0x27244cf833f00f2 0x26e410d80431312)) (q (w 0x232c01288a90222 0x34c409242378602 0x96c1744125841e 0x270c564895504fe) (w 0x42e409e8ca706ce 0x1a9c69385bd0b96 0x1e1c4ff89891392 0x275c2a68079031e)))))) (q (q (q (q (q (w 0x6bc056425b8736 0xc440e681d104ba 0x1e2454783bf0f2e 0x9a2056c111031e) (w 0x2ecc17182710162 0x35ac85c811f0d9a 0xd642a686a70dd2 0x149c44280ad0756)) (q (w 0x255428f85230a42 0x23ac2f382410c3e 0x27241cd89d704b6 0x63c3c888251312) (w 0x16d4088821b00f2 0x232c4b58025133e 0x10e45489b90086 0x8dc021842b0749))) (q (q (w 0x10e2da85cf1372 0x2b62c1877f1039 0x2b2437c8057072d 0x170c02140578916) (w 0x3e416740438b6a 0x7f602b81fc8163 0x13f42bf810b0dd1 0x349c353815d06ce)) (q (w 0x16f42e5892f186a 0x10c0bf8efb12d6 0x76211bc5b50ace 0x6741508b9f0072) (w 0x2645ee875b0896 0x2c201cc355048a 0x3bec14e813d186a 0x2c62a6856702fe)))) (q (q (q (w 0x175412c81bf1651 0x1f8c547821306d6 0x2a0dfc3b50616 0x6fa005c10d022a) (w 0xa144ff800b048e 0xfcc1858abb0fc2 0xe6c4eb8f2d146e 0x10c0bf89890ace)) (q (w 0x232c11083b50856 0x275c7968b1e8017 0x1c044ea839b0016 0x232c11083b50856) (w 0xb1c4dc400b846e 0x2e4e1800b021b 0x3bec73181990b69 0x5a42a6856702fe))) (q (q (w 0x2c4aa80431562 0x9dc6c390b88017 0x10ac4eb8f2d1576 0x88400583b50736) (w 0x16d411b88cb1372 0x42e2005c00b0cea 0x162427b8e110a22 0x10c005895502d2)) (q (w 0xc0401282c70b6a 0xfc090898a8017 0x10e3a889d4807f 0xada08ac17503f9) (w 0x5a090c27b197e 0x59c73140178bea 0xbfc168416789a6 0x31e400541998526))))) (q (q (q (q (w 0x1cc1a888f88017 0x15cc4d640738c06 0x1b7c6ad41bf8016 0x86c0df85df13ae) (w 0x26e446585bd0222 0x2c4d685c30b9e 0x3e320dfc96b1152 0x3eec4c581f50196)) (q (w 0x14d406883b10a02 0x11d40df85b483b3 0x267c00589ad1386 0x16344f18dde837f) (w 0x7f623b85b483eb 0x6fc11bc00b135a 0x16d41aa8164837f 0x5344aa840b0276))) (q (q (w 0x26b44b588a9037e 0xf2485c41658016 0x149c3538885169a 0x44410d81e90a3e) (w 0x255420585cf1196 0x11d44b581bf029a 0x22a403c800b135a 0x267c4e181650ce2)) (q (w 0x9408682370b6a 0x1ee4251827482cb 0x26ac47f8b691c5a 0x11d44e48989008e) (w 0x13942908f10837f 0x74430f81af0356 0x6fc4ea83c1039a 0x54c0c3806900e2)))) (q (q (q (w 0x51c4e489890222 0x23ac2f088a9041e 0x44600589ad02ca 0x4440a9c3011195) (w 0x1e6c41588191db6 0x205440889f70f22 0x178445489c30632 0x267c4d6816511d6)) (q (w 0x2c4d681fd0016 0x3332088c10d004a 0x11c23e89d70b96 0x444160814d12aa) (w 0x2c4d688a9133e 0x2d40f241658b6a 0x5940a9418780c6 0x94405a41659372))) (q (q (w 0x5960b289c2816b 0x2bcc4ea804706b5 0x17844f889f71032 0x11d40b288eb028e) (w 0x2c4cf89ad1386 0x22a408889b9044e 0x44600589ad03fa 0x27520b2c46d0ef1)) (q (w 0x9438081110b86 0x104c1118fb68223 0x23aa0d5ca850466 0x26b42ea85e10786) (w 0x6ac47541af8016 0x6fe2ef85e113ae 0x28ac0d3812d1f89 0xbdc4b5412d8466)))))))) (q (q (q (q (q (q (w 0x349c35390be834f 0x2c4d689fd1386 0x2a9c76641cd933e 0x3b1463888eb110a) (w 0x4444cf81cd12aa 0x2c4d685df008e 0x2a40dd41cd804a 0x940d7819e8153)) (q (w 0x255465487d915d2 0x275c04e89c30152 0x2c4ea81a7039a 0x28bc096409d92d6) (w 0x276380809c8153 0xd0a096c3590501 0x23ac0a8895501be 0x37e4ea813b0356))) (q (q (w 0x270a00ac0150339 0x3b3440c83371eea 0xe40a8888512aa 0x275c5cb836311d6) (w 0x275402381bf01be 0x44404e813b12d6 0x1c0400589ad133e 0x262c04589548073)) (q (w 0x68c475811d02a2 0x26b451780a90e2a 0x27c24e813b0016 0x2744b580390222) (w 0x8cc1c485b48073 0x26b40a888eb0222 0x19c456a408b8016 0xa6c463409f88ea)))) (q (q (q (w 0x28544e9809f1386 0x1dc2938ecd1032 0x31c410088eb110a 0x25ac4ea88471d8a) (w 0x1c044eb80e30bbe 0x26b44cf813b0222 0xe404589550016 0x270a054c96b013a)) (q (w 0x38ac44285d520a2 0x103409686f30e76 0x22c4aa80a9133a 0x44400589ad133e) (w 0xe404e813b12d6 0x28a406a4039804a 0x2762ef82128117 0x26b404e82d91195))) (q (q (w 0xe42158f2d0016 0x113a04ec70113ae 0xd02054c5df1eee 0x95414783930066) (w 0xbe08e802e8067 0x264074819d0192 0xcac442851f0462 0x2064219809b0c46)) (q (w 0x10ac7968f750fc2 0x3564cf89d70bbe 0x8c404c802f0339 0x3dd440c809b110a) (w 0x3541f383950522 0x23ac0b080331386 0x3cb411083b5146e 0x275c2ef80390856))))) (q (q (q (q (w 0x255400589ad133e 0x52017c111013a 0x4a40b0822b1016 0x23ac51e82d8802b) (w 0x25544eb8039002a 0xbc4658111013a 0x1dc293809e802b 0x26b4700899e805f)) (q (w 0x1322019c9d70016 0x9244d58c970f4e 0x26611087e11032 0x26e04d8a51170d) (w 0x26ac64b87a7074d 0x26450a82210bbe 0xc4c2388ae0813f 0x2854124883b0bbe))) (q (q (w 0x27c41287eb13ee 0x26244e480990066 0x10ac796899f002a 0x26b44eb80390442) (w 0x23483440338016 0x2665978328811b 0x26204fc41b1d79 0x6d453240998c32)) (q (w 0x262c7c882e30192 0x173c04c80af0166 0x584405808d013e 0x26c47588851f06) (w 0x10ac79681111e0e 0x2744aa89d70bbe 0x186400589ad133e 0xcc4658039002a)))) (q (q (q (w 0x541db82d8802b 0x5601988cb0072 0x52017c229005d 0x18ec4124015804a) (w 0xce85c87bd1cde 0x3472021c0470085 0x14d406883510056 0x221485c823118de)) (q (w 0x4442da85cb0066 0xed411081c7002a 0x2c4d6899f0086 0x88452740338072) (w 0x3ebc1f38af0811b 0x23ac2f0870113aa 0x5411083b50066 0x2c4d680390086))) (q (q (w 0x3eba005c02502a6 0x2c0864015973a 0x17042dc90068017 0x3fa019c59b153e) (w 0x44a01cc67108ea 0x148c5694043840e 0xa601487e48133 0x662005cb9b0015)) (q (w 0x944d1409b85ae 0x51c2f689ec813b 0x2cc4c886e4813f 0x2be16b83510d56) (w 0x2ce0a38b430f39 0x79c3648af9082d 0x356012889c8193 0x2a06fc21b04c5)))))) (q (q (w 0x1c06f400b8dfe 0x175443040df86f6 0xf644e240e39bbe 0x60c1a3827c81d3) (w 0x89429380e281ff 0x1d4112818e81c7 0x252c0098958821b 0x63402584a88223)) (w 0x97 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,106114818875444),(1,2576128490155799620174094440783916),(2,1056889),(3,1491011),(4,38690090668535231570845721),(5,53),(6,100609676443681),(7,55314185976978668372869145),(8,14631420108),(9,17114521721),(10,1148557009844887672),(11,123710025187543),(12,9798992004),(14,130868433726703586047631365),(15,1261025489527685125),(16,16979533911),(17,693328631907169929454030012421),(18,201),(20,6510911005433407482528833294639129),(21,515044718533180521813973803150),(22,1427412406985301338753536574708771845163950105),(23,2596403474235426107995796384587793),(24,65894131807252909323853960),(25,9408956494005188894840),(26,9298122889581065871412),(27,138548733771828),(28,255041945181172799619887079432),(29,7181353014),(30,17047003262),(31,5030431294094090815248404235559032),(33,38388006850631809420746781),(34,8296488536912743199085680914571289),(35,16979599447),(36,10330505465492771381255),(37,245464316405211622860920615557715509982258062956756996),(38,129659876868988179732037639),(39,4612122915424361177119),(40,549710364954077981220312350760),(42,9335020881330796134440),(43,38219808106123012211099813100884451369),(44,9372085469425919336473),(45,631416523351533311160042528820),(46,896320791733747847),(48,900790302338998313),(50,1961803824876260653513014481622999430490919507541960572932),(51,31133308234798268361678855),(53,7563957790077264994440),(54,2576165633193640785307732891901977),(55,15638011944),(57,4665496491564233520230229093826705),(61,10330568511489306730504),(62,99135717629532080812924953),(63,129757539770420),(65,79723788034088),(66,801735851965055028),(67,968374534258720808),(68,1646745),(69,4503172828855548908593704898429048),(70,38689205319404631670399005),(71,79723788017704),(72,51510160965147787008143367013698682896),(73,86321930862632),(74,123159664861280),(75,14161658060),(76,316944085707382498340551000072),(77,70126183859674299342553128),(78,17046683720),(79,38386604821502869941461000),(81,12953264180),(82,7379382251952721133609),(83,16711868456),(84,21270224053623285482581012988654223389),(85,42374172960366318783549057588778967048),(86,9150598488686549147768),(87,628943666140792312754418720913),(88,1117019715610550392),(89,26296830116540656939950105),(90,614084151809489374495202279464),(91,1139528365683712054),(92,15503564852),(94,1148544913673674942),(96,869299743725125656),(97,8486403099393105141824),(98,21103948867120188807617410311779491865),(99,14462598659850004193286),(100,9408884436414439743671),(101,71938096854073946101915783),(102,1148557007093473463),(103,118211258556468),(106,10201137176),(107,119860794851473),(108,42373564366741046240971477182202290228),(109,9150287705672744706081),(110,13909417055256641544223),(111,71282447736864191189984439664172539924),(112,14093889002892570574913),(113,513204299709827777492249263706638341251080),(115,972895730904850567),(116,1035945570361876582),(117,3568289390562598732611920067987327424508715033),(120,28412155085388391460806675),(121,174245675508129179252760046605563259461636),(122,15503646772),(123,2040024),(124,1040451924943102099),(125,139101174480948),(126,117658012532788),(127,54500457413203962877485736440696578052),(128,100065826373686),(129,38688024583653881769361430),(130,968374535534575763),(133,136354408833144),(134,10330613570575056142353),(136,819724409534857270),(137,38388006850631809420754975),(138,4665503919204469264050270221099049),(139,106390194929462836482801695),(140,569519521387309359252769136775),(141,1008892088639037473),(143,71334556403085101264928918),(144,7748613367788507216164435339321352),(145,10000425012),(146,38690312137529063779778568),(147,1148541613729366175),(149,316941969976499676303992234004),(151,10268876852),(152,9150296712871999447073),(153,707144865218076712),(154,10537312308),(155,10000310324),(156,4686017983607143129113),(158,1117019715812384888),(167,9371954895824662298696),(170,8322375776),(171,212945636025492529259076435972),(172,87421443301508),(173,1130533261459882036),(174,9150553418602596302968),(175,15503237160),(177,792320315233451520006277144608),(178,138003206013061),(179,65289927305011402011459716),(181,490934144717930540),(182,968361341193601156),(184,69825498456095),(185,7933032297433958424721),(189,97867541930036),(190,130855843791021),(192,314474552489409746191140593681),(195,5030577384014900443416787589210121),(197,67132504475162457479154663042536800285),(200,34894779011849069888095872348997663481071233499167),(201,1044926384022028328),(202,4021795574921199894572),(203,140204712845364),(204,70126183859674299409661992),(205,38388006895679900658098201),(208,316944085707427537635560914952),(210,36573843402994766131421215),(212,12987084358469325938717),(214,38690238206452976041852950),(217,100615246479400),(219,12819341489),(220,62568921770066171340759190),(224,127008761045032),(225,316951037252296286634104045600),(226,6004046376795608914162544965656584),(228,123708011438132),(229,38690312245655591842996249),(231,10478448724796764299276),(233,614090199131996715687700930599),(235,467994533489602041545992814728),(236,2765616387828734504866291245387716078613962872),(237,9150598493086072537208),(239,106115153993800),(240,623991299749632836744430034969),(241,130568711353293813119049760),(242,9150485859658302169097),(243,140202833731774),(244,257515709381291294091886362632),(245,59243416400319521383055493),(246,140203236532430),(247,8080642276071874658451),(248,9408956492909435781240),(249,1148544912935420097),(250,38689205319396932068753425),(251,62871669760841433184608308),(253,11474446837527853146167),(257,8191322758109539328135),(258,1044962122311278799),(260,81373725884456),(261,123155570753623),(262,1148555909259911376),(264,9408807859274566238248),(266,1148544912665772072),(271,767594764003532546839159431193),(285,15101255840),(286,38690312164586949052014624),(287,933483867202506863650611322905),(289,1427420573762594236438610301792774221778329620),(291,1908776),(294,13909421545661458292767),(295,76170259600465075204685864),(299,1139541561568526376),(303,49187358565168813515078392299078606852),(304,11879456808),(306,122609976516767),(307,48060594296453870786855057),(309,5030428809448340686453929226461209),(310,11879702568),(311,11611185204),(313,11074052148),(316,100617059360808),(318,99143871166973854233985028),(323,446468079780823724670288953215687047266320),(324,10847144907794660253702),(325,96218475716648),(326,8052809881137044397161287738605572),(328,100616522227752),(329,1044931881714614312),(330,1134989028707237940),(332,1139548160517480500),(334,8523368657784918974599),(335,1148544911391768617),(337,1035923583015108649),(339,337593341606449510499999752254651862614041),(340,15101255881),(341,548888),(342,136349643415576),(343,103366374359080),(344,479138842422789515630427776307415400841247),(345,49183545378065376905500901325257498645),(348,465547487504681314626225060976029596196889),(349,963870386418819095),(350,1148536115768320150),(351,38387195238940657437827097),(353,123159664394264),(354,124257967702056),(356,70124560519169264784408616),(357,139101174423604),(358,103366375186484),(360,1044931881580167208),(361,1139508573870653492),(362,307041168527758110209454997532),(365,38388006954235494054682697),(367,16912449608),(368,614083549412853627751976960120),(369,12483674284),(372,255037713018322819097787834388),(375,8523409190731657134287),(376,9335169523762563776632),(377,38388006751547118584045593),(378,12483698833),(379,1139547058119573544),(380,1017933926738911284),(381,495228912380657396922425835560),(382,106115154313268),(386,12483698728),(387,9408969986661927780404),(388,1148541614467678398),(389,96718751479049958212427805),(390,1052357243690982083009507156015),(391,70124560519167615516966952),(394,76170259559929931591811124),(397,15570935972),(398,123709488111775),(401,15237474523479363805209),(402,127557309030589),(403,106113879220276),(404,1687709),(408,1480779323962796200058800211902473),(409,117656200593472),(413,118207768731700),(414,67133275152251083079786674996017242141),(420,129755525840936),(421,70124671231164953828556840),(422,14093889002892301967407),(423,16980230348),(425,4612122911576070422557),(426,12953460776),(427,1035951067718557792),(430,12282388532),(431,12550823988),(432,12013690932),(435,129756265242800),(436,631418941572179510276503748808),(438,124807187431476),(439,104465886683271),(440,14631420061),(441,103366039601204),(442,97867541938228),(443,846774597487591476),(444,103365100077108),(446,8782540868951955669640180626825224),(450,11073388584),(453,2596329188160407874007276720431124),(454,4722803382067118260256),(455,1135033558257049705),(456,90169886793780),(462,90170222338100),(463,140202430939295),(464,9408807838931856293928),(465,1017926228882333748),(468,68312389427991221124948146),(470,106115154231348),(472,7674624745370176069774),(473,792724803009544232),(483,139101643276316),(485,842263300809064500),(486,139100906020916),(489,139101174472756),(490,1693423836756254761),(491,631412290081838163164841181236),(493,103915459944500),(495,139100905775156),(496,9371981927318366920809),(498,16711876648),(510,4686031507602916499503),(523,140200551833772),(524,257515709381291294091886379016),(528,614073271440214840638880809057),(530,5152281742740121736583994464714894),(532,106390194929471083222999072),(534,10330505459994743455761),(535,100616454529047),(551,96718788372538105765789725),(554,109411205955716),(563,106115154288692),(569,108210962388052655999623236),(575,14352044306644888641580),(578,7933045821429597528223),(581,126457260597391),(585,103365100068916),(588,1035941177416278150),(597,10367646698900910612512),(598,118760410341428),(600,8486403077402872586264),(602,117655797940248),(603,21270224056100978138143382098443239432),(606,15237587135462763929655),(612,15053020595190753755202),(616,1139514613868953628),(623,1148541614534811808),(624,77078245336349749439611014),(634,67102504287595721525436558),(637,1612345848116158543),(640,7674638256168252850309),(641,96718788507646093580116000),(652,7969961827575153287321),(658,2150098845719558013830939430526982),(660,262472305868950137102397882384),(667,139102582915100),(674,38690312137559852118704153),(685,314474552710671593135073992736),(699,864791743836618804),(700,89464311009554755215458329),(702,972895730300821651),(710,10330613570575056158737),(739,139103724847310),(747,106115557081140),(748,119688342092277903713206338),(761,9150598493085333971064),(782,7010587004609114660999),(794,25577460692159741781977912399438903222636397125650),(796,1049457474527338644),(810,38690312196112147450150944),(813,3468379716619109343251),(820,1040455772629491847),(827,81922609283096),(830,1022615248536987143355796742169),(831,7932964730244871258176),(832,96718788498638893922623505),(834,38690090803652566576455705),(846,7674683292164526555269),(848,732948758678933967724783665156),(850,200118431744044),(857,15503909071),(873,8215069157966257656968425051930630),(874,1148555357825917087),(875,1144045712428351662),(876,1693423836756500553),(878,3568292112821534100119627774984186879459794973),(879,140201625657503),(893,15237479035874883067945),(901,5866771763054439981108),(938,1751936540138848260),(939,11437553313091718209561),(944,1823994134176776196),(945,1842008532686258180),(947,4685909891719199383577),(948,31435871731111196889497625),(952,1769972931565568044),(958,3547409),(960,19949194611137382822494212),(965,3449113),(967,3514649),(968,3547417),(969,3350811),(973,3547421),(975,140202162356383),(982,1013430327178879126),(984,3481897),(986,3547433),(987,14352044320389790793794),(988,14942340130748496445506),(989,1783483730447679532),(991,1819512527466643500),(994,15827882929326312136721),(1000,1337638912679927846),(1001,38690312137547757826334745),(1005,3547447),(1007,14093889002892302229583),(1013,3547457),(1014,3318085),(1022,3481929),(1023,3514697),(1026,14610298737421724516418),(1029,100615985537171),(1033,1139528366354800704),(1038,136354543026296),(1039,68177841971287),(1040,3514721),(1044,9334597495682864062516),(1066,3416445),(1078,1148524020133707828),(1083,8301967182756440096913),(1089,11946467380),(1092,4095636594410358423596),(1097,15570346036),(1101,118210654576692),(1112,140201625510047),(1124,1148536115432775837),(1140,1148544912935469256),(1145,139100905914420),(1151,38689205287875036433350678),(1152,96718751587136349269131295),(1155,100617059221556),(1156,8486484173537817460935),(1168,124805576818740),(1173,36573843402994766265679897),(1174,1396185707164606511),(1175,1117012568181407864),(1176,1040441469917642804),(1177,968361341596360756),(1180,3800358072195683131399),(1181,38690090808144070837764128),(1187,1139516820879081524),(1192,38689205224816944196427793),(1193,99139259480959275338375193),(1204,1139511321576022068),(1209,9150409303414520447096),(1211,9298194951023394496617),(1212,8486403093895547002934),(1213,123709958054086),(1217,1148555359033942175),(1218,4722938491703528972310),(1221,1116972980930379896),(1237,12987084341975309688864),(1242,968382234062151812),(1243,38388006751549868503990294),(1248,140204712501300),(1255,4722911475605671903264),(1256,96718788498638894191026193),(1261,17114652807),(1264,8707881119672733827124),(1269,38388006895662306659917849),(1270,28412966809682178847457288),(1271,3579060201952221798408),(1275,3383639),(1279,3383607),(1283,9298023808193461977243),(1286,77078282337941882249027756),(1290,3383679),(1292,140204712517791),(1294,576530577130709023),(1297,1135012671898640540),(1299,9297884160865784561694),(1300,106115691282591),(1303,119307280253000),(1305,1013431976445812881),(1312,1148555358362935455),(1313,3210048738393241862152),(1314,1148518522240098454),(1315,9408636702147627589684),(1326,12618144960200965808201),(1329,176475777458214),(1331,99135754568056224505733137),(1336,139104060145843),(1338,262470492037476332793191841836),(1340,118760678555720),(1342,109411407282228),(1348,9408852906269715611783),(1349,100615582687284),(1353,14905541226988472623148),(1355,16980435108),(1356,3383655),(1358,3800421132487614603289),(1360,1144014920733589556),(1362,4827787959666002072814074915397640),(1364,14093889002892771729463),(1366,968358042658701342),(1367,869295345343234198),(1371,118761685418117),(1372,1396185707835744294),(1373,38690311993429820635922464),(1374,2629929),(1381,1035942826683719814),(1382,96718788507646093647142937),(1384,9408623198495705374772),(1385,316944085707396009139433111560),(1388,4722938491703528972326),(1389,900803498021822473),(1393,96718788507646094117044256),(1396,3514711),(1397,2810167),(1399,77078171409736024206540852),(1400,38689205319392536505581600),(1403,14093889002892771680311),(1416,127558516842548),(1419,11806488233050628382752),(1421,38690090808125926412566548),(1422,999917878962176135),(1424,316944085707396009139298893832),(1425,140202833797270),(1428,139103792021668),(1430,3210026233039891406868),(1432,9297717512285737893918),(1436,19647073881740212246355976),(1437,864776896871931929),(1438,18740379517029239962648584),(1440,257506036793998641153001570312),(1442,12987084341976450179097),(1446,869299194304913553),(1447,316932297389292586809755336712),(1448,11437274089914821238809),(1453,127558516768901),(1454,8781695128561727701157),(1455,10330505466592283009046),(1456,117658012811350),(1457,117658012852310),(1479,96718788498638894392385561),(1485,249),(1489,15503769766),(1494,10330424396301230874632),(1497,9150553435095270719608),(1523,116011832492164),(1526,1612398074985766950),(1530,123709958054038),(1532,1035937873579024425),(1533,16980590780),(1538,539806844418294389203784573063),(1540,140204511650014),(1550,138004548583588),(1586,38386604821521011883319304),(1591,140201625485471),(1593,14430052500),(1596,2040023),(1598,14647012062339038109700),(1599,14093889002891899527230),(1600,10330361346456203501573),(1601,12987084341976248877087),(1607,1396149973036507155),(1611,12987084358469326430240),(1618,2150158270771006118245676664365097),(1619,9150589481488032718968),(1630,9150553421901131186296),(1631,1720445434922934319),(1650,62871669679760696973426833),(1654,17114652870),(1657,19949194611138482535448580),(1659,96718788498638895130607647),(1670,7932955736241568268447),(1682,139103656787996),(1683,16980123825),(1690,14905446628855839596585),(1693,869298094457880751),(1694,9371914350785645805694),(1695,21269757543339866656112722941657268249),(1697,9150287690829337731133),(1698,96718788507646094385348637),(1702,38690312124036959078678560),(1705,227053312335894),(1706,140202632290476),(1711,96718788228411921164140573),(1713,38385424085766964454301704),(1717,16980082875),(1721,123709958053911),(1723,12101951378659562012680),(1724,9371914347487110922366),(1725,1396185707835744278),(1726,38690312137547757826342943),(1727,3837386676580274069545),(1729,122408425186410819356295234),(1730,2109531549725444853037173026586632),(1738,14647043593583743614985),(1763,8194885800189954724826600075165725),(1765,1396151622303997977),(1772,16711868569),(1774,213312571277356),(1776,316951037916410611678642102313),(1788,2039961),(1792,15237582618668124790857),(1795,15839584420),(1814,4722803382067117948950),(1817,1540278906014588953),(1821,12987084341975510655001),(1824,89464347903048400192700433),(1825,10330613566177009647636),(1828,8523395679382683246727),(1835,67103020796430335752716433),(1841,972895731106570390),(1844,17114833084),(1855,314467903397401870129397424169),(1859,115457101809195093984813111),(1865,96718788228420168440864793),(1876,999919528296767623),(1878,138553499181212),(1887,15839584452),(1917,119305065381912),(1930,12987070831177568362525),(1933,10330505479785952755729),(1939,93998705134287252797775901),(1942,1144050657679908961),(1950,14905446628856175190060),(1956,89464975227449398050234376),(1960,1860034478551121945),(1967,140202632208556),(1975,140200551743647),(1978,1860043277261791305),(1981,20771337592410081520240230993746149422),(1982,2535563670948496279326200072478766),(1992,105015642783903),(2012,8302007711304795758740),(2013,9150409306713055330424),(2018,9150301217023463555192),(2022,4722803379866618486815),(2027,9150337241971252297848),(2039,9408956494009484279928),(2048,9297983259302731743356),(2074,14631420101),(2099,1265559328208117785),(2101,154485075001366),(2113,140204712976559),(2121,139100435169308),(2124,139103254085660),(2127,139104864895072),(2131,38690090668519286236192788),(2142,14905446628856040898589),(2145,3468379739159299039239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2540566 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4764ec8013135d 0x2413b846f1745 0x3afc12c845b056a 0x1e433986a7152e) (w 0x141ea884d0f6a 0x238400988ee8013 0x25bc00989608253 0x208403a80e2825b)) (q (w 0x4c4de40759096 0x26ac0c840e3934a 0x1f7c10785e71906 0x365423c827c828f) (w 0x1efc3dd87ed0ec2 0x1b6442587ff0cda 0x2dc4ab4151800a 0x360c21487b8816f))) (q (q (w 0x8840a9c9ab192e 0x1294273872082c3 0x1acc2e341838a46 0x67e2e5834e8323) (w 0x14c405e80c9053d 0x3a205ec8e90cea 0x3432064c99918e6 0x182472b41a39f22)) (q (w 0x257c0ef8948834f 0xee40f803a8357 0x1cc20d7c81f1351 0x6d600286bd07fa) (w 0x268a0ddc0211329 0x23020dfc9950026 0x30220e6c8cf0026 0x7b429885fb041a)))) (q (q (q (w 0x77e3258aa883a3 0xb8a0f6c08911bd 0x14d41d88f910372 0x381c4e341b981a2) (w 0x91c4908b2883fb 0x2312106c00b070a 0x2fe400288b71bc2 0x7b42f38ad88427)) (q (w 0x9fc6bf846f0a32 0x4bc08080c907e6 0x1401b819f0b12 0x42f436e40c98016) (w 0x38464b810182c2 0x1fac50a88210a06 0x2134420884b0a46 0x8840648705139e))) (q (q (w 0x159c0bf82ab0426 0xdc0cf84f90b9e 0x3260058bf9000a 0x16240648d791cc5) (w 0x4c01b819f0a9a 0x339421240c98016 0x99411880d103db 0x21d455688d90a6a)) (q (w 0x1ffc4108a670352 0x25bc45c87051096 0x8345fc80c912be 0x224051812f0322) (w 0x16f42e7833b019e 0x226c22d8037033e 0x3260058013000a 0x1624097820902cd))))) (q (q (q (q (w 0x59e005833b0a9a 0x25344de8de11365 0x6440648bf912c6 0x142de85c30112) (w 0xdc0cf81670026 0x62064c00b0146 0x82614e848d0afa 0x3240b4c1691541)) (q (w 0x326005812f0026 0x67c0648dd905c1 0xdc2c4854d0676 0x19cc6f040c98016) (w 0x8407e4213800a 0x3f600580c9006e 0x836005812f0419 0x140a111ca2f14f1))) (q (q (w 0xebc41288890fd6 0x195431084f90772 0x232c110819f15e2 0x11c1f985df0b9e) (w 0x83404482231cfe 0x1eac03181c48453 0x23ac1188f75033a 0x2a2c4b980a907f2)) (q (w 0x270c01788850ce2 0x2a600585df01ea 0x25a416688cb0756 0x88c6fc822912aa) (w 0x8340238089025e 0x22c4475419d8016 0x2554479819f1f9a 0x37e44eb8aef1cd2)))) (q (q (q (w 0x2c0ce8047025e 0x170c04a419d96c2 0x2e6c4b5419d833a 0xdc06480fd033a) (w 0x35da01bc00b0146 0xb141988af70c9a 0x1bdc65f82d51572 0xddc5718163191e)) (q (w 0x1fac3ed8a150ffe 0x2134420884b0756 0x19b436c806d1276 0x89c4e6898d000a) (w 0x944d080371156 0x2c1c2811d07e6 0xb8c00582f88193 0x1acc0e082c5206a))) (q (q (w 0x3f6005862d0172 0x1b406481351199 0x22ac07e8977138a 0x4744d789cd006e) (w 0x2712064c00b004a 0x6417183290cd2 0x9bc139835f0af2 0xde41b9836d04b2)) (q (w 0x21341d589330f6a 0xf54083893b119a 0x3248538673018a 0x1409c83f311da) (w 0x22ac11389cd131a 0x268408e89af006e 0xdc2064c00b004a 0x5d407a817300e6)))))) (q (q (q (q (q (w 0x1e8c12f40738016 0x32046af816102ae 0x6340778073119a 0x1ed4410800f110e) (w 0x37403a87eb0f22 0x1e4853884d1096 0x25dc4e2824f0e0a 0x14064895701ea)) (q (w 0x89c21589cd131a 0x153408e80371156 0x2c01289a1135e 0x1b6470088408193) (w 0x159c07480051342 0x1d9c05b80f5004a 0x3242b380371156 0x1434241738016))) (q (q (w 0x57c5f38214833b 0x57e00589db19da 0x57c33a823f07a9 0x3a44748ced0a22) (w 0xdc4558005033a 0x5cc4ec80c90ace 0x40020cec0251342 0x2c1ae8a451106)) (q (w 0x3a436c824d11da 0x26840ce80b701ea 0x3242b38005004a 0x326005817313b2) (w 0x24b41c18c8f0c69 0x1fac3ed879115c6 0x14382893b109a 0x3f20b9c3f30432)))) (q (q (q (w 0x6764d0838f0ce6 0x3204853810902a1 0x27141278cbf075e 0xfe4566890102c6) (w 0x1fac3c88a1501ea 0x213442089571662 0x8640ce870502e6 0x171415488cd1342)) (q (w 0x22ac00289af023a 0x10ac01b89cd131a 0x58e00580c91376 0x1ae4719846f0cc1) (w 0xe0c3ec81fb15d2 0x268434280e90c5a 0xfcc2b38025048e 0xdc4558163029a))) (q (q (w 0x1a1407441c1800a 0x9412389a103a2 0x159c06489bb000a 0x276401b88ab02c6) (w 0x19f442041c18382 0x26840f083d5017a 0x3244dd8005004a 0xdc45581630ace)) (q (w 0x10ba064c1c106f6 0xa542188b1b0522 0xabc0d983ab020e 0x1c1442687eb001a) (w 0x32405b80f5071e 0xdc45581630ace 0x3fa0e0c00b000a 0x429c23a818d004e))))) (q (q (q (q (w 0x21343c8807900fa 0x14382884b0ffe 0x3a41c781c105be 0x32405b80f5001a) (w 0xdc45581630ace 0x62064c00b131a 0xb4402982950722 0x91c1aa88930526)) (q (w 0x3244b6800b070a 0x273403a809081ff 0x48413f87db0a9a 0x15e41738841142a) (w 0x21343da80791e92 0x26ea048c00507aa 0x1d5c4768091063a 0x21343ed896d04fe))) (q (q (w 0x2332048c00507aa 0x27344c680c50652 0x23345d68a2682c7 0x58c4dd85c50476) (w 0x1e4404889c50d66 0x67403c83d5109a 0x22ac00280251342 0xdc08e89af0192)) (q (w 0xc541d6409181fe 0x26bc048895706ba 0x24600580c912da 0x3244b685670069) (w 0x10d201ac00b0122 0x46c0b0830b067a 0x15444b409187e6 0x1fac54c88210122)))) (q (q (q (w 0x2134420884b1116 0x12c445187050b9e 0x142e180fd1142 0x22b445282ab070a) (w 0x227c012889d0026 0xdc01a800b0042 0x21c33b81b28193 0xdc44f80c9112a)) (q (w 0x32600580350042 0x3fe005856306ed 0x27fc50a81df0701 0x3fc1d5830b0fc2) (w 0x47600283f300da 0x22fc08e805512bd 0xd244cc86f70b9e 0x91c07e8b29029e))) (q (q (w 0x3241c285c30d4e 0x840df837b0026 0x2c012899b006a 0x1ea40248288823b) (w 0x1e2c41081530702 0xd5c336882913fe 0x24ec3f087e50fd2 0x141f9811b0862)) (q (w 0x126005837b000e 0x11bc3f78d9504f9 0x4242c087b7100a 0x11cc64b89ab021e) (w 0x208406f82650cfe 0x212c46c8a990ffe 0x86c38281391082 0x259c061896512c6))))))) (q (q (q (q (q (q (w 0x1534002804909a2 0x170c1bd8007004a 0x173c236845b01fa 0xf4c47983030756) (w 0x91c59486f701fe 0x2c1c286a70692 0x147c35c82568093 0x160423784a50c9e)) (q (w 0x99469e8a990ffe 0x1b6409488411096 0x38c0fe83e1034a 0x9b41e98049025a) (w 0x11b407f83ab11e6 0x2ca41a486f708b6 0x170c353824701fa 0x15341c28021000a))) (q (q (w 0x47400580250026 0x1260648035006e 0x30e00589b5120d 0x9b414580830765) (w 0x7402540838016 0x20143c98d950362 0xfb44d58c970992 0x1408d80dd1256)) (q (w 0x20843ff884d0f22 0x6407689431096 0x2a643ff84730106 0x1d4420884b10e6) (w 0x22dc4a689790db2 0x1c4a4894f0222 0xeac1e988f30186 0x116c23685cf01fe)))) (q (q (q (w 0x3f459483490dee 0x142e186a7048e 0x942a683850042 0x48c00c401d8016) (w 0xd7404381b31106 0xec00e404b8016 0x32401a80370092 0x7401281ba803b)) (q (w 0x28644d84049806a 0x204c6e5809111c2 0x1fac3ed8a991042 0x210442583d311e6) (w 0x1b6407f88c1109a 0x3a437b85cf0cda 0x2a5c59489a50692 0xdc2e186a7048e))) (q (q (w 0x25d40d78385000a 0x12401a8021003a 0xd2a024c00b0192 0xabc1ae838500de) (w 0x10bc58d406f8016 0x1bc0dd866d1276 0x23cc083800d04f2 0x6cc07488130756)) (q (w 0x2dc07a8947055e 0xe14064801d0092 0x760058035000a 0x642024c03701a9) (w 0x1b41e3406f8b7a 0x5b42c0406d9336 0x1fc1b386090406 0x349c14c86ef033e))))) (q (q (q (q (w 0x1bc5fc806d12be 0x2740a7813911be 0x15342e186a7004a 0x124005837b0026) (w 0x1212024c01d006a 0x68c13b819f17da 0x2a641ae854d05a6 0x145fc87051082)) (q (w 0x99458e406d8016 0x4dc00c854d0ac2 0x39a043c00b0246 0x4dc00c819f0abe) (w 0x1b4048c00b0246 0x6fc0d580dd001e 0x25244cc89970042 0x24c45fc85c30e0a))) (q (q (w 0x12401b80d5004a 0x2c0028035003a 0x28a45a68ada8093 0x223412c826f056a) (w 0x222c37781a913c2 0xf4c2e78bfb14e2 0x228c13f8213112e 0x22b424e86a700de)) (q (w 0x208442687b50026 0x1433987051096 0x30407d409d8016 0x62a060c00b112a) (w 0x4d444581611abe 0x374281888d00da 0x12740608897001a 0x4c45688a50556)))) (q (q (q (w 0x212c410884d0fd6 0x228c00286730e0a 0x2c04e889501ea 0xdc00e8049006a) (w 0x2742e188a0813b 0x231204ec035006e 0x3142e782b304fe 0x89c07090a716be)) (q (w 0x1e4424e80610042 0x210450a884d0f6a 0x2c00286730e0a 0x173c06288b88183) (w 0x31446240c392ce 0x278412c8579137e 0x173c5fd8a710dde 0x18406080c307a6))) (q (q (w 0x1c1442687b5093a 0x2c35380050ce6 0x429c1598b5e8183 0x1ed43c8849d00c2) (w 0x143398705109a 0x271c13f80590016 0x1b400740598182 0x41c01a8009093a)) (q (w 0x12404e8227214e 0x3e0058005003a 0x357c85e8a931255 0x208424e806102c2) (w 0x1fac11385031096 0x143398705109a 0x424c0078d248183 0x19cc38280dd0182)))))) (q (q (q (q (q (w 0x2402c803b000a 0x740098049013a 0x19cc0e540c3806a 0x41c03640c9800a) (w 0x23640398b3b214e 0x259403a88750192 0x1c1424e854d1286 0x2402c80050ce6)) (q (w 0x14d4439406d8026 0xb8c3668d3b0dd2 0x67c03a89e104de 0x35ac5fd8a710dde) (w 0x1a9c2a68d2707a6 0x30c03640758016 0x4c004805900ea 0x74339809d0e0a))) (q (q (w 0x1b600280350092 0xeac1ef802d0399 0x3c853810706ee 0x271c096835d001a) (w 0x1d4036803d12b2 0x8400480590076 0x12740308013006a 0x124339809d0e0a)) (q (w 0x3e0058005003a 0x18433981732131 0x2fea016c49d000a 0xb44b183d302b6) (w 0x21343da857904b2 0x1a9c00286730e0a 0x35140a8402d8016 0x173c4618c811abe)))) (q (q (q (w 0x34853818d01de 0x1fac24e806100f2 0x19cc382884d0f22 0x26cc00989bd000a) (w 0xee00585c30012 0x253401d82cb12c5 0x26f44d981b5005a 0x3c0aa85c30012)) (q (w 0x2743828841142a 0x4c00e80490ce6 0x260058005006a 0x25d444f80c50a6d) (w 0x30429b400f8042 0xb2c40940138042 0x7400780b70026 0x6ec0d78021113e))) (q (q (w 0xdc0048025006a 0x31bc15d400f8016 0x89c0cf8b5f019a 0x26c41998e691382) (w 0xf544268791001e 0x7400280250376 0xd40108009113e 0x2692002c00b006e)) (q (w 0x8400480050b86 0x2c02a4005806a 0x2752004c00b070a 0xf92007c00518f2) (w 0x1401b88a91df6 0x29c4cf40138ace 0x26ac1468804803b 0x28543c5882118fe))))) (q (q (q (q (w 0x1f943f48109021e 0xeac22782430fc2 0x70c2e780ff1196 0xd2459489c30dee) (w 0xfcc353824701fa 0xe144e4896b044e 0x9400e804b000e 0x65c4eb8f2d0016)) (q (w 0x2c02580a712aa 0x8609b8ab6803b 0x14007801d0025 0x29c84f800f0012) (w 0x3da004c00f000a 0x1401b88a91df6 0x149455d40138ace 0xcb41bc825905d2))) (q (q (w 0x2cf40a48671096e 0x1e41f9822704fe 0xaca00ec0910016 0xeac121830b157a) (w 0x173c47588cb003a 0x9fc1f98d63167a 0x89c03c89891392 0x3cb44eb801312d6)) (q (w 0x1bc4e18671032e 0x14012899f001e 0x3a00ec00b0012 0x50c292402d8b9e) (w 0x2bc4092812b0d7a 0x23ac2f383f90caa 0x2403c89891392 0x267c009896b044e)))) (q (q (q (w 0x65c79689d7004a 0xb4465806f1386 0xd6005800f000a 0xa8c129834501c9) (w 0x45402b8acb014a 0x329c05d84850406 0x68c7c885cb033e 0xb4c1398bb3006a)) (q (w 0x242a6803706ee 0x3c0378619004a 0x1400e895506ba 0x40201ac00b005a) (w 0x78c0908c971356 0x28543d887e9104a 0x1e1c3c6878f0f22 0xd9c242403b8ce2))) (q (q (w 0x23ac0d18317033e 0xd41d588f30fa6 0xec0c7810705a6 0x25541ae802d1196) (w 0x275c79689c3003a 0x1534353819700de 0x1e44c489c9001e 0x4c4b582270012)) (q (w 0x2c0028025133e 0x31e40078005213e 0x160465e88ea8027 0x1ba413f810b1ac6) (w 0xb8c69d86cd12aa 0x86c03f89e104de 0x67c46586ef06ce 0x35ac14c8a711386)))))))) (q (q (q (q (q (q (q (w 0x1bc69389d70b9e 0xf4c2a686a7032e 0x170c4dc899f00f2 0xdc454800b004a) (w 0x4c004800f000a 0xc3c4c5400998f2 0x23cc1e6812304da 0xabc0d982471106)) (q (w 0xe1415f895506ba 0x2a5c4e1400f8016 0x427c0058385001e 0x244d680371152) (w 0xc12007c00513aa 0x91c73482f1079a 0x275c4ea800b0d4e 0x3e002896b001e))) (q (q (w 0x1b4c2928a931a99 0x1e446af8503031e 0x196c31088250fd6 0x26244e485df2186) (w 0x270a009c22700f2 0x25544798a9d2106 0x4c4eb80151cd2 0x944cf85cf1196)) (q (w 0xdc454800b008e 0x25ac4ea8009135a 0x275484f800f000a 0x41c31c400f800a) (w 0x177c10d89e10256 0x275c46586ef0de2 0x173c14c8a7105e2 0x267c3538d271cd2)))) (q (q (q (w 0x26e41e98047004a 0x16ac17b800b0b86 0x944d6800f0b86 0x1401b88a913aa) (w 0x3aa2002cb9b0012 0xe7400880190b5a 0xe140b385890676 0x2600580cf0016)) (q (w 0xbea007c6fd0009 0xa4c0cc82d10496 0x91c1aa823b1126 0x24012838501fa) (w 0x2c441f140098016 0xd7c00582470126 0x4bc490837906ea 0x561c280050e3e))) (q (q (w 0x7600282ad0016 0xab2016c00f1151 0x2c002801d0146 0x16247318328803b) (w 0x8842ad40358a9a 0xd44654037877a 0x57405889c3006e 0x1bf400580050676)) (q (w 0x1400e8b63000a 0xf637e896a806b 0x40d201ac005006a 0xa7400c80f90412) (w 0xcec44d85890a9a 0x7b447540478016 0x80410e8207110a 0x242424583bd0ab6))))) (q (q (q (q (w 0x17142dc857f1196 0x26e40ed815d1386 0x33c19d80470dfa 0x224394837b0b12) (w 0x145b1800b000a 0x1401e8035003a 0x11e005870a806b 0x232c005812f007e)) (q (w 0x221409d88211e2a 0x6044c2886311d6 0x177c1f98e870dfa 0xf40028743143a) (w 0x17cc315403d800a 0xef402188eb046a 0x3c00285c51196 0x17042dc80110a62))) (q (q (w 0xf601e820b0b36 0xd401e800f12d5 0x7ba00ec02d003a 0x28c016403586c2) (w 0x5200ec00b003a 0x35a00ac00b0146 0x6404083d700d6 0x291c06c8159008e)) (q (w 0x2c2df822b025e 0x7c40ae857a807b 0x3bec2a680cf0676 0x25201fc00b096a) (w 0x3612021c567009e 0x1dc19a827f0ce2 0x221410089c3077a 0x28cc26f80bd1196)))) (q (q (q (w 0x17044978fef0b8a 0xfc4021859b0b72 0x25ac044899f000a 0x2c2b389d70146) (w 0x1dc19a80388087 0x298c22740398a4e 0x19c437d404984fe 0x60c53a404b88ea)) (q (w 0x1f8442987f91abe 0x1241f783e90096 0x884046838d0bba 0x221401e88cb077a) (w 0x1c33884750072 0x1d444eb89c906f6 0xe600580a312d6 0xf6005827316b5))) (q (q (w 0x3f144c58047060d 0xa7c33a84e1007a 0x270c3168ced13b6 0x4bc1bd80050072) (w 0x23ac4eb899f0146 0x2242b380950086 0x10c47580330016 0x5400789d7007e)) (q (w 0x7aa00ac02d003a 0x20c00c846d011e 0xf2c11680af05c6 0x91c1c281351266) (w 0x43c3b1401d8016 0xd840bd402d8992 0xe600583268067 0x2c82010c00b0041)))))) (q (q (q (q (q (w 0x149c0868cf3004e 0x23ac00e888503ca 0x1ca41bd8007028a 0x24e446580050e86) (w 0x3f44e1899f044e 0x2c00a800f004a 0x21940a388ea807f 0x1f6c1dd801d1042)) (q (w 0x35ec08181e50fb2 0x1c01f818d035a 0x944cf89c906f6 0x1d0c39480fd1386) (w 0xfcc00a8227000a 0x3df201fc00f1196 0x10e63f84311356 0x28543f48825061a))) (q (q (w 0x1e3c3c889ff1532 0x1c01f87870f1a 0x8f41f989c906f6 0x267c07e89c3044e) (w 0x9400a80050e86 0x1dc4063403f801e 0x2c5c4e88023065e 0x8e3f5877d15c6)) (q (w 0x219425386491551 0x33cc01380231002 0x22140f28527021a 0x5140a488eb003a) (w 0x1ca44e4837b000e 0x3f44e18227047a 0x540028743133e 0xfc00788cb004a)))) (q (q (q (w 0x7413540238016 0x544cf81e50946 0x1ca407e800f004a 0x63200ec0050e86) (w 0x7400a82270046 0x7600788cb007e 0x1fa4412834d0085 0x1e1c3c78791142a)) (q (w 0x3ca011c743047a 0x741de8243021e 0x1c11383f30046 0x544cf89c906f6) (w 0x1d0c07e89c3004a 0x7600789b9000a 0x32f465384f50141 0xb7420782c9063e))) (q (q (w 0xa4c44982d10842 0x25ac01c83550332 0x5fc1bd8005003a 0x3c01280151372) (w 0x3f41c282470636 0x1574108401d8016 0x4ec0a2857b11d6 0xc6c0f8854d002a)) (q (w 0xe60058385048e 0x3b44c580510231 0x7943c081330766 0x62400f806300d2) (w 0x541bd8007031a 0x3f42a68025133e 0x232c09a83cb060a 0xfe0058385001e))))) (q (q (q (q (w 0x320c08b82831ef5 0xdec0038b511d26 0x10e11387511356 0x16fc4c58051125d) (w 0x10c47589330742 0x1e444ff87e9104a 0x6b401f87870f1e 0x4d41e583050072)) (q (w 0x15344cf89c91196 0x7c407e89c3004a 0x3c1c282470636 0x5411380050ea2) (w 0xbac0e740398016 0x2e3c1f38f3d03fe 0x1d443f5879b089e 0x7fa01fc3bd044e))) (q (q (w 0x1bdc7b78377140e 0x1a8c352863f05ca 0x209442d89ab0e42 0x8444188087007e) (w 0x160447586d30916 0x4ec09f81450292 0x27241bd80070e3e 0x3f4012854d133e)) (q (w 0xe14123831b03e2 0x5411387510856 0x3c01c83bd038e 0x2d4201fc00b000a) (w 0x288c24940439e4e 0x160402f898b054a 0x10c47583a1197a 0x541bd871f04ee)))) (q (q (q (w 0xc6c0f880fd0a9a 0x10ac0078385048e 0x2c00283bd038e 0x79413083b28087) (w 0x632024c00b00c6 0x10c0248227007e 0x9400287510072 0x5aa01fc015001e)) (q (w 0x113c4d583e907de 0x21543f488250e42 0x1e243c787910956 0x89c01c83bd007e) (w 0x544cf80050ea2 0x355201cc00f004a 0xe44b583550136 0x3f400e89d703e2))) (q (q (w 0xe141bd82470636 0x76005800f1372 0xc6c0ed8d73136d 0x5fc06d8385048e) (w 0x244b583bd002a 0x1714465800506f6 0x2c00789ad003a 0x2b2c19284928013)) (q (w 0xc24544897b1316 0x3f40ed800913ae 0x941c282470636 0x742c180210a9a) (w 0x26005800f135a 0x3c486180710f01 0x1c2f089ef165a 0x76005822706f6))))))) (q (q (q (q (q (q (w 0x7447581871485 0x53411388cb0b7e 0x29d200ec9b9133e 0x1240c680990956) (w 0x1c3b482770506 0x38b40d689c906f6 0x534113875111fe 0x1c8201cc99f08ea)) (q (w 0x1fac42a806505da 0x38ec1a988251036 0x7c72184a30212 0x6b41bd8007031a) (w 0xef40a68751044e 0x1c844d58194803f 0x1e442558855104a 0xef401c801f0f12))) (q (q (w 0x57c4e18475003a 0x275c4e4837b000e 0x1d4447f8e2d0336 0x240a68227000a) (w 0x26e4012899f002a 0x2c019401d801e 0xb447eb8292803f 0x7c12383551126)) (q (w 0xce4b5800b070a 0x23aa00ec00f003a 0xfcc1f889d7024e 0x350c081403987ce) (w 0x2d201fc14d0b8a 0x10e00584930b7e 0xf6c1c18aeb0571 0xfc09880db0086)))) (q (q (q (w 0x1e1c78d888502fe 0x2c0a6899f1aa6 0x275c364881c8087 0x152402187450dd6) (w 0x1e1c78d888504c2 0x5344cf80051aa6 0xe400a80250012 0x7412383850636)) (q (w 0x36a021c00b001e 0x275c3a2803f0b8a 0xe402189c303a2 0x5fc00282470636) (w 0x540078009070a 0x3c019800b003a 0x7635983288013 0x160c5fa87ad002d))) (q (q (w 0x63c3e882b2802f 0x9fc3388023167a 0x89c03c837b000e 0x270a011c00b07e6) (w 0x14011801d803a 0x17144dc899f1392 0x54004800f004a 0x20044a985808047)) (q (w 0x2d0469f837d0276 0x16c4428527066a 0x19c459c88eb0c16 0x244cf807904fe) (w 0x143a880250a9a 0x542e289b9044e 0x2c007802313ae 0x3012011c00f003a))))) (q (q (q (q (w 0x299c44283590b9a 0x6c01387ff0032 0x1c1598cf30f66 0x9fc2e289b906f6) (w 0x232c2df89330ce2 0xa00dc00b0292 0x26ac1c082e7192e 0x27fc3d88825056e)) (q (w 0x63c3c3878d0f22 0xdec003823d05d2 0x1d0c338827f00f2 0x69c1d88a288007) (w 0x221419480d10a6a 0x4ec00d8003044a 0x27ac475822f1392 0x232c2e289b904fe))) (q (q (w 0x6e13f906a8007 0xec42808cbd0115 0xca465380d10a6a 0x163444283590b9a) (w 0x23ac11780030036 0x232c2e289b913d6 0x6c0c6400384fe 0x23244758145041e)) (q (w 0x26e403c800313ae 0x25ac00e88cb0b8a 0x267c00480050046 0x3c01280151196) (w 0x1e1c3698dc68007 0x4fc1bd80070fc2 0xaf423786fb0292 0x6e338821b0276)))) (q (q (q (w 0x11fc39089ab1bb9 0x1e442558855104a 0x6c0c68b3d0f12 0xdc59c89d711d6) (w 0x1e44e48751077a 0x6e13f821b133e 0x20844d585d91689 0x32041598c7d0f66)) (q (w 0x1e41bd8007031e 0x1d0c338827f0436 0x1f2419c401d8016 0x18940a982e70a4e) (w 0x20940908579056e 0x1e343c88a150f62 0x1e41bd80070f0e 0x8e338827f0436))) (q (q (w 0x1d0c011801d0319 0xe8a00ec21b00f2 0xe7c00890350dde 0x104c36f8a410f3e) (w 0x41ac5d640238016 0x275c01188eb028a 0x1400d896b003a 0x5400180791392)) (q (w 0x3c012899f04fe 0x180439f401b8012 0x4f4361829f0e2e 0x29f401a8018803b) (w 0x180c65e8e490b02 0x153433a813d007a 0xdec210800b0c5a 0x270c0018005038e)))))) (q (q (q (q (q (w 0x8e00789ad0036 0x270c011801d13ad 0x26b4004837b0036 0x9fc179401b801e) (w 0x2fc23c804c803b 0x43c35087a10eaa 0x1ec43c781850212 0x5143ab87d70fb2)) (q (w 0x8ec47588850402 0xdec003831d015a 0x2c338827f00f2 0x1e4cf801d12d6) (w 0x1ec42bc8259003d 0x79c1f383870fae 0x4ec65e817904fe 0x275c5918a8906d2))) (q (q (w 0xdec0028647000e 0x267c004801502fe 0x84001854d004a 0x26b400d89b90b06) (w 0xbbc40e4003801e 0x26e42c180031386 0x3c4d6854d0036 0x14c24886668007)) (q (w 0x14d40184007814a 0x23ac0fa888506b2 0x1d0c50e85df12d6 0x2d7200dc14d0336) (w 0x138400f84ad141a 0x33b414f820508aa 0x1c00d89d713b6 0x2e433a86c5007a)))) (q (q (q (w 0x270c316837b000a 0x444cf8009153a 0x18642d585cd0b7e 0x540bf80030ace) (w 0x1e005800f004a 0x2a943c386b90979 0x461f9814d031a 0x1c00dc5c51371)) (q (w 0x1d140084007801e 0x1d0c2a240118432 0x1b1440e401d8436 0x18b43c389ff043e) (w 0x232c33a801d1372 0x2454e89c3000e 0x540018025133e 0x2d32011c00f000a))) (q (q (w 0x9e442854903ee 0x26e40a68023085a 0x28744758a29003a 0x19d4008896b0172) (w 0x2a744e180071196 0x944cf80790006 0x3c00280150012 0x744dc85c10016)) (q (w 0x5400180071196 0x2eb2011c00f000a 0x74a018c3ff20ce 0x1cb44f68f5108de) (w 0xea2019c14d154a 0xb8c04b892f06be 0x18b436386c50bae 0xd600580b91452))))) (q (q (q (q (w 0x85c21680330f0d 0x2a744e1814d00f2 0x744dc8035004e 0xc44758a290046) (w 0x19d4008896b0172 0x2a744e180071196 0x944cf80790006 0x3c00280150012)) (q (w 0x744dc85c10016 0xc00388cb000a 0x1382008c00f002a 0x33b414f8a7d060e) (w 0x444eb81f313b6 0x2a744e1856706f6 0x267c00480150006 0x2c003800f004a))) (q (q (w 0x2c09781688007 0x64c0db836e800f 0x2612382910526 0x840b781770031) (w 0x1872008c583002e 0x56005835d052e 0x232c442804704cd 0x267c2ef80a9005e)) (q (w 0x25cc07a89c3004a 0x23ac3a281b31516 0xeac00289d70226 0x2bbc00389ad059a) (w 0x28c4b5800d025e 0x2c007800312aa 0xb0c2cd8fb8802f 0x1408988eb002e)))) (q (q (q (w 0x344eb82cd0756 0x1c4d680a312d6 0xc4aa812f15de 0x1e005800f1152) (w 0x7c44180091315 0x25541ae8385055e 0x26005800f0006 0x23ac03989511109)) (q (w 0x267c1bb83ab1afa 0x1d4400680250012 0xd7400280111372 0x4d4001800f12aa) (w 0x1f143d940178016 0x23ac03988851c82 0x232c00b825902e2 0x3d44e180090ce2))) (q (q (w 0x26e40028751133e 0x9400189550022 0x1b5a00bc00b001e 0x1aac1a8817d023e) (w 0xd7407a82a30346 0x18dc37440198016 0x68c1bb83210dd6 0x6416b8a23068a)) (q (w 0x10423c8ad30a3e 0x41c08481570276 0x32045af88eb110a 0xec6be8951031e) (w 0x1ca400b81c7077a 0xd744c489c90e3e 0x267c004867100f2 0x1c2a680f51386))))))))) (q (q (q (q (q (w 0x1d44006842b004a 0x25544d680111372 0x2c002800f0006 0x663a88950802f) (w 0x77429a80d30d39 0x7540eb401d8652 0x2941cb8105063e 0x32c00e8bb31316)) (q (w 0x1b2c00c888505ea 0xf2c1bb82e30756 0x240bf899f000a 0x9400380111372) (w 0x4d41ae8085082e 0x2c001800f12aa 0x33dc65280ea8033 0x1f9c4d58c83022e))) (q (q (w 0xad43d987b11042 0x9cc5d9839704ee 0x26244e4801904b2 0x267c004867100f2) (w 0x9400380f51386 0x444dc8751001a 0xd740428417000a 0xc0078955026a)) (q (w 0x149c56940198016 0x1cc15e888508de 0x1e400c88eb02ea 0x270c4cf80090ce2) (w 0x34012800701ea 0x255400889b90ea2 0x2c002800f0006 0xfac41282b08033)))) (q (q (q (w 0x2d3c3c884ab07ea 0x761de8751031e 0xaf402e8ead0931 0x1438f8175083e) (w 0x441ae80f5004a 0x2c001800f12aa 0x220c5d98576803f 0x7c475801d020e)) (q (w 0x5c4eb80191196 0xd744c489c9000a 0x26e44cf800900f2 0x9400389ad0022) (w 0x3c4aa800d0856 0x2eca008c00b0006 0x25ac0008aaf1106 0x25541ae89ad0022))) (q (q (w 0x60058003001e 0x3e440dc834503b1 0x4d404280470652 0x1ae4465813b045a) (w 0xb6c00989ed054e 0x34338835d0bbe 0x27bc47580050ea2 0x255407a89c308ea)) (q (w 0x2403c80010006 0x3c0038025133e 0x5944c540118016 0x2b4449780150daa) (w 0x2142e685bf1016 0x255420f835d026a 0x4e0058003001e 0x12ac42a81950e41))))) (q (q (q (q (w 0x232c1de80450f12 0x16ac00889d70026 0x23ac0bf85670c32 0xe34264880513de) (w 0x27244c484750132 0x19c400287510342 0x2403c80f51386 0x944cf8001000e)) (q (w 0xc0078955001a 0x3c00d80118016 0x560de892e8027 0x19c419a80290d01) (w 0x7e443b8014802f 0x1c8200ac5f30472 0x17a4294885509c6 0x27b420c87890bd6))) (q (q (w 0x541714019831a 0x34440e40159f22 0x9bc1a883770056 0xd742e08ce5002a) (w 0x1524001800f12aa 0x1f200ac00b0472 0x297427d828708ba 0x27dc54c87fd0ec2)) (q (w 0x1e1c3c683ed1a6a 0x63c5a7838b03d2 0x5040a58015020e 0x5c44280190276) (w 0x23ac00988cb077a 0x2724002874518ca 0x2433880791312 0x267c0008475000e)))) (q (q (q (w 0x3407a89c3004a 0x444dc800312aa 0x2ca009c00b001e 0x11ac093401588ea) (w 0x23ac4c1841f183a 0x3d7c13786ab002a 0x1e400989d70156 0x423a80070012)) (q (w 0x3d44e18025133e 0x26e40018955001a 0x36005800f0022 0x19c32d802d0255) (w 0x177c11e838d0132 0x19c403c821b0e86 0x80404f401188ea 0x2c0e482fd11d6))) (q (q (w 0x272400280111372 0x1c00480791312 0x944cf800108ea 0x119c46580f51386) (w 0x3c4aa800d12d6 0x1e1a002c00b0006 0x3eec475807b0646 0x220c00289d710da)) (q (w 0x344b584671196 0x267c00480790002 0x3d44e1835d004a 0x1c007800312aa) (w 0xb9b0016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h58 h81 h92 h106 h110 h114 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2540566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R u1 Z3 1),(R u1 Z3 1)⟩,Z777,Z1573,Z2420⟩,⟨⟨Z172,Z3912,Z172,Z172⟩,Z946,Z1796,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z449 65),Z3999,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1128,(R u37 Z1969 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z566,Z4091,Z566,Z566⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2222 u123 123),Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,Z793,Z1599,(R (R Z2458 u44 44) u46 46)⟩,⟨⟨Z189,Z3931,Z189,Z189⟩,(R Z984 u81 81),Z1825,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u106 Z492 106),Z4029,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1168 85),Z2016,(R (R Z3182 u46 46) u61 61)⟩,⟨⟨(R Z614 u92 92),Z4112,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1487 85),(R u106 Z2265 106),Z3488⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,Z817,(R Z1653 u92 92),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z308,Z3951,Z308,Z308⟩,Z1022,Z1868,(R Z2830 u56 56)⟩,⟨⟨Z516,Z4049,Z516,Z516⟩,Z1216,(R u120 Z2053 120),Z3265⟩,⟨⟨(R Z668 u69 69),Z4149,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1519,(R u110 (R u106 Z2366 106) 110),Z3525⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,Z920,(R u106 Z1749 106),(R Z2641 u123 123)⟩,⟨⟨Z400,Z3971,Z400,Z400⟩,(R u85 Z1073 85),(R u37 Z1906 37),(R u120 Z2901 120)⟩,⟨⟨Z544,Z4069,Z544,Z544⟩,(R u121 Z1271 121),(R u106 Z2158 106),Z3325⟩,⟨Z718,Z1547,Z2389,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,Z781,Z1584,Z2426⟩,⟨⟨Z176,Z3917,Z176,Z176⟩,Z959,Z1800,(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z460,Z4013,Z460,Z460⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4097,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1367 u25 25) u59 59),(R u106 Z2253 106),Z3433⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,Z797,Z1605,(R u110 Z2474 110)⟩,⟨⟨Z261,Z3937,Z261,Z261⟩,Z995,(R Z1842 u44 44),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R u106 Z498 106),Z4034,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1180,(R Z2035 u56 56),Z3211⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1496,Z2269,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3862,(R u1 Z102 1),(R u1 Z102 1)⟩,Z822,(R (R Z1657 u92 92) u128 128),Z2600⟩,⟨⟨Z331,Z3956,Z331,Z331⟩,(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120)⟩,⟨⟨Z520,Z4053,Z520,Z520⟩,Z1220,(R u120 Z2057 120),Z3271⟩,⟨⟨Z692,Z4156,Z692,Z692⟩,Z1530,(R u110 Z2371 110),Z3550⟩⟩,⟨⟨⟨Z150,Z3896,Z150,Z150⟩,(R u114 Z924 114),(R u114 Z1754 114),(R Z2646 u123 123)⟩,⟨⟨Z404,Z3976,Z404,Z404⟩,(R u21 Z1078 21),(R u110 (R u101 Z1933 101) 110),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z548,Z4074,Z548,Z548⟩,Z1288,Z2188,Z3335⟩,⟨Z749,Z1554,Z2394,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,Z785,Z1588,Z2430⟩,⟨⟨Z180,Z3922,Z180,Z180⟩,Z970,Z1810,(R u120 Z2690 120)⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,(R u21 Z1143 21),(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨⟨Z592,Z4101,Z592,Z592⟩,(R (R Z1390 u92 92) u123 123),Z2257,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,Z808,(R Z1629 u28 28),(R u114 Z2571 114)⟩,⟨⟨Z285,Z3941,Z285,Z285⟩,(R Z1010 u28 28),Z1846,(R u120 Z2795 120)⟩,⟨⟨Z502,Z4038,Z502,Z502⟩,Z1193,(R u120 Z2045 120),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R Z644 u5 5),Z4132,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1504,(R u110 (R u101 Z2310 101) 110),Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,Z827,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z335,Z3961,Z335,Z335⟩,(R Z1041 u92 92),(R u101 Z1892 101),Z2850⟩,⟨⟨Z531,Z4059,Z531,Z531⟩,(R u120 Z1224 120),(R u121 (R u106 Z2100 106) 121),Z3280⟩,⟨⟨(R Z697 u46 46),Z4160,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1538,(R u110 Z2375 110),Z3572⟩⟩,⟨⟨⟨Z156,Z3901,Z156,Z156⟩,(R u114 Z928 114),Z1770,Z2657⟩,⟨⟨(R u1 Z411 1),Z3981,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z555,Z4079,Z555,Z555⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2195 u44 44) u59 59),Z3347⟩,⟨Z768,Z1559,Z2411,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3758,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z789,Z1595,Z2435⟩,⟨⟨Z184,Z3926,Z184,Z184⟩,Z980,Z1814,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z486,Z4024,Z486,Z486⟩,(R u85 Z1157 85),(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨⟨Z604,Z4107,Z604,Z604⟩,(R u85 Z1475 85),(R u106 Z2261 106),Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,Z812,Z1634,(R u114 Z2583 114)⟩,⟨⟨(R Z297 u69 69),Z3946,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1015 u28 28),Z1862,Z2806⟩,⟨⟨Z506,Z4044,Z506,Z506⟩,(R Z1206 u56 56),(R u120 Z2049 120),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z656,Z4138,Z656,Z656⟩,Z1514,(R u110 (R u106 Z2356 106) 110),Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,Z883,(R u101 (R u65 Z1704 65) 101),Z2626⟩,⟨⟨Z346,Z3966,Z346,Z346⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R u120 Z2886 120)⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,(R u120 Z1228 120),(R u110 (R u106 Z2144 106) 110),Z3319⟩,⟨⟨(R u110 Z706 110),Z4167,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1542,Z2385,Z3578⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,Z941,Z1775,(R u114 Z2676 114)⟩,⟨⟨(R u65 Z440 65),Z3989,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1109 85),Z1958,(R u121 Z2944 121)⟩,⟨⟨Z559,Z4085,Z559,Z559⟩,(R (R Z1340 u92 92) u122 122),(R Z2217 u123 123),Z3384⟩,⟨Z773,Z1563,Z2415,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,Z778,Z1580,Z2421⟩,⟨⟨Z173,Z3913,Z173,Z173⟩,Z954,Z1797,Z2681⟩,⟨⟨(R u65 Z450 65),Z4003,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1129,(R u37 Z1970 37),Z3052⟩,⟨⟨Z567,Z4092,Z567,Z567⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2250 106),Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,Z794,Z1600,(R Z2460 u44 44)⟩,⟨⟨Z190,Z3933,Z190,Z190⟩,(R Z985 u81 81),Z1837,Z2753⟩,⟨⟨(R u106 Z495 106),Z4031,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1169 85),Z2022,Z3193⟩,⟨⟨(R Z615 u92 92),Z4113,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1488 85),Z2266,Z3495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,Z819,(R (R Z1654 u92 92) u128 128),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z309,Z3952,Z309,Z309⟩,Z1027,Z1869,(R u120 Z2837 120)⟩,⟨⟨Z517,Z4050,Z517,Z517⟩,(R u120 Z1217 120),(R u120 Z2054 120),Z3267⟩,⟨⟨(R Z669 u69 69),Z4151,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1525,(R u110 (R u106 Z2367 106) 110),Z3540⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,Z921,(R u114 Z1750 114),(R Z2642 u123 123)⟩,⟨⟨Z401,Z3972,Z401,Z401⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1908 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z545,Z4070,Z545,Z545⟩,(R u121 Z1274 121),(R u110 (R u106 Z2161 106) 110),Z3327⟩,⟨Z724,Z1550,Z2390,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z782,Z1585,Z2427⟩,⟨⟨Z177,Z3918,Z177,Z177⟩,Z967,Z1801,(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨Z462,Z4015,Z462,Z462⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4098,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1381,Z2254,Z3434⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,Z804,Z1606,(R Z2486 u128 128)⟩,⟨⟨Z262,Z3938,Z262,Z262⟩,Z996,(R Z1843 u44 44),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,Z1182,Z2042,Z3220⟩,⟨⟨Z619,Z4128,Z619,Z619⟩,Z1500,Z2274,Z3508⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,Z823,(R (R Z1658 u92 92) u128 128),Z2601⟩,⟨⟨Z332,Z3958,Z332,Z332⟩,Z1038,(R u101 Z1889 101),(R u120 Z2841 120)⟩,⟨⟨Z521,Z4055,Z521,Z521⟩,(R u120 Z1221 120),Z2059,Z3274⟩,⟨⟨(R Z693 u46 46),Z4157,(R Z693 u46 46),(R Z693 u46 46)⟩,Z1532,(R u110 (R u106 Z2372 106) 110),Z3564⟩⟩,⟨⟨⟨Z151,Z3897,Z151,Z151⟩,(R u114 Z925 114),(R u114 (R u106 Z1755 106) 114),Z2647⟩,⟨⟨Z405,Z3978,Z405,Z405⟩,(R u21 Z1079 21),(R u101 Z1934 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z550,Z4076,Z550,Z550⟩,(R (R Z1309 u25 25) u28 28),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3337⟩,⟨Z751,Z1556,Z2399,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,Z786,Z1589,Z2431⟩,⟨⟨Z181,Z3923,Z181,Z181⟩,Z971,Z1811,(R u120 Z2691 120)⟩,⟨⟨Z473,Z4020,Z473,Z473⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨⟨Z596,Z4102,Z596,Z596⟩,(R (R Z1391 u92 92) u123 123),Z2258,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,Z809,Z1630,(R u114 Z2574 114)⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,(R Z1011 u28 28),Z1849,(R u114 Z2796 114)⟩,⟨⟨(R u106 Z503 106),Z4040,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1196,Z2046,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,Z1511,(R u110 (R u101 Z2311 101) 110),Z3514⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,Z829,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z336,Z3963,Z336,Z336⟩,(R u21 Z1049 21),(R u101 Z1894 101),Z2851⟩,⟨⟨Z532,Z4060,Z532,Z532⟩,Z1225,(R u121 Z2102 121),Z3283⟩,⟨⟨Z699,Z4161,Z699,Z699⟩,Z1539,(R u110 Z2379 110),Z3574⟩⟩,⟨⟨⟨Z158,Z3902,Z158,Z158⟩,(R u114 Z929 114),Z1771,Z2667⟩,⟨⟨(R u1 Z417 1),Z3983,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1105 85),(R u110 (R u101 Z1939 101) 110),(R u121 Z2941 121)⟩,⟨⟨Z556,Z4080,Z556,Z556⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2196 u41 41) u59 59),Z3351⟩,⟨Z769,Z1560,Z2412,Z3639⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,Z790,Z1596,Z2444⟩,⟨⟨Z185,Z3927,Z185,Z185⟩,Z981,Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z488,Z4025,Z488,Z488⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨⟨Z609,Z4108,Z609,Z609⟩,(R u85 Z1478 85),(R u106 Z2262 106),Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,Z813,Z1635,(R u114 Z2586 114)⟩,⟨⟨(R Z298 u69 69),Z3947,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1016,Z1865,Z2823⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,Z1213,Z2050,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z657,Z4139,Z657,Z657⟩,Z1515,(R u110 Z2358 110),Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,Z894,Z1712,Z2627⟩,⟨⟨(R Z352 u69 69),Z3967,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R u120 Z2888 120)⟩,⟨⟨Z541,Z4065,Z541,Z541⟩,Z1229,(R u106 Z2145 106),Z3321⟩,⟨(R u110 Z707 110),Z1543,Z2386,Z3579⟩⟩,⟨⟨⟨Z162,Z3906,Z162,Z162⟩,Z943,Z1782,(R u114 Z2677 114)⟩,⟨⟨(R u65 Z443 65),Z3990,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z560,Z4086,Z560,Z560⟩,Z1341,(R Z2219 u123 123),Z3388⟩,⟨Z774,Z1566,Z2416,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R u1 Z10 1),(R u1 Z10 1)⟩,Z779,Z1582,Z2424⟩,⟨⟨Z174,Z3915,Z174,Z174⟩,Z956,Z1798,Z2682⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨(R Z586 u28 28),Z4093,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u106 Z2251 106),Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,Z795,Z1601,(R (R Z2461 u44 44) u46 46)⟩,⟨⟨Z191,Z3934,Z191,Z191⟩,(R Z988 u81 81),(R Z1839 u44 44),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R u85 Z1170 85),Z2026,(R u110 Z3204 110)⟩,⟨⟨(R Z616 u92 92),Z4124,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u85 Z1490 85),Z2267,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,Z820,(R (R Z1655 u92 92) u128 128),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z323 u5 5),Z3954,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1034,Z1870,(R u120 Z2838 120)⟩,⟨⟨Z518,Z4051,Z518,Z518⟩,(R u120 Z1218 120),Z2055,Z3268⟩,⟨⟨(R Z670 u69 69),Z4152,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1527,(R u110 (R u106 Z2368 106) 110),Z3545⟩⟩,⟨⟨⟨Z146,Z3886,Z146,Z146⟩,(R u114 Z922 114),(R u114 (R u106 Z1752 106) 114),(R Z2644 u123 123)⟩,⟨⟨Z402,Z3974,Z402,Z402⟩,Z1076,(R u37 Z1909 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z546,Z4072,Z546,Z546⟩,(R u121 Z1277 121),(R (R u106 Z2167 106) u122 122),Z3328⟩,⟨Z747,Z1551,Z2391,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,Z783,Z1586,Z2428⟩,⟨⟨Z178,Z3919,Z178,Z178⟩,Z968,Z1808,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z465,Z4017,Z465,Z465⟩,(R u21 Z1141 21),(R u101 Z1987 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4099,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1384,Z2255,Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,Z805,(R Z1627 u28 28),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R Z270 u5 5),Z3939,(R Z270 u5 5),(R Z270 u5 5)⟩,Z999,(R Z1844 u44 44),(R u120 Z2793 120)⟩,⟨⟨(R u106 Z500 106),Z4036,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1187,(R u120 Z2043 120),Z3221⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,Z1501,(R u110 (R u101 Z2304 101) 110),Z3509⟩⟩,⟨⟨⟨Z113,Z3864,Z113,Z113⟩,Z824,Z1659,Z2613⟩,⟨⟨Z333,Z3959,Z333,Z333⟩,(R Z1039 u92 92),(R u101 Z1890 101),(R u120 Z2842 120)⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,Z1222,(R u121 (R u106 Z2093 106) 121),Z3276⟩,⟨⟨(R Z694 u46 46),Z4158,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1533,(R u110 (R u106 Z2373 106) 110),Z3566⟩⟩,⟨⟨⟨Z152,Z3898,Z152,Z152⟩,Z926,(R u114 (R u106 Z1758 106) 114),Z2655⟩,⟨⟨Z406,Z3979,Z406,Z406⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z551,Z4077,Z551,Z551⟩,Z1319,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3339⟩,⟨Z756,Z1557,Z2401,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,Z787,Z1591,Z2432⟩,⟨⟨Z182,Z3924,Z182,Z182⟩,Z972,Z1812,(R u120 Z2692 120)⟩,⟨⟨Z476,Z4021,Z476,Z476⟩,Z1154,(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨⟨Z598,Z4104,Z598,Z598⟩,(R (R Z1392 u92 92) u123 123),Z2259,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,Z810,(R Z1631 u28 28),(R u114 Z2579 114)⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,(R Z1013 u28 28),Z1853,(R u114 Z2797 114)⟩,⟨⟨(R u106 Z504 106),Z4041,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1199,(R u120 Z2047 120),(R Z3236 u59 59)⟩,⟨⟨Z647,Z4135,Z647,Z647⟩,Z1512,(R u101 Z2316 101),Z3515⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59)⟩,⟨⟨Z343,Z3964,Z343,Z343⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z2852⟩,⟨⟨Z534,Z4062,Z534,Z534⟩,(R u120 Z1226 120),(R u121 Z2106 121),Z3317⟩,⟨⟨Z700,Z4165,Z700,Z700⟩,Z1540,Z2382,Z3575⟩⟩,⟨⟨⟨Z159,Z3903,Z159,Z159⟩,(R Z930 u81 81),Z1773,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R u65 Z434 65),Z3985,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1106 85),(R u110 (R u101 Z1940 101) 110),(R u121 Z2942 121)⟩,⟨⟨Z557,Z4083,Z557,Z557⟩,(R (R Z1338 u92 92) u122 122),Z2203,Z3352⟩,⟨Z771,Z1561,Z2413,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,Z791,Z1597,(R (R Z2456 u44 44) u46 46)⟩,⟨⟨Z186,Z3928,Z186,Z186⟩,Z982,Z1818,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u106 Z489 106),Z4027,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1166 85),Z2009,Z3155⟩,⟨⟨(R Z612 u92 92),Z4109,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1481 85),(R u106 Z2263 106),Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,Z814,Z1640,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z300,Z3948,Z300,Z300⟩,Z1018,Z1866,Z2824⟩,⟨⟨Z513,Z4047,Z513,Z513⟩,Z1214,(R u120 Z2051 120),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z660,Z4140,Z660,Z660⟩,Z1516,(R u110 (R u106 Z2361 106) 110),Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,Z897,Z1725,Z2630⟩,⟨⟨Z363,Z3968,Z363,Z363⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120)⟩,⟨⟨Z542,Z4066,Z542,Z542⟩,(R u121 Z1265 121),(R u110 (R u106 Z2154 106) 110),Z3322⟩,⟨(R u110 Z713 110),Z1544,Z2387,Z3602⟩⟩,⟨⟨⟨Z163,Z3908,Z163,Z163⟩,Z944,Z1785,(R u120 Z2678 120)⟩,⟨⟨(R u65 Z446 65),Z3993,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z564,Z4089,Z564,Z564⟩,Z1358,(R Z2220 u123 123),Z3399⟩,⟨Z775,Z1571,Z2417,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3668,(R u1 Z11 1),(R u1 Z11 1)⟩,Z780,Z1583,Z2425⟩,⟨⟨Z175,Z3916,Z175,Z175⟩,Z957,Z1799,Z2683⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z587 u44 44),Z4094,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2252 106),Z3432⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,Z796,Z1603,(R u110 Z2465 110)⟩,⟨⟨Z247,Z3935,Z247,Z247⟩,Z989,(R Z1840 u44 44),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z497,Z4033,Z497,Z497⟩,(R u85 Z1171 85),Z2029,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z617 u92 92),Z4126,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1493 85),Z2268,Z3501⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,Z821,(R Z1656 u128 128),Z2594⟩,⟨⟨(R Z326 u5 5),Z3955,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1036 u92 92),(R u37 Z1878 37),(R u120 Z2839 120)⟩,⟨⟨Z519,Z4052,Z519,Z519⟩,Z1219,(R u120 Z2056 120),Z3270⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1529,(R u110 Z2369 110),Z3546⟩⟩,⟨⟨⟨Z149,Z3895,Z149,Z149⟩,Z923,(R u106 Z1753 106),(R Z2645 u123 123)⟩,⟨⟨Z403,Z3975,Z403,Z403⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u120 Z2908 120)⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,(R Z1282 u81 81),Z2170,Z3333⟩,⟨Z748,Z1553,Z2392,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,Z784,Z1587,Z2429⟩,⟨⟨Z179,Z3920,Z179,Z179⟩,Z969,Z1809,(R u114 Z2689 114)⟩,⟨⟨Z470,Z4018,Z470,Z470⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4100,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1389 u92 92) u123 123),Z2256,Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,Z806,(R Z1628 u28 28),(R u114 Z2570 114)⟩,⟨⟨Z284,Z3940,Z284,Z284⟩,Z1008,Z1845,(R u120 Z2794 120)⟩,⟨⟨(R u106 Z501 106),Z4037,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1190,Z2044,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,Z1503,(R u110 (R u101 Z2307 101) 110),Z3510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,Z825,(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,(R Z1040 u92 92),(R u101 Z1891 101),Z2849⟩,⟨⟨Z528,Z4058,Z528,Z528⟩,(R u120 Z1223 120),(R u121 (R u106 Z2096 106) 121),Z3277⟩,⟨⟨(R Z695 u46 46),Z4159,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1537,(R u110 (R u106 Z2374 106) 110),Z3570⟩⟩,⟨⟨⟨Z155,Z3900,Z155,Z155⟩,(R u114 Z927 114),Z1765,Z2656⟩,⟨⟨(R u1 Z408 1),Z3980,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u110 (R u101 Z1936 101) 110),(R u121 Z2939 121)⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,Z1331,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3341⟩,⟨Z764,Z1558,Z2409,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z788,Z1592,Z2433⟩,⟨⟨Z183,Z3925,Z183,Z183⟩,Z979,Z1813,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z484 u42 42),Z4022,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R u121 Z3143 121)⟩,⟨⟨Z600,Z4105,Z600,Z600⟩,(R Z1393 u123 123),(R u106 Z2260 106),Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,(R Z1632 u28 28),(R u114 Z2580 114)⟩,⟨⟨Z289,Z3945,Z289,Z289⟩,(R Z1014 u28 28),Z1855,(R u114 Z2798 114)⟩,⟨⟨(R u106 Z505 106),Z4043,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1205 u56 56),Z2048,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z648,Z4136,Z648,Z648⟩,Z1513,(R u101 Z2317 101),Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z344,Z3965,Z344,Z344⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z2858⟩,⟨⟨Z538,Z4063,Z538,Z538⟩,(R u120 Z1227 120),(R u121 Z2109 121),Z3318⟩,⟨⟨Z705,Z4166,Z705,Z705⟩,Z1541,Z2383,Z3577⟩⟩,⟨⟨⟨Z160,Z3904,Z160,Z160⟩,Z936,Z1774,(R u114 Z2675 114)⟩,⟨⟨(R u65 Z437 65),Z3987,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z558,Z4084,Z558,Z558⟩,(R Z1339 u122 122),Z2205,Z3372⟩,⟨Z772,Z1562,Z2414,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,Z792,Z1598,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z187,Z3930,Z187,Z187⟩,(R Z983 u81 81),Z1824,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,(R u85 Z1167 85),Z2011,Z3158⟩,⟨⟨Z613,Z4111,Z613,Z613⟩,(R u85 Z1482 85),(R u106 Z2264 106),Z3467⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,Z815,Z1646,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z305,Z3949,Z305,Z305⟩,Z1021,Z1867,(R Z2829 u56 56)⟩,⟨⟨Z515,Z4048,Z515,Z515⟩,(R u120 Z1215 120),Z2052,(R Z3263 u123 123)⟩,⟨⟨(R Z666 u69 69),Z4148,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1517,(R u110 (R u106 Z2362 106) 110),Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z908 u50 50),(R (R Z1737 u42 42) u50 50),Z2639⟩,⟨⟨Z375,Z3969,Z375,Z375⟩,(R u85 Z1068 85),Z1905,(R u120 Z2898 120)⟩,⟨⟨Z543,Z4067,Z543,Z543⟩,(R u121 Z1268 121),(R u110 (R u106 Z2156 106) 110),Z3323⟩,⟨(R u110 Z715 110),Z1545,Z2388,Z3613⟩⟩,⟨⟨⟨Z164,Z3909,Z164,Z164⟩,Z945,Z1788,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z447 65),Z3997,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z565,Z4090,Z565,Z565⟩,(R (R Z1362 u25 25) u28 28),(R Z2221 u123 123),Z3415⟩,⟨Z776,Z1572,Z2418,Z3658⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
