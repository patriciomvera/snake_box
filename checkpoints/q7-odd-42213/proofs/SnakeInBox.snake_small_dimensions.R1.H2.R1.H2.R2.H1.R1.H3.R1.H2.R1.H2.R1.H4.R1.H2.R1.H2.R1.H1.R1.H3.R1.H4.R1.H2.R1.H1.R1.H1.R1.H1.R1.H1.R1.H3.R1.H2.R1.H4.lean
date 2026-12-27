import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2518463 : Store4 := (node (node (node (node (node (lf 155653) (lf 95119098552453) (lf 15101305037) (lf 86871887822876)) (node (lf 112710479126669) (lf 106114751783057) (lf 876643) (lf 15435874371)) (node (lf 87421443301511) (lf 4228309023) (lf 3244301) (lf 87421443301511)) (node (lf 86441664369572614550765582) (lf 7449862223) (lf 3293515) (lf 86441664369572614550765582))) (node (node (lf 4630683653) (lf 127005875298439) (lf 6376087583) (lf 123155906297886)) (node (lf 82209907429036952849055752) (lf 3959873587) (lf 132507192058031) (lf 15033368672)) (node (lf 18143619768341) (lf 1441187618913386528) (lf 3490077) (lf 18143619768341)) (node (lf 53328528793625) (lf 6510223377) (lf 3408225) (lf 53328528793625))) (node (node (lf 13355786375) (lf 3288703013) (lf 53332555735073) (lf 11275108392)) (node (lf 29139004465171) (lf 104465886920854) (lf 8389615707) (lf 29139004465171)) (node (lf 50029859676187) (lf 5839118407) (lf 3260715) (lf 50029859676187)) (node (lf 88521357631641) (lf 1540278906820018198) (lf 3359091) (lf 88521357631641))) (node (node (lf 92918464454791) (lf 12819243183) (lf 61029808136231) (lf 12214796342)) (node (lf 17044108140551) (lf 33538661785629) (lf 17248944320) (lf 17044108140551)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 3326271) (lf 85837127663781805736280084)) (node (lf 106113677861009) (lf 14967070875) (lf 3539325) (lf 106113677861009)))) (node (node (node (lf 1204357) (lf 30239321546759) (lf 1008927827197264028) (lf 123155772080156)) (node (lf 43432789811215) (lf 97318390276241) (lf 68727060930661) (lf 1597560)) (node (lf 118207768879239) (lf 106115691405471) (lf 3490067) (lf 118207768879239)) (node (lf 122606218043535) (lf 14027448463) (lf 3277139) (lf 122606218043535))) (node (node (lf 11074084997) (lf 96768366002340) (lf 123710025195735) (lf 131951999451166)) (node (lf 7674638256168252850312) (lf 1387137825643986964) (lf 7584210993) (lf 16107044964)) (node (lf 1261021641035644936) (lf 9445602264933595480224) (lf 3522847) (lf 1261021641035644936)) (node (lf 18143888220177) (lf 132505178595473) (lf 3539297) (lf 18143888220177))) (node (node (lf 13355901063) (lf 7315365933) (lf 1585320401457250336) (lf 819252)) (node (lf 10182728842672787832836) (lf 12685107355) (lf 1711436586065690716) (lf 10182728842672787832836)) (node (lf 87421711769747) (lf 127008023109831) (lf 3375413) (lf 87421711769747)) (node (lf 88521357598865) (lf 118761685827734) (lf 3408249) (lf 88521357598865))) (node (node (lf 92919001325701) (lf 8781505959783715618958) (lf 843877) (lf 123158187999296)) (node (lf 47830433718279) (lf 106115557073053) (lf 3195139) (lf 47830433718279)) (node (lf 121508719730829) (lf 7315628109) (lf 3440961) (lf 121508719730829)) (node (lf 303139) (lf 53332555816989) (lf 3441023) (lf 303139)))) (node (node (node (lf 1597575) (lf 88859811084653856798556166) (lf 53332690001999) (lf 10469965852)) (node (lf 96217938927759) (lf 132503030833297) (lf 110016382146554406048989228) (lf 126458199326806)) (node (lf 118209782145171) (lf 105015911309471) (lf 3375385) (lf 118209782145171)) (node (lf 8191210140627843072142) (lf 14966972559) (lf 3490135) (lf 8191210140627843072142))) (node (node (lf 1105927) (lf 483373) (lf 123710025097375) (lf 14362632278)) (node (lf 1812127763) (lf 1396149973036711974) (lf 1153054011731607728) (lf 15436021862)) (node (lf 720660063086346376) (lf 680003) (lf 3227941) (lf 720660063086346376)) (node (lf 53328528777233) (lf 132506252353681) (lf 3244397) (lf 53328528777233))) (node (node (lf 1677795335) (lf 15906218125) (lf 9445746397716005191840) (lf 12214362166)) (node (lf 86321931657349) (lf 68723839311931) (lf 1711436585126035516) (lf 86321931657349)) (node (lf 981886983952621714) (lf 1477224662940811272) (lf 3522869) (lf 981886983952621714)) (node (lf 123705863954577) (lf 123709622509721) (lf 3539321) (lf 123705863954577))) (node (node (lf 756688309476966532) (lf 35737416605737) (lf 925797) (lf 131954281152576)) (node (lf 47830836371463) (lf 4362592315) (lf 3293443) (lf 47830836371463)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 3547567) (lf 8117414157133615890572)) (node (lf 1368227) (lf 68725987057693) (lf 86871082516496) (lf 1368227)))) (node (node (node (lf 1089541) (lf 127005875314855) (lf 53332689936415) (lf 105563719991326)) (node (lf 927837190414786694) (lf 132504104607889) (lf 7449927759) (lf 14362312790)) (node (lf 118209782145159) (lf 1441187619047702576) (lf 3522841) (lf 118209782145159)) (node (lf 18144022470673) (lf 6510223439) (lf 3293533) (lf 18144022470673))) (node (node (lf 4765048839) (lf 1532077) (lf 1008928926708908190) (lf 16107462768)) (node (lf 84672462880915) (lf 104465886920854) (lf 679987) (lf 16107110512)) (node (lf 972865490711134344) (lf 1613893) (lf 3309863) (lf 972865490711134344)) (node (lf 53330676293657) (lf 120960776175764) (lf 3285391) (lf 53330676293657))) (node (node (lf 1677860873) (lf 7449468967) (lf 106993846205060452603936802) (lf 12214632502)) (node (lf 1237015) (lf 35738221977629) (lf 210014103650366) (lf 1237015)) (node (lf 51131384569883) (lf 1794253) (lf 3506487) (lf 51131384569883)) (node (lf 123705863938201) (lf 6241869907) (lf 3391869) (lf 123705863938201))) (node (node (lf 86321394720901) (lf 62126769446929) (lf 925737) (lf 14362894422)) (node (lf 84023517546408279781031942) (lf 4362592287) (lf 3449251) (lf 84023517546408279781031942)) (node (lf 52228882915351) (lf 6376005711) (lf 3162443) (lf 52228882915351)) (node (lf 55528894308389) (lf 12839492372788972978204) (lf 9664692240) (lf 55528894308389))))) (node (node (node (node (lf 155655) (lf 94569074278532) (lf 15101304989) (lf 10469408796)) (node (lf 112710479093893) (lf 132504104607919) (lf 1007723) (lf 1597547)) (node (lf 100615985504407) (lf 4228243487) (lf 3211535) (lf 100615985504407)) (node (lf 86441664369572064459407374) (lf 7449731087) (lf 3342667) (lf 86441664369572064459407374))) (node (node (lf 4630814725) (lf 1384489) (lf 6376054863) (lf 10604019742)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 1076488969238724782) (lf 15435874404)) (node (lf 10330320810210796666888) (lf 869299194305052832) (lf 3522845) (lf 10330320810210796666888)) (node (lf 35736342749201) (lf 62128917192721) (lf 3440993) (lf 35736342749201))) (node (node (lf 11208351879) (lf 4094042157) (lf 1585320401457348688) (lf 11275165736)) (node (lf 29139004497941) (lf 4228358203) (lf 8389615675) (lf 29139004497941)) (node (lf 10404368998033204142098) (lf 6912925767) (lf 3309867) (lf 10404368998033204142098)) (node (lf 88521357631633) (lf 1540282755446259734) (lf 3391859) (lf 88521357631633))) (node (node (lf 92919001325703) (lf 12819226791) (lf 130857387475110) (lf 12214829110)) (node (lf 30238650343447) (lf 68723570810925) (lf 17248813248) (lf 30238650343447)) (node (lf 85837127663781805736230924) (lf 7315529805) (lf 3350935) (lf 85837127663781805736230924)) (node (lf 123705863905425) (lf 122060556427418) (lf 3359103) (lf 123705863905425)))) (node (node (node (lf 1335429) (lf 56628540153895) (lf 1826911) (lf 10469802012)) (node (lf 9961593105864873598982) (lf 132503030833321) (lf 68726792429645) (lf 1015875)) (node (lf 118209782161559) (lf 106115691372719) (lf 3178773) (lf 118209782161559)) (node (lf 7010483411371519295630) (lf 14966972615) (lf 3359063) (lf 7010483411371519295630))) (node (node (lf 13221568645) (lf 96768366002312) (lf 123710025195679) (lf 10604183582)) (node (lf 7674638256168252833928) (lf 11363464594523139899412) (lf 1153054011731837104) (lf 983140)) (node (lf 1261025489527685128) (lf 1153027620231053472) (lf 3293473) (lf 1261025489527685128)) (node (lf 35736342732825) (lf 132506252353741) (lf 3162467) (lf 35736342732825))) (node (node (lf 13356032135) (lf 12684992677) (lf 1585320401323032608) (lf 876596)) (node (lf 86321931657363) (lf 12819325083) (lf 1711436586065690684) (lf 86321931657363)) (node (lf 102815008792731) (lf 127008023044231) (lf 3391797) (lf 102815008792731)) (node (lf 106113677910169) (lf 122060220711062) (lf 3424633) (lf 106113677910169))) (node (node (lf 92919001391241) (lf 1450033) (lf 925799) (lf 12885721152)) (node (lf 47832447000599) (lf 105565801365676) (lf 3227907) (lf 47832447000599)) (node (lf 8117288054694580748428) (lf 7315496973) (lf 3473729) (lf 8117288054694580748428)) (node (lf 319523) (lf 68725718605853) (lf 3506559) (lf 319523)))) (node (node (node (lf 1335443) (lf 100617059377319) (lf 6510338135) (lf 10469998620)) (node (lf 113810124972175) (lf 106114751733905) (lf 132507057627309) (lf 14362173526)) (node (lf 100615985488007) (lf 105015642808479) (lf 3408153) (lf 100615985488007)) (node (lf 8191210140077751713934) (lf 16040714383) (lf 3539287) (lf 8191210140077751713934))) (node (node (lf 1543577607) (lf 483375) (lf 122610245099679) (lf 819235)) (node (lf 82814444134824463330082835) (lf 1396149973036711958) (lf 1153054011597390000) (lf 983147)) (node (lf 7969714099905612644488) (lf 811075) (lf 3309861) (lf 7969714099905612644488)) (node (lf 53330676293661) (lf 6107619411) (lf 3309933) (lf 53330676293661))) (node (node (lf 1140924421) (lf 4228259887) (lf 9445746397716005126304) (lf 13087719478)) (node (lf 10537345173) (lf 33539064504349) (lf 210014909087838) (lf 10537345173)) (node (lf 1286173) (lf 745551) (lf 3359031) (lf 1286173)) (node (lf 123708011454623) (lf 15101272217) (lf 3187075) (lf 123708011454623))) (node (node (lf 1155085) (lf 35737416605713) (lf 991333) (lf 12885884992)) (node (lf 47832447049751) (lf 35738356211743) (lf 3326211) (lf 47832447049751)) (node (lf 1302559) (lf 8707854109071898083468) (lf 3375433) (lf 1302559)) (node (lf 1351717) (lf 68725718491165) (lf 100065222246416) (lf 1351717)))) (node (node (node (lf 2483101701) (lf 127004935774343) (lf 6510338079) (lf 10603749406)) (node (lf 927837191354310790) (lf 3691421747) (lf 7449927727) (lf 15033204832)) (node (lf 6715326495144419672198) (lf 1441187619047702560) (lf 3195163) (lf 6715326495144419672198)) (node (lf 35736342749213) (lf 6510223437) (lf 3342685) (lf 35736342749213))) (node (node (lf 9597689991) (lf 1925293) (lf 1843297) (lf 983075)) (node (lf 1220629) (lf 12752183462) (lf 1666398938913718322) (lf 16107143280)) (node (lf 972865490711117960) (lf 13758931077) (lf 3162411) (lf 972865490711117960)) (node (lf 53330676293649) (lf 1761367) (lf 3309935) (lf 53330676293649))) (node (node (lf 2751602697) (lf 4228243471) (lf 7315693637) (lf 126456051843126)) (node (lf 17044108140563) (lf 68723839311925) (lf 1720442135247568958) (lf 17044108140563)) (node (lf 51129505521685) (lf 1794255) (lf 3522871) (lf 51129505521685)) (node (lf 106113677893777) (lf 6376087635) (lf 3416479) (lf 106113677893777))) (node (node (lf 95117487743109) (lf 91882494582086001678942224) (lf 991273) (lf 15033172035)) (node (lf 87421443301523) (lf 4228341815) (lf 3514795) (lf 87421443301523)) (node (lf 34636696838159) (lf 7449747535) (lf 3195211) (lf 34636696838159)) (node (lf 55528894341157) (lf 15101305051) (lf 100065759117336) (lf 55528894341157))))) (node (node (node (node (lf 9518817198302440767492) (lf 1368103) (lf 123709890863261) (lf 100066027552796)) (node (lf 112711552966797) (lf 132503030849681) (lf 1958123) (lf 16107724912)) (node (lf 118208171548823) (lf 96111964126363120197550110) (lf 3457297) (lf 118208171548823)) (node (lf 88521357615255) (lf 14027448519) (lf 3162451) (lf 88521357615255))) (node (node (lf 9463472261) (lf 26940786663461) (lf 6376054815) (lf 126454441230366)) (node (lf 7674566190327676371080) (lf 1387141674136125476) (lf 1974385) (lf 876644)) (node (lf 10330320810210796666888) (lf 1153027620231151792) (lf 3359007) (lf 10330320810210796666888)) (node (lf 53328528793617) (lf 132506252353743) (lf 3490145) (lf 53328528793617))) (node (node (lf 13355835527) (lf 7315267629) (lf 1585320401457348640) (lf 11275272232)) (node (lf 29138736029701) (lf 94905178124558541550665754) (lf 1007707) (lf 29138736029701)) (node (lf 10404369013426501156891) (lf 5839052807) (lf 3326251) (lf 10404369013426501156891)) (node (lf 106113677910173) (lf 122060287959238) (lf 3252619) (lf 106113677910173))) (node (node (lf 84122371432581) (lf 11745419407) (lf 15503769766) (lf 12885450816)) (node (lf 47830836387863) (lf 68723570810909) (lf 3162371) (lf 47830836387863)) (node (lf 103914654638235) (lf 6241755205) (lf 3375425) (lf 103914654638235)) (node (lf 123708011454617) (lf 1810525) (lf 3383707) (lf 123708011454617)))) (node (node (node (lf 1597573) (lf 56628540203047) (lf 53332690034775) (lf 126454307012636)) (node (lf 87420906365063) (lf 106114751766673) (lf 68726792429613) (lf 123159664394326)) (node (lf 100615985488019) (lf 106115691372703) (lf 3326229) (lf 100615985488019)) (node (lf 8191210140627843104918) (lf 16040714439) (lf 3408215) (lf 8191210140627843104918))) (node (node (lf 11074117765) (lf 96768365985928) (lf 123710025162959) (lf 10604216350)) (node (lf 1204243) (lf 1387141674136010772) (lf 1085498367919390896) (lf 1015908)) (node (lf 1261025489527668744) (lf 1153027620096835744) (lf 3178789) (lf 1261025489527668744)) (node (lf 53328528777241) (lf 123709085556881) (lf 3228003) (lf 53328528777241))) (node (node (lf 7305658333200028598407) (lf 12684992653) (lf 9445746397716005191888) (lf 983092)) (node (lf 10268876947) (lf 1548349) (lf 1711436586065559612) (lf 10268876947)) (node (lf 120407194837147) (lf 963883583311200390) (lf 3424565) (lf 120407194837147)) (node (lf 123705863954585) (lf 15101272279) (lf 3449251) (lf 123705863954585))) (node (node (lf 684626317392527492) (lf 35737416622121) (lf 991335) (lf 126456722931776)) (node (lf 47830836371475) (lf 103916332482716) (lf 3252619) (lf 47830836371475)) (node (lf 8117414157133615939732) (lf 14027432133) (lf 3506497) (lf 8117414157133615939732)) (node (lf 811043) (lf 68725987057741) (lf 3539327) (lf 811043)))) (node (node (node (lf 1597587) (lf 127005338443943) (lf 53332690001951) (lf 10940039198)) (node (lf 96217938911367) (lf 132504104607913) (lf 1957999) (lf 131955757547606)) (node (lf 118208171532423) (lf 860289795624386718) (lf 3424537) (lf 118208171532423)) (node (lf 1318945) (lf 8781650092566125265038) (lf 3178845) (lf 1318945))) (node (node (lf 1543626759) (lf 10994736881380318609442) (lf 122609976598687) (lf 1335396)) (node (lf 10134659219) (lf 1396146124410372118) (lf 1007699) (lf 1925240)) (node (lf 972865490711134356) (lf 1614019) (lf 3211559) (lf 972865490711134356)) (node (lf 35736342700049) (lf 5839151123) (lf 3211631) (lf 35736342700049))) (node (node (lf 1677795333) (lf 7449485359) (lf 9445746397715736690848) (lf 117659958689846)) (node (lf 10268876933) (lf 68723570860085) (lf 210014909087806) (lf 10268876933)) (node (lf 33537319477275) (lf 12175328519692063703106) (lf 3408183) (lf 33537319477275)) (node (lf 88521223381137) (lf 123159866687640) (lf 3219847) (lf 88521223381137))) (node (node (lf 24740152582149) (lf 35737416572945) (lf 827433) (lf 12885917760)) (node (lf 47832446984199) (lf 4362592311) (lf 3350935) (lf 47832446984199)) (node (lf 34636831121435) (lf 1695823) (lf 3424585) (lf 34636831121435)) (node (lf 29140078370853) (lf 12839366271999406604316) (lf 126453501706256) (lf 29140078370853)))) (node (node (node (lf 1409392645) (lf 100617059360903) (lf 6376087639) (lf 13087522846)) (node (lf 82208726765350394861289480) (lf 3959857203) (lf 110620845065368920025317422) (lf 126458870415456)) (node (lf 7896026205551422750854) (lf 11806208975238779502624) (lf 3244315) (lf 7896026205551422750854)) (node (lf 53328528793629) (lf 5436448785) (lf 3318163) (lf 53328528793629))) (node (node (lf 10134560903) (lf 1053944579064430754) (lf 53332690051105) (lf 1335416)) (node (lf 15944596496403) (lf 12752183446) (lf 3080313) (lf 1015928)) (node (lf 1269787) (lf 112163408068740) (lf 3195179) (lf 1269787)) (node (lf 87045020344130017658339344) (lf 1540282755446358086) (lf 3342703) (lf 87045020344130017658339344))) (node (node (lf 2751668233) (lf 7449600047) (lf 1892455) (lf 12214689846)) (node (lf 30238247673875) (lf 68723839311917) (lf 141303419248833) (lf 30238247673875)) (node (lf 51131384602653) (lf 1053962173398220994) (lf 3391803) (lf 51131384602653)) (node (lf 123705863938193) (lf 6376087579) (lf 3441021) (lf 123705863938193))) (node (node (lf 112709673787525) (lf 106114751783081) (lf 893035) (lf 819267)) (node (lf 100615582834835) (lf 4228341791) (lf 3547567) (lf 100615582834835)) (node (lf 86441664369572614550798358) (lf 6375989319) (lf 3244363) (lf 86441664369572614550798358)) (node (lf 55528894275589) (lf 123709890977949) (lf 10201366552) (lf 55528894275589))))) (node (node (node (node (lf 1106053) (lf 30239724216359) (lf 14832738461) (lf 117658213859356)) (node (lf 25840603766799) (lf 106114751766697) (lf 1941613) (lf 983107)) (node (lf 100615582834823) (lf 106115691405495) (lf 3522833) (lf 100615582834823)) (node (lf 105014032031895) (lf 14966989007) (lf 3227987) (lf 105014032031895))) (node (node (lf 10000343173) (lf 792726454291169416) (lf 6375989279) (lf 10604077086)) (node (lf 7674638256168252850316) (lf 1387141674136125460) (lf 62129856946225) (lf 1925220)) (node (lf 1261025489527685140) (lf 1153027620231151776) (lf 3490079) (lf 1261025489527685140)) (node (lf 53330676293663) (lf 123709085573265) (lf 3514795) (lf 53330676293663))) (node (node (lf 11208417415) (lf 7315234853) (lf 12986944728738600452128) (lf 548916)) (node (lf 29139004465157) (lf 12819341499) (lf 1007675) (lf 29139004465157)) (node (lf 10404369013426366930962) (lf 56630687948871) (lf 3211569) (lf 10404369013426366930962)) (node (lf 123705863954589) (lf 122060287959190) (lf 3375481) (lf 123705863954589))) (node (node (lf 92918464454789) (lf 16040452239) (lf 130857387475110) (lf 117660629778496)) (node (lf 30238247673863) (lf 106115557187741) (lf 3187075) (lf 30238247673863)) (node (lf 103914386186381) (lf 7315497029) (lf 3408193) (lf 103914386186381)) (node (lf 123708011454609) (lf 68725987057755) (lf 3408255) (lf 123708011454609)))) (node (node (node (lf 1335431) (lf 56628540137479) (lf 6510338139) (lf 10469859356)) (node (lf 96216999387271) (lf 132504104607917) (lf 68726792233005) (lf 14362116182)) (node (lf 118208171532435) (lf 106115691307167) (lf 3277079) (lf 118208171532435)) (node (lf 8191210140627843104910) (lf 13893165199) (lf 3424599) (lf 8191210140627843104910))) (node (node (lf 13221601413) (lf 385069) (lf 123710025162911) (lf 12215148598)) (node (lf 1543675923) (lf 1499191) (lf 9445818464107209818288) (lf 15435915366)) (node (lf 119307280507017) (lf 581699) (lf 3195173) (lf 119307280507017)) (node (lf 35736342732817) (lf 132505178579089) (lf 3178861) (lf 35736342732817))) (node (node (lf 1122313) (lf 15906349229) (lf 8302034753247350751392) (lf 105565330604086)) (node (lf 10537312403) (lf 35738222026805) (lf 14020088513050138345532) (lf 10537312403)) (node (lf 837756402579759250) (lf 1035941177349128326) (lf 3506485) (lf 837756402579759250)) (node (lf 106113677910161) (lf 14564384921) (lf 3506553) (lf 106113677910161))) (node (node (lf 756683911430455428) (lf 35737416622097) (lf 843817) (lf 12885778496)) (node (lf 47832446984211) (lf 1564735) (lf 3260675) (lf 47832446984211)) (node (lf 8117414157133615939724) (lf 14832771277) (lf 3522881) (lf 8117414157133615939724)) (node (lf 1351843) (lf 53332555702301) (lf 85771570872336) (lf 1351843)))) (node (node (node (lf 873787397950718084) (lf 100616656707719) (lf 6510338127) (lf 100066161770526)) (node (lf 113811198828687) (lf 132503030800529) (lf 7584211023) (lf 14362280022)) (node (lf 118209782210711) (lf 1581121) (lf 3490073) (lf 118209782210711)) (node (lf 18144022470681) (lf 1712209) (lf 3277149) (lf 18144022470681))) (node (node (lf 2617434119) (lf 1433773) (lf 1008928926708973774) (lf 1335403)) (node (lf 10403111059) (lf 11437260579116744491030) (lf 1007667) (lf 1015915)) (node (lf 972861642219094152) (lf 1630403) (lf 3227943) (lf 972861642219094152)) (node (lf 53328528744465) (lf 12470404365078690807826) (lf 3244399) (lf 53328528744465))) (node (node (lf 2751537157) (lf 4228243495) (lf 9445746396616225063072) (lf 123157516910646)) (node (lf 10537312389) (lf 35738221977645) (lf 210014908956734) (lf 10537312389)) (node (lf 51129237069845) (lf 1695949) (lf 3424567) (lf 51129237069845)) (node (lf 106113677893785) (lf 6376104027) (lf 3375485) (lf 106113677893785))) (node (node (lf 9887797121271134789636) (lf 62126769446953) (lf 991345) (lf 14362001475)) (node (lf 84023517438318590189256710) (lf 4362592303) (lf 3416479) (lf 84023517438318590189256710)) (node (lf 34636696870935) (lf 5436465223) (lf 3490121) (lf 34636696870935)) (node (lf 29139809902597) (lf 105181121531399715726917660) (lf 9664659472) (lf 29139809902597)))) (node (node (node (lf 2483200005) (lf 127005875364007) (lf 52232909938719) (lf 117658348077086)) (node (lf 82209907356971112272592904) (lf 3557187603) (lf 132507192058063) (lf 15033262176)) (node (lf 1253401) (lf 1441187619047604256) (lf 3440925) (lf 1253401)) (node (lf 35736342749209) (lf 7584096337) (lf 3375457) (lf 35736342749209))) (node (node (lf 11208302727) (lf 1417261) (lf 53332689952801) (lf 105564391079976)) (node (lf 29138736029715) (lf 12282282134) (lf 1024123) (lf 29138736029715)) (node (lf 32437673631771) (lf 1630279) (lf 3244331) (lf 32437673631771)) (node (lf 87046201075363972919820304) (lf 1540282755446358038) (lf 3482023) (lf 87046201075363972919820304))) (node (node (lf 84122371432583) (lf 7449468943) (lf 7449927779) (lf 131953610063926)) (node (lf 47830433718291) (lf 68723839311901) (lf 17248944352) (lf 47830433718291)) (node (lf 33537050976269) (lf 1679437) (lf 3211583) (lf 33537050976269)) (node (lf 123708011454621) (lf 14967087323) (lf 3506557) (lf 123708011454621))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 909419) (lf 1597540)) (node (lf 118207768879251) (lf 4228309039) (lf 3383707) (lf 118207768879251)) (node (lf 86441664369572614550798350) (lf 7449731143) (lf 3260747) (lf 86441664369572614550798350)) (node (lf 88255274378863047984037892) (lf 14832853149) (lf 10201530392) (lf 88255274378863047984037892))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xef235fc3430779 0x168a1a3c3470822 0x135a2d1c5150b9a 0x1b0e18086c1897e) (w 0xf0a362c4b509ad 0x4ac28884ff0b16 0x162a364c4150d8f 0x17942a946cb8bca)) (q (w 0x49c15985110d9b 0x106c36146cf8536 0x1b4e2ed85d88da3 0x111426486d58b42) (w 0xbfc10382b08daf 0x14b429f81ff046a 0x139427584e709da 0xb240a846d9800a))) (q (q (w 0x14420a8c16b02e2 0xaca36dc3bf0d96 0x17a42ac84d7096e 0x163c2c884f909f6) (w 0x1b7e25c83be8dbb 0x3cc370c29b0565 0x1b962f285e28dc7 0x1b9e26684d70bae)) (q (w 0x5a374c4bf084a 0xa9a375c0fb0202 0x12e416c86ed8186 0xc24187823c8ddf) (w 0x1bc60e581388613 0x12f42f185e50b8d 0x18ac0e986728de7 0x173428f46f58d42)))) (q (q (q (w 0x176c2b3451f8a9a 0x1be62ea857a8def 0x4e40f281cb0c41 0x1bf62f2859e8df7) (w 0x1c0622486ff8bc6 0x170627f85c10975 0x159427f85e309ad 0x1c162e6854c8e07)) (q (w 0x186237dc6fb0cd1 0x4e437d81e5039a 0x1bee36685488c33 0x1c1e27c85cb0979) (w 0xef42c5c6fd0b15 0x16962d385a48dfb 0x1c2e22487098ada 0x134a386c6f70a95))) (q (q (w 0x10bc1e3470f897e 0x1c4e25a84d28e23 0x135a385c70b0641 0x1c5e25f871585ea) (w 0x15a238cc5e50ac9 0x1c6e18f87078e0e 0xc7a28dc5d50a35 0x1c762f184ff0aca)) (q (w 0x159238fc1d70c01 0x7040c547218d9a 0x1c9614d82a88e47 0x160227dc4fb0a41) (w 0x8d41aa85430b3a 0x1c9e17782bc8a43 0x151611a84f50a89 0x1ca62a585db0b91))))) (q (q (q (q (w 0x111e22386ff0d85 0x5a395c5db0a95 0x178a344c63d0d12 0x1c7426c45e38e32) (w 0x1c762e685ca8e33 0x135a396c1d90265 0x12dc26b472f898a 0x150e2a182348e63)) (q (w 0x98e16382630629 0xefa1c6c38d0945 0x187400b44a38d8a 0x41408480ff0c2a) (w 0x19e4375861e8c2b 0x18ba30ac6150c62 0x8aa30ec1f1057e 0x1c8418d46eb852a))) (q (q (w 0x1c1638285dc8e43 0xfc417284cd054e 0x1772399c4bf0186 0x1c1426647358b9a) (w 0x1ce617a831a8e6f 0xa9c2a584f70ace 0xfc4266473b8536 0x12fc2ee84cc8e7b)) (q (w 0x133227cc54d09f2 0x12fc265454d897e 0xac436685d68bbb 0x1cfe25f82f5099a) (w 0xac2373c4bf0dcd 0x1c84158474185ea 0x1bdc2ec472185ea 0x4ea3a1c31b0def)))) (q (q (q (w 0xf8421b474581a2 0x6440c5838b07c3 0xfc439b82a48e8f 0xef23a4c4bf05ca) (w 0x1be42da474b8826 0x163a37cc49d06aa 0x15d22c7c5e90b9a 0x17342ab45758b9a)) (q (w 0x135c15885578bd2 0x14fc2e284ea8e9b 0x1764266474f800a 0x1b54266475189ee) (w 0xa923a9c44b0dab 0xa6c15847558536 0x1d6637f84d68eaf 0x110a279c4f509e5))) (q (q (w 0x1b4420d85eb0b4a 0x16462d3859089eb 0x12fc264475b8ab2 0x1d7e17a87568ebb) (w 0x11123b0c307064d 0xb3419446fd8dfa 0x1d96386831a8ec7 0xe7c2254767854e)) (q (w 0xd723b5c1b90ed3 0x12c425583850926 0x1b542224385866e 0x1dbe3ad83c28edb) (w 0xc8437bc6f70995 0x1d6c15a477185b6 0x3ac14d83c30eb7 0x1b2607286c88ee7)))))) (q (q (q (q (q (w 0x14622bbc5a70aed 0xba4184451989fa 0x1dd60e2832d0656 0x121d1c3a30891) (w 0x632275c4ed09d6 0x106c30f44ed8296 0x15142de47778826 0x12b624384ac8ef3)) (q (w 0x156a1b3c3670991 0x52c0b7455b89fa 0x13f627e855082df 0x8d22a8c74f0469) (w 0x15f41aa453f8a7e 0x1d3e0a683e28afb 0x1dee2a585db0a25 0x1df609685a30895))) (q (q (w 0x139627384e50009 0x1532273c0d90785 0x159c3bfc4f70bb2 0x68436447818e72) (w 0x14562e685148d93 0x104c37e45cd8ad2 0xd3619b834c8dfb 0x97424e82f10ef1)) (q (w 0xad23bcc4d309ae 0x12e41e047838536 0x1e1e02e812a8f0b 0xad23c4c0c50259) (w 0x5b227fc4ff0aa6 0x1fc05345538292 0xa9c25b84cc8f17 0x13dc2a585d90f1b)))) (q (q (q (w 0xf0c2c5844889ef 0x162e14880a68a97 0x1bf61f383b30df9 0x33c3c7c1490171) (w 0x193c10c863e8f23 0x133e25f84ce8c7f 0x1e362ef854f0f19 0x5b23c9c0d90261)) (q (w 0x65409d4795829a 0x1e660e081348f2f 0x176c2d0839f0885 0x1d9415245d98bb2) (w 0xb940ce876c8ecb 0x1e761cd84428f37 0x262175c2c905d5 0x9d4190409984ca))) (q (q (w 0x1e8625a83bc8f3f 0x135a37dc6fb054d 0x12aa3d1c42505f2 0xf0a1b8c4b106e2) (w 0x2a2255c343084a 0x50429044b18122 0x10b41e2413f827e 0x1e9621483c48283)) (q (w 0x8f23d3c1110d11 0xafa3d4c2e705d2 0x14823d5c0490096 0x1b0a3d6c4990936) (w 0xc2c3d447af884a 0x1d823d8c32b065a 0xa3c141823d0f52 0x102c22a47618f62))))) (q (q (q (q (w 0xcb414783088f67 0x10bc22a47b5864e 0x1ee6085861c8f6f 0x1eee1d2842d08a9) (w 0x1ef621483fd08a1 0x132a09fc087027d 0x9c09a47bf8912 0xa3418447c18272)) (q (w 0xaea3e1c327065a 0x1cd42e547c5843e 0x8f239ac4cd0b97 0xf341e347c7860e) (w 0x1f2e0a5816c8f93 0x123e6c04108c9 0x2440c844f389e6 0x1f4617c86e88f9f))) (q (q (w 0x47600480070239 0xc742b7c5710add 0xec4055431d8bda 0xb601681708fa7) (w 0x1f560e983090655 0xae23dcc2af0f71 0xc743d147d7861a 0x14a218ec2f9097e)) (q (w 0x12fc3d145298ae2 0x10e02180988fb3 0xcf204cc337069d 0x7bc1014335866a) (w 0xcf6242838c8407 0x8421a7c47d0921 0xcc41db41eb83d6 0xe3623f849c8423)))) (q (q (q (w 0x7fa1dbc48108b1 0x39425541ff83d2 0x8ee11d838488b3 0x1e6a1c2c1cf0f85) (w 0x11fc3d6448187e2 0x7a60f486d8890b 0x12248c4f10009 0x13bc002449d89d2)) (q (w 0x2ce28480b2800b 0x8d2255c53b0469 0x150411a44e98a7a 0xb162ae82c4846b) (w 0xd52277c57906a9 0x15fc1aa44f18af6 0x14ee2c083548a13 0x8421aac58306a9))) (q (q (w 0x1624108453d8b0e 0x8462c282108a83 0xeda2aec5ad076d 0x170c25d43b78b56) (w 0x14962f285248977 0x12ea162c5db0589 0x16fc28244bb8bb6 0x145e2d385168a0b)) (q (w 0x2ca293c5a70a4d 0x15c429140b38b4e 0x141e2b885068a47 0x13ba255c5d30955) (w 0x174c10844ef8ba6 0xede2e983b68423 0x1272297c5d50a5d 0x1754274449d8baa))))))) (q (q (q (q (q (q (w 0x13c62ea84f089d3 0x14da298c5c50a61 0x171429e45378b8a 0x15762e2855c8a7b) (w 0x8d2002c5b90009 0x16e428442358b72 0x14ae2ce852a8a13 0x12422b8c59d0b31)) (q (w 0x167429d44918b3a 0x15862b185608a77 0x5a286c5630a19 0xcdc00b45638d06) (w 0x15e633f8016866f 0x5a2bdc685002d 0x194c00b457f8cf2 0x5600a835c802f))) (q (q (w 0xd72006c00d06b9 0x18dc2b140118022 0xede0f683b686bb 0x15e20f6c1ed0ab9) (w 0x18e42bd455d8c6a 0x15e6318857e8ac7 0x154200bc62f002d 0x1a222a8c29f053a)) (q (w 0x1ad40068011002a 0x41c07e86888af7 0xbcc07982b28aff 0x17b42ad82b28b03) (w 0xa6c18087af0b07 0xd14275458581e6 0x161e1df83c3076a 0x188a2c0c29b0b01)))) (q (q (q (w 0x11cc32c458988e6 0xb6c16f86028b33 0x169e1d2844c8b3b 0x1ab22d5c4730c91) (w 0x4fc0c045ad88e6 0x4fe0c0808902fa 0xc9c140828d0f8d 0xa0411e4181865a)) (q (w 0x37427545b9851a 0x170e17783228b7f 0x2e22e2c40f0e5d 0x16e42fb45d3821e) (w 0x143a2eac63d0d6a 0x111207cc0f9000a 0xa8c15945db8dfe 0xfa420784448bcb))) (q (q (w 0xc0420d84d887d3 0x10d4219857a8c07 0x18be03f80a28c47 0x16fa17ec2fd09ad) (w 0x38c15945bf81ce 0x17b4294817c8c63 0x120c26586b68c6b 0x12fc3df463788fa)) (q (w 0x192626184cc8c73 0x194e08781150d11 0x135232cc1190f4d 0x136233cc25304aa) (w 0x174233fc25304aa 0xe642be46838a32 0x120c23f84d28d0b 0x1b6626384d68d5b))))) (q (q (q (q (w 0x105c224837b09a5 0x1e6e178831a8e5f 0xe323d3c1170581 0xea405347ad8b6e) (w 0xd241ca47bf8126 0x10d404983a9093e 0x14ec2d9834e872b 0x127e2de838c886b)) (q (w 0x150a168c2d10f35 0x1aaa3cdc26d04e2 0x15bc18d47c388ea 0x1c0e381831a8f8f) (w 0x1b422e6c5cd0259 0x70c05247db8aae 0xd6c04983a90812 0x10263a1854c86b7))) (q (q (w 0x1db22edc5db0d81 0x1f7620d8743897e 0x14ea37bc6f70635 0x15f23efc417081e) (w 0x48a3f0c417081e 0xa0c11e41238a2a 0x1b34159428f851e 0x1bfc26945158aca)) (q (w 0x24405347e3888a 0x23405147e5850a 0x2a401280a68fcf 0x1fa61b6857a804b) (w 0x11223f5c2730641 0xb6c26544198832 0x1fbe1d084488fdb 0xf9437447f1836e)))) (q (q (q (w 0x1fd608581348fe7 0x1c423fbc0410131 0x1f32388c3d1020a 0x1b2c1df47cd807e) (w 0x12d41df47f98b3e 0x1fe63fc84448ff7 0x12023fec10b078d 0x179a240c41b097e)) (q (w 0x1b9a3a8c4bf0ea2 0x62a373c3f105ca 0x42c1e447ff8122 0x200e1c580989003) (w 0x20160d384150891 0x201e06880650261 0x1dd2404c3430785 0x1112173c2e70b72))) (q (q (w 0x3a427947598eb2 0x15f41aa858701be 0xb9e17383849017 0xf9c20683b30ff1) (w 0x12fc37984d4870b 0x12f436685c68ff3 0xa9a406c29b0566 0xbd4159480f8536)) (q (w 0x204e25f84ba9023 0x1b7240ac0c3024d 0x172240bc41305ea 0xccc19884bd1026) (w 0x11cc33e48138536 0x1ce60d987388cfb 0x25c0c8481985b2 0x54604181509037)))))) (q (q (q (q (q (w 0x12f23bfc77f0b91 0x72c09a481d8b9e 0x206e218881a903f 0x11523bfc77f0979) (w 0xe2c1e44821874e 0x147c0b0438b878e 0xa6c318451f854e 0x208e28a831a8c63)) (q (w 0x18c213ac275063d 0x1241e346318602 0x149c2ac4049878a 0x209e08a83ca904b) (w 0x4aa023c0470791 0xcbc3a5482980b2 0x104c38b482b8662 0x20be1848322905b))) (q (q (w 0x191a418c1a10889 0x209415946479026 0x145c40e481382fa 0x20960cf831a903b) (w 0xc62383c7070641 0x79422a483385ea 0x204614d881088ab 0x1c0426c483581d6)) (q (w 0x20e604080aa906f 0x6cc18d483b875e 0x1a2c3238650907b 0xf7c21c46478d0e) (w 0x10e633e868687bf 0xc6a020c0411001 0x1b7c15a465185b6 0xda41eb83548cfb)))) (q (q (q (w 0xbec17f85208d17 0x3ac36f82b2907f 0x2052420c6cb0d9a 0x15441534815832e) (w 0x12fc172873c8aa3 0x210e17184cc8e7b 0x21161d081a50891 0xb8c152824709a1)) (q (w 0xf02268c6d30e56 0x156c36582b50072 0xf0607a85d10b8e 0x1b2203bc36b00ed) (w 0x4b21b5c05d0686 0x49a341c4bd0d06 0x11cc31946c9903a 0x20760cd831a8c67))) (q (q (w 0x211e1d881e30151 0x4e2389c713077d 0x1d6c1df48498082 0x212e2ab84d48eb7) (w 0x794195484d85ea 0x12fc20984d2909f 0x20be0e5882e90a3 0x18ea429c1a90259)) (q (w 0x104c22146338c66 0x21561c384568c77 0xfe242bc2f90635 0x4143cc43f986c2) (w 0x7b619981ec8f33 0x1a2a1dbc333076d 0xd5c1ad468b88fa 0x21660fe82a886b7))))) (q (q (q (q (w 0x19f636686cb0cf9 0xefa42dc0eb0251 0xa8c15a485d81be 0x79409d485f81de) (w 0x104c34b486187a6 0x1aee23b86ba90c7 0x11dc354c4730d51 0x219e239869a90cb)) (q (w 0x6c430048698d42 0x6942f7486b8be2 0x1142435c86b033a 0xf6c221485590aa) (w 0xf6c2a043d987b2 0x150639a84bc87b7 0xc6239ac1b50fd5 0x145617a829b0a2a))) (q (q (w 0xacc158803701ed 0x39420f83be81ef 0x11241b08444883f 0x1de6319877886c3) (w 0x1392242c6330909 0x18cc00244e58c66 0x1276319849c800b 0x13aa279c63309e5)) (q (w 0x18cc24844eb8c66 0x150e31985428923 0x151209fc633027d 0x18cc29f45458c66) (w 0x12ae31984aa8a7f 0x8d2274c63309d1 0x18cc2c342358c66 0x3e631980f88b0f)))) (q (q (q (w 0x1e6a290c6330a41 0x18cc2df479b8c66 0x1fae319880a8b7f 0x1542405c633107d) (w 0xe6429045518c66 0x209617c88248c67 0x1a5a41fc2db0a99 0x1a22436c5ff079e)) (q (w 0x1d9a437c0cb01a2 0xbe420d8731034e 0x124429c81ea90e3 0x5fc01a84f28a73) (w 0x31c0ab80c102fa 0x5f401a817e90e7 0x165443983f8806b 0xd841bd835509de))) (q (q (w 0x149423f84450892 0x1a1c2b685a50aca 0xc6c2b4871d097a 0x171436084d9034e) (w 0x5f643882f90836 0x5f41fcc7c70bd9 0x14ca0bec1a705f2 0x1d5a299c1ff0922)) (q (w 0x83424d82ff1096 0x126e08883c6841b 0x1c760f283d108ad 0x946128824f02e1) (w 0x13be277859507e9 0xa94153801f0a65 0x16e403d80a28a67 0xd041de459580ca)))))))) (q (q (q (q (q (q (q (w 0x3ac15947c78846 0x3941df484b8536 0xd2c4134871884a 0x21ce08582be904f) (w 0x2d609c80b50275 0x2182105c20b0ead 0x35409d487581aa 0x21e6075867c90ef)) (q (w 0x139a43dc0eb0785 0x12ea273c2c1067e 0x3bc1df487d876a 0x3fc066813690ff) (w 0x1b9439882b09103 0xac62e885c70ab6 0x220e16782d70a89 0x1b2c37286c50d7d))) (q (q (w 0x1c363868318910b 0x1fde1e487f70265 0x1212023c04b008d 0xe7c31d404b87ce) (w 0x221e0698134890b 0x160a2e6c5cd0641 0x222636e85838dbe 0x222e17a80eb0e2e)) (q (w 0xa92446c05f0271 0x11404c488f83f2 0x224e02a85be9123 0x1a9a43dc41310f5) (w 0xa92353c6b508e6 0x126426946b5853a 0xf342274895882e 0x16ba44bc403085e)))) (q (q (q (w 0x12443cd44ab8956 0x1e4608687908b5f 0x226629f820909d5 0x226e06f80e909e5) (w 0x227626182d50995 0xb12328c1b90ca1 0x13a429a489f853a 0xbc42a148a183d6)) (q (w 0xac1dc48a385ee 0x229e0178170914b 0x1482257c3b1095d 0xf940b648a986f6) (w 0x1d5c11282a49157 0x15bc2ad84fd0632 0x3dc002850e844b 0x3de0eb8886800b))) (q (q (w 0xfda287c37f0e1d 0x143a1fbc5090b2e 0x1234265437d86fa 0x7140ef8620891b) (w 0x143e17a84d48a13 0x11f424187ed0cdd 0xb5c0fd82ac8b2f 0x123616e848c83f7)) (q (w 0x8f2110c22108c9 0xafc183830b03e2 0x1ada443c6a7057a 0xbf23aec47d0eba) (w 0x13141aa42fd898e 0x1b6617d86d8898f 0x7e414d81f503d1 0x136046804c83d3))))) (q (q (q (q (w 0x22a35ac2d50d69 0xa742e0408b84b6 0x170614f84f284b7 0x1792059c0ef0165) (w 0x1a9c11e45e581de 0xc263538308847b 0x1ea23bac6a70ee9 0x1a9c3d847a98d4e)) (q (w 0x1ed635387b48f63 0x323eac6a70fa9 0x1a9c0c0400d8d4e 0x16e635385b88303) (w 0x52008c6a70021 0x1a9c14740158d4e 0x1d863538760851f 0x20ba173c6a705cd))) (q (q (w 0x1a9c2ca482f8d4e 0x1a9e08982b88b2b 0x142430481d30c01 0x1c7e0e5871e8a13) (w 0x150a456c4b70549 0x1332457c2cf05ae 0x7242f748b1915a 0x7542f845ef8382)) (q (w 0x5b22f7c5ef0c02 0x24405145f1816e 0xc4c188823c9167 0x22de183823c916b) (w 0x217c2f2825703d5 0x217e18588b68bcb 0x1d8245bc2470549 0x13b411e476189ba)))) (q (q (q (w 0x19e418c44ed916a 0x40c0e681348cf3 0x44c08686889173 0x22f602c85f69177) (w 0x22fe07d81010d11 0x15ea1fec3fd0af5 0x11a435848c18862 0x23160ed83229187)) (q (w 0x74c3ea824b0659 0x231e12c84d48fab 0x19e21fec40507f9 0x144094467985ee) (w 0x232e24a84629193 0xcda466c4a70fd9 0x61c0b647ab8f56 0x12ae255834e830f))) (q (q (w 0x115a467c3a50af5 0x5340b548d18756 0x232e19f88ca91a7 0xb02233c34d08cd) (w 0xbbc3b148d5916a 0xe8e0dd83a291af 0x7a20a3c1470305 0x1141a6418383ee)) (q (w 0x7a627e82ac808b 0x4a20c1c1830551 0x25411e434d8ef6 0x1aac23886b891b3) (w 0x236e23586b888e3 0xab246ec1f90d55 0x11bc35848df8ef6 0x238e23c86b891c3)))))) (q (q (q (q (q (w 0x15ea258c2850961 0x5b40b8814d010a 0x23962f18730810b 0xaf2473c2051195) (w 0x6ac2e648e9916a 0xa922e6c2d900ba 0x23943b348eb83ea 0x1cac39882a691cb)) (q (w 0xc642b285670dca 0xbd438682a691db 0x17c34448ef8536 0x254133846691e3) (w 0xf3c3fe4095812e 0x22061e78880812f 0x107a44bc1c7112d 0xa8c059441f8766))) (q (q (w 0xa8e0ef87608167 0x16520f7c1ef0fa9 0x99404a45958016 0x99600185e4812b) (w 0x4fa2f2c6ad0ef1 0xed4059413f8332 0x6660f085948167 0x23022cac05d10b5)) (q (w 0x1f3c27647618856 0x11a43554779916a 0x6ac09347cf8d62 0x13fe27f85108fab) (w 0x4d2460c1f70551 0x239418d486f90de 0x71c3b0845291cb 0x11ec239864091e7)))) (q (q (q (w 0xac447384d88c83 0x1b9436584130e96 0xcfc23242b18b8e 0x1a8a3a5c6cb0e96) (w 0x11b432d46a388da 0x1a8e23986a291eb 0x197a2fec4730bf9 0x1b6c09348f788ee)) (q (w 0x154236dc3b501be 0x7ee0fd82ad03fa 0xc6a0fec0e9077d 0x7c415f48f99146) (w 0x35c0b841f191d2 0xe1c05448e980f2 0x1fea1c3c0930322 0x8f23d1c7a3084a))) (q (q (w 0xbe4472426184c2 0x125427384628ff7 0x12d436284d305de 0x1b9436584130e96) (w 0xb4c170854289cf 0xb861b6833485a7 0x5161ee851b0289 0x1c4a19ac29d054d)) (q (w 0x1b2c37283c31196 0x5d40aa814486db 0xed40598535077e 0x154161853903d6) (w 0x49c407825700a2 0x1b2c42582b510b6 0x173c2ad851909fa 0xa6c25e85d10b8e))))) (q (q (q (q (w 0x2ce07582af0c8e 0x1c4a0a2c3b50a71 0x33c2a9415591ce 0xefc17f814482eb) (w 0x191c36588410cfa 0xc820a2c0eb055e 0x7ae16b82ad0482 0xbec1df83b50305)) (q (w 0x82415786470826 0xac20c1c29b056a 0x104c2e386e50d8a 0xac601c83c28413) (w 0x18a2161c0f5056a 0xcc41de43dd88ee 0xdfc3d6432f865e 0x14d61e187130b0e))) (q (q (w 0x3a402883450d8d 0xefc12e86c48aa7 0x51229ac5350e26 0x1b2c075867d0562) (w 0x205c2ab84a2828b 0xac620982f51022 0x14d636586e50a69 0x1e6a314c1b51051)) (q (w 0x1b1e190831b05e2 0x10743a5c3b3077d 0x139428580c88f5b 0x3c42c344e58872) (w 0xed443f40f189d6 0x11241f486848a17 0x81c3ab468586c2 0x9dc385481785fe)))) (q (q (q (w 0x2340524277873e 0x127e2a2849e814b 0xb4c06080c70921 0x1c2e386888e85a7) (w 0x1c36093877b101d 0x1cac36586df054d 0x205442dc5130a22 0x49a43fc0e50186)) (q (w 0x1dbc371485b90b6 0x642371c30101e6 0x2441c3818b07c2 0x8dc11c83148123) (w 0x1b2c0c18840862b 0x144c288872b0d9a 0x30c46f812c8307 0x60c2ca438785b2))) (q (q (w 0x21fa0c1c0eb0826 0x30c40743e1884a 0x1b8e21286e28b2b 0x19aa22cc6cb08b1) (w 0x1bec425476f88e6 0x21fe40582b28df7 0x112a465c2fb0a85 0xc7a1f7c39b07de)) (q (w 0x160c25148df84da 0x160e18080f30dba 0x139236ec2f711bd 0x40c3eb450b8a16) (w 0x160e21285828faf 0x3b62c380ed01e1 0xe3202fc05f0261 0x1b14078c4d304ba))))))) (q (q (q (q (q (q (w 0xa1404844d3896a 0x31405f84f28123 0x13ce10484bc850b 0x2072305c4730c15) (w 0xed442e46c585b2 0x2be05784e4876b 0x8f240ec8db0d61 0x774229423b8476)) (q (w 0x217616d86f688a7 0x1f22321c47b0c85 0x229c1dc48db822e 0xb9430780d703be) (w 0xbe433782cd0c96 0x45c08c862706ba 0x1d7426a83c707ca 0x171c36986e50996))) (q (q (w 0x120c23e84bd0b92 0x126c35b86b308fe 0x46632e8693079a 0xd7610c846d0d5d) (w 0x126e0cf82f910b9 0x1adc35986f30e1d 0x46608c840b08fe 0x1354177835d0581)) (q (w 0x189c08b847f0906 0x171c37286ad0836 0x464321869f097a 0x466359865d0d26) (w 0xd761f882e50ed9 0x81c44c460f835a 0x15f41f584e48c4f 0x1352272c43909d6)))) (q (q (q (w 0x13f437285e1119a 0xa6c15388ef0a92 0x6ec2244643897e 0xb240b2814e8c97) (w 0x1a3a0b2c185016e 0x11dc34a418588e6 0x197621688208593 0x207a2cac2e50b29)) (q (w 0xc3415e466f820a 0x1a5617188ea8d27 0xf12357c3e706a9 0xb640be43c5866e) (w 0x1bce16d817c8d6f 0x13ba37dc29b0df5 0x200c1e4475d86d2 0x200e1e7810b012e))) (q (q (w 0x228a3f7c1b10fdd 0x11dc34447df8fbe 0x49c449812c903f 0x21761a083c29043) (w 0x1142449c4030771 0xfec228436f86de 0x7f2453c4291133 0xfd424883b3083a)) (q (w 0x15c406280c3017e 0xa6c16d882283fb 0x233625b85408ae3 0x122449c3d31125) (w 0x41c2bc48df8852 0x2fc24e457981fa 0x6ee0dd879e893b 0x1e7e39586d31161))))) (q (q (q (q (w 0x112a458c3f30a41 0xe1a473c39b07da 0xe2405143878356 0xf1a051c1db0156) (w 0xb6c3b244338866 0x10441cc854a8ecb 0x83c27f812a91d7 0xdc09544ff80a2)) (q (w 0x28c00648ef80a2 0x3247dc40707fe 0x50247ec40707fe 0x100446841418692) (w 0x92412287068693 0x30c17282ac91a3 0x189e16a862691ff 0xbae0b582eb02e1))) (q (q (w 0x1d9a449c0d31125 0x240614d81ab0186 0x139438b838109a9 0x7c06080370dca) (w 0x1d9c41183f30aca 0x1c843c0831b0eca 0xbd448084bf0536 0x68c13a42df85be)) (q (w 0x1c86209874284eb 0x16762ce87510e2d 0x5461ac840502a1 0x1022133c2670135) (w 0x43c1e2435985f2 0x110a087c3c7022a 0x1ea419443c58daa 0x1b5644486c08653)))) (q (q (q (w 0x1ea20c7c14d031d 0x1dd40e287b50506 0x104c07586d48e87 0x99e1c982668ea3) (w 0x1d9602a805109d5 0x111a170c2e10771 0xd1c29044478836 0x16ae2d5864c868f)) (q (w 0x193620d82f909b1 0x1ed620d81a10891 0x135a444c08306e5 0xd2c1e440f181e2) (w 0x44608882be9203 0x12be14c84dd095d 0x111a452c0d51149 0x34c39644478742))) (q (q (w 0x20c620d88308e5b 0x1d3a481c4dd0691 0x16fc2be474f87fe 0x234e1ff88d2920b) (w 0x1a12414c1b71051 0x23405346858fc2 0x16e43d4816e920f 0xe6420c416f8502)) (q (w 0xd7625f835c8503 0x542130c2cb04c1 0x260ec800901a2 0x1bc2068c0c50939) (w 0x10c0c54151820a 0xdca165c14b0582 0x13aa03ec33b00fa 0x158a06dc0db01c2)))))) (q (q (q (q (q (w 0xd2c11040e1903e 0xcc4199825a8443 0xe342da84f109d2 0x9542548369048a) (w 0x1fb431b838107ae 0x135c26a83190a9a 0x13f437285670bc2 0xb6c25f85490e56)) (q (w 0xe041eb86f884b7 0x135c26a8255094e 0x1b942e8856f0632 0x1fb41b486370b8e) (w 0x1b4c16d854d097e 0x35434443198b92 0x30c4294333819a 0x17e080805e86e7))) (q (q (w 0x18ca080c3b108a5 0xd84222844907ce 0x1b0412e870e8833 0xfec200857a88a7) (w 0x129e0858578893b 0x662254c42f11b5 0x45c34941998472 0x158e1e9872c89e3)) (q (w 0x127a2bcc1071091 0x70c3bc449f88fe 0x18ce1a088ea8b73 0x161a0b7c1db02dd) (w 0xcbc0764587865e 0xcbe1c587f681db 0x1cd227fc0e709fd 0x3407042dd85ba)))) (q (q (q (w 0xd5420e80f081c3 0x1d52263c4c70b7a 0x13f417185dd048e 0x1a4e2e486d30ba2) (w 0xcde19b8801002d 0x1cb626083d70999 0x1cd63ec85e31049 0x1bb23bcc85f0575)) (q (w 0xdbc3db46ed85ca 0xbe4476436f885e 0xdec1bc870e8f6f 0x1a4e34984bc86f3) (w 0x1c4a3fbc42b1131 0xb4c392446188c2 0x72402f42d38eaa 0x7263bb844480bf))) (q (q (w 0x1e923bbc41308a5 0x104c44540998132 0x1b2c3c282b28f4b 0xcec1dc42b38d9a) (w 0x162e03f858a8677 0xfb422183630991 0x1e1607283c286c7 0x2242073c0e71191)) (q (w 0x90c4544801871e 0x171417e83610892 0x169442b864d0cfe 0x171c2e7856f0dca) (w 0xbe40d3871b0ba2 0x90e1b28366834f 0x22ca1b0c3cd114d 0x1e521b2c7a902de))))) (q (q (q (q (w 0x1ffc3d4436787fe 0x1ea20b3c1c302ce 0x7403b430f861e 0xcea00ec24902be) (w 0x42448040778802 0x9262df87e082bf 0x100634a87051085 0x1b0a2e2c7db0c61)) (q (w 0x2332326c6310aae 0x1ca437682e507e2 0xe440c5467f897a 0xa7c43e418b831a) (w 0xfc01e82b88723 0xfe17283e0807b 0x23e10e808f04d1 0xb8c2ee82470559))) (q (q (w 0xa3c3d487ca843b 0x1482141c1c50506 0xfb402543038606 0x13a42af83048097) (w 0x1b7445786c687c3 0x177625f87708abf 0x126a363c4b70fd9 0xeb422b449b897e)) (q (w 0x1b1e36382a68e37 0x1a9a185c30b0f89 0x6c41ae46a7861a 0x1ca60cf87fa8363) (w 0x1b023b8c25d093d 0x1d2a2f1c6510bc6 0x21743f5440d881a 0x3447e833a8e97)))) (q (q (q (w 0xf9c26083c48677 0x89614d8224878b 0x8bc136870b069d 0xe0429d86f90b66) (w 0x1c5c26a83d706d2 0x17b42a686370996 0x191c25f82250bc2 0x89616d829b055e)) (q (w 0xabc32382e30c4d 0xc040ce8758845f 0xbd4112419d8836 0x5400880e0844b) (w 0x9b60ee871a81c3 0x9b43de865d01c1 0x1dec42c40e183ba 0x4a2136c0550f12))) (q (q (w 0x9b21ebc5590a2e 0x2134408426d818a 0x1c1440744d5897e 0x95c45045b38996) (w 0x49c28886cd056a 0xa6c00180bf0d9e 0x30c1a686ec8007 0x30c17285b284af)) (q (w 0x189e0cb870c8b67 0x81424a837508cd 0xb8c45b84ca88cf 0x15c617a85708cbb) (w 0x13ac299848b0af9 0x130406080c70782 0x150440784cf096a 0x13f414d82e509a2))))))))) (q (q (q (q (q (q (q (q (w 0xf062e486d30ba2 0xf042a083770f41 0xdde2e386cb05ca 0x20e2245c5a50ed1) (w 0x4d225ac1db0532 0x4a2267c0d3079e 0x12b2268c055018a 0x106c0d34705892a)) (q (w 0xa741298346834f 0xf9c32883210972 0x1b2c2b682a703d6 0x144428b872b09ee) (w 0xd1e0dc82db0a26 0x144c1a383ed09ed 0x13041f3876c868f 0x1c2e16d87808983))) (q (q (w 0x1de1e980d500ed 0x1c5e0d580c303d5 0xc843f682411159 0xab238dc2d711a2) (w 0x1641b9475983ea 0xdce1eb82b480b3 0x12f21ebc0c51181 0x110a1e0c3f10782)) (q (w 0x16941e0841106ee 0x12f42a085cf0906 0xb94157864707e2 0x1b4c31c86aa86ef) (w 0x104636083c18bce 0x18aa05ec0bd0db5 0x1b2c06c88bb0f46 0x1b4c36346398dca)))) (q (q (q (w 0x1ca42ff46c78e56 0x5541e146db8c56 0x55637286cb0cfa 0x12f233ec80b0ff1) (w 0x1dbc339477b8632 0x17dc2ea862e8f03 0xb6441142398472 0xda41a745d58536)) (q (w 0xd3e16d84cd0fda 0x12f2317c72f0a41 0xfc42a041a7834e 0x1e560d687208a83) (w 0x5123d0c0eb0e19 0x3ac43c887b08c2 0x31437286cb0826 0x11862c1862a828b))) (q (q (w 0x1c4a399c7330d79 0x1c4e37286cb0826 0x1086210842709dd 0x15841df80eb0609) (w 0xc1637c84c70766 0x18ba1dfc3a10c95 0xfb41f3824505a2 0x1fb40dc86790e0e)) (q (w 0x15bc25f82db0a9a 0x16942e386e50ba2 0xbf2263c4bd0b9e 0x3cc2ea42fd8836) (w 0xbe41fc42f385e6 0x190432243f98fb2 0x1586120875489df 0x1b822eac3d10ff9))))) (q (q (q (q (w 0x1a5a01bc757006e 0x10a42bd462f9012 0xbce0cd82f28c83 0x1b3437288c70ead) (w 0x184344464585fe 0x174a325c4ef00ce 0xbd418c45d38292 0xbfc34988ca8dc3)) (q (w 0x62c02187228f47 0x16fc34240438382 0x4b409383ef00aa 0x5fa342c5170b4a) (w 0x135a044c4270112 0x8b427746358c6a 0x3fc0848688845b 0x1f2e0f0888c8f8b))) (q (q (w 0x18ac30883f10339 0x176a0cec4bf0cc2 0x18c27747db85de 0x2ac1c4809a80c7) (w 0x78411b828d0332 0xeac38e409b80ca 0x23d43304199880a 0x5c3dc8336846f)) (q (w 0xf243d58236802f 0x5c007810902be 0xfc422340179102 0x18ac2fb86a10d7a) (w 0x5c0a886a30c22 0x6543e580f702be 0x5e084813903ca 0x151207bc6eb09dd)))) (q (q (q (w 0xc6c19082f104e2 0x127a0a8c6dd1106 0x94c2a842378702 0x15bc27e831b0e2e) (w 0x1b2438385d10066 0x30c16c84bd0d06 0x2be00f80ae84a7 0x67e315819f0bfd)) (q (w 0xf43b080810149 0x2342c588b50b72 0x17fa01ec3b10c7a 0x201a052c6110356) (w 0x11cc34441d583aa 0x35c19d42718aba 0xc6e1d784b4851b 0x26a19bc47d0955))) (q (q (w 0x11fc37c409b800e 0xe0623e84348677 0x59a1c4c07911f5 0xb6c3634167861e) (w 0x101616d86428793 0x19e2165c3110595 0x73c1b24311897e 0xa1e14384ee839f)) (q (w 0x13ba144c28909dd 0x804277428b8516 0x9f613e84ee8403 0x13ba149c29309dd) (w 0xa5c2774295852a 0x9fe13f84ee852f 0x13ba035c06b09dd 0x19c277406980d2)))))) (q (q (q (q (q (w 0x18603084ee80cf 0x13ba109c21309dd 0x86c2774215842a 0x86610c84ee8437) (w 0x13ba10bc21709dd 0x89c27742298452 0x8ae11584ee844f 0x1c2037c22300dd)) (q (w 0x37400140718446 0x37616d83468007 0xae2111c21908c9 0x84c3d443478432) (w 0xc3430e82b90646 0x131a1b2c2af022e 0xcaa21ac4bd0b96 0xb7447c4447852a))) (q (q (w 0x7743e942dd836a 0x119603c829703bb 0xe41a184d10a71 0x4a400d82a88073) (w 0x864113447d818a 0x12ae0888270844f 0x1a425544b58052 0xa2403380aa8957)) (q (w 0x6c0f444ef80f6 0x12f412986830ba2 0x6ac00dc0c305b2 0xa2c13f823c83d3) (w 0x154616d880e84a7 0x157634b83430f09 0x172e35e82db0db5 0x241a30ec42d0c81)))) (q (q (q (w 0xec053416f82de 0x35c45d403b8156 0x9e013807081af 0x137447b858307b9) (w 0x19821eec4dd0592 0xf761ee869708c2 0x21d231ec0cd0269 0x41c138464180d2)) (q (w 0x18f205ac0b50272 0x36415f463d81fa 0x9c21b6c21906da 0x7fa321c0b500c6) (w 0xa7435a82a7003e 0xa7629784e905aa 0x15e4297c0cb04e1 0xc622bcc7f50f82))) (q (q (w 0x18c00b467985f2 0x1ad603581388d07 0x4e409a80410a5d 0x334138452f8216) (w 0x5dc0bc84d68d8f 0x5861538161096e 0x5a0bbc0630c31 0x1a0a00bc0070082)) (q (w 0x21dc05a4007800e 0x2d6135822a8083 0x1a220bcc2190955 0x6440a4814b11b2) (w 0x1bc09b418d831a 0x9c431e80fd03c2 0x786035813080df 0x26a255c2190455))))) (q (q (q (q (w 0x84392407b80f6 0xb5419a40238046 0xcd61b483368137 0x1fc26bc0610fcd) (w 0x1e442dc86890512 0xd3415646198386 0x80e1258202869b 0x34008801504e1)) (q (w 0x4621685a6801b 0xca200ac1e50659 0xf4c22a424b83be 0x2c00782708653) (w 0x237c04c400b8026 0x4e1a4800c801f 0x11441d283fb0019 0xf4c0f283290692))) (q (q (w 0x1fdc3dd800c8133 0x74e1e681d306de 0x79431e86410c85 0xd84009432987a6) (w 0x32009c3cd0f76 0x321b0c7f70862 0x7943dd87bd0332 0x8a4131884e8333)) (q (w 0xd8414a80150652 0x7941e980990692 0x87c04a826884c7 0xc34005824b0942) (w 0x18c0348270812b 0x78605d81e080c7 0xd3c0ff85310b61 0x9a6049800c8497)))) (q (q (q (w 0x50c26182a10589 0x9ec2a3851b09d2 0x9ee0eb87448287 0xa8604d83370791) (w 0x2aa162c2931189 0xa260e1807f0512 0x9fe13f82150455 0x86c03081150099)) (q (w 0x994275404d8696 0x34c3c941158a6e 0xbaa132c2050f06 0xb5432443498176) (w 0x5ac0a482708697 0x101c040806100ce 0x18121a7c2971076 0x193a1b7c6570cfe))) (q (q (w 0x6ac32386050036 0xdbc2fd401b8c0a 0xdbe17285408357 0x22721fdc5bf0f05) (w 0x92a118c2310702 0x354138424b8da6 0x1ac440813b01ab 0x10c61e7819510d6)) (q (w 0x2a222ac21910e5 0x2a60e1883b04d2 0x32134c06b052e 0xa5c41d80a90752) (w 0x11fc28781188943 0x52c02144838906 0x13a60eb83228987 0xe6c21f815106a9))))))) (q (q (q (q (q (q (w 0x223c19b4151881e 0x13f40f5443f8d2a 0x70c250450f8ade 0xe6424c88368387) (w 0x9a42fb4499882e 0x15b2134c3970742 0x146e0d987390d0a 0x34c08281c1065d)) (q (w 0xcbe1dd85ff10da 0x15c424c80c51209 0x6e416d82f50e76 0x102c39385e28a63) (w 0x1bcc3158117065e 0x8fc23483808a6f 0xbbc45a84990dee 0x2c0dc84bf05b6))) (q (q (w 0x84c19e823a8703 0x53400582530582 0x20041c081930296 0x198408b85370796) (w 0x1acc358832f0a62 0x1bcc31584a50d0e 0xa342e982708327 0x4140af838b0866)) (q (w 0xeec2ff886d01a6 0x178c06282488477 0xb6c17a873b0ae2 0xbbc16042498372) (w 0x12cc24a8397106e 0x102c311849306e2 0x116c1a84253822e 0x194437b85690aea)))) (q (q (q (w 0x17dc1d087a705de 0x804113804f00ce 0xf2c413833f0d12 0x235414586ab04a6) (w 0x198410c8791022e 0x64c11d81b90492 0x12fc16d86870d66 0x64e00586f30c56)) (q (w 0xfb421d831709c6 0x1af41f8861107ce 0x89e24486aa8403 0x16fa100c20108e1) (w 0x1f0c100423b84da 0x92616d87b68403 0x94e1d383ad0019 0x126c38183690841))) (q (q (w 0x1acc315819f05f2 0x12fc16d85ff0d0e 0xe94007857a8517 0x117414588970756) (w 0x80435083cd02a6 0x1d3c146400f8d7a 0x504145842f021e 0xf340a9800f0d62)) (q (w 0x2c35e82010d42 0x9e411385dc801f 0x138407085f7036a 0xc5c1f2800f0d72) (w 0x80435083cd0bfe 0x68c381400f8d7a 0x158c03580e18bee 0x10b4214828d0f8a))))) (q (q (q (q (w 0x1af425f83d10816 0x68c2b8410f85f2 0xec433080d90bee 0x43c22780970f92) (w 0xf4435e82db0f86 0x43e388862b03b2 0x9ac14883490491 0xec4374227862e)) (q (w 0x1af43158081044e 0x12fc17c87c501c2 0x102c30e80090756 0x1af416d87110c56) (w 0x892070c3d103b2 0x159433086cd0416 0x17dc17c82750baa 0x18ac070844f0762))) (q (q (w 0x76435e84a50e22 0x43c00740e187a2 0x43e1f282010d42 0x7641e886b511c6) (w 0x1c4430e80090f8a 0x82e00782010d42 0x1c5426286c307ed 0x1c642b284970dca)) (q (w 0x9e42978661063e 0xbe410585f70346 0x102c30e835f0012 0xf440a986870d66) (w 0x3c388862b03b2 0x43c35c82010d42 0x114418b84e08013 0x15e2105c3d103b2)))) (q (q (q (w 0x43c10542278216 0x80435083e50012 0x1ca43154009801e 0x30c16c840b085e) (w 0x1982007c6110bfe 0x80435082df0952 0x43e00486110d66 0xf1c2b480d90245)) (q (w 0xb64087862b104a 0x3c2ff80c3014a 0x2430882010d42 0x1d9c2e08354801f) (w 0x18ac2e582f9084e 0x3c087805500a2 0x1acc35e83eb07e6 0x30c05282d90d0e))) (q (q (w 0xf3400486110bfe 0x1ad2007c2010d42 0xe0c272410f83c6 0x1b940bf803509b2) (w 0x31c0ab85650a4a 0xbe447286c50182 0x102c217862b0336 0xb6435982010d42)) (q (w 0x1af41f9800f023e 0x17da01ac0090c22 0x6540d7844f0762 0xd404b866105be) (w 0x3c1e886b307ca 0x184435e82010d42 0xbe420840358012 0xb64205842f0c56)))))) (q (q (q (q (q (w 0x65416f41238d72 0x48c04b84510cc2 0xf9435e803509c2 0x2430886b3062e) (w 0x804350800f07a2 0x26c17185208013 0xb8c3ac400f901e 0x1cac0ac82a6806b)) (q (w 0x38c18085551026 0x38e061829b0c62 0x3c2a785171041 0x2c3a1400f850a) (w 0x1b3c171880a8247 0x197443f41578e1a 0x144439586d30d9a 0x2fc3b2812b0a26))) (q (q (w 0x12fc13685bf02ae 0x198435581578536 0x1f8431581c506ca 0x19cc21e84170836) (w 0xfb434386b30012 0x5661f8861107ce 0x5fe1cc87011129 0x5fc1aa800f0af9)) (q (w 0xa6c25f84ff041a 0x55e0ab857c801f 0x1d94100c5bf0255 0x197436c80030a7e) (w 0x13f436986e50c8a 0x16a42d0859f0a32 0x3c0ab83990892 0x3e14d84bf04da)))) (q (q (q (w 0x23a403c8067039d 0x5aa0abc00b038a 0x33c0a4817502ce 0x63a067c00b038a) (w 0xc6c25083090c46 0x9c404680610472 0x17dc0ab8653019e 0x714355800f036e)) (q (w 0x1a1c35985c50c56 0x7141b2400f8016 0x1ea410980f680c3 0x2c0ed88e900ce) (w 0x12ac01482288293 0xa5423486b10432 0x9c410b82be82cf 0x3c33081670cb2))) (q (q (w 0x230a0b3c6a10d56 0x1aac0b381110432 0x1af4350800f0cc2 0x19cc1f2829502b2) (w 0x18441f383ed0012 0x3e35086bd07e2 0x7141d7808102dd 0x1f0c00740818016)) (q (w 0x22f2007c5ff08e2 0xc92088c04f0636 0x53c0b2811b060e 0x1f2402483e3016e) (w 0x113400883ab0af6 0xf941e681d30026 0x19cc14a800f09ba 0xa8a008c4710012))))) (q (q (q (q (w 0x77c00940498016 0x3c26e8011016f 0x4623880090ce6 0x46e00582190ef1) (w 0x124c08d80e30cc1 0x18440cb87cf0966 0x19cc14a84dd0bfe 0x10bc315840b0012)) (q (w 0x11c4008861d0756 0x193433040e3801e 0x10bc31580e30092 0x1af42ff80110816) (w 0x3c004867308e2 0xa1c42f400f8f86 0x18a008c00b0f62 0x3c09d813501fe))) (q (q (w 0x75c355847501c7 0xfc4308886d01a6 0x47c1dd86a10d7a 0x46e0048673001e) (w 0xf4400386410d8d 0x46c0f283d101c6 0x260048673001e 0x22007c4dd0025)) (q (w 0x13740cc40098f86 0x122c2ef40e387a2 0x1ae40d680090e7a 0x17fc30886a10d7a) (w 0x1e403380a28237 0x71404981910ca6 0xa1c0f8413b8526 0x802030c061022e)))) (q (q (q (w 0xc29f87650f12 0xb5417185190c8a 0x1da43a985a90b3e 0x9c2001c4bf073e) (w 0x33e0ab8653019e 0xe34386b30005 0xc0db82e70bed 0x137c315881d08ba)) (q (w 0x1af408d80090b8a 0x2c2ff86a10d72 0x1aac24486d68007 0x2435c84bf0836) (w 0x1984030862b0342 0x17fc08d86bd0006 0x1ccc30840038d42 0x1204315411b8536))) (q (q (w 0x46c33086bd09e2 0x46e2ff86110d42 0x53e11482210969 0x1b3a0abc737101d) (w 0x320acc29b0476 0x1df20b2c40707fe 0x59e2fb88bd0742 0x63c1ff808d019d)) (q (w 0x714311813b001a 0x101c04080ce8277 0xbbc0ac86aa8103 0x240b380810276) (w 0xffc06741598d0e 0x1efc26b800d801a 0x20409d830900fe 0xa540ac81b70bee)))))))) (q (q (q (q (q (q (q (w 0xb8c29f800b038a 0x55c16a86b1041a 0x1a84001811b097e 0x1acc35e80090bfe) (w 0x4ee040813a819f 0xe5402680810019 0x17fc0048167001b 0x33c35080030236)) (q (w 0x3600685f6809b 0x1a8408d804d036e 0x13600180cf0bfe 0x33e16a82e30a7d) (w 0x1db43a9839b0fc1 0x83427f84eb019e 0x33a0acc4bf0536 0x146432288290b7e))) (q (q (w 0x1d4c22585a90b3e 0x1ac400684bf0742 0x1a1c359800902b2 0x5663df857a801b) (w 0xc3c184836700fe 0x6dc2fb80810276 0x2ec06280bf001a 0xa5435085ff009a)) (q (w 0x46c0e286bd0006 0x171431540038016 0x1af435085ff0006 0x3643ed82bc8007) (w 0x11242d48519024a 0x18431581a10836 0x362fb88bd0742 0x18ac20d87db0589)))) (q (q (q (w 0xb34006804d80c2 0x18431581a10fba 0x21c04f400d8012 0x36c28080cf003a) (w 0x1acc45e83a11052 0x3142fb81a10d0e 0x1464283804d001a 0x20c436b82cd0b52)) (q (w 0x106c0d080090fba 0x198425f80610c56 0x17fc08d86bd0006 0x20fc35e40038d42) (w 0x1ae43b585a10da6 0xc00486730d42 0x1acc28d400d8bfe 0x30c33982d90d0e))) (q (q (w 0x1f7a00ec5ff0c22 0x1c5c41e844507de 0x1464395856d0b52 0xb640dc85130a2e) (w 0xa7c058851e809b 0x4b4019805501f2 0x6e435b804d0faa 0x241dd80c305b2)) (q (w 0x184400e86870d66 0x1a842ff80030ce6 0x103c1cd8192803b 0xb6c25f876d0ea6) (w 0x6e400486bd09c6 0x3400e86a10ce6 0xe3e185ff0006 0x17841cc856f02a1))))) (q (q (q (q (w 0x12fc2a687530eda 0x58440a400d85b6 0xce005823c803b 0x1dd2026c00b0611) (w 0x2c3d440818016 0x2c60058180810f 0x20ba06dc00b051d 0x2c42f40f98016)) (q (w 0x4ee00588b48237 0x23520a8c00b09d9 0x2c2dc41618016 0x5be005826082cf) (w 0x6320c0c00b0505 0x2c30c418d8016 0xb9425f81568017 0x1af400486110186))) (q (q (w 0xc26e80b70bfe 0x7205bc67308e2 0x30c278862b032e 0x148c27e85190bfe) (w 0x13342eb86e50bc2 0x1af41728009097e 0x198402486110ce6 0xc3398471016e)) (q (w 0x29c13384ae803b 0x46c126824f0076 0x79c058832b061a 0x1c2a01dc4dd0762) (w 0x19842a888110242 0x13f4412862b0952 0x15342f0856f0ab6 0xb6c2ff80030012)))) (q (q (q (w 0x18a001c6bd003a 0x1bc4337801d819a 0xeec43640b1820a 0x1af205bc003023e) (w 0x4160d986b305be 0x18ac35e819b0e15 0xafa0abc0090e22 0x21b4058418f8432)) (q (w 0x1b4431583bb023e 0x1af439e85d70dca 0x1a8433986110006 0x1aac0fc87488323) (w 0x1af414d86a10c22 0x200a0c8c6610322 0x47c1dd886d002e 0x1c9c39841938006))) (q (q (w 0x4dc1ef88a48333 0xaac05d806f0cde 0x175c27e86e50332 0x5c350873d0bc2) (w 0xeec08f886d0716 0xc04b840b0216 0x1aac0fc86bd05ca 0xc0c984550c22)) (q (w 0x3a00bc6730322 0xc339801703ca 0x31c002400f88e2 0x13f42a8829b0182) (w 0x66c2f0820f0ab6 0xbd416f854d0e7e 0xeec35e829b05b2 0x47c34386b30012)))))) (q (q (q (q (q (w 0x1ac400786110006 0x1b9c17787a6800b 0x3c30886b70c56 0x21b435e840b008e) (w 0x200c04b83bb023e 0x1a8400286610006 0x12a41ac862a802f 0x17dc0d786bd0012)) (q (w 0x184400782d9021e 0xf4400286610216 0x1a82023c003002e 0x1be0078611020a) (w 0xc03784550cc1 0x240064017802e 0x18440d986b30d0e 0x1af4350800f002e))) (q (q (w 0x3c0ab8610801b 0x11c00184550cc2 0x66c1ac4017801a 0x24254862b0d7a) (w 0x3c006861105b2 0x16002800d8cc2 0x11c425282250019 0x1422e800f002e)) (q (w 0x13419340058d7a 0x4d40658062801b 0x18c13d400f8272 0x75c00780ff0f8a) (w 0x2dc00bc003000a 0x13647080478ce6 0x1af437987990c55 0x1be002800301a6)))) (q (q (q (w 0x1a22026c04d016e 0x1a8202fc05f03aa 0x5c339404d809a 0x25e3888002802f) (w 0x13e42a840c1809a 0x4cc05d86bd05b6 0x140ec83d10012 0x1ac23287c50006)) (q (w 0x2438581a30bee 0x1af400b82270cc2 0x1400183d103b2 0x207406080098c56) (w 0x5e358846f009a 0x1a8405b806f008d 0x25c00440478f86 0xff2004c04708e2))) (q (q (w 0x19cc00480e10282 0x11c1e8847101c6 0xe00b80050006 0x2040e282870019) (w 0x22f40d48124800b 0x52c01940098bee 0x164423e874a801b 0x15542ac872b0a2e)) (q (w 0x11e0618626802f 0x18cc1aa828510b5 0x23c006404d8aa6 0x9445d86890316) (w 0x361d480930b16 0x1cac15988d7101d 0x9609485130a22 0x1be1ab83a511e5))))) (q (q (q (q (w 0x22f408887610201 0x20a42d187f0811f 0x1d6c1d98016812f 0x39c32e88a1056a) (w 0x14442a4859f06c6 0x11740c181550bae 0xbfc20984bf0536 0x1c3a00bc75105f6)) (q (w 0x17ac3b980f108ce 0x16f42c88031068a 0x14fc2a2858709d6 0x14d42eb85490cba) (w 0xbec00b80c5017e 0x12fc209875105fe 0x198414d845d094a 0x17fc23886b30d0e))) (q (q (w 0x5e00186970d7a 0xd8c25187770609 0x1b9438985a90136 0x146439586d30d96) (w 0x17409485130a22 0x129419f83410446 0xc620984bf08ba 0x4a4027805d0955)) (q (w 0xc41e185930a32 0x1a1c04b85f70532 0x17fc33984710d66 0xc34b84130d7a) (w 0x1a9c03382708063 0x19e14c82190956 0xd54078858f0f59 0xd1406882850b6a)))) (q (q (q (w 0xd2c24f40b78682 0xd4422083991086 0x340b283b90672 0x17ac3bb870f092a) (w 0x1e1c05b83c30b22 0x167c1b1806700ba 0x14d42eb85110ae6 0x17dc05d80c50532)) (q (w 0x7143c880970062 0x12fc209860f0c22 0x11c425286b30d0e 0x1af422e85ff02e6) (w 0xc21d83d50d2e 0x19cc3e78017061a 0x121c1d884b2801b 0x11c412b85b3117a))) (q (q (w 0x228200bc5ff0536 0x1b4c322809b0cba 0xd1428985110e56 0x23c01283730252) (w 0x1acc00b86110806 0xa6c00184dd0d2e 0xa5425f85ff0cc2 0x5e35e845d08e2)) (q (w 0x95c012c1230c21 0x198414d847100ba 0x30c01240318bfe 0x5c23884dd0bfe) (w 0x11c426e86bd0062 0x17fc46e88fe802f 0x96289872b0d7a 0x60403780d70595))))))) (q (q (q (q (q (q (w 0x254201829901b6 0x4a2018c4dd0006 0xc430880c3004a 0x5c186844700ba) (w 0x3435086f509ba 0x5cc33984710f9e 0x21c191400d8bfe 0xfc43ca4017838a)) (q (w 0x1af400b861105ca 0x11c414a82b90426 0x3ac330830d01b2 0x1a5c33985ff001a) (w 0x96358846f0006 0x36401287c3068d 0x340758661061a 0x19cc00186970bfe))) (q (q (w 0x13743e18446804b 0x11c401286a10dea 0x3ac330830d02e6 0xc34b85ff001a) (w 0xc2c043400d8ce6 0x34371862a804b 0xc600186970686 0xe5c17184ad0995)) (q (w 0x12fc17e84950096 0x1af40e4870f0a96 0x19cc2388687052a 0x10542ff81a101ca) (w 0x1a5c1a1800d0c56 0x167c2f5836b0006 0x163436585910da6 0x10542ff86b10aba)))) (q (q (q (w 0xc34b800d0c56 0x17fc2e286608097 0x19e35e800d0c56 0x16ec2c3858f01e1) (w 0x49429d857d018a 0x175c288859f06c6 0x12fc2738633070a 0x19c10c84ab009e)) (q (w 0x12943598687052a 0x684072867308e2 0x3431584150bfe 0x1a5c02586bd08ba) (w 0xf5c29a40678006 0x144439586cb0dbe 0x117403387870a26 0x11c425286870096))) (q (q (w 0x10542ff81a101ca 0xc34b800d0c56 0x11e17280468097 0x30c00484590a21) (w 0x1984024803b0c22 0x18ac07286b10062 0x17fc0018697001a 0x19cc14a804b0d42)) (q (w 0x97c0a3400988e2 0x14742db838d0466 0x107c1da84db01da 0x149c2c885ed09a2) (w 0x21042ac855b0a22 0x11c18086310682 0x109425f80e50dc6 0xa43e6806c8063))))) (q (q (q (q (w 0x864255803b0452 0x2422e80310cc2 0x17fc0018697052a 0x11c4006862b094a) (w 0x19cc02586a10d7a 0x198423780308013 0x1a5c006862b094a 0x1af423885ff0006)) (q (w 0xfc31540098012 0x1af40018697001a 0x124238400d8bfe 0x24339804b0d42) (w 0x216a004c00d0c22 0x394061819705ca 0x15406e8788801b 0xd54026889b050a))) (q (q (w 0x1c840bf855307da 0xb6c0dc84bf0826 0xc632581c28053 0x1a1c35e86fd0051) (w 0x2435081b90d66 0x1a5c35883430bfe 0x8fc20c40298006 0x139c06c859f02c2)) (q (w 0x13041f68219009a 0x178c17b82f10cc2 0x1a1c3d284130e42 0xb6c2ff81b90d66) (w 0x2400186970d7a 0x11e1fc862a807f 0xa435e82db007e 0x1a840dc80030d2e)))) (q (q (q (w 0xa63e185ff0012 0x1cac36586ef0779 0x30c09685130a22 0xc34b8611014a) (w 0x22c201fc5ff0012 0x108c2a683110e2e 0x1b9436982db083a 0x26c28b856d0a22)) (q (w 0x12e289872b0186 0x1a5c30886b30d0e 0x2435e85ff0006 0x1e3427d8162809b) (w 0x1074211857d07e6 0x1d94055807305b6 0x13c0e883b1052e 0x49c09685f701be))) (q (q (w 0x1acc343804d00b2 0x1844061802908e2 0x17fc00180a50d2e 0x29402380090d7a) (w 0x1af416d80030d2e 0x3ac2b840478012 0x17fc00186970cc2 0x1512026c0090d7a)) (q (w 0x19e190868b048a 0x1bda036c3131035 0x8fc45184090d16 0x1d3c2bd806d02a2) (w 0x226c248835506be 0x1e2405f80d901d2 0x1acc343812d0256 0xa40e382db0bfe)))))) (q (q (q (q (q (w 0x2425f840b009a 0x1a5c211841d0d7a 0xc44033406d8006 0x15b42a684cb05a2) (w 0x144428b86d30dca 0x12fc211806d0a26 0xc34b86b30d0e 0x19e00486bd05b6)) (q (w 0xa2425888bb02a1 0x13c45e84650762 0x11c42ff804d00ce 0xa402381c70816) (w 0x2fc32e8142809b 0x1bec12a872b0da6 0xbd428a84d50aaa 0xb6c14d80eb106a))) (q (q (w 0x1d3c018406d897e 0x1512018c4710f22 0x26c34582470622 0x13dc1e486e50ada) (w 0x144c28885170e56 0x1be16d8129069a 0x2e0b384ef0015 0x107403680310cc1)) (q (w 0xc25286970d66 0x5cc0a9840b0d7a 0x1340da85f7008e 0x11e23880090bfe) (w 0x136315819f07f1 0xb6c0018697008e 0x4b2023c0090d7a 0x184405280c30096)))) (q (q (q (w 0x2434b86b30d0e 0x11c02e86bd0006 0x11bc112404b8bfe 0x15343ae84ca80db) (w 0x1e431c408f897e 0xc34b82eb02ce 0x1f40384095862e 0x2a4049808d0af6)) (q (w 0x254148878b04a2 0x100c3a7808f0bae 0x10ec35986870176 0x108c20e840b05b6) (w 0x17dc1d881c702a6 0x1740258067036a 0x11c03686610052 0x11c425280090d7a))) (q (q (w 0x1f600186970bfe 0xac0a688890af5 0x9c038825102d6 0x1fc04981dd07fa) (w 0xf4013c2910f16 0x1f403780d902ce 0x17dc1d8806d0cc2 0x12c0e38067036a)) (q (w 0x1a5c35986870846 0xa40018471094a 0x17fc02e840b0d7a 0x1a5c0268009008e) (w 0x2435e82db0006 0x58411f85e48057 0x1ac401f82190682 0x1bbc37686bf096e))))) (q (q (q (q (w 0x144439586cb0dca 0x18ac33080d90a26 0x343d0885b025a 0x1a5c30880a50186) (w 0x17fc0018471094a 0xac00486bd05b6 0x7ac0fd8334801b 0x1cac27b83c90ada)) (q (w 0xb6c09685130a2e 0x2841bd808a807f 0x1b94282870f013a 0xb7413985650ad6) (w 0x1c0c17882f70a86 0xd3c3b04047897e 0x1cc02385f70062 0x100c2a1823f05d6))) (q (q (w 0x2fc06884910a06 0xbc401f80bb018a 0x1a1c2a9870305ee 0xc5c23884a50d66) (w 0x340e3817305b6 0x222c33084bf0052 0x242ff86bd0056 0x1192018c0030d2e)) (q (w 0x11e08688bb0c96 0x192a005c1c70015 0x2c3b0883b0f22 0x17dc1d88297008e) (w 0x222c3308031036a 0x17fc00184710d2e 0x71c01580090d7a 0x1a5c0268029001a)))) (q (q (q (w 0x2435e82db0006 0x7dc17885ae8017 0x2f42a987030b9a 0x184405280c3070e) (w 0xb6c2ff86b30d0e 0xc34b800b0056 0x3635e8009097e 0x1c3c23783530719)) (q (w 0x123c372879f07ea 0x17742b2856703ea 0x166c3cd855f1146 0x34414284910b6a) (w 0xbc401f80c5017e 0xb6c2a9870305ee 0x7e41504031897e 0xd4156836908a6))) (q (q (w 0x1cac27b83c90dca 0xd616d85130a22 0x9e1d881c7004d 0xf60e3803d03e2) (w 0x5aa01ac0350251 0x52c01a80bb0806 0x9c03c87e50066 0xf406c81131176)) (q (w 0xc40da85f70762 0x19840068153038e 0x1a1c39a888b0c56 0x11c425286970d66) (w 0xa421d85ff0006 0x2c01586bd05b6 0x1c14387400b8012 0x143c2f085ed0996)))))))))) (q (q (w 0x2f438184911146 0x1a1c30880a50186 0x14401582db0d66 0xa5c01483b100aa) (w 0x2c02e8471117a 0x12fc00186970bfe 0x59a006c6bd0012 0x70c14480470856)) (q (w 0x222c3158661001a 0xb6c00186970e6a 0x13c01580090d7a 0x2c45e83b100ba) (w 0x2623880290bfe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14429388853),(2,9445602263832137539624),(3,7969961819875551797288),(4,10201530421),(7,7969714102104837242920),(8,77378373758836863948529704),(9,1153054010859249824),(10,9445746381770938777753),(11,7121298993149788807325),(13,3894673301227992154271609306652697),(14,84122639867944),(17,1387146622072692741),(18,1040437629479739549),(22,66497856797758229383905413),(25,12483674284),(27,1396149973036736519),(28,381130707746119746003516050035947564351506),(29,8892344059559316684945),(32,972878135564640392),(33,470467693448185180483509993616),(34,117661570228367),(36,1085491218207924381),(44,1261037034668236817),(47,393712388476550109485916627064),(48,7932969247039175237672),(49,84122438541352),(52,84121834528808),(53,84122371432488),(59,123708816695429),(61,7121222422059109458053),(64,1153027619291390109),(66,4462640200925449885942090529144952),(67,106115557081245),(68,86441110967250403264249873),(71,7707625166437532506185357479870492),(72,40047537162667575893057693577821429896),(76,9445818456959444590745),(77,1387177408666705940),(81,62569032400989367489888392),(87,1365185175439756402694),(88,7969961819875954597928),(89,299612320325443395514253123604),(90,91268592312360),(103,14610384314609596538926),(106,84122639941766),(109,132504104681649),(113,8892344071654615523481),(115,1261038133911388167),(118,14648255077280829923332),(120,115465919339359775612452942),(123,1085473624209555496),(124,7121289985950399848601),(138,8052884166304888524987180295176196),(140,7181353014),(141,106115691372716),(142,963870386419851397),(157,105015642783903),(159,389300641935232441916208542080267184160785),(162,1022567792110830957768873287701),(164,596753596976899554611077095464),(167,69823399006952029919715368),(170,15238050988080897646614),(172,4888600517998891772894538535895160),(175,1040450275608043655),(176,824253300950163606),(178,14832746653),(183,105015240130715),(186,8117414157133750182035),(187,534836343918515799165768106014),(188,69823399006939383589814312),(190,436884902009806879),(191,4501469478079372582944),(192,72845898068465885511917716),(194,14362288214),(195,544751350430150354575589302420),(198,4503165401215313196312055503683704),(199,127005875159080),(206,6715326497341697884257),(211,4464589500728956428319),(213,554652149480711595650594553909),(216,4612122919271846354961),(221,11806353092076122742801),(233,9445818456958974828703),(240,5903647236803147399189),(244,36573917050359472051167257),(246,218259904036963),(247,9445746381770133381279),(254,67299104108408413215215053980158861333),(255,10773348923201055662084),(257,12684927108),(260,13909885416423077429303),(264,1751949738842415122),(265,100617059360808),(266,127005338427432),(267,100616522227752),(268,127005875298344),(269,127004801294376),(270,14020912673427523215380),(276,96768164659240),(277,96768164429864),(278,96768030212136),(279,2535563662182935433296210846433284),(280,63140865378312755687914631901024313397),(282,1806001728584532012),(283,33854018585813373099032620),(289,1711436586065436741),(293,567611759686290796807270489894932118282244),(297,123709689569425),(301,11400650843585379811381),(305,77380144799395825222623272),(306,767573302913569934055821467701),(308,4888600504397775294408518267445288),(312,9798992004),(315,34155733495837676966060064),(317,7969862720892540354693),(318,106114751782952),(319,1085494515534463016),(320,1585320400450224159),(329,106114751537192),(330,132504104607784),(331,132503030603816),(334,7971749583082149293950498632990760),(344,3579060199205053571094),(353,103374594981762691779411975),(356,131955757621334),(361,6247244621162348395399592877989894),(367,37782842865465004040388637),(368,990910679304274052),(373,66498004403236016451911820),(377,3210026233041367851037),(385,2150158270771006118244577152696351),(392,14094753692918695297071),(394,105015575683230),(396,113945870644100677342052405),(398,37782141889192951520952351),(404,1013416031312617512),(409,84122639843448),(411,33853944789819433645621292),(413,277332120254960645426268094510),(419,1040435979809374248),(426,15053020595190753755202),(429,596754806935844924858555269256),(430,4612122919271846379549),(432,77379554494590914330362015),(433,114860939934234693262360653),(435,8080520668986331078804),(438,15238051037009635106856),(439,4612235524108890578973),(443,309521583406448604964677025821),(444,210015110176847),(446,210015110160455),(452,66800272769640569601327237),(454,13503521126143398363182),(456,15385134050510213914643),(465,12987016787982039916561),(475,213861857525859),(479,1585320401457127441),(480,1724947384813625404),(482,4612122919274396909628),(492,1585320401255948368),(493,1801492083522560018),(494,9482639881463565566110),(496,262462633466165444101101944862),(500,1585320401255530525),(503,1585320400316006429),(508,4612077867333123833887),(509,983018085378830016879719030788),(512,37783433282871452972195881),(514,37783101119885884399198228),(518,1540284404982276118),(520,4612226512511388074044),(524,58488567378209363114481932416573603872),(536,532361975218661571473181048865),(538,309521583738535040335842025497),(540,67),(543,419248647505930095806747381927993737068585),(553,210015110283311),(554,1040449723704746024),(560,86869472370743),(568,1966200),(576,563003283292282909),(577,210013902258241),(578,1585329197751697495),(582,14020088513049668362285),(584,1823994134176776196),(590,123709890871416),(591,33854018585804027250196524),(595,824242854582845526),(596,123709488029855),(597,1040432131048800296),(598,1085498366040080493),(605,1878068121400131634),(609,470473738372440167657258533008),(611,7707625170971373296140291330711577),(615,968361891352223894),(616,1261037034399776773),(617,115465919294318281243648078),(627,15238051037014467027031),(628,7121298999746992775321),(633,8522940750940877602871),(634,4612122918174146879519),(638,3547445),(643,3547409),(644,869283245211238428),(645,6936816843472422781061918690951172),(646,3350805),(650,2398346975800010866710),(652,3547417),(656,262470492037476332793191841836),(660,3547423),(661,3318049),(665,51177306242105847302383458256748167174),(666,1022572326136232493918474911748),(668,252559716987521837668862312452),(670,1787978535861379090),(671,1783483730447679532),(673,1819512527466643500),(674,1842030525603495980),(677,29319919505397767626555414),(680,11363757335096324431892),(683,3137847),(685,3547447),(688,11363464595622852960301),(689,1013396238090027144),(695,3547457),(698,3449161),(699,3514697),(701,119860593524856),(702,14610298737421724516418),(703,824242854582845560),(704,11437373174605322559519),(705,5838921759),(706,562997785868541983),(708,10604191774),(712,3514711),(714,11363757329598631878681),(715,1711473419906539573),(716,12214804534),(718,5755947152634022469687),(722,3514721),(725,52),(726,1015929),(737,869298093987987519),(748,1715933586945458268),(749,4612122919274463871008),(754,945823066384058867567972327468),(759,725163654659670032),(760,66497856775238581576958099),(766,10201538584),(769,1720435537305067551),(773,10469974044),(778,689133764974657566),(788,1261043631469543441),(791,12618536782715201241110),(792,1396146124611641369),(793,436896997912608790),(794,36875705765372818387845142),(795,25502244924),(797,1585320401323090000),(799,8523260544995784310824),(800,1013416029299187752),(802,1860053720004730927),(803,1491011),(808,96718677692073663508422681),(814,114859316620756203868667949),(828,113945870644100677341978655),(830,20771641878080200864011986909748715564),(836,80273342496888),(841,563016477566214189),(849,1884281),(852,16107118704),(854,25636462686),(855,1010196854899879905402200621122),(861,16107143289),(864,210015110283326),(869,3383639),(872,1720443783642275871),(873,3416445),(874,4612109404625277739030),(876,210013029621815),(880,113945870644100677341995061),(882,3383679),(883,4612122919272450531357),(884,4612100397426023039007),(889,563003284097769503),(895,3137889),(900,2892097),(903,210015110414430),(904,123709487833241),(905,1860047125753815062),(909,7708108024104677745792057365340192),(911,869283249036443676),(912,4612122918174616682528),(913,57429843203460139597349006),(918,1711436584253612092),(919,14094897806459651350560),(926,1711436584387518493),(928,1396151622304153638),(930,7969714102104837128325),(931,554661822473859659052858130574),(934,4501428926438655279142),(937,37783433305410893599178784),(938,1387141674270367780),(939,1396149973036736550),(943,1396151622304178214),(944,1013432525396369528),(945,9445602264932790042685),(951,12885893184),(952,33854018585804027585839148),(955,1720443783642538031),(957,37783396434426449659150389),(959,68727597662268),(960,1572928),(961,1396146124611698710),(967,716158662482231443),(968,100615985537171),(971,972861642084778017),(974,1585320401457348685),(977,122106120012089807289638965),(979,968378385771577503),(982,188022595969046),(983,1720443782971187231),(985,9445746394416664543327),(986,1585320400517324825),(991,72845418376549429549342860),(993,983081),(995,188022327492687),(996,123709958054038),(1000,4612100397426224365599),(1003,869295344537821337),(1004,1720443782971269151),(1009,4501501003276764282912),(1012,981899631557910648),(1014,14020088513050138124341),(1015,1585320401456832529),(1017,8154023878365960175647),(1019,9445746396066468855967),(1020,68727597809726),(1026,12986944724889504325663),(1029,262470492037476332793527459884),(1030,544969643463712790),(1031,1387141674270367764),(1032,1396151622304178198),(1035,1396146124611772457),(1036,11806353092075787296797),(1042,1441187618913247257),(1045,188022998622275),(1046,14093875475599671697463),(1048,1585320401322631193),(1049,1441187618913443888),(1053,72845344589573134576918664),(1058,1585320401456848913),(1059,72846082459332233862955144),(1061,11437373172956055117849),(1063,9445746381771072995481),(1064,1720443784515035223),(1066,9445746396616225054880),(1072,1013416029299310728),(1073,117655798030431),(1074,1966201),(1075,15033376864),(1076,1835104),(1080,1540278906819698713),(1090,1860043277261791294),(1091,106115154411670),(1097,123708212748441),(1098,1720442134777831503),(1099,1013428127618293917),(1103,126035017979635242799374362),(1104,262474118076930293647676858374),(1105,1819512527936544812),(1109,6936696433977169444957),(1116,8302007711304795758740),(1119,716156463525953656),(1127,8892344073304957091960),(1129,8080394567646874599564),(1136,15436021801),(1137,16107110441),(1139,1585335794821341216),(1143,1261029338288168967),(1144,5645361291824506896504),(1151,11363757328497979400217),(1153,8892344072205176938656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518463,get4 s2518463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4c2005c21902c1 0xe3c022400d8afe 0x75c0ce40278e8e 0x176439e40298396) (w 0x9f4043402b87e2 0xcea002c081000a 0x1eb4229837f0f3a 0x1c4c2d2862f0786)) (q (w 0x175c2ef86cb0dca 0x104c34383f10e7a 0xe42018c0030d2e 0x143415580c908be) (w 0x22544058355048e 0x17ac26586c10e1e 0x16342c884fd0da6 0x1acc343862f0b26))) (q (q (w 0x1a5c2098009023e 0xd614d84bf0006 0x9fc11680870059 0xf9c1f680350d62) (w 0x198445f801907ca 0x184406981310206 0x72c25282950062 0x18bc29a402d8012)) (q (w 0xb426685d70d96 0x1a1c09888bf0032 0xc34b84130396 0xc430880d3097e) (w 0x1e3a00cc009094a 0x34c00c806301f6 0x129400480310c22 0xb625280308033)))) (q (q (q (w 0x17dc33081490afd 0x167c2f588450da2 0x1a2201ac6cb0b22 0x474043821b0be2) (w 0x1ac4255827f0456 0x105414a80350c5e 0x75c06981310c56 0x5a405140358d2e)) (q (w 0x69417785f709d2 0xf940b287210dd2 0x18ac34b8295006a 0x1c4c229833a806b) (w 0x167c1f683430dca 0xf143a986330a96 0x10541d081a5108a 0x1ac01a403d897e))) (q (q (w 0xb4308803d0bee 0x1a5c34380190c56 0x11c425280090006 0x4c200cc6bd0ce6) (w 0x238c00c402d81a6 0x132c1b1843e806b 0xfe2eb85490b3e 0xcec24f83ed0801)) (q (w 0x1c4c20683c306fe 0xbfc17d803f0d96 0xfe14d84bf0daa 0xfa022c00310c5) (w 0x40c330803f88de 0xc430880d30262 0xc34b80090d0e 0x11400481cb094a))))) (q (q (q (q (w 0x5c401288e0808f 0x4c42bf80790712 0x17dc0eb80d30532 0x160c01e86110cc2) (w 0x129400486870062 0xc34b80470c56 0x5c10f88e0804b 0x10c0a580db008f)) (q (w 0xc343c882b900be 0x34c01f86610206 0x2434380310c22 0xc34b8045094a) (w 0xbbc3f98170807f 0x221c15e82e900fe 0x75c06980650afe 0xf430886610bee))) (q (q (w 0x2434380310b06 0xfc31580030d2e 0x6401a8025094a 0x4c200cc6730d7a) (w 0x18c09840258666 0xac00286108063 0x1ae421d84df0826 0x18a015c0030d2e)) (q (w 0x34c09880358f1e 0x240e583f10c22 0xa9c0f085f6807b 0x13f42d284430742) (w 0x12fc26685e10bbe 0xc34b829b0826 0x2435e803d0396 0xfe339801901b2)))) (q (q (q (w 0x6c42fb806b0049 0xa5400b86110826 0xae410b82130056 0x72c01f8661061a) (w 0x2400c80d90ce6 0x9635e80030d2e 0x1ac41a382ef0821 0x27a01fc6b908d6)) (q (w 0x114c0bd852100ea 0x1b94442823101da 0x11a428386d30d96 0x16842cf83ed0afa) (w 0xf14390817f0b52 0x17dc1d081a5108a 0x34c098804f00d6 0x12fc240861103ae))) (q (q (w 0x105406c86b30d0e 0xc34b86b10012 0x198401f818f094a 0x94315841501e6) (w 0x19cc00186970d7a 0xae200cc01901b2 0x34c1868181008e 0x663e18018804b)) (q (w 0x15ec04188bf0319 0x202c1ba8437010a 0x5c4359868705de 0xe640108350807f) (w 0x15c0fb82a90682 0x8bc27e85750a42 0x3bc2f685e9040e 0xfc36a86c10e9a)))))) (q (q (q (q (q (w 0x1a1c1f283e707da 0x12fc14d84130d66 0x34c1b382e305aa 0xb3400482e50c22) (w 0x1a5c21d85830c56 0x5542cf40218006 0xfe20983a10c76 0x6f4319849f0fc5)) (q (w 0xbfc2a1852b007e 0x1acc23786d50d62 0x3c201fc4bf0826 0xe84237863b0dfe) (w 0x155c40b40438826 0x22ac27a40458eee 0x18ac18a816f01a6 0xac193832d0c22))) (q (q (w 0x1af426f82e50052 0x19cc00486b9073e 0xabc21d8019059a 0xf940c3803c8057) (w 0x34c1b382690c76 0x17ac2d282e50c22 0xa419182ef0d82 0x19cc14a8009055e)) (q (w 0x1af42098019059a 0xf600186970056 0x17dc102806b0455 0x18ac0798845056e) (w 0x17ac2ad85a5007a 0xc8c17786c10bda 0xac14a86bd0052 0x19cc00482af0536)))) (q (q (q (w 0x1a5c2098019059a 0x4419340298006 0x6540ae861109be 0xdb42cf84850892) (w 0x1ae41cf846b0d62 0x1a5c209843b059a 0x1ac03d800c8023 0x169442280d30bee)) (q (w 0x46c360862b0bd6 0x75c27482ef061a 0xa5435e82e50c22 0x2401486610022) (w 0x104c00c82cd0ce6 0x11e4006c0030d2e 0xdd402140118d72 0x17c07c85f7010a))) (q (q (w 0x12fc25281750302 0xa606981cb0d7a 0xa643df807f01f1 0x5941ba80430bee) (w 0x151406c85bd0052 0x840228611007e 0x12fc17282d505c6 0x72c00884a50d7a)) (q (w 0x47c35985830c56 0x6416686730012 0x8600680030d2e 0xc8a012c1030049) (w 0xa614c807f0236 0x104c31983030c69 0x27c0bd86c08057 0x167c01585070dca))))) (q (q (q (q (w 0xe840d288450b52 0x18ac01485f700b6 0x5c409e8073004a 0xf9c1f680d302da) (w 0x104c359868707ca 0x18d2015c1d7097e 0xf620986330ee2 0x176c283817b013d)) (q (w 0x11bc3f185a9007a 0x16c1d081a5108a 0x4f403980290bee 0x18ac069816d02e2) (w 0x12fc2528413004a 0xb94308802b03ae 0x4435e82d505c6 0xb3400680210cc2))) (q (q (w 0x1a5c00486730032 0x130c06d40258006 0x40c15c83230532 0x176a01ec1d7061a) (w 0x69423787e30ee2 0x132201fc4bf0826 0x1b042f386d3095a 0xc8c05382ef0726)) (q (w 0x17dc14c80290752 0x18ac0b28375007e 0x75c0158025007a 0xb9416a82e30c22) (w 0x4425286bd097e 0x104c00680210cc2 0x6416686730012 0x2ba006c0030d2e)))) (q (q (q (w 0xac42a882a501ea 0x20b437385ed09fa 0xa6c17a86bd05b6 0x104c0068009023e) (w 0xdb2008c0030d2e 0xb64224859f04ee 0x661cf84130366 0x18ac03581030059)) (q (w 0xe8c40285f70bde 0xe7c209836d0b3e 0x184434b846b0d62 0x11ac358801908f2) (w 0x198400680090d72 0x6600186970022 0x234010c0cd01a9 0x6cc1ae86bc804b))) (q (q (w 0xc34b8413001a 0x7043c880308053 0x1af2015c0d30206 0x34015862b0de6) (w 0x184400480110cc2 0x1c240dd402b8052 0x194478402d877e 0xf61ad81648063)) (q (w 0xbac148883b02b1 0xfe00480d311a6 0xfa021c3130121 0x3418b843b007a) (w 0x2340a58722807b 0x1fc344813b0066 0xc4021803d00f2 0x17dc2f781030f22))))))) (q (q (q (q (q (q (w 0x240be802d0c56 0x1a5c00886610826 0xac00c843b0006 0x460148611001a) (w 0x3400882db0d79 0x5dc0108134801b 0xf4c0f28173117e 0x4633986a10c82)) (q (w 0xc34b83c10f5d 0xb9435c862b0d7a 0x2400680110d7a 0x115a00cc6110cc2) (w 0x4406982e107ba 0x7941e984030c82 0x64014c6a10ce6 0x66004800d0006))) (q (q (w 0xb1c17680110629 0x137414a8015109e 0x3435080090032 0x2400180290ce6) (w 0x94c3d94011801a 0x6bc0ad85f70b3a 0x1fdc35e82df080a 0x18ac0e686b90d66)) (q (w 0xc34b861105e6 0x3435083d305ea 0x4418b84e10012 0x21543f440198cc2) (w 0xc5c27087f708ae 0x100c1e981d90022 0x3435080191126 0x198434b84610012)))) (q (q (q (w 0x17b43ec40198006 0xa631585810ab6 0x1ac42380250269 0x960e683d3052e) (w 0x624049849d089d 0xa5c0358847004a 0xb7c0d785f70762 0x198435981cd0d7a)) (q (w 0x1a841e980190022 0x18aa012c009001a 0xc34b802505e6 0x113a012c6610022) (w 0xbc3b088d3119e 0x100c0ec83d300ee 0x158a015c0d31126 0x1a8401588bf006a))) (q (q (w 0xa400480d3001a 0x1a5c01286110d7a 0x6400886610006 0x22e400e80408023) (w 0x18a00cc3d3039a 0xca4004401d81fa 0x96008800d0d42 0xc34b80b50639)) (q (w 0x8410b862b0ce6 0xb640ca8019026e 0xf4c02081d90c22 0x2400686a10022) (w 0x4fa014c0250ce6 0x17b41f982730a52 0x1f6421287d1063a 0x1af401480d905f2))))) (q (q (q (q (w 0x7642fb861105b2 0x1a1c020819503c6 0x19cc00186970d66 0x6431583d3004a) (w 0x2400686a10022 0x22444f85208053 0xfcc13782730a52 0xc742f685e707d6)) (q (w 0xbe43ec87d1097e 0x76430882db0346 0x2e409a86bd027a 0x1ac06680fd0bee) (w 0x64315802900c6 0x1a5c359868707a6 0x4400686a10006 0x1f0c01286730012))) (q (q (w 0x18b42c186628007 0x3643280028013 0x12f42e381450165 0x22841fd40118006) (w 0x9615786470a7e 0x842014c0371141 0x14b41db84bb07b2 0xb8c012402b83fe)) (q (w 0x14642ad880f01ce 0x184312402589fa 0x11dc001402d8cb6 0x181402c85f2805f) (w 0x183402c85f48063 0x193c00d80028067 0xd60f480028037 0xd4201ec47b0005)))) (q (q (q (w 0xfe12181bf073a 0x53c07b40418a56 0xa021c219052a 0x86427340458b5a) (w 0x12e2688534808f 0x3c41c6840f0cf9 0x13625f88e70e5e 0x31405f84410055)) (q (w 0x12fc40787550efe 0x16942e884fd0b92 0x1a4c14d84bd0b9e 0xd4c269402b8006) (w 0x92027c53d07b6 0x12ec0278001017e 0xb54067823503da 0xa742da804d0056))) (q (q (w 0x1b942e884fd0b92 0x1a4c14d85cf0b4a 0xc25e85c70c8a 0xc23986a5097e) (w 0xc25288670c8e 0xcea000c00d008a 0x1b041f3837904ba 0x20c43da83630e1e)) (q (w 0x172436984bf0836 0x173c2d285c70dca 0xa012c003097a 0x6000802b8b32) (w 0x1a44306802d0cd9 0x1a3c021866a805b 0x10d4012802d08e6 0x1cf41578119094a)))))) (q (q (q (q (q (w 0xc25e85c90da6 0xbbc3d3861a804b 0x10c33286510de6 0x9434086770432) (w 0xc25e85d10ade 0xb62398336804b 0xda408b800b047e 0xbc43f6877f0c42)) (q (w 0xb6c18c82f905ee 0x1a7434680430cd2 0x129400080250cf6 0x1b4c02284bf001a) (w 0x11ec00184bd0b92 0x142400940018006 0x2e21d878109ba 0x2c012c1850005))) (q (q (w 0x342ca86e10c62 0x174427e855b008a 0x2e0008003097a 0x3432784dd03a5) (w 0x18a42f9404d8c2e 0x225c3e483b101b2 0x13418b801b085e 0x174428c800d0c2e)) (q (w 0xc200dc003097a 0x137400981df03ce 0xc25e85d10a32 0x4c33c864e8027) (w 0x2c08c86550036 0x12f4022800d0c8e 0xca005c0010006 0xa5402480430076)))) (q (q (q (w 0x146400680250f02 0x400184bd0ba2 0x12a42c440138016 0x12f42e8856f104a) (w 0xb200dc00305b6 0x15bc18884fd043a 0xda42e386e50ba2 0x172436984bf0fda)) (q (w 0xc16d877f097a 0xd4c39685e4804b 0x12342a2859b07ea 0xc6401a82f10d1e) (w 0xc441b4801b0cee 0x4c16d87ed0efe 0x129400582af0232 0x15bc02284bf001a))) (q (q (w 0x1b942e486d30ba2 0x10ec00184bd0b8e 0x6001847b0002 0x202c2958051007d) (w 0x124447780390846 0x1eb43c1804b0f46 0x191434f80c5017e 0x2cc34980eb1096)) (q (w 0x156c25f80110b2a 0x1b4c2e884fd0a32 0x15dc2e386cb0b92 0x2e00184bd0b9e) (w 0x9c2318215002d 0x12c24a82ef01b2 0x214414a81c50d82 0x195c32786170826))))) (q (q (q (q (w 0x1294005865b0356 0x174428c8045001a 0xc25e85c70dca 0x2e32380010776) (w 0x171c07284250095 0xc25e85d10a32 0x1e8c020880a8023 0x4e0018693097e)) (q (w 0x18dc26e82950ec5 0x23bc0ca80130b2e 0x14e401c842300a2 0x1eb43c1804b05de) (w 0x212c32280c5017e 0x12fc2ca80b301d6 0x174427e85190ab6 0x171c36585c90da6))) (q (q (w 0xc25e85cf0aee 0x4e21d84a50022 0xf843fc82370d81 0x174427e821d0136) (w 0x171c37285c90da6 0x166200dc003097a 0x191c008800b0026 0xc022800d094a)) (q (w 0x11c306400b8002 0x84c15d40138c12 0x189200bc30d002e 0x5c013c621008e) (w 0x139a009c2950026 0xabc33686690c7e 0x1a7410c82ba802f 0x1a7a016c30d0eee)))) (q (q (q (w 0x4a018c47f10a2 0x9c016801b0186 0xc400b82af094a 0xc25e85c70dca) (w 0x21c419880108027 0xc25e85c70d96 0x4400980448023 0x2c00684a50002)) (q (w 0x7bc47f86008027 0xcc10c822903e6 0x137414a80490076 0x6e3b78002802f) (w 0x174428c84fd002e 0x12940088003097a 0x4022800b0026 0x2e001847b001a))) (q (q (w 0x174427e809b0049 0x1a6a008c003097a 0x131c0fe88a3091a 0x165c2e386cb0632) (w 0xb6c3bf8369062e 0x172436984bf0fda 0x19ea009c003097a 0x1b2c00880131056)) (q (w 0x129400184bd0b8e 0x1eb43e3808e8023 0x1c6c32e81210972 0xbc401281fd1146) (w 0x13f42b78319006a 0x165c2e386cb0ba2 0xb6c3bf8369062e 0x172436984bf0fda)))))))) (q (q (q (q (q (q (w 0x10ec21c8003097a 0x400584a50022 0xc2368045001a 0x42fe80028003) (w 0xb5c2b088328003 0xbd4014875e8017 0x461f686ae801b 0x400184550309)) (q (w 0x12f2009c0030d46 0x38c33540178dc2 0x417282db0c16 0x14ca012c00310ca) (w 0x13f436980370cba 0x1b042f685e70ab6 0x2b407f83c70816 0xa6c000843900c6))) (q (q (w 0xb7c3054027897e 0xc0998563032a 0x90412540298002 0x36440885150aaa) (w 0x1544152801f0052 0x1a9425f829b04b6 0xa4430866a8053 0x16b42398025004e)) (q (w 0x1c4401085890602 0xf44009859902be 0x219c00181850002 0x10e400b40138006) (w 0x4c35140178006 0x9ec13840138006 0x3c07f810900c6 0xc23b8012804b)))) (q (q (q (w 0x5410182628027 0x5614a84dd0c82 0x3c25380690e89 0x94000400f8002) (w 0x18c3cb83f8804b 0x41c07e85890042 0xb6c2cc818f0032 0x16b400083d30006)) (q (w 0x6600988690006 0x21a400183290edd 0x5432740278002 0x9e0008869004e) (w 0x9c32f83290ce1 0x6600c800110d2 0x5e00180170b59 0x137448183610131))) (q (q (w 0xc3b7858903ca 0x2013c00107a6 0x16140134015802a 0x21a400b80150cea) (w 0xc35480130032 0x4e00186a3005e 0x69c30f8103031d 0x46400084390caa)) (q (w 0x5e409b40158006 0x842cc80178216 0x400a83cf02be 0x5622e80130006) (w 0x171c209836d0b31 0x5422e8013097a 0x2bc15340158006 0x66000811f054a))))) (q (q (q (q (w 0x102c34c83cf078d 0xb3c006825909b2 0x1d0401b84830032 0x13f437288190016) (w 0x171c06c856f0ab6 0x425e880d0ba2 0xc14d845d0026 0x10e43bd801505ea)) (q (w 0x5417a800308ba 0x117400982f509e6 0x92005c0150006 0xa4c116400d879e) (w 0xb0c285401580d6 0x1b2c2ad8001023e 0xa9c152801f0b8e 0x12f42e884fd0536))) (q (q (w 0xdf400840198006 0xe84029863b06a2 0x47c21c8419037a 0x16942bb85830002) (w 0x150c29585450b9e 0x1b6434986ad0eee 0x8c20985c70dca 0xc25e85d109fa)) (q (w 0x1ddc00c80cf022a 0xb0c21c867506ee 0x1b2c14d85d10ab6 0x12f42e386e50d5a) (w 0x4600180130826 0xc8c193829509bd 0x6438f82ef059a 0x104c21d83770d82)))) (q (q (q (w 0x12f42e386e50b06 0x82200fc0010006 0xb3426f82950b86 0x10ec3098019000a) (w 0x240e584bd0826 0xc1578013003e 0x117400580110002 0x7cc17f82d28013)) (q (w 0x421c80150412 0x17442ad82c309fa 0x1b9435686cb0536 0x4c20984bd0b8e) (w 0x1fbc2fc800308ba 0x104c25e85cf0b4a 0x24001845d0026 0x4c0058011003e))) (q (q (w 0x2c00d400988ba 0x26004802a8023 0x240c7801d0955 0x21940088001052a) (w 0x1e3c30f40098006 0x1a40318615099e 0x5600080d30012 0x400a82650455)) (q (w 0x2c200ac011052a 0x663038601079e 0x1b94368871f002a 0x4c2e885c70ab6) (w 0x4008800908ba 0x6e0eb8024802b 0x4002800d0c3d 0x137c368871f0032)))))) (q (q (q (q (w 0x12f42e380150dca 0x1174009843b0006 0xdbc00080110012 0x12fc001845d0026) (w 0x140058674800b 0x75c00686988023 0x1400486130002 0x96419d400d8022)) (q (w 0xfbc18086030eae 0x16941f4862d0502 0x171c2e7855b0dca 0xc21c84bd0ba2) (w 0x4c0038431094a 0x54c00083cf0162 0x14008800d0d32 0xa006c45d0012))) (q (q (w 0x16002800d0d76 0x3633384550c9d 0x40c7812f01ed 0x75c00782c90432) (w 0x1f5c30f84810c0e 0x117400986550432 0x24002800d0006 0x1812007c0010016)) (q (w 0x5c30b84810036 0xf3c00380b10042 0x3422e8013001e 0x40058009000a) (w 0x3dc03484a6801f 0x24002800d031e 0xb2410c80010016 0x2400280030caa)))) (q (w 0x8400b86628023 0x3c00883cf000e 0x2c0048005001a 0xf400186a30002) (w 0xb56 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h52 h58 h59 h63 h64 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2518463 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z921,(R u106 Z2366 106),Z3940⟩,⟨Z288,Z1216,(R u37 (R u21 Z2719 21) 37),Z4089⟩,⟨Z543,(R u63 Z1572 63),Z3375,Z543⟩,⟨Z749,(R u37 Z1972 37),Z3668,Z749⟩⟩,⟨⟨(R u1 Z44 1),Z982,(R u63 Z2398 63),Z3972⟩,⟨Z379,(R u57 Z1248 57),Z2839,(R Z4138 u124 124)⟩,⟨Z566,(R (R Z1632 u28 28) u64 64),Z3456,Z566⟩,⟨Z784,(R u36 Z2029 36),Z3759,Z784⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1077 21),Z2450,(R Z4026 u114 114)⟩,⟨Z465,(R (R Z1393 u89 89) u123 123),(R u57 Z3111 57),Z465⟩,⟨Z622,(R u36 Z1770 36),Z3522,Z622⟩,⟨Z804,(R (R Z2194 u44 44) u59 59),Z3833,Z804⟩⟩,⟨⟨Z173,(R u85 Z1157 85),Z2613,(R Z4062 u124 124)⟩,⟨Z517,Z1517,(R (R (R Z3312 u124 124) u126 126) u127 127),Z517⟩,⟨Z694,(R u37 Z1907 37),Z3612,Z694⟩,⟨Z820,(R u101 Z2317 101),Z3879,Z820⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z944,(R Z2379 u126 126),Z3952⟩,⟨Z309,Z1220,Z2764,(R Z4098 u124 124)⟩,⟨Z547,Z1582,Z3408,Z547⟩,⟨Z768,(R u101 Z1988 101),Z3703,Z768⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1037 u92 92) u116 116),Z2409,Z3977⟩,⟨Z404,(R (R Z1312 u28 28) u58 58),(R u52 Z2866 52),(R Z4144 u114 114)⟩,⟨(R (R Z589 u28 28) u44 44),Z1656,Z3467,(R (R Z589 u28 28) u44 44)⟩,⟨Z788,Z2047,Z3764,Z788⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1085 21),(R (R Z2460 u44 44) u64 64),(R (R Z4042 u90 90) u114 114)⟩,⟨(R Z481 u42 42),(R u85 Z1481 85),(R (R Z3179 u58 58) u64 64),(R Z481 u42 42)⟩,⟨Z645,Z1808,Z3563,Z645⟩,⟨Z808,(R (R Z2220 u105 105) u123 123),Z3859,Z808⟩⟩,⟨⟨Z181,Z1180,(R u52 (R u36 Z2650 36) 52),Z4070⟩,⟨Z521,Z1540,Z3319,Z521⟩,⟨Z717,(R u37 Z1913 37),Z3616,Z717⟩,⟨(R u21 (R u1 Z836 1) 21),Z2333,Z3883,(R u21 (R u1 Z836 1) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z959,Z2387,(R Z3958 u124 124)⟩,⟨Z334,Z1224,Z2776,Z4126⟩,⟨Z554,Z1591,Z3432,Z554⟩,⟨Z775,(R u101 Z1999 101),Z3722,Z775⟩⟩,⟨⟨Z88,(R u21 Z1046 21),Z2417,Z3998⟩,⟨(R u1 Z417 1),(R (R Z1363 u28 28) u59 59),(R Z2910 u116 116),(R Z4151 u124 124)⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1677 1) 37),Z3491,(R Z612 u92 92)⟩,⟨Z792,Z2057,Z3813,Z792⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1112 85),Z2484,Z4051⟩,⟨Z496,Z1504,(R (R Z3184 u58 58) u64 64),Z496⟩,⟨(R Z670 u69 69),(R (R u36 Z1840 36) u44 44),Z3570,(R Z670 u69 69)⟩,⟨Z812,Z2256,Z3864,Z812⟩⟩,⟨⟨(R Z191 u100 100),Z1193,(R u52 (R u36 Z2659 36) 52),Z4075⟩,⟨Z530,(R u63 Z1557 63),Z3325,Z530⟩,⟨Z723,(R u101 Z1934 101),Z3620,Z723⟩,⟨(R u85 (R u65 Z868 65) 85),Z2345,Z3897,(R u85 (R u65 Z868 65) 85)⟩⟩⟩,⟨⟨⟨Z35,Z971,Z2391,Z3966⟩,⟨(R Z349 u69 69),Z1228,(R u63 Z2823 63),(R Z4131 u126 126)⟩,⟨Z558,(R (R Z1628 u28 28) u64 64),Z3439,Z558⟩,⟨Z779,(R u36 Z2016 36),Z3747,Z779⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1062 85),(R Z2432 u127 127),Z4010⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1388 u89 89) u92 92),(R u57 Z2928 57),(R Z4162 u124 124)⟩,⟨(R Z616 u92 92),Z1712,Z3505,(R Z616 u92 92)⟩,⟨Z796,(R u106 (R Z2165 u105 105) 106),Z3823,Z796⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1142 21),Z2511,(R Z4057 u114 114)⟩,⟨Z512,Z1512,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z512⟩,⟨Z681,(R u101 Z1891 101),Z3578,Z681⟩,⟨Z816,(R u37 Z2281 37),Z3874,Z816⟩⟩,⟨⟨Z284,Z1202,(R u52 (R u36 Z2666 36) 52),Z4084⟩,⟨Z538,(R u63 Z1563 63),Z3333,Z538⟩,⟨Z737,(R u37 Z1960 37),Z3661,Z737⟩,⟨Z898,(R Z2354 u42 42),(R Z3916 u126 126),Z898⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z934 u90 90) u114 114),(R u106 Z2368 106),(R Z3944 u90 90)⟩,⟨Z291,Z1217,(R u37 (R u21 Z2720 21) 37),Z4093⟩,⟨Z544,(R u63 Z1573 63),Z3384,Z544⟩,⟨Z750,(R u37 Z1974 37),Z3670,Z750⟩⟩,⟨⟨(R u1 Z45 1),Z989,(R u63 Z2399 63),(R Z3973 u114 114)⟩,⟨Z400,(R u57 Z1251 57),(R Z2858 u127 127),(R Z4141 u114 114)⟩,⟨(R Z586 u28 28),(R Z1653 u92 92),Z3458,(R Z586 u28 28)⟩,⟨Z785,Z2031,Z3760,Z785⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1078 21),(R (R Z2456 u44 44) u64 64),Z4028⟩,⟨Z471,(R u21 Z1449 21),(R u57 Z3112 57),Z471⟩,⟨(R Z640 u5 5),(R u36 Z1773 36),Z3524,(R Z640 u5 5)⟩,⟨Z805,(R (R Z2195 u44 44) u59 59),Z3835,Z805⟩⟩,⟨⟨Z175,(R u85 Z1166 85),(R (R Z2643 u113 113) u116 116),(R Z4063 u126 126)⟩,⟨Z518,Z1518,(R (R (R Z3313 u124 124) u126 126) u127 127),Z518⟩,⟨Z697,(R u37 Z1908 37),Z3613,Z697⟩,⟨Z821,(R (R Z2325 u105 105) u125 125),Z3880,Z821⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z945,Z2382,(R Z3953 u114 114)⟩,⟨(R Z326 u5 5),Z1221,Z2770,(R Z4099 u126 126)⟩,⟨Z548,Z1584,Z3412,Z548⟩,⟨Z771,(R u101 Z1995 101),Z3716,Z771⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1040 u92 92) u116 116),Z2412,(R Z3978 u124 124)⟩,⟨Z405,(R Z1313 u58 58),(R Z2907 u116 116),(R (R Z4145 u114 114) u124 124)⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1657 u92 92),Z3473,(R (R Z590 u28 28) u44 44)⟩,⟨Z789,Z2051,Z3765,Z789⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1107 85),(R (R Z2461 u44 44) u64 64),(R Z4044 u90 90)⟩,⟨Z486,(R u85 Z1487 85),(R (R Z3180 u58 58) u64 64),Z486⟩,⟨Z647,Z1811,Z3564,Z647⟩,⟨Z809,(R (R Z2222 u105 105) u123 123),Z3860,Z809⟩⟩,⟨⟨Z184,Z1182,(R u52 (R u36 Z2653 36) 52),(R Z4071 u114 114)⟩,⟨Z522,(R (R Z1548 u90 90) u126 126),Z3321,Z522⟩,⟨Z719,(R u37 Z1915 37),Z3617,Z719⟩,⟨(R u21 (R u1 Z842 1) 21),Z2339,Z3885,(R u21 (R u1 Z842 1) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z967,(R u63 Z2388 63),(R Z3959 u126 126)⟩,⟨Z335,Z1225,Z2795,Z4127⟩,⟨Z555,Z1596,Z3433,Z555⟩,⟨Z776,(R u101 Z2000 101),Z3724,Z776⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1050 21),Z2421,(R Z4001 u114 114)⟩,⟨Z429,(R (R Z1364 u28 28) u59 59),(R Z2911 u116 116),(R Z4156 u124 124)⟩,⟨Z613,(R u37 (R u1 Z1678 1) 37),Z3495,Z613⟩,⟨Z793,(R u57 Z2076 57),Z3816,Z793⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1131 21),Z2485,Z4052⟩,⟨(R u106 Z498 106),Z1506,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u106 Z498 106)⟩,⟨Z671,(R u37 Z1879 37),Z3572,Z671⟩,⟨Z813,(R u106 Z2262 106),Z3866,Z813⟩⟩,⟨⟨Z247,Z1196,(R u52 (R u36 Z2661 36) 52),(R Z4076 u124 124)⟩,⟨Z531,Z1559,Z3327,Z531⟩,⟨Z724,Z1957,Z3652,Z724⟩,⟨Z883,Z2349,Z3902,Z883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z972,(R u63 Z2392 63),Z3967⟩,⟨(R Z352 u69 69),(R u57 Z1239 57),(R u63 Z2824 63),(R Z4133 u114 114)⟩,⟨Z559,(R (R Z1629 u28 28) u64 64),Z3443,Z559⟩,⟨Z780,(R u36 Z2022 36),Z3749,Z780⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1064 85),Z2435,(R Z4011 u124 124)⟩,⟨Z459,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4163 u126 126)⟩,⟨(R Z617 u92 92),(R u106 Z1756 106),Z3517,(R Z617 u92 92)⟩,⟨Z797,Z2170,Z3824,Z797⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1143 21),(R u52 Z2553 52),Z4058⟩,⟨Z513,Z1513,(R u63 (R Z3237 u59 59) 63),Z513⟩,⟨Z684,(R u101 Z1895 101),Z3579,Z684⟩,⟨Z817,(R u37 Z2287 37),Z3875,Z817⟩⟩,⟨⟨Z285,Z1205,(R u52 (R u36 Z2667 36) 52),Z4085⟩,⟨Z539,(R u63 Z1566 63),Z3337,Z539⟩,⟨Z741,(R u37 Z1961 37),Z3663,Z741⟩,⟨Z901,(R u106 Z2356 106),Z3924,Z901⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z936,Z2370,Z3945⟩,⟨Z293,Z1218,(R u101 (R u85 Z2742 85) 101),Z4096⟩,⟨Z545,Z1574,Z3395,Z545⟩,⟨Z751,(R u101 Z1985 101),Z3697,Z751⟩⟩,⟨⟨(R u65 Z62 65),Z990,(R u63 Z2401 63),Z3974⟩,⟨Z401,(R (R Z1310 u28 28) u58 58),Z2859,(R Z4142 u114 114)⟩,⟨(R Z587 u44 44),(R Z1654 u92 92),Z3460,(R Z587 u44 44)⟩,⟨Z786,Z2045,Z3762,Z786⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1080 21),(R (R Z2458 u44 44) u64 64),(R Z4031 u124 124)⟩,⟨Z473,Z1470,(R u63 (R u57 Z3117 57) 63),Z473⟩,⟨(R Z642 u5 5),(R u36 Z1774 36),Z3525,(R Z642 u5 5)⟩,⟨Z806,(R (R Z2217 u105 105) u123 123),Z3854,Z806⟩⟩,⟨⟨Z178,(R u85 Z1167 85),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4065⟩,⟨Z519,Z1519,Z3317,Z519⟩,⟨Z700,(R u37 Z1910 37),Z3614,Z700⟩,⟨Z822,Z2329,Z3881,Z822⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z954,Z2383,Z3954⟩,⟨Z331,Z1222,Z2771,Z4124⟩,⟨Z550,Z1585,Z3420,Z550⟩,⟨Z773,(R u101 Z1996 101),Z3718,Z773⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1041 u92 92) u116 116),Z2413,(R Z3979 u126 126)⟩,⟨Z406,(R (R Z1314 u28 28) u58 58),(R Z2908 u116 116),(R (R Z4146 u114 114) u126 126)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1658 u92 92),Z3488,(R (R Z591 u28 28) u44 44)⟩,⟨Z790,Z2052,Z3769,Z790⟩⟩,⟨⟨Z139,(R u85 Z1110 85),Z2482,(R (R Z4047 u90 90) u124 124)⟩,⟨(R u106 Z489 106),Z1500,(R (R Z3181 u58 58) u64 64),(R u106 Z489 106)⟩,⟨Z648,(R Z1813 u100 100),Z3566,Z648⟩,⟨Z810,(R u106 Z2250 106),Z3861,Z810⟩⟩,⟨⟨(R Z189 u100 100),Z1187,(R u52 (R u36 Z2655 36) 52),Z4072⟩,⟨Z525,(R (R Z1551 u90 90) u126 126),Z3322,Z525⟩,⟨Z720,(R u101 Z1932 101),Z3618,Z720⟩,⟨(R u21 (R u1 Z849 1) 21),Z2343,Z3886,(R u21 (R u1 Z849 1) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z969,Z2389,Z3962⟩,⟨Z343,Z1226,Z2806,Z4129⟩,⟨Z556,(R Z1605 u127 127),Z3434,Z556⟩,⟨Z777,Z2009,Z3742,Z777⟩⟩,⟨⟨(R u1 Z99 1),(R u21 (R Z1059 u5 5) 21),Z2426,(R Z4002 u114 114)⟩,⟨(R u65 Z434 65),(R (R Z1365 u28 28) u59 59),(R u57 Z2924 57),(R Z4157 u124 124)⟩,⟨(R Z614 u92 92),(R u101 (R u65 Z1692 65) 101),Z3500,(R Z614 u92 92)⟩,⟨Z794,(R u57 Z2080 57),Z3820,Z794⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1133 21),Z2486,Z4055⟩,⟨(R u106 Z500 106),Z1507,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u106 Z500 106)⟩,⟨Z674,(R u37 (R Z1888 u5 5) 37),Z3574,Z674⟩,⟨Z814,(R (R Z2274 u100 100) u124 124),Z3868,Z814⟩⟩,⟨⟨Z259,Z1199,(R u52 (R u36 Z2663 36) 52),(R Z4077 u126 126)⟩,⟨Z532,(R u63 Z1560 63),Z3328,Z532⟩,⟨Z727,Z1958,Z3654,Z727⟩,⟨Z894,(R Z2351 u42 42),Z3911,Z894⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z979,(R u63 Z2394 63),Z3968⟩,⟨Z374,(R u57 Z1242 57),Z2829,Z4134⟩,⟨Z564,(R Z1630 u64 64),Z3445,Z564⟩,⟨Z781,(R u36 Z2024 36),Z3756,Z781⟩⟩,⟨⟨(R u65 Z116 65),(R u85 (R Z1075 u69 69) 85),Z2439,(R Z4012 u124 124)⟩,⟨Z460,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4165 u124 124) u126 126)⟩,⟨Z618,(R (R Z1761 u100 100) u114 114),Z3519,Z618⟩,⟨Z798,(R (R Z2191 u44 44) u59 59),Z3825,Z798⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1144 21),Z2594,Z4059⟩,⟨Z515,Z1515,Z3310,Z515⟩,⟨Z687,(R u101 (R Z1904 u69 69) 101),Z3591,Z687⟩,⟨Z818,(R u37 Z2291 37),Z3876,Z818⟩⟩,⟨⟨Z286,Z1213,(R u37 (R u21 Z2710 21) 37),(R Z4087 u114 114)⟩,⟨Z541,(R u63 Z1569 63),Z3339,Z541⟩,⟨Z747,(R u37 Z1969 37),Z3665,Z747⟩,⟨Z903,Z2359,(R Z3932 u114 114),Z903⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z941,(R u106 Z2373 106),Z3951⟩,⟨Z308,Z1219,Z2753,(R Z4097 u124 124)⟩,⟨Z546,Z1580,Z3399,Z546⟩,⟨Z762,(R u101 Z1986 101),Z3701,Z762⟩⟩,⟨⟨(R u65 Z63 65),(R Z1036 u92 92),(R u63 Z2402 63),Z3975⟩,⟨Z403,(R (R Z1311 u28 28) u58 58),Z2863,(R Z4143 u114 114)⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1655 u92 92),Z3465,(R (R Z588 u28 28) u44 44)⟩,⟨Z787,Z2046,Z3763,Z787⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1083 21),(R Z2459 u64 64),(R Z4036 u90 90)⟩,⟨Z476,(R u85 Z1475 85),(R u63 (R u57 Z3118 57) 63),Z476⟩,⟨(R Z643 u5 5),Z1782,Z3546,(R Z643 u5 5)⟩,⟨Z807,(R (R Z2219 u105 105) u123 123),Z3858,Z807⟩⟩,⟨⟨Z179,(R u85 Z1171 85),(R (R Z2646 u113 113) u123 123),Z4069⟩,⟨Z520,Z1529,Z3318,Z520⟩,⟨Z705,(R u37 Z1911 37),Z3615,Z705⟩,⟨Z823,Z2332,Z3882,Z823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z956,(R u63 Z2385 63),Z3955⟩,⟨Z332,Z1223,Z2773,(R Z4125 u114 114)⟩,⟨Z551,Z1587,Z3427,Z551⟩,⟨Z774,(R u101 Z1997 101),Z3719,Z774⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1044 21),Z2415,Z3986⟩,⟨(R u1 Z408 1),Z1341,Z2909,Z4148⟩,⟨Z600,(R u37 (R u1 Z1672 1) 37),Z3489,Z600⟩,⟨Z791,Z2053,Z3810,Z791⟩⟩,⟨⟨Z141,(R u85 Z1111 85),Z2483,Z4050⟩,⟨(R u106 Z492 106),Z1501,(R Z3182 u64 64),(R u106 Z492 106)⟩,⟨(R Z665 u69 69),(R Z1814 u100 100),Z3569,(R Z665 u69 69)⟩,⟨Z811,(R u106 Z2253 106),Z3863,Z811⟩⟩,⟨⟨(R Z190 u100 100),Z1190,(R u52 (R u36 Z2657 36) 52),Z4073⟩,⟨Z528,Z1553,Z3323,Z528⟩,⟨Z721,(R u101 Z1933 101),Z3619,Z721⟩,⟨(R u85 (R u65 Z862 65) 85),Z2344,Z3896,(R u85 (R u65 Z862 65) 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z970,(R u63 Z2390 63),Z3965⟩,⟨Z346,Z1227,(R u63 Z2814 63),(R Z4130 u124 124)⟩,⟨Z557,Z1606,Z3437,Z557⟩,⟨Z778,Z2011,Z3746,Z778⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1060 85),(R Z2429 u127 127),Z4007⟩,⟨(R u65 Z443 65),(R Z1367 u59 59),(R u57 Z2925 57),(R Z4158 u126 126)⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1698 65) 101),Z3501,(R Z615 u92 92)⟩,⟨Z795,(R Z2086 u42 42),Z3821,Z795⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1140 21),Z2487,Z4056⟩,⟨(R u106 Z503 106),Z1511,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u106 Z503 106)⟩,⟨Z678,(R u101 Z1889 101),Z3575,Z678⟩,⟨Z815,(R u37 Z2278 37),Z3873,Z815⟩⟩,⟨⟨(R Z272 u5 5),Z1200,(R u52 (R u36 Z2664 36) 52),Z4083⟩,⟨Z534,(R u63 Z1562 63),Z3331,Z534⟩,⟨Z736,(R u37 Z1959 37),Z3658,Z736⟩,⟨Z897,Z2353,(R Z3915 u124 124),Z897⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z980,Z2395,Z3971⟩,⟨Z375,(R u57 Z1245 57),Z2838,Z4135⟩,⟨Z565,(R (R Z1631 u28 28) u64 64),Z3454,Z565⟩,⟨Z783,(R u36 Z2028 36),Z3758,Z783⟩⟩,⟨⟨(R u65 Z117 65),Z1076,Z2444,Z4019⟩,⟨Z462,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u63 (R u57 Z3106 57) 63),Z462⟩,⟨Z621,Z1765,Z3521,Z621⟩,⟨Z801,(R (R Z2193 u44 44) u59 59),Z3830,Z801⟩⟩,⟨⟨Z172,(R u21 Z1145 21),(R u52 Z2595 52),Z4061⟩,⟨Z516,Z1516,(R (R (R Z3311 u124 124) u126 126) u127 127),Z516⟩,⟨Z688,Z1905,Z3608,Z688⟩,⟨Z819,(R u101 Z2304 101),Z3878,Z819⟩⟩,⟨⟨Z287,Z1215,(R u37 (R u21 Z2716 21) 37),(R Z4088 u114 114)⟩,⟨Z542,(R u63 Z1571 63),Z3341,Z542⟩,⟨Z748,(R u37 Z1970 37),Z3666,Z748⟩,⟨Z906,(R u106 Z2362 106),(R Z3937 u124 124),Z906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
