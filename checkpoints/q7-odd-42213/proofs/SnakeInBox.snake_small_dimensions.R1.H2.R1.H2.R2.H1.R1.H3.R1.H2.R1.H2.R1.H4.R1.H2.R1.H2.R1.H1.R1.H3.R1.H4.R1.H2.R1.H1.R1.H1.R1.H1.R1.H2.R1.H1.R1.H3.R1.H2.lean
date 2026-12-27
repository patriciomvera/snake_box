import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2612671 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1335416) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 1925327) (lf 16577650871)) (node (node (lf 7379454313395251101828) (lf 835651) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745419407) (lf 123709085524113) (lf 3195179)) (node (lf 1237015) (lf 855784546461073558) (lf 139103322218653) (lf 3309935)) (node (lf 121508719730843) (lf 1153027620231151792) (lf 16175145161) (lf 138548666662936))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331913224) (lf 13758931085) (lf 25636487230)) (node (node (lf 96217938911367) (lf 15772221512) (lf 96217938911367) (lf 96217938911367)) (lf 91880723694654925561987088) (lf 120960574963908) (lf 3375425)) (node (lf 118207768879251) (lf 35738221977629) (lf 6376054815) (lf 3219847)) (node (lf 999903581552427150) (lf 11953868503918561476612) (lf 16980517101) (lf 131951865233436))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 16040714439) (lf 3293443)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 1108003719927611542) (lf 3244363)) (node (lf 7896026205551422750854) (lf 139100905971869) (lf 141302345474257) (lf 100065222246416)) (node (lf 6510092317) (lf 118211393167559) (lf 131407344681134) (lf 10604077086))) (node (node (node (lf 84122371432583) (lf 117660629778496) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 62128917192721) (lf 3473689)) (node (node (lf 99516339626131) (lf 983147) (lf 99516339626131) (lf 99516339626131)) (lf 103366241173668) (lf 68725987057693) (lf 3277149)) (node (lf 120407194837147) (lf 106115691405471) (lf 61029808136231) (lf 10939990040)) (node (lf 29139809902597) (lf 128106595131529) (lf 2023651) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 100066832859176) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 5436448837) (lf 2072701)) (node (node (lf 112710479126669) (lf 1925315) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 8855378520966094717072) (lf 3457327)) (node (lf 47830836387863) (lf 1107989974220062870) (lf 139103053652125) (lf 3457393)) (node (lf 990878240020267148) (lf 140750441906352) (lf 131957033337000) (lf 92369446043676))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 128104984289417) (lf 8707854109071898083468) (lf 141304224686273)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 120960574849172) (lf 3178821)) (node (lf 100615582834823) (lf 139101174472891) (lf 123710025162959) (lf 3408255)) (node (lf 6509813789) (lf 117111478853765) (lf 139104396091565) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 16040714383) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 15033262176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855234388183685070992) (lf 6376104027) (lf 3359055)) (node (lf 84122774184073) (lf 1564735) (lf 1153045214564942032) (lf 109960827043856)) (node (lf 6510092305) (lf 927851487757353094) (lf 13577312605488510992432) (lf 138549069316126))) (node (node (node (lf 110511187370119) (lf 15772155968) (lf 110511187370119) (lf 110511187370119)) (lf 4228259887) (lf 132505178595529) (lf 3522845)) (node (node (lf 99516339658901) (lf 16107110512) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 105181121531399715324264476) (lf 3375457)) (node (lf 837756402579759250) (lf 105015911309471) (lf 13208364209916567142438) (lf 105563317338136)) (node (lf 99517145063557) (lf 1044945627757707400) (lf 2056403) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 109962437656616) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 7315497029) (lf 139104127525053)) (node (node (lf 918828891648401540) (lf 1597560) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446959) (lf 14698602707) (lf 3522869)) (node (lf 47830836371475) (lf 12819341499) (lf 1826911) (lf 3375481)) (node (lf 1302559) (lf 1614019) (lf 1941739) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 1044928033423917192) (lf 7449731143) (lf 141304157569216)) (node (node (lf 7674638247921714299016) (lf 15772319828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 188022797295638) (lf 3227975)) (node (lf 118208171532435) (lf 106115557138605) (lf 122609976598687) (lf 3539327)) (node (lf 4362330129) (lf 14295801989) (lf 9298240007368015970476) (lf 105563719991326))) (node (node (node (lf 7305658333200028598407) (lf 15772074038) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 62127843434569) (lf 3490067)) (node (node (lf 15944596496389) (lf 138553498501216) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 14967070875) (lf 3391829)) (node (lf 84122707067016) (lf 4362592303) (lf 15637979301) (lf 9664512016)) (node (lf 303139) (lf 44535120453701) (lf 141303419314385) (lf 12080930868))) (node (node (node (lf 110510650499205) (lf 13422362691) (lf 110510650499205) (lf 110510650499205)) (lf 4228243471) (lf 132505178595473) (lf 3227941)) (node (lf 117110136316053) (lf 170428463505430) (lf 139103053766869) (lf 3424615)) (node (lf 981886983952621714) (lf 1581121) (lf 62129454243881) (lf 116558433779736)) (node (lf 12148121765) (lf 745551) (lf 1728691) (lf 835619)))) (node (node (node (node (lf 1409359877) (lf 11275124776) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 15906513101) (lf 1139548160517701820)) (node (node (lf 113809185431687) (lf 117661166649416) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 1531274456545656852) (lf 3473719)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 6510338127) (lf 3473785)) (node (lf 855771350710796430) (lf 1613893) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 131953475846196) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 14966989007) (lf 3187075)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 135804653068487) (lf 3490121)) (node (lf 118209782210711) (lf 139101174472877) (lf 1843297) (lf 9663963152)) (node (lf 4362313753) (lf 56630687899719) (lf 7584210991) (lf 116558836432926))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 12684992677) (lf 62128917192781) (lf 3277079)) (node (node (lf 83418980732527781374738436) (lf 983142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661720085) (lf 1810525) (lf 3490135)) (node (lf 10404224882845128286226) (lf 4228309039) (lf 127558517031076) (lf 138548129792016)) (node (lf 1466531) (lf 12101424440460528091144) (lf 9445818464107209818288) (lf 12886237248))) (node (node (node (lf 92919001391241) (lf 14362001475) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 132506252353741) (lf 3457321)) (node (lf 117110136283269) (lf 105015642742935) (lf 139103322218709) (lf 3178861)) (node (lf 6241361941) (lf 106115691421873) (lf 66528037642313) (lf 10201423896)) (node (lf 30239724216359) (lf 1794253) (lf 991285) (lf 1925283))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449571) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 1794243) (lf 25233924200)) (node (node (lf 7379454317793297612932) (lf 1597542) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040452263) (lf 132505178546321) (lf 3244331)) (node (lf 30238247673875) (lf 1107989974220161190) (lf 139103053717709) (lf 3342703)) (node (lf 103914386137229) (lf 140750441922748) (lf 16175145129) (lf 86871887822876))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 15906611405) (lf 25636356158)) (node (node (lf 113810124955783) (lf 131954818023496) (lf 113810124955783) (lf 113810124955783)) (lf 91882494649641645491191824) (lf 120960574963860) (lf 3440961)) (node (lf 87421443301511) (lf 68723839311925) (lf 105784551419033653416149022) (lf 3416479)) (node (lf 2080612377) (lf 117111747322053) (lf 16175177933) (lf 10469965852))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 13893165199) (lf 3326211)) (node (node (lf 14161207443) (lf 14362280022) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 1108007568553853078) (lf 3260747)) (node (lf 1253401) (lf 139100905906333) (lf 1153045214564942032) (lf 105562780467216)) (node (lf 4362280977) (lf 113812943986823) (lf 1974385) (lf 15771877406))) (node (node (node (lf 92918464454791) (lf 123158187999296) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 101553310987325458780586000) (lf 3522841)) (node (node (lf 117108525670547) (lf 1925240) (lf 117108525670547) (lf 117108525670547)) (lf 103366241173652) (lf 105181121531399715726983244) (lf 3293533)) (node (lf 102815008776339) (lf 106115691372719) (lf 1612349146718330950) (lf 92369177608216)) (node (lf 10773132750418740527108) (lf 1044949476249747652) (lf 2023635) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 6241787981) (lf 141304224768189)) (node (node (lf 112711552868493) (lf 16107044931) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 14430150867) (lf 3178801)) (node (lf 30238247673863) (lf 9076653868811560468630) (lf 8265136760400524181660) (lf 3482023)) (node (lf 990895282651873428) (lf 1597507) (lf 1925227) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 109963242962996) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 5436465223) (lf 141304224555201)) (node (node (lf 5435957257) (lf 123159530176596) (lf 5435957257) (lf 5435957257)) (lf 106114751783057) (lf 1761367) (lf 3195205)) (node (lf 118207768879239) (lf 103916399665309) (lf 123710025162911) (lf 3441023)) (node (lf 2080579601) (lf 13490495621) (lf 16980484301) (lf 92369580261406))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 8781650092566125265038) (lf 3514795)) (node (node (lf 1220629) (lf 15772418144) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 1558297154291458074) (lf 3178833)) (node (lf 84122707067016) (lf 4362592315) (lf 140752589668560) (lf 116557896908816)) (node (lf 10625612833327407104016) (lf 963880284776317062) (lf 13577312605488242360368) (lf 11274616867))) (node (node (node (lf 110512261111943) (lf 131954281152576) (lf 110512261111943) (lf 110512261111943)) (lf 7449485359) (lf 114912858284177) (lf 3178785)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 123709890978005) (lf 3490145)) (node (lf 981871590655615122) (lf 105015642808479) (lf 1908841) (lf 10201096216)) (node (lf 12148088997) (lf 1044949476249747592) (lf 2056371) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 819750800901554310) (lf 7315628109) (lf 1153060609606910172)) (node (node (lf 918828892453707908) (lf 16912449603) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 14430134419) (lf 3359031)) (node (lf 47832446984211) (lf 12685107355) (lf 6510338139) (lf 3408249)) (node (lf 4228112407) (lf 1630403) (lf 1958123) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 12080431156) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957384) (lf 5302181903) (lf 141304157438144)) (node (node (lf 936845489248256140) (lf 131955623329876) (lf 936845489248256140) (lf 936845489248256140)) (lf 97318390276241) (lf 188022327394326) (lf 3375433)) (node (lf 118209782145171) (lf 106115557138589) (lf 1008928926708973774) (lf 83572547584016)) (node (lf 6509813777) (lf 7822338331541218279556) (lf 1957999) (lf 10603749406))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 62128917192783) (lf 3178773)) (node (node (lf 46731190542357) (lf 876646) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 14698569883) (lf 3359063)) (node (lf 10268885128) (lf 4362592287) (lf 15906414757) (lf 15771762704)) (node (lf 319523) (lf 40136939708425) (lf 9445818464107210014928) (lf 12214255651))) (node (node (node (lf 92919001325701) (lf 13423370312) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 123709085556937) (lf 3326247)) (node (lf 99516339626117) (lf 170427993604118) (lf 121510733455517) (lf 3457383)) (node (lf 1286173) (lf 4362592305) (lf 66527500755017) (lf 117657945423896)) (node (lf 12148056197) (lf 12175328519692063703106) (lf 1126035161941164210) (lf 1335398)))) (node (node (node (node (lf 4630585349) (lf 15771959336) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929636) (lf 14027432077) (lf 1153060608667254972)) (node (node (lf 96217938927759) (lf 123158724870216) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 121510330785941) (lf 3506487)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 6510338079) (lf 3506553)) (node (lf 999886538786652302) (lf 46734412161093) (lf 68727060930605) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 12080578612) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 16040730831) (lf 3195139)) (node (node (lf 1812127763) (lf 14362132566) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 1108007568553951430) (lf 3539273)) (node (lf 118209782145159) (lf 139101174472861) (lf 6510338141) (lf 10939924496)) (node (lf 6509797401) (lf 47833655336967) (lf 7449927727) (lf 117658348077086))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (lf 11611185293) (lf 62128917192777) (lf 3326231)) (node (node (lf 86321931657363) (lf 16912449638) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 53332555816989) (lf 3539287)) (node (lf 10404369013426501156891) (lf 4228309023) (lf 129757540286628) (lf 85772107743256)) (node (lf 1859747) (lf 12101532526851584983048) (lf 9445818464106941382832) (lf 1597475))) (node (node (node (lf 110511187435657) (lf 14362894422) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 123709085556881) (lf 3506473)) (node (lf 6641530511650192507012) (lf 135802505322663) (lf 123709890928797) (lf 3309933)) (node (lf 6241624093) (lf 141300197744817) (lf 66528037642281) (lf 15771828248)) (node (lf 56628003282983) (lf 1925325) (lf 1024085) (lf 16107044899))))) (node (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 1925339) (lf 16980599003)) (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 132506252353681) (lf 3309867)) (node (lf 47830433718291) (lf 1107989974220161174) (lf 121510330736797) (lf 3375473)) (node (lf 121506572181645) (lf 1153027620231151792) (lf 15638012073) (lf 10469269532))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 14832738445) (lf 210014103650366)) (node (node (lf 113811198828687) (lf 13422755912) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783081) (lf 117112082825364) (lf 3522881)) (node (lf 100615985504407) (lf 106115557187765) (lf 123710025195735) (lf 3359103)) (node (lf 2080612369) (lf 13758963909) (lf 16175177901) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 109963377180726) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 16040845519) (lf 3350935)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 7084346957107568115856) (lf 9076798001593970114710) (lf 3293515)) (node (lf 1677910025) (lf 9298023808194401697964) (lf 123709958095056) (lf 9664225296)) (node (lf 6509764625) (lf 118210990497927) (lf 62129722499121) (lf 131951999451166))) (node (node (node (lf 110510650499207) (lf 12885737536) (lf 110510650499207) (lf 110510650499207)) (lf 8707709976289488437388) (lf 101553901350691461298487312) (lf 3277083)) (node (node (lf 117110136283283) (lf 16912449643) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 105181121531399715726917660) (lf 3211615)) (node (lf 120407194820755) (lf 106115691372703) (lf 1612349146718330918) (lf 98966247473176)) (node (lf 99517413531813) (lf 936859236700815496) (lf 2023603) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 11274838056) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 7315529805) (lf 141304224653501)) (node (node (lf 95118293049477) (lf 16107724912) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622121) (lf 14698586323) (lf 3211569)) (node (lf 47830433718279) (lf 4228358203) (lf 9298167940976811278492) (lf 3506545)) (node (lf 990895282651873420) (lf 565315) (lf 893035) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957412) (lf 6376005711) (lf 141303419248833)) (node (node (lf 792713258540826760) (lf 14227914836) (lf 792713258540826760) (lf 792713258540826760)) (lf 132504104607919) (lf 52232641372183) (lf 3227973)) (node (lf 118209782161559) (lf 139100906021045) (lf 123710025097375) (lf 3473791)) (node (lf 4362330137) (lf 14295867589) (lf 16980484269) (lf 98966650126366))) (node (node (node (lf 13355901063) (lf 12214648886) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 1712209) (lf 3547567)) (node (node (lf 15944596496403) (lf 131956428636256) (lf 15944596496403) (lf 15944596496403)) (lf 12282405043) (lf 14967087323) (lf 3211601)) (node (lf 84122707067016) (lf 35738356211743) (lf 140752589652176) (lf 117657408552976)) (node (lf 10625756948515482959888) (lf 963883583311200390) (lf 13577312604388730732592) (lf 11275624488))) (node (node (node (lf 84122371432581) (lf 12885884992) (lf 84122371432581) (lf 84122371432581)) (lf 3154436111) (lf 132506252353743) (lf 3211553)) (node (node (lf 99516071190661) (lf 16912449656) (lf 99516071190661) (lf 99516071190661)) (lf 34638307581975) (lf 139103322218715) (lf 3514795)) (node (lf 981886983952629915) (lf 864796144299327662) (lf 66528037642343) (lf 13087473688)) (node (lf 11342749829) (lf 1044949476249731208) (lf 1859795) (lf 15033172003)))) (node (node (node (node (lf 873787397950718084) (lf 117659019165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 14027432133) (lf 1153060609606910140)) (node (node (lf 87420906365063) (lf 16913031292) (lf 87420906365063) (lf 87420906365063)) (lf 62125695672361) (lf 1744981) (lf 3408183)) (node (lf 47830836371463) (lf 12819325083) (lf 6510338135) (lf 3424633)) (node (lf 122606218076311) (lf 1728707) (lf 1925347) (lf 109961632350236))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915941000) (lf 100949364644900102929432590) (lf 141303352131776)) (node (node (lf 936845489248256136) (lf 14228062292) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030833321) (lf 1540282755446259734) (lf 3408201)) (node (lf 100615985488007) (lf 139101174472885) (lf 1008928926708908190) (lf 85771570872336)) (node (lf 6510092319) (lf 1630279) (lf 7584211047) (lf 13087522846))) (node (node (node (lf 40133852209157) (lf 12214796342) (lf 40133852209157) (lf 40133852209157)) (lf 11879686285) (lf 53331750395977) (lf 3162391)) (node (node (lf 46732801155093) (lf 1925222) (lf 46732801155093) (lf 46732801155093)) (lf 12282388627) (lf 16846119067) (lf 3424599)) (node (lf 10268868744) (lf 4228341815) (lf 129757943185604) (lf 131951059927056)) (node (lf 1351843) (lf 44535120453641) (lf 9445818464107210014896) (lf 12215148598))) (node (node (node (lf 110511187370117) (lf 14227767363) (lf 110511187370117) (lf 110511187370117)) (lf 91277957943850287122137102) (lf 132505178579145) (lf 3375401)) (node (lf 117108525670533) (lf 1396149973036613654) (lf 139103053766813) (lf 3506535)) (node (lf 4093878299) (lf 4362575921) (lf 66527500754985) (lf 123155503644696)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1024121) (lf 1925155)))) (node (node (node (node (lf 2483200005) (lf 131952670539816) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 14832738501) (lf 7449862207)) (node (node (lf 113810124972175) (lf 13422608456) (lf 113810124972175) (lf 113810124972175)) (lf 62125695639569) (lf 117112149942421) (lf 3522871)) (node (lf 87421443301523) (lf 35738222026805) (lf 6376087639) (lf 3539321)) (node (lf 999903581552459926) (lf 46734143692805) (lf 62129722466349) (lf 10469818396))) (node (node (node (lf 9597689991) (lf 138550545711156) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 14027448463) (lf 3227907)) (node (node (lf 1234000593027235859) (lf 14362173526) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106114751733905) (lf 999917328870719638) (lf 3162443)) (node (lf 6715326495144419672198) (lf 103915996946589) (lf 1585320401457348688) (lf 92368640737296)) (node (lf 4362313745) (lf 56630687883271) (lf 110620845065368920025317422) (lf 123155906297886))) (node (node (node (lf 40134926016521) (lf 109964048269376) (lf 40134926016521) (lf 40134926016521)) (lf 15906218149) (lf 53331750363153) (lf 3375385)) (node (node (lf 99516071190675) (lf 16107044971) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995749) (lf 53332555767837) (lf 3391835)) (node (lf 87421711769747) (lf 4228243487) (lf 129757942939812) (lf 86871619387416)) (node (lf 1351717) (lf 12101532530700077023240) (lf 9445818463007429755056) (lf 1335363))) (node (node (node (lf 110512261177481) (lf 15033172035) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 132505178579089) (lf 3522857)) (node (lf 7822122132367603810436) (lf 135802505322647) (lf 139103322218701) (lf 3244399)) (node (lf 85837127663780156267462668) (lf 141300197728433) (lf 62129453998121) (lf 131951596797976)) (node (lf 30239321546759) (lf 1695939) (lf 1024053) (lf 16107462768))))) (node (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 16980598971)) (node (node (lf 95118293082253) (lf 1597547) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 8855446076609906966728) (lf 3326251)) (node (lf 30238650343447) (lf 1107986125593821334) (lf 139103053717661) (lf 3441009)) (node (lf 846763051944411276) (lf 140750441922736) (lf 132506789159081) (lf 10940022812))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 15906480269) (lf 141304224686305)) (node (node (lf 927837190414786694) (lf 138551887888456) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524493969) (lf 990909030104334484) (lf 3547567)) (node (lf 118208171548823) (lf 106115557187741) (lf 123710025195679) (lf 3383707)) (node (lf 4362330141) (lf 14295834821) (lf 139104396091597) (lf 10603487262))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 14966972559) (lf 3449251)) (node (node (lf 14161240211) (lf 15033221216) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320616) (lf 1794139) (lf 3342667)) (node (lf 1261021641035644936) (lf 9298023808194401632412) (lf 140752589668572) (lf 13087408144)) (node (lf 6510092313) (lf 118211393151111) (lf 13577312605488510992464) (lf 10604183582))) (node (node (node (lf 92919001325703) (lf 12885778496) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 123709085573321) (lf 3293467)) (node (node (lf 86321931657349) (lf 16913358972) (lf 86321931657349) (lf 86321931657349)) (lf 846776247694688404) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 120409073901723) (lf 106115691307167) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 11611218085) (lf 8560226109437932765320) (lf 2056419) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 13087604776) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 6241755205) (lf 141304224522429)) (node (node (lf 112710479093893) (lf 983107) (lf 112710479093893) (lf 112710479093893)) (lf 62125695688745) (lf 14295916691) (lf 3375413)) (node (lf 47832447000599) (lf 4094124059) (lf 9298154428528259072156) (lf 3252619)) (node (lf 990895282651824268) (lf 581699) (lf 909419) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 6375989319) (lf 141304157569248)) (node (node (lf 936828446616682632) (lf 14227955796) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849681) (lf 188022797295686) (lf 3342661)) (node (lf 100615985488019) (lf 139100906021021) (lf 122610245099679) (lf 3506559)) (node (lf 6509813785) (lf 117111747289221) (lf 15906480301) (lf 100066161770526))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 53331750412361) (lf 3383707)) (node (node (lf 46731190509587) (lf 15033368672) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 14832853147) (lf 3375445)) (node (lf 10268885140) (lf 4362592311) (lf 15906709669) (lf 123154966773776)) (node (lf 1335331) (lf 1646665) (lf 141303419347153) (lf 12080021539))) (node (node (node (lf 92918464454789) (lf 138551351017536) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 123709085573265) (lf 3326241)) (node (lf 117108257235077) (lf 170428463505446) (lf 123709890977949) (lf 3359079)) (node (lf 981886983818403986) (lf 864796144299262110) (lf 62129454243913) (lf 109961363914776)) (node (lf 99517413499013) (lf 745549) (lf 1859763) (lf 15033720928)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 14832771277) (lf 1153060609606779068)) (node (node (lf 96216999387271) (lf 116561655005256) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 6241820741) (lf 3424567)) (node (lf 47832447049751) (lf 12550824091) (lf 53332690001951) (lf 3449251)) (node (lf 122608365592727) (lf 1859779) (lf 2056427) (lf 116558702215196))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 14027448519) (lf 3162371)) (node (node (lf 936845489248239752) (lf 138552693194836) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751766673) (lf 1540282755446259734) (lf 3424585)) (node (lf 118208171532423) (lf 106115557073053) (lf 1004422578034032798) (lf 86871082516496)) (node (lf 1946361873) (lf 47834058006599) (lf 7584211023) (lf 109961766567966))) (node (node (node (lf 40134925950981) (lf 138550679928886) (lf 40134925950981) (lf 40134925950981)) (lf 15906250925) (lf 62127843418185) (lf 3211543)) (node (node (lf 83417800140907063963435012) (lf 16107044966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 9224371956933029675162) (lf 3473751)) (node (lf 1269787) (lf 4228341791) (lf 129757943185572) (lf 9664659472)) (node (lf 1368227) (lf 12101532530700077023300) (lf 8892402629997261095088) (lf 12885426211))) (node (node (node (lf 110512261111941) (lf 14228676692) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 114912724066449) (lf 3424553)) (node (lf 117110136348821) (lf 1396149973036613654) (lf 123709890928845) (lf 3539303)) (node (lf 4093878293) (lf 1441187619047702576) (lf 57731273269289) (lf 10201382936)) (node (lf 1368103) (lf 1679555) (lf 991317) (lf 1335403)))) (node (node (node (node (lf 4630814725) (lf 11275272232) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929608) (lf 15906480325) (lf 25636487262)) (node (node (lf 113811198713999) (lf 13422649416) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 121510330671253) (lf 3350935)) (node (lf 100615582834835) (lf 35738221977645) (lf 6376054863) (lf 3187075)) (node (lf 999903581552459918) (lf 11953832472922519257092) (lf 13429788191944845393964) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 14966972615) (lf 3252619)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 1108007568553951382) (lf 3195211)) (node (lf 7895918115861830975622) (lf 139100905971885) (lf 123710025212113) (lf 98965710602256)) (node (lf 6509797393) (lf 98531217785703672605851654) (lf 132507191861423) (lf 10604036126))) (node (node (node (lf 40134926082057) (lf 116561118134336) (lf 40134926082057) (lf 40134926082057)) (lf 12684992653) (lf 62127843385361) (lf 3408153)) (node (node (lf 117108257235091) (lf 16108052592) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 53332555702301) (lf 3440987)) (node (lf 102815008792731) (lf 106115691405495) (lf 61029942616135) (lf 10200834072)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 2056439) (lf 1597603))) (node (node (node (lf 110512261243017) (lf 15033983072) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 132506252353737) (lf 3162411)) (node (lf 7822230220957683957892) (lf 135801968320663) (lf 123709890863261) (lf 3285391)) (node (lf 86322065875085) (lf 106115624304816) (lf 66527500509225) (lf 10201530392)) (node (lf 56628540153895) (lf 1794255) (lf 696373) (lf 983075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc22477c3b9095d 0xba2180c3010bca 0x7be07981ef067a 0xba2184c2cd0609) (w 0x188a478c0f303d2 0x13422548f386b6 0x9f40b8852d0342 0xb8a47ac23d04f2)) (q (w 0x1c9c36948f78666 0x12d447dc6b311f3 0x23f61dc857707b6 0x1b5c32486f30acd) (w 0x15dc0ff84b50c93 0x1c9c34948ff8772 0x240e178865d1203 0x1882482c51b11e5))) (q (q (w 0x168430949078b6a 0x188a485c6051213 0x243636a86470e56 0x184c487c5e90945) (w 0x244e08b82f09223 0x5248ac7270e49 0x12c248bc11d0246 0x45c2908919921a)) (q (w 0x12f42f184c29237 0x130e29483c1097b 0x247607c83a90949 0x247e41c85a11079) (w 0x902490c5df0c25 0x8c2491c36106ce 0x7ac2ae492583d6 0x3c42514927874e)))) (q (q (q (w 0x24ae39086be9253 0x24b632787250c45 0x1b5a497c56d0b95 0x187a498c6f30e16) (w 0x1c8c36849338e4a 0x24d62d085548da3 0x1baa49bc5850aa9 0x180418246eb8dda)) (q (w 0x24ee1d184a09273 0x188a49ec3c50979 0x195c08d493f869e 0x1e2c07887968caf) (w 0x250e2f282e29283 0xbba4a2c2b10481 0x12a2136c27104da 0x1a4c17742718746))) (q (q (w 0x251e23f854c8747 0x252640980f1100d 0x252e44b80f11055 0x22d24a6c7270e09) (w 0x186a4a7c83b01e2 0x17ac30a49518b42 0x25560f582e092a7 0x255e41c80f11165)) (q (w 0xfcc34286e70d89 0xb441714959846e 0x12ba4aec0e512b7 0x79417444338866) (w 0x258619a861692bf 0x1a1e11b86450d0d 0xc024b1c48b0945 0x259e1b28965841a))))) (q (q (q (q (w 0x9024b4c3410c2d 0x3ac416496b8c0e 0x18924a0c94101d2 0x141c251496d8b6a) (w 0x196e322865a92df 0x524b8c2510481 0x186a448c8011122 0x13024b9c5090b4e)) (q (w 0xd041714975878a 0xc024bcc0f712ef 0xb344bb497b8412 0x7540eb823092fb) (w 0x1c5638b871492ff 0x149449e49818d46 0xafc31483889307 0x261e39386ee930b))) (q (q (w 0xc1a4c4c5a10ba5 0x150a4c5c5e30be2 0x16842ea498d89fa 0x1a163428236931f) (w 0x25a2392c94d0e49 0x11042e0494d8a02 0x193c28889329323 0x1ea43da80149267)) (q (w 0x49c09581210f6b 0x21ec48b87ba9327 0x1ee24cac9930fd6 0x245e43b87e7122e) (w 0x1f544cbc601060d 0x8ca4ccc1d703b2 0xe224cdc587057e 0x1414138499d8676)))) (q (q (q (w 0x267e03d814c84e3 0xe8a4d0c3b10949 0xd3c17743a38c9e 0x9fc13b837e9347) (w 0x269e2688532934b 0x12ba4d4c3a70ab1 0x193c36989ab8a2a 0x26be0da875c935b)) (q (w 0x1a6c32586d9095d 0x192e1a7851505de 0x1cac4d8c7170da9 0x12ba4dac4af1367) (w 0x1ada369c64f0da6 0x1c5c34b49b78e2e 0xbbc4dcc72b0d2f 0x1cca4dec6231377))) (q (q (w 0xcfc12049bf80ba 0x19de38b86769383 0xcb44e049c38e0e 0x191c36a84ae9383) (w 0x1b5600f821c8c8f 0x135a4e2c2cd05c9 0x15524e3c16109ea 0xd0c12049c98b56)) (q (w 0xc541b6432f865e 0x190a1b6c1a10336 0xb4406446438c8a 0xda412c82408c8b) (w 0xb3418482e505c6 0x1b6637686d89397 0x3844ad49cd8d36 0x273e1a4862292b7)))))) (q (q (q (q (q (w 0xd7c1c149d1860a 0x27564e682f293a7 0x19ec35cc6ed0d71 0x198e32686628cf7) (w 0x18f631f863d0005 0x18fe13f82770701 0x1c0a4ebc15f0339 0xb3417047038d0e)) (q (w 0x19f6326867c93b3 0xf7234ec64d0d39 0x17c4edc45b0afa 0x277e0af818c93bb) (w 0x2762326c64d0d21 0x116c1eb469183e2 0x1a0e341823693c3 0xfca4f1c05f07b5))) (q (q (w 0xc9412046c18d82 0xcf4195824093cb 0x1c2638587088657 0x20a4f3c16109ad) (w 0x9641714083804a 0x27ae043826493d3 0x27b602f805b0e79 0xbd24f7c5ad0aad)) (q (w 0x6ec3c749f1820e 0xa4fac1c713e7 0x27c231bc6390c6e 0xd941bf463986b6) (w 0x27de4ea84b293e3 0x26aa33cc70b0cf1 0xd2c38149f9876a 0x187c31182730b7a)))) (q (q (q (w 0x27ee1d885588e07 0x193e327869305e5 0x2ca4fec15d0315 0xaec05949ff810e) (w 0x280e1d884a89403 0x322502c5151029 0x28260718a0782ba 0x121a505c48f05aa)) (q (w 0x283605680b50112 0x1a4c507c7270ce9 0x2846247896e8d27 0x62a48dc35b1235) (w 0x3040cd4a1382c2 0x285e24584be942b 0x1b961f9892b0dc9 0x29a1a2c3130689))) (q (q (w 0x1fc0aa40a78502 0x286608084b29257 0xbde17b89cd0965 0xd1a4e6c33113c9) (w 0x14ac2a249e584b2 0x19ee33d83da9437 0x87a50ec3990951 0x122c25249c39386)) (q (w 0x14841a98622943f 0x288e02f821e9443 0xaac4e64a258afa 0xb82513c3870706) (w 0x95c30a85eb04a2 0x28ae22f83dc9453 0x187a516c09b0169 0x1c942e54a2f8b6a))))) (q (q (q (q (w 0x28ce38b872a9463 0x180409984930981 0x28de0998890946b 0x28e602f80590e91) (w 0x28ee19a88e71399 0xc9e19383370481 0x12ca19bc7210d55 0x2242355c5691262)) (q (w 0xb8c4ec80bf005e 0x23ec1ed4931859a 0x28f638b870691f7 0x262c182827f0421) (w 0x14744ac4a3f8be2 0x10342cd835506b2 0x1724310861f085a 0x1c5c382872b0b96))) (q (q (w 0x15a437786f10e4e 0x172a2cdc5b503fe 0x133c0b74a418e0a 0x291602081529487) (w 0x3b40aa802505c9 0x29262da8562948f 0xe1c1c48363064d 0x90419389d29497)) (q (w 0x274e52582b9055a 0x5ba526c5b50b91 0x1532527c1990a4e 0x1bc2528c4fd08e6) (w 0xb7c2ad4a339466 0xe2415c892294a7 0x1c2c3794a558706 0x295e236854a8de7)))) (q (q (q (w 0x266252cc52b0a95 0x14a42a54999825a 0x283c3774a5b88da 0x231429087c88ddf) (w 0x54c011814e941f 0xb8c18889e494bb 0x3a417449e585ca 0x1ade51e86b694bf)) (q (w 0x248c51ec277070d 0x248a530c331139a 0x298e1c18389056e 0xaac532c09b0511) (w 0xcc44e68a611246 0x17ac1714a6194c6 0xd8c15c824094cf 0x29a61c1838906be))) (q (q (w 0x12c4535c8f90e21 0x13e428080fc94db 0x14005862b0c2e 0x29c61af824094df) (w 0x12c2539c15f0631 0xadc05a4a759366 0x15fc2ba889c94ef 0x17d42fb88b694f3)) (q (w 0x29f62d0861494f7 0x22b253fc61511cd 0x1592540c8b30b6a 0x9e44b84a838b6a) (w 0xb8c17482cf12e3 0x2840d04a858712 0x2a2607884a4950f 0x155c545c5ef05c1))))))) (q (q (q (q (q (q (w 0x2a3e1cc83de951b 0xb92548c45f07bd 0x122c5444a938bde 0x2a5e20c854c952b) (w 0xa54cc4270125 0x17ec45a46438c86 0x2a7629284bc9537 0xab41c382870bb1)) (q (w 0x2a8602e83de953f 0xc0a551c2ad1399 0x2732552c363147a 0x2a9e1c4838706c6) (w 0x15a2554c3b905ed 0x246c3e34aab8772 0x2abe04d81a0955b 0xdba558c0950169))) (q (q (w 0x7cc172436f8622 0x2ad614183029567 0xb34184827f060d 0x177c3038241156f) (w 0x172c35b83dc9573 0xdba35bc45f0b6a 0xb921b7c309156e 0x1a9c35249e993d2)) (q (w 0xc0414081a08d4b 0x9dc1804abb86d6 0x2afe1dc8566957b 0x29d62908a751441) (w 0x2b0608081250f8e 0xb8c55b89cb06dd 0xa743be436f859a 0xee43554ac38e66)))) (q (q (q (w 0xe9c25246ab8b6a 0x1d2c14e88b2958b 0x10402380ac958f 0x2b2e49183869593) (w 0x2b36005800501f9 0x2662378c7170de1 0x13e4251471785d6 0xce419482409333)) (q (w 0x2b4629087ac959f 0x2b4e1b18abd070d 0xc0256ac0270949 0x14843234ad786ca) (w 0x4940a746478e56 0x17c42a982e495b3 0x13e449484a91222 0x15ec4514adb81e2))) (q (q (w 0x2a8c5344add8afe 0xae41c44aa3954e 0x179c2ad4aa78662 0x1852570c61315bf) (w 0xb8c54285eb0b22 0x502542c3350706 0x29a571c2cd05a2 0x164c2e040a7808e)) (q (w 0xf361c983cc8b83 0xeca1e4c3930791 0x75c10943b38722 0x8460eb82108427) (w 0x16c21e5c3930795 0x7540fa45b18b22 0x26462c9899083eb 0x23da4b8c1d512e1))))) (q (q (q (q (w 0x16342cf48f781d2 0x81e0e982068b3f 0xe7a1d0c38d0741 0xe3c1df439f871a) (w 0x16f62c785bc877f 0x259a0f1c1d103c5 0xcfc5144967826a 0x28fe2f18a3e9453)) (q (w 0x1aaa219c51f0865 0x9ec47a46ab8ade 0x23d655b89ca84f7 0x166a35bc56f0d6d) (w 0x1904001459b8ae2 0xe31d80028c83 0x8da05ec6510179 0x1a0411b463b8cfe))) (q (q (w 0x9d63448274846f 0xfca328c6bd07e5 0x1b0c1f9467f8d7e 0x1a2636283f28d03) (w 0x10d21f9c6c707e5 0x1b7426544358d92 0x132e36f84ca8d7b 0x1af221ac7270869)) (q (w 0x1c2c13a46bd8e46 0x2f637680bc84eb 0x1952334c6a70cd1 0x1c7c31d46558e3e) (w 0x194638f86508c77 0x8da001c7210005 0x1c8433f42378e42 0x19c638786708cff)))) (q (q (q (w 0x1ac2353c70f0d59 0x1bfc34046ad8e1e 0x199e37386668d03 0x1902358c6e70dc5) (w 0x1b9c34446418dce 0x19ce34f86728d13 0x52337c69f0cdd 0xff400a469f9112)) (q (w 0xe561ca801487fb 0x521c8c3910029 0x221c00a46bf8fb6 0xe2e1c580148d87) (w 0x521c9c3930029 0xfdc00a4397872e 0x100e201801487ef 0x52362c80f0029))) (q (q (w 0x21dc00a46c790e6 0x1b7642d80148d93 0x5236fc8950029 0x21ec00a46e3911a) (w 0x1bb642180148dcf 0x5237fc8830029 0x21fc00a470b8eda 0x1c7e41480148e1f)) (q (w 0x52390c7470029 0x4c20340158f26 0x1c8e3ef84068027 0x101a004c009080d) (w 0x1fe4391400f801e 0x1a7e3fc869e880f 0x1b0a35fc1cf0d7d 0x1f741c546c38fee)))))) (q (q (q (q (q (w 0xe5e0ed83968717 0x1b1a362c7cd0d89 0x1f9c36446c78fc6 0x1b763ec86dc8d93) (w 0x1b8a36fc8050dbd 0x1fac37346e38ffa 0x1bb63ea86ec8dcf 0x1c2a37fc7f30dfd)) (q (w 0x1fbc387470b8ec2 0x1c7e3e8871e8e1f 0x52390c73b0e41 0x2c13d40158f0e) (w 0x1c8e2cc855a84f7 0x11fc2c083a707d9 0x3c00988908e4f 0xfb239dc8e30012))) (q (q (w 0x1d1e2c0847f0756 0x1db6094811f0721 0x1e4e094811f1121 0xbc21a6c34d1225) (w 0x1f7e39887db8d3a 0x7ac3fcc2d105c9 0x37c07786c4901f 0x20ac1dc88329053)) (q (w 0x20e42da88329087 0x21ce0f482e490b7 0x8341ca4877859a 0x11b42a1487b9316) (w 0x220e247839090ff 0x29c2443c4a91252 0xe241c182ab056e 0x22361b183869113)))) (q (q (q (w 0x22564448acf0556 0x180409d8ac9060d 0x9e414280ac9397 0x2b9601782e094e3) (w 0x25aa573c45b07bd 0x95e30d861704ae 0x9024b5c3710c69 0x18f2574c2b70556)) (q (w 0x7fc2b24aeb8206 0x188a577c5b515db 0x3843644af18a26 0x2bd62f5861895e7) (w 0x172257bc5e90981 0x86a57cc58d0b1e 0x271a57dc1d303a2 0x271e302852f0922))) (q (q (w 0xb4424981310191 0x1d5a57ec0e102ba 0x2bfe40088e315d2 0x1bee34486fb0b3d) (w 0x882580c6790e31 0x181c30b4b0380a6 0x2c1e04e80b2960b 0x141c584c0f70945)) (q (w 0x2c3621080929617 0x1892587c1ff0acd 0xe2a588c35b0a36 0x2162589c0e501f2) (w 0xf0c1f24b15869e 0x24ee281893a962f 0x2c66298852f0e75 0x2400780130db9))))) (q (q (q (q (w 0x2c762db861e9637 0x2c7e0428071016d 0x2b2558c0651561 0x188a590c095010e) (w 0x42c575435786ae 0x2bae08382f08217 0x2c8e083835b05e1 0x128a49ec1371279)) (q (w 0xd241c24b258196 0x25d609b8974964f 0x2242594c5310979 0x2242558cb1f1562) (w 0x28da595c131026e 0x9ac3104a378276 0x21c491426984d2 0x2cb61e3800e84d7))) (q (q (w 0xa8e151863b0d15 0xbba365c6510d95 0xb341714b2f86aa 0x29961b58a649663) (w 0x2cce09d81330dbd 0x2cd619a83330f49 0x1c7259bc3351661 0x17c10e4b398cc6)) (q (w 0x2cf619a89d89677 0x215c41f862910a5 0x222c3148858967f 0x16a44914b419126) (w 0xb9c2f586169687 0x2d1e2c7861e968b 0x180a5a4c34b0c45 0x122c2534b399672)))) (q (q (q (w 0x2d3602f83dc9697 0xe42584c48b1611 0x7410e4b4f8066 0x19e438c860296a3) (w 0x2d56300830896a7 0x8825abc0f90dbd 0x1c6a580c6031602 0x201451d4b598d72)) (q (w 0x3dc2534a3b866a 0x7545a74b5b8916 0x26064c08602969f 0x2c6a5aec71d0c05) (w 0x10742864b1b90d2 0x11c40594b5f894a 0x141c3ac4b61813a 0x7dc1854b638e6a))) (q (q (w 0x2d9e009839296cb 0x17725b4c6ad0d81 0x1a125a1c3851686 0xba2146c28d0526) (w 0x1b9a149c0f70682 0x22fc0098009001e 0x2db61b1838096d7 0x2dbe3008a37097d)) (q (w 0x13025b8c0e51589 0x2dce30083c50276 0x24fa5bac1f70439 0x13d439d4b77922a) (w 0x181c30c4b798a12 0x2cac58c84bc96f7 0xccc07b8b3096fb 0x2e06377821c96ff)))))))) (q (q (q (q (q (q (q (w 0x159a5c1c1ff0439 0xb0c1c24b819702 0xb0c2418b42970b 0xed425e4b438c52) (w 0x1cea5c4c101170f 0x24125c5c46908ea 0x2e3631c89059372 0x2ba5c7c9730e75)) (q (w 0x18525c8c09d08e2 0x16a430a4b938c0e 0x2d3a5cac2411382 0xd3c1784b97801e) (w 0x2e6e34e86f69733 0x144e28c85130d81 0x19d228cc69d05dd 0xa1c4e643a38746))) (q (q (w 0x29865318a61144e 0xae615c82ad0481 0x298e0ec81d505c1 0x2e7607b80f90029) (w 0xdfa5cfc33305d1 0x2d9a5d0c915139e 0x2ca5b3c3c1078a 0x3c3714ba3855e)) (q (w 0x2c8a5d2c8df0026 0x3941c94ba78d3a 0x2eae245891c9753 0xf8a5cec0e51739) (w 0x12921f5c3eb004e 0x2b941714bad81ca 0x1bdc34e89a295cb 0xf9237bc1ff15de)))) (q (q (q (w 0x4ec25e4baf807e 0x2240c74bb1878a 0xabc04d80b29767 0x3dc19582e2976b) (w 0x2ee604a80ac976f 0x8725ddc49f05cd 0xbca5dec2ef0d26 0x1a0c320810b040a)) (q (w 0x21436e4bbf8d0a 0x2f0605a80b7012a 0x2f0e031806f0db9 0x2ca5e2c3b507ad) (w 0xf225e3c0b50042 0x840494bc98882 0xc025e5c0b3016a 0x3a41714bcd8202))) (q (q (w 0x2f46233854a979f 0x6140494bd38a5a 0x2d412a8029084a 0x10fc1e64029815e) (w 0x1d40768154830b 0x2f5e3158a8497ab 0x12a25ecc6270c25 0x2c0404bdb89f2)) (q (w 0x22325eec15301fe 0x29a41948acf0572 0x1ade1dc86b694d3 0x130429480430791) (w 0x16642ae4bdf897e 0x3c004808097c3 0x20625f1c48508f2 0x83c1804be58ae6))))) (q (q (q (q (w 0x29a63148a6897cf 0x13025f4c06d02a9 0xe525f5c12d1316 0x10fc1e44bed80d2) (w 0x2fc6091815297df 0x4ac0a94bf380c2 0x20425fbc06117eb 0xfc0aa4bf997ca)) (q (w 0x2a4c2ac4bfb829e 0x2ffe22683e697fb 0xe7e31b86a9073d 0x201a600c5ad0c31) (w 0x15e440e4c038bf2 0x39c036814a980b 0xa1e1438ab4980f 0x12a255ac48b0981))) (q (q (w 0x28cc2b24c09874e 0x303602582109817 0x12c2607c1f70601 0x10cc21a4c11821e) (w 0x10ce47c85b7076e 0x171a022c045027d 0x122c250413f8e4a 0x1c96574837e886b)) (q (w 0x1282609c02b0159 0x16c35b4c15874e 0x306602d8a90982f 0x25c260dc8f90965) (w 0x9dc1084c1d86be 0x307660e89d8983f 0x186a610c6b307b9 0x11c0d04c2389f2)))) (q (q (q (w 0x26cc51740478602 0x28ce51986209367 0x2aca612c33d0d21 0x2ebc2614c2781e6) (w 0x127c27b800f08ce 0x152a5d7c3c509d6 0x74c1774c2988fe 0x30b608784b29857)) (q (w 0x30be25080310945 0xba417182d1169d 0x1e440b087b29863 0x129a619c1af0376) (w 0x243425b4c359862 0x3041c54c378a42 0x14541a7890c9873 0x30f61c78c2c9877))) (q (q (w 0x30e23edc7db0db5 0x26b43884c3981de 0x30fe2fc888e935b 0x224a620c5f710e9) (w 0x11fc2a14c438bea 0x3d41d484a8988b 0x31262fc8826988f 0xe341c7857913c1)) (q (w 0x312e5898c4893c3 0x133c2698c410946 0x313e3138908989b 0x180a628c4cf09aa) (w 0x21c2535cc2d14d6 0x17dc2bc8875182a 0x31344474c538c06 0x209c0f982e6989b)))))) (q (q (q (q (q (w 0x7ac1744c558bf2 0xc4c1a0816e98af 0x26ac28a890c98b3 0x316e1a7890d871e) (w 0x1eca62ec84110b2 0x317e42c887d036a 0x1d140ae8c070715 0x49c0e081c90f22)) (q (w 0x21e442c887d18be 0x151262ec87d18ba 0xe3c61b4c5f88ce 0xe3c2594c37822e) (w 0x318e5ac83da98c3 0x17e441383b1110d 0x310461c84a90fba 0x4c004838a98cb))) (q (q (w 0x21d2634c46d18cf 0x17d42fb889309f2 0x317662e8c6518d7 0x3196189833302dd) (w 0xe2c63281f305d1 0xcd46214c6d9872 0x30e463680c505c6 0xe3c2bf83da9873)) (q (w 0x9740fa4c6d871a 0x31c619d861a98df 0x2c3a639c07f02a1 0xcec30b4b0f871e) (w 0x31a623c8c6898eb 0x17e443a8c39104d 0x30e66268c5d0bee 0x31b45accb590c05)))) (q (q (q (w 0x21c262ec05f0afe 0x17dc43a8c5d158a 0x31de2a984a698db 0x7cc1c580c718d9) (w 0x21d45898c57101a 0x17d444983350bee 0x31b61d884a6818f 0xb440b7838b0a0e)) (q (w 0x31c17385f1059e 0x224c43a83351626 0x1dac62685f50bee 0x141c30c40c79872) (w 0x1c4447c8c2c98f3 0xe2a63ec87918f7 0x312263fc0c101ea 0x3044bb40c7818e))) (q (q (w 0x1c4462940c5818a 0xe3c6168c6b11f2 0x16d4519856292ef 0x314e1c788810ada) (w 0x1e42640c5731101 0x30e43b580c50372 0x312462180c710b2 0x30e66258c6c818b)) (q (w 0x17e462a8c59104d 0x13e461c85f11896 0x310c6268c410716 0x31fc4b74c39818a) (w 0x243443c848b0f22 0x2c4c1714c4b869e 0x5bc18b83131892 0x17dc43a8c4d02e6))))) (q (q (q (q (w 0x17dc43a8c4b018a 0x21646218c3910fa 0x1862062c841018e 0x840a640c78b56) (w 0x30f2010c0e7031e 0x152a073c10f0fb6 0x10fc260431788de 0x1e40a54c39897e)) (q (w 0x128c20e84a4987b 0x2d7e5af84a29897 0x241a626c88518d1 0x13dc2544c55869e) (w 0x316062888e98b3 0x31a625d804d097d 0x2c3e4c38b0f1101 0x140c636c3ad0941))) (q (q (w 0x320e1e384bc98ff 0x5ac0078c85826e 0x321e005850109fa 0x155a644c439001d) (w 0x12c2604c8b8b42 0x323e1d38554991b 0x24fa325c1ff0c95 0x17d45a04c918a2a)) (q (w 0x2d042da88809927 0x1b6439785f50c3e 0x32561c785151356 0x12a42f8860f05c5) (w 0x325264bc0f11512 0x3256420888f18b6 0x1daa64cc3a7143d 0x15e45ac4c9b838e)))) (q (q (q (w 0x14c400749e193c2 0x12f449d84cf16b3 0x21c41e283a70942 0xd6c3d9813713c2) (w 0x224c5a088750916 0x327644285f50bee 0x223a64fc48b1275 0x27846494ca1993a)) (q (w 0x188c288893c9927 0x6bc3d987df1947 0x326c6508c9310e2 0x210464a8879018a) (w 0x220264dc88f0ed6 0x180c2fa8b410ada 0x21c464e8ca29943 0x2a1c1204c939926))) (q (q (w 0x2a1e44287dd1246 0x24540838c930f65 0x223a649cca10e22 0xf1c2624c9d8bee) (w 0x181c26a816e9943 0x326c0e38c929947 0x210444780c50ed6 0x25ba649cc9510f2)) (q (w 0xf1c594496f81d6 0x312c267816b001e 0x17e441380f11252 0x17dc43a848b12de) (w 0x21e4095800b110a 0x3296245896e9937 0x223c1b88c9b0c65 0x2d640b54c9b8a72))))))) (q (q (q (q (q (q (w 0xf1464f84bd09a2 0x27844384b598016 0x21d46528b59194f 0x22143048b410bee) (w 0x248c1bf4ca98256 0x326c6548c429957 0x2d6264dc879111e 0x2d66245812b12de)) (q (w 0x31464a8c9b1925 0x325623483ec9927 0x310a521c3131485 0x18525acc88516b2) (w 0x328c2d089291486 0x17e44498827194a 0x21c44f0888b0bea 0x290e005848b16b2))) (q (q (w 0x31025acc5e90c2d 0x324c44780c51486 0x134c26784a29487 0x316c54288589937) (w 0x17e4449882701e2 0x327443a87dd0bea 0x21044478a4310f2 0x1c443014a439926)) (q (w 0x224c19a8c569953 0xc541c04cad8bea 0x1d1453081690626 0x32b415f80f7038a) (w 0x31744f0880d1116 0xe12530c8850fba 0x2ba403280ad04d6 0x1e443a2809502be)))) (q (q (q (w 0x6ec0e287b318ca 0x22143ee81af1866 0x2c53088710016 0x2986298893c84d7) (w 0x31043b5826b1891 0x30ce621888e84d7 0x223c13581c710b1 0x3146498a430ed6)) (q (w 0x3c296836c84d7 0x5bc1d6803d047a 0x3c42698bdb029a 0x22142fc88271252) (w 0x21f427c888f0016 0x1dac062812304d6 0xd3c61b87b301ce 0x3122269c84106e2))) (q (q (w 0x134c42c862b12c2 0x9ac43e888f09f2 0x3104062800b1946 0x107c64444d3911e) (w 0x290e309854d0a8e 0x30dc3d98123029d 0x290c3158859069e 0x326c2518bdb0bd2)) (q (w 0x221464e887501d6 0x134c2808841018a 0x39a521c26b10fa 0x39a58ac62b162a) (w 0xcec4a840e7869e 0x2d644bb4c378a02 0x216419d8c371116 0x290c3b58b1501ce))))) (q (q (q (q (w 0x210444784d30a02 0x2cb2073c26b10fa 0x4dc2a484c50832 0x181c26a81710a56) (w 0x185c00585df0bd2 0x2214280833b0c36 0x14ac0b544d38c56 0xc4c30b44d589a2)) (q (w 0x328c315816f12ef 0x2a1c19c86169487 0x59e315813702ce 0x290c0b3897702d1) (w 0x2c26a8ca30c56 0x5a62678c8682cf 0x221426984d502ce 0x13540b441678016))) (q (q (w 0x16ac00741698016 0xc4c25e8619078e 0x328c0b5816f026e 0x22140b4800b09aa) (w 0xd3c629888a82d3 0x59c42c816918a2 0x122c5858c4882cf 0x5a643c85f710ea)) (q (w 0x5ae2ef85e918d1 0x39c43c816902cd 0x314447826b10fa 0x2a5c30d40c59082) (w 0x59e315854681cf 0xf920b4c52b1279 0x310a135c473074a 0x1772062c88f018a)))) (q (q (q (w 0x189c62144d3857e 0x3c62644d58a9a 0x189c2d086130c0a 0x11e423685f51126) (w 0x302226ac88509aa 0x124c064497781e2 0x290e09080dd05a2 0x260e2618983001d)) (q (w 0xae2543c48f0945 0x3c6334a978c0e 0x8b413f8386965b 0x2e4e2d08b9296b3) (w 0x2cb226acc6b09a9 0x4ac6414b2d910a 0x1d1e03a8746986f 0x4ac1e2826b1305))) (q (q (w 0x119c58b426b80d2 0x13ac27b83a7165a 0x1a42fb887512ee 0x313613185b09307) (w 0xe540f980350ab6 0x13e454485ed091e 0x25dc27b83a701e2 0x13544c187dd1882)) (q (w 0x31962478ac498a3 0x1d41c580dd1882 0x12824c1c98318a2 0x25825d7c48b175e) (w 0x128442c8b150bd2 0x17d463581b91126 0x3dc3c88baf10f2 0x12a2589c8851626)))))) (q (q (q (q (q (w 0x21d41d38b1318d6 0x21044c1876b0bee 0x2c4e29685449307 0x26642458c7d0c05) (w 0x15e41c785f710ea 0x21c442084d51116 0x258258acc431306 0x14c0a64baf8c56)) (q (w 0x31841ed810118a3 0x1c4438d88f90d72 0x266424588790c06 0x310c2bc838d071e) (w 0x21c458a876b1882 0x2c5626a888b1306 0xe22629c34f18a5 0x216419a862b057a))) (q (q (w 0xf6c02d874518a6 0x180c406871b0d72 0x1dac2fa889318ba 0x15e41c6838f01e2) (w 0x260c58a8c4110e2 0x135642084d51116 0x31224c1c34f06ed 0x31a41c944d589aa)) (q (w 0x314e2f48612962b 0x318620a84190942 0x2e62587cb0f0e21 0x117c2e54b99821e) (w 0x9842d84c67853e 0x135626a888e98d7 0xe2a63ec49118d1 0xa6c2e54c8381be)))) (q (q (q (w 0x32261a78620990f 0x23ba649c10105e1 0x22405b4c9b8a2a 0xd044a84ca388fa) (w 0x203462e8870995b 0x1752657c5830b02 0x32bc658c5dd0876 0x181428182b9165a)) (q (w 0x168453e89511726 0x21d444788850fba 0xcd46244caf993a 0x223c4498b41195e) (w 0x223c2fa88590b86 0x32ce2fa888e995f 0x135443e81c7195d 0x32d62b58602995f))) (q (q (w 0x141c65bc1bb0f21 0x224c44785f710ea 0x32ce26a887d1966 0x21c42fb8c0910e9) (w 0x21f4657888b13c2 0x32be659888f09aa 0x209c65780f7196d 0x21f42fb85f910ea)) (q (w 0x3122657c88f09aa 0x21c41d38cb3952a 0x223c26a887d13c2 0xf8a65bccaf0ed6) (w 0xf042348581074e 0x1dac659888e9973 0x16fc2ea4cb3995e 0x26f40ff880c9977))))) (q (q (q (q (w 0x155c440835b03d6 0x144429885e10f66 0xff409584bd0982 0x1f742fc88271486) (w 0x1dac44780c51082 0x31644585a1195e 0x160c3018b0f1019 0x1ece44788410ad6)) (q (w 0x10dc2e981c11681 0xec43d980c50882 0x135443e85a11966 0x122c28387910c12) (w 0x13c45968cb71116 0x26b430140c58a06 0xe3c406c56b0f67 0x26b644784d510fa))) (q (q (w 0x135443e838f0f65 0x1ece4478c81111e 0xf0c0128c831589 0x15741f183ed0bda) (w 0x11a42d083a70aaa 0x222c4d687b310e2 0xfb23d9ccaf0ed6 0x6fc3a2807b08d6)) (q (w 0x1ecc4f08871074e 0x141c3c880c510f2 0x21f428184f1165a 0x32bc3b5888f09aa) (w 0xe3c0628879101a 0x31644784d510fa 0x12f4034843907c9 0x3bc4d047458256)))) (q (q (q (w 0x1ece034814c8f23 0x310444780c51885 0x25dc65340c5911e 0x17dc1c188751682) (w 0x243442c8349066a 0x210461f882718b6 0x18240628caf0ed6 0x223c26a887d1866)) (q (w 0x2036078896289ab 0x209a420c3a70869 0x17dc2fc8875101a 0x314657876b111e) (w 0x12fa062c4d510f2 0x17b42aa44d58922 0x1564637855490f3 0x37c632490d8bda))) (q (q (w 0x26b6034815292c7 0x184443c49e18252 0x3c41718a890952 0x224c43a8827059a) (w 0x3142fa85f70bf2 0x1a451f4b0f911e 0x209c0788a8902a2 0x2cb606287dd0bf2)) (q (w 0x2b142f88ab31891 0x2cb4094838b01de 0x2c3c2c280c512c6 0x2cb64478c41111e) (w 0x544247807310f5 0x21ee06287dd094a 0x21d443d80f11891 0x223c2e185890bee))))))))) (q (q (q (q (q (q (q (q (w 0x262c0208a3e90f7 0x1f740788a8902a2 0x17dc43a8c49018a 0x2c3c43d888b0b06) (w 0x2aca43dc88f165a 0x21d441380ef059a 0xe2c06285f70bf2 0x31443d8129023e)) (q (w 0x189c4a8487b911e 0x262e26685349117 0xb9251fc4f90941 0x1db40a74b0f81e2) (w 0x1f740788b0f0066 0x1f7606282cd10f6 0x1804020804317d5 0x2cb61fc853490f7))) (q (q (w 0x31225a0c601142d 0x3c459b47dd8fba 0x1f763ee888e97d7 0xb9250cc8f91431) (w 0x54a619c1eb01ba 0x327443a4c3f80fe 0xe3c52447dd8fba 0x310612d81f490eb)) (q (w 0x1daa621c1eb1389 0xf92624c7dd18ba 0x4c3644c5b80e2 0x3176458800f0012) (w 0x31be06e80ed0d91 0x32060f582cf05c1 0x25624a2c2a51289 0x7d2641c35506b2)))) (q (q (q (w 0xd043c74c9d8066 0x5160a283dc994f 0x32be0e481b50e6d 0x186a4d7c1c7135d) (w 0x2dea659c33b0c52 0x180a5bdc241065e 0x4c3854cb78af2 0x32f63bd8009001e)) (q (w 0x90250ac0bf1429 0xdac1b489c11802 0xc5618a816e997f 0x33062338473001d) (w 0x17b42f48a530c31 0x15cc2bc88d694a7 0x331618882409987 0x2e9646f80091749))) (q (q (w 0x331e01780230455 0x156a664c3150335 0x10ac1df45af8b5e 0x333628a84b09997) (w 0x45c34d86d90961 0x245451049139226 0x15d462187ca999f 0xb8c05f86be99a3)) (q (w 0x47c52386be99a7 0x1afa66ac2cd0252 0x1e9c3c2813501e6 0x335e05f81ad0372) (w 0x130266cc1f105c1 0x2a0c3f84cdb825a 0x74c2c08a838ff6 0x74c59d4cdd8ad6))))) (q (q (q (q (w 0x160c5414b3b83a2 0x33743f08b3b0f96 0x1c7433e856b03a6 0x21ca541c711130e) (w 0x17d43ff487381f2 0x334e5728cd299bb 0x1f9266fc1eb1679 0x17dc3ff4ce18bee)) (q (w 0x1e140e087d699c7 0x338c3f2897917d6 0x1d7c66e8803059a 0x25e4541860292f3) (w 0x2bea4bcc56b0ffe 0x153c6114ce5853a 0x1fea673c5f70fca 0x225439c8ce514d2))) (q (q (w 0x33963fa81cf0c56 0xcd43158ce71679 0x1fb466e88030ffe 0x2b6c6704ce792f2) (w 0x32d4541875f15b7 0x337440187ff0c4e 0x2bea4bcc9790fda 0x25e43fd829b16a6)) (q (w 0x339c3eb856b0ffe 0x15ac30187fe92f3 0x3c46704a839506 0x1d7c673c7ff196b) (w 0x25e43e58c431506 0x2a0e4398ce092f3 0x33a63ff80e519c1 0x1afc4398ce30fc9)))) (q (q (q (w 0xb34183820d19d2 0x7a4011823099c7 0x307453a87d699d3 0x8c411987a705be) (w 0x4ec01f81350fd2 0x1fd417c8ce90d7e 0x33ae05f810112f2 0xc0c0258a830d7d)) (q (w 0xb3467180bf19d6 0xfc4924a838ffe 0x2fc17f8ce90d7e 0x200a492ca8312f2) (w 0x73c4e08a838bea 0xb3417087ff0fea 0x33ae13c822c99c7 0x25e467182090602))) (q (q (w 0x42453a4925924a 0x310c0f5892499c7 0x33b667187a6924b 0x1ffc677cb371505) (w 0x16cc532873899e3 0x2bec2b2828b0532 0x1c74388867d130e 0x1d7c67186030f4e)) (q (w 0xc0467887d719aa 0x1fa449287cb03a6 0x1ffc3f88cd10c02 0x175c2a983e699e3) (w 0xed43fd87390906 0xa6c14c80530fc2 0x2bec10e8b3b0ace 0x1c74388867d130e)))))) (q (q (q (q (q (w 0x1f2c0e881d30c06 0x33cc67787d699e7 0x1ffc668892512f2 0x19f4628821c99df) (w 0x33bc3af86030e3a 0x74c141827705fe 0xb9449287cb03a2 0x1ffc3f88cd1059a)) (q (w 0x25f40d3878485ff 0x1f5c3d385f51006 0xbfc678836306d6 0x144425842ff8ffe) (w 0x2adc66a875e8f0b 0x11fc2eb47a785fe 0x33be13c8cf299a3 0x33bc181827719e5))) (q (q (w 0x200c59b87d70fe2 0xa1c3d385f505ca 0x25e449282ff059a 0x15d43f842878ffe) (w 0x1f2c3ff828705ff 0x3e46704287924a 0xa1c05f820f0d7e 0x1f5a3d3cab70ffe)) (q (w 0x1e9c181836319ae 0xb3455b8cd50ebe 0x299402247a7850e 0xa2c2d987390512) (w 0x51c57d856500b2 0x1c44331867d130e 0xbf405f86030e3a 0xa1c06581d30202)))) (q (q (q (w 0x24943e587f10aea 0x1ffc3d386010286 0xdac67687d6808b 0x1fa4022830106c6) (w 0x1d7a022c7a70c02 0x1ffc1438045196a 0x3e407286be808b 0x11410785f70fca)) (q (w 0x1bf2022c7ff050e 0x2d4c59d42878d5a 0xbf62d08a828513 0x1ffc49282ff0f95) (w 0x14c67381508d7f 0x180c38e867d043a 0x1afc0e881d30ffe 0x1bf666a89250f96))) (q (q (w 0x187a3d3c6271505 0x24543f68a658a2a 0x120c2eb85b30e22 0x74c10e80590e72) (w 0xa6c3fd828b03a2 0x1f5c38e867d15f6 0x1d7c14487e10c06 0x1f2c37e87ff0d7e)) (q (w 0x17743d38979124a 0x1f5c14d87fb0906 0x1f8457d828b12f2 0x1d7c02c87390512) (w 0x1c7433e821d0dfa 0x1afc0e881d30c06 0x1e9e3ff89250f96 0x1c42541cce51505))))) (q (q (q (q (w 0x19f457d828b1742 0x1afc3ff86030e3a 0x1fd44e689250f96 0x1fb428a81cf008a) (w 0x19f43d387ed9506 0x1f2c35f86030e3a 0x1fb23d3c7ff124a 0x1afc301871d0cfa)) (q (w 0x1fb63ff89250f96 0x1f5c14d82fd0ff5 0x2bec3d387ed1507 0x1ffc301871d0cfa) (w 0x1e9e49287cb0d7e 0xd7c184813b19a5 0x276412e87ed8482 0x1fd44e68601059a))) (q (q (w 0x2bec54181cf008a 0x1ffc301871d0cfa 0x1fa449287cb0d7e 0x15943f84a838f4e) (w 0x1fec24185d70b66 0xa2c0e987d70536 0x27640f887ec9677 0x1fd40e78b3b139a)) (q (w 0x24943e58979059a 0x2a0c30086bf008a 0x1f8439c87a70fd2 0x1bf43af828900b2) (w 0x19f44c38afb043a 0x74c301871d0e22 0x24943e587ff03a2 0x21ec0a940458d7e)))) (q (q (q (w 0x1afe27c880c83a3 0x268a37ec5730fe1 0x1bcc2b2473983a6 0x17c417247a78d32) (w 0x21ee56d87fe8fdb 0x180c492c56d0fe1 0x1f5c4d189010e22 0x21ec313862b0ff6)) (q (w 0x1143e981d30ffe 0x25e64808ca890f7 0x24940e98a839346 0x1ffc3fd8adb8fae) (w 0x1143e986270c56 0x32d627c88409677 0x1e1627c87850a85 0x11fc492c9250ff5))) (q (q (w 0x32d43f4810f0f0a 0x2cec39c869b0db2 0x1143e9887b0ebe 0x1f823c2c5f70fca) (w 0x1c4430187850dfa 0x1143e987391202 0x25842f48c148f0b 0x1e143eb8b3b09f2)) (q (w 0x1f2a669cce10fd3 0x25842f5828912aa 0x1f842fb87e509f2 0x21ec3af8b3b19a6) (w 0xa263c287d7066a 0xa2437e87e90fc1 0x1d7e2d089248513 0xa263ff828919c1))))))) (q (q (q (q (q (q (w 0x27ba3c2c9d50961 0x2a0c3eb47e983e2 0xbfe17f860290f7 0x1f92492c33514f9) (w 0xbf43e587e1124e 0xbfc2b586fd0bee 0x2a5c1c042fd8c06 0xcd43fa81cf124a)) (q (w 0x240438882fc8dfb 0x1bf41a48c2b0fcb 0x1bf63ff80450fa6 0x1bf43eb87e50e71) (w 0x1bf63ff80450fa6 0xd243af89791855 0x25142f583810c2a 0x73c0f58c8105c2))) (q (q (w 0x1ffc02287d30fea 0xa2c1c04739866a 0x30ac57d87e58692 0x15ec38e869d0cfa) (w 0xcd439c87cb05fe 0x1bf43fd80450fa6 0x1143e98adb0ffe 0xbfe3ff86fd0ff6)) (q (w 0x1bf60f585851519 0x1ce657d828b06fd 0x1f2c640894506fd 0x19f461583490e72) (w 0x1ffc301871d0d3a 0x1f4c3fa81cf066a 0x1bc42b241cf808a 0x241c2da8c0a8e73)))) (q (q (q (w 0xd3c3f881d30feb 0x73c3eb80450fa6 0x18a443d87fe839f 0x1f4c0e981cf0ff6) (w 0x18d20e7c2ff008a 0xbfc14487ff05fa 0x74c4d189010e22 0x11602287d306e2)) (q (w 0x1f2c3f0875f0df9 0x1fec3ff857b0af2 0x74e17f83350c52 0x73c0e980450fad) (w 0x73e4dc8620808b 0x28ba0e9c41f0765 0x123c5b842898a22 0xbfe1928c8085fb))) (q (q (w 0x1160228cdd1005 0x1ffa37ec0670295 0x145429e475f8bf2 0x1f4e1538a2c8f97) (w 0x10e42a647d780f2 0x1fc61698a728fc3 0x5523fdc1010961 0x13f407347ff80e6)) (q (w 0x200e242854a81cf 0x116022875f0f9d 0x31323afc7dd0ed5 0x3c46374427884e) (w 0x1f3e20b8c608ed7 0x9ea3eec4f11215 0x3c4443427b87fe 0x1bee2c686fa90f7))))) (q (q (q (q (w 0x2f92443c46d17c5 0xa945ac490b8afe 0x22563158894924b 0x30ca219c51f0865) (w 0x11fc443492785a2 0x10ce2288432910f 0x255640f806b1121 0x32b24eac1e51679)) (q (w 0x17a463b4a8d8a02 0x2a5e30b861b168a 0x25a256dc013172d 0x3dc533c34114ce) (w 0x29e45fc4afb8a0e 0x28e44df876e9677 0xe7e022839e937f 0x25a25acc1ff05e5))) (q (q (w 0x155a27ac60509ea 0x25a62d08a7d0bce 0x153220fc41f0c35 0x4142594b718902) (w 0xee42b14b978772 0x1b4e369871097c7 0x180a5f2c10f028d 0x186a536c52114da)) (q (w 0x3fa5fcc5a9067e 0x12ca605c00b000a 0x3e45d44c2b8772 0x30ce08982f29753) (w 0x11431b865301ad 0x78e12281e281af 0x53a5f4c0ed17d1 0x1ffa626c12101ba)))) (q (q (q (w 0x17d44714c6181e2 0xe4428684a698df 0x12c263bc3f70806 0x334e08b8cad8a42) (w 0x234266ac20b0455 0x17d44674cd78bea 0x33860788c5699bb 0x19c4a28cd50481)) (q (w 0xb445af8c77080a 0x7ac17281d90be2 0xcc419a83250666 0x318663080f119c2) (w 0x31de39b81bf0f05 0x31dc0d481b30e69 0x24009872098ef 0x151a66ac753001e))) (q (q (w 0x46406b47e18fc2 0x1862670c10f0226 0x91c37d4ce58a02 0x3312673c5c70b96) (w 0x6240c5828504be 0x203a662c19d0336 0x13c25e4ced81ca 0x10c25e4cef8096)) (q (w 0x28c43124cf1807e 0x316e1d48c5a9463 0x32b2679c51d0c3d 0x147c4ac41098212) (w 0x224acc0450a3a 0x184a656c47b08de 0x17b42534cf58b5a 0x1c0e022870299ef)))))) (q (q (q (q (q (w 0x18da2cdc0450b35 0x1140014637808a 0x190e02286428007 0x190231ec0450c79) (w 0x1143424641808a 0x1a1e02286868d0b 0x18ea341c0450d05 0x11411b463b808a)) (q (w 0xa36022828c846f 0x42a151c0450545 0x1145df410b808a 0x1160228c82977f) (w 0x12c2641c6810dc1 0x1e41154115822a 0x175c22480b099f3 0x175a058c5a904b6))) (q (q (w 0x172a12ec25d04a2 0x3c387444988b6 0x33ee46580130012 0x12fa67ec64307e5) (w 0x33fe24986010266 0x1e0a20fc41d083d 0x2d02680c1ab036e 0xf2425e4b41825a)) (q (w 0x34161db84ae9a07 0x35a32bc0030cad 0xe6c67e40d78172 0x9c01881549a0f) (w 0x3bc2544d098766 0x8c1f24d0b8752 0x129a686c3a90952 0x19dc3954d0f81f2)))) (q (q (q (w 0x344e2fc88e29a23 0x345646f82bf1035 0x239a68bc091030d 0x165c30a4d198bea) (w 0x17d453f4d1b8b22 0xde41bd85910b2e 0x29fe02e8b0086f7 0x2a22580c5f711c5)) (q (w 0xb8c6188d1d8be2 0x22c268fc0f117f6 0x348e4718d218bee 0x1dea692c1530ef5) (w 0x17c4504d2781d2 0x1b0435683be9a53 0x34ae2fc88368d5b 0x34b60a980bf02a9))) (q (q (w 0x1a4e1778693043d 0x34be08f81290d3d 0xbba689cd13106d 0x15d468a4d3183fe) (w 0x24544834d158ada 0x16542c88c8e9a67 0xdee1bd88e2991f 0x185269acc8f1a41)) (q (w 0x17e44738837066a 0x34de2c885970bea 0x18a468c4d3991c6 0x214269dc8e31a72) (w 0x34f60fb81ff0606 0x238c2c483a71a41 0x86c0ee85570ab6 0x237c2b885950b22))))) (q (q (q (q (w 0x3bc6974d3f9036 0x17c3bd81551a12 0x14c40d83fb1142 0x34241d38d229a13) (w 0x348e69a88e29a13 0x7fc4288d090601 0x422684c1f71036 0x1f0c301871111f2)) (q (w 0x1a7c3008135117e 0xb3465e80bf1a7a 0x8ec0fa8d2f1662 0x15c4202840107f6) (w 0x206c0ff88510602 0x1b2c2314d2f83ee 0x33cc28a851f081a 0x16d452684b10b96))) (q (q (w 0x34aa365c8850b16 0x156c4718d2f03e6 0x237c2ca85911a12 0x34be33181469a13) (w 0x8840ee89d91a25 0x34fc0ff88511a12 0x237c2b8837b0516 0xdee1be881b1a76)) (q (w 0x19e438c860311c5 0x34ec46f857106f6 0xbd21bdcd391036 0x1f0c42881ff06b6) (w 0x34260808127025a 0xc12689c1ff043d 0x346a606c303181a 0x346e11f88e71476)))) (q (q (q (w 0x34e638387150c05 0x18ac67d8461125e 0x33541458d151a6e 0xfec2028401057a) (w 0xdec15f88df0b6a 0xf5a1bdc8e311ce 0x18042f94cd58772 0xb342ca85970916)) (q (w 0xdee637837a8be7 0x34aa327c10f0c9d 0xc41d94d15859a 0x16442cb86129a77) (w 0x155c64e85549a7b 0x16542c8823b1a7f 0x350e08984b09a83 0x1a7a6a2c05d043d))) (q (q (w 0x23526a3c0dd01da 0x142c30c437b86f6 0x165c4738d1b0c56 0xfee2c8840507f6) (w 0x542202c04b1489 0x3462285c12101be 0x291624285d30c4e 0x352601880c10725)) (q (w 0x352e28a8c3b0969 0x16542c881eb0aad 0x353628c871c8b2b 0x353e2fc8595106d) (w 0x28fa693cd270f3d 0x122c6174d518916 0x4940a94d5389f2 0x237c16087529aab)))))))) (q (q (q (q (q (q (q (w 0xb0448388de9aaf 0x232c0e48d598ea6 0x356e46a837b10d2 0x357648a890711a9) (w 0x357e1bd8869069e 0x2f3c4738323106d 0x70c3cf877b19ca 0x237c1608753037a)) (q (w 0x260c18d8d5b1abe 0xa2c2c88597069e 0x24542f2837b10d2 0x2352191c71d0d4a) (w 0x1b2a5e7c9151ab2 0x23e41458c1b0772 0x1b2e46a856d122a 0x3a46acc1270295))) (q (q (w 0x15cc64788a09ab7 0x358647c88ee991f 0x1f0a6a7cd4f11c5 0x7fc4d14d6386a6) (w 0x359e38e869d1acb 0x16442c98a451195 0x8fc11d82c7058a 0x29161bd88e31a9e)) (q (w 0x180418382cd1a81 0x1a740e3877b1a12 0x15d452286030e3a 0x21a44718d4f1036) (w 0x2142684c8d506f6 0x1c7434e8d091aca 0x235440d85750c06 0xdec43488e31a9e)))) (q (q (q (w 0x35060f082209a13 0x23e46848c9b117d 0x348c45086030e22 0x23544718575148a) (w 0x349a522cd4f1036 0x49c25e4c9b8382 0x12fc2458d209a13 0x34960e38d249a47)) (q (w 0x232a691cd2311c5 0xdec434852b1a4a 0x1c42692ca450452 0x349469186030646) (w 0xc8e4718a450ad6 0x2a0a691c5e505c1 0x21a44718a450ad6 0xc8c40d81ff06f6))) (q (q (w 0x25e417a432391aa 0x70c6ab4a8383fe 0x206c30187111abe 0x404093877b1506) (w 0x2354522856b0646 0xdec43488e3069e 0x2a0e0ff8d4c8647 0x237c3a982c11036)) (q (w 0x23543888d5f0362 0x180c1bd8869069e 0x34964718a450ad6 0xc8e69283230f85) (w 0x17dc41b85f31161 0xc8c42885f38bf2 0x3c4690432391c6 0xa2c1bb831b05c6))))) (q (q (q (q (w 0x26041bd886911c6 0x20de4718a450ad6 0x77411085811a51 0x2f3c4ec881b058e) (w 0x19f41bb81c30636 0x180c38e87110d4a 0xc041a488370ef6 0x15ac145823f0476)) (q (w 0xdec43488e3148a 0x6e4613879e9a4b 0x1f0c09a812f0d3e 0xdec434877b19c6) (w 0x1a7e6928323117e 0x1a7c41b81251ac5 0x1a7e692837b10d2 0x34aa41bc3491799))) (q (q (w 0x1c4234fc8e30d3e 0x2a41638603179e 0x15ac11d823f0596 0x2f3e471837b148a) (w 0x21a434f8851069e 0x160c5224d2586f6 0x359c3014d259a4a 0x2144692881b1a4f)) (q (w 0x2354522856b0d3e 0x1a7e1bd886911c6 0x180c6b38d1510a1 0x2354522856b1036) (w 0x1a7c1bd886911c6 0x214234fca450b06 0xd241a786cb179a 0x237c1658bcf0152)))) (q (q (q (w 0x1c4438c87090d3e 0x15ac11f823b0c06 0x22fc1bd886911c6 0x842165ca450646) (w 0x3232111c0410446 0x7dc55f4323809e 0x180c38889870596 0x1a7e46a88a10ae6)) (q (w 0xb2c0fb89a310a1 0x1c7434e837b10d2 0x22842b986030be6 0x1a7e34f88bf11aa) (w 0x120c11183a707c9 0x13c11d82c7058a 0xb2c11f869f0422 0x34d434f423b86f6))) (q (q (w 0x348411d82cb044a 0x8ee0e38c9a844b 0x12d2112c22511c5 0x116c1dc856f028a) (w 0xb1607882e2828b 0x43c1a787df0c49 0x15844de42cb8a2a 0xd3c16585151a96)) (q (w 0x165440d42cb821e 0x16560ee82da86f7 0x299439589b111dd 0x116c3e5469f8a2a) (w 0x43c3ef893e8d97 0x26d451747cb869e 0x26d63788be29347 0x28924d1c3b91345)))))) (q (q (q (q (q (w 0xd3c0ff89071a22 0x1241e44a458536 0x2afe01781f494cb 0x2f363008139142d) (w 0x1abe32186af0741 0x123c16a812f1411 0x2f3e2c085d69413 0x165c67283411a55)) (q (w 0x1882646c8e30b22 0x32343cf4c9b8696 0x32363bd88cb0372 0x3392688c42b095d) (w 0x33962c885970682 0x345630c84f91a41 0x32364718c8d1a31 0x3496471862b1a6d))) (q (q (w 0x172a694c05908c5 0xf7a69ac42d0b6e 0x12042a24d3780be 0x21a46928d189a97) (w 0x323646588e3191a 0x21a43cf833b18f1 0x16442cb81c70376 0x1dec6468b011162)) (q (w 0x1dee47185f511ce 0x436082810d0c85 0x1a0a646c4f91a79 0x24b43884d258b72) (w 0x172c12385c69a7b 0x17ce2f988be9a9f 0x1c446abc915145d 0x358e4718d5f8c06)))) (q (q (q (w 0x304269ecd3d0c05 0x180c3888c1191f2 0x102e20585cc9acb 0x35a61a8834b0d09) (w 0x53a6b5c365070d 0xee445089e11a8e 0x261c6544d478ef6 0x238c2da85691adb)) (q (w 0x14fc05381a09adf 0x189c5ec85d9090a 0x22fc6a38d6f11be 0xc0430081f711aa) (w 0xd4c3e181250612 0x10042c985970692 0x29e3bd82250b22 0x238c3018d5d0e21))) (q (q (w 0x6f43a940a7814e 0x237c31385d9090a 0x8942c88593014e 0x29e4348ce50f3e) (w 0x1006473862b1a35 0x165c1bb831b1a29 0x54a29fc8e30b22 0x1d4c649877b00f2)) (q (w 0x14fc14d829f1036 0x21a447386a50d3a 0x2d74471453f8802 0x29c428834f0a7e) (w 0x29e200886911ce 0x237c3138c8d1a41 0x17d447388e3014e 0x3d450140a791c6))))) (q (q (q (q (w 0x232c0538d2a8803 0xb40c740a791c6 0x238c2bf837a8a7f 0x164c6684b5d8ad6) (w 0x15ac46582250b22 0x15ec1bd48cb814e 0x2d7445088cb11be 0x34ac053856b11c6)) (q (w 0x2ddc38840a791c6 0x1e7c4be8d1886f7 0xdec42881c10476 0x8ee47180a70c06) (w 0xcd45f588f707f5 0xdee166877b0c12 0xdec1fdcc6f11cd 0x26ac5b48cca86f7))) (q (q (w 0x2bc422c845303fa 0xd2429e8d4d12da 0xcd430c837f09b2 0x22142c8858b0b2e) (w 0x1c6c3758515044a 0x1c4448a80a711f2 0x162c26c86ca8b17 0x21441fd83350c32)) (q (w 0x165c11d886906f6 0x1c6c37585150b22 0x8ee47180a70c06 0x29c24181c90ea5) (w 0x16442c983fb979e 0x23522c5c8df044a 0x23e4053851511de 0x180c388858b1142)))) (q (q (q (w 0x162e40d823b11c6 0x31bc47386291a35 0x8ec46f858b10d2 0xfec450423b9036) (w 0x8942c8859311de 0x237c301871111f2 0x29c28a88d51ac6 0x318469043fb91c6)) (q (w 0x8ec1fd88690b17 0x238c05385390ef6 0x17cc11dc8e31a56 0x2a0c46a43fb91c6) (w 0x238c301834f0b23 0xfee43483fb10a2 0x1d4c03c8d5b1a55 0x7040e487c30f3e))) (q (q (w 0x22fc053877b036a 0xfec40d88e30476 0x31bc51d423b90d2 0x34ac112823f06fe) (w 0x89611d834911c6 0x164211fc37b0475 0x238c3018851044a 0x238c2c5881b047e)) (q (w 0x8ec05385390ef6 0x14f2053c8e31a56 0xb54503422588b6 0x8fe024819a8477) (w 0xdee38888f91999 0x2c044588c8f11a9 0x29e053856b11c6 0xdda10dcb650435))))))) (q (q (q (q (q (q (w 0x924342417782ee 0xfee313894c8493 0x139634086e109c9 0x2d422180950799) (w 0xcd4653458b87ce 0x2cf401780fc8b23 0x1641104593966e 0x18ac28085468b2f)) (q (w 0x1d4e3138a8c8be7 0x27c41c4862b0f79 0x2b5c3e4477b866a 0x171c46e479f90ae) (w 0x8740f1821e8f87 0x6c1e9839e83c7 0x21460af81989037 0xbd6310856105e9))) (q (q (w 0x21a62d085810bb9 0xe7a442c0e912f9 0x206c1dc81ff0daa 0xcd43158388873f) (w 0x206e14d8af88dab 0xe0a450c0a71571 0x177c4e848b1939e 0xd8c0eb8240917f)) (q (w 0x29c182830706be 0x235600c8b509197 0x237e00c801d0441 0x238e04a806100a1) (w 0x239e0ef831f05b5 0x156a4a6c2470441 0x25402849cf8b5a 0x1d9459b876693a3)))) (q (q (q (w 0xc3618686229507 0x2a363c6833b107d 0xa3e14a828f0d05 0x1a0e2d085810ab9) (w 0xee41f98673040d 0xc6c2ca4207876e 0x189c31488628b2b 0x1394209840a8ce7)) (q (w 0x13960158c408817 0x13242054ab98ab6 0x75c181440b9a6a 0x7fc2b44b0183b2) (w 0x218c59e883096a3 0x15525aec8d11096 0x6c10e4b658bce 0x6e6198643003e))) (q (q (w 0x248a120c0a70481 0x29c47a4923814e 0xcbe053832e91eb 0x2732195c0a70655) (w 0x29c19349cd814e 0x292e0538a4a864f 0x2a8a52ac0a714a9 0x29c4b84aa3814e)) (q (w 0x2b2e0538aca92e3 0x2702567c0a7159d 0x29c1b749c1814e 0x289e0538a2686df) (w 0x2222004c0a70011 0x29c12b4889814e 0x2ba60538ae884af 0x4a007c0a7001d))))) (q (q (q (q (w 0x29c5a14013814e 0x2da60538b949687 0x221a5bbc0a7176d 0x29c15c4887814e) (w 0x29a60538a688573 0x2d9a4e9c0a713a5 0x29c1354b67814e 0x1c96053872484d7)) (q (w 0x307244ac0a71129 0x29c65f4b95814e 0x25160538944976f 0x2dea5e7c0a71981) (w 0x29c6564b7b814e 0x30760538cc497b3 0x2b6a619c0a71955 0x2e432b40a7814e))) (q (q (w 0x47436f46578ebe 0x2a8e3168aa295b7 0x1c7a607cc0f0439 0x4d41804c418012) (w 0x3236598884a98df 0x321a647c29b0b99 0x4c36f4ca78b6a 0x119c5e780091957)) (q (w 0x3c37f4cad88e6 0x2ff265fc0090026 0x3102660c1eb0b06 0xb92620c013001e) (w 0x1572662c1d903aa 0x16962c181e70b4a 0x332e491894506fd 0x1b12668c3291289)))) (q (q (q (w 0x171a672c0090026 0xbfc4a24d158822 0xd7c4a24d198daa 0x223268dc3890706) (w 0x346c1948acf128a 0x332666481a0911b 0xd2051c1230146 0x16145fe4d21810a)) (q (w 0x3c6554bfd83d6 0xc7c3424cab8012 0x70c39a4685863a 0x160c2d0855c9a57) (w 0x351e1dd84b29a6b 0x351a6adc20b0461 0x1c3da4d478232 0x4a44b24d5d8022))) (q (q (w 0xaa415a824092cb 0x21c0af8240856b 0x358e197818f0316 0x9026b7c1eb13b1) (w 0x35aa6b8c36b06d2 0xdac4e04cd199a2 0x35ce1a08c569ad7 0x24009800f0029)) (q (w 0x30760ae8c1c9aeb 0x1e403989270e41 0x3c6724d7780ce 0x35e61af824099cb) (w 0x2a0e3b48a830f01 0x62c665c15f1995 0x109415e80909af7 0x248c6bd818706fe)))))) (q (q (q (q (q (w 0x2cdc46841879996 0x2cf44024d7b9096 0x4bc36e4d7d83aa 0x8241b58301026a) (w 0x1f6443b8b311382 0x31be1068c6e9663 0x1b7405f80c10339 0x2b940f28d7118de)) (q (w 0x35fe16687d913b2 0x25ea668ccd11a35 0x360619f89c11ae2 0x33426c1c0530455) (w 0x251411a4cd18c56 0x36160f582ff0b0a 0x52a1e8c3d119cd 0x30726c3c0670246))) (q (q (w 0x35ac4b24c1d823a 0x3b436e87d91afe 0xac4491496581ba 0x2b2a6b5c3830712) (w 0xce41948d7f928a 0x36263158d6b9ad6 0x34626bcc3631af1 0x160c1194d8b94c6)) (q (w 0x341e1ce8d068467 0x363609781350e1d 0x30726c7c5b90c41 0x7946b84c1d8022) (w 0xdac4bd4d9193b2 0x36464e08d909b27 0x21fa6cacd89107d 0x18b44e94d978c4e)))) (q (q (q (w 0x35c44eb824093a7 0x18b4313886e93af 0x36563ea8d949b33 0x12ba6cdc5b90b91) (w 0x2d9247dc3b911f6 0x2d9648485830b42 0x340eb8ad71ab9 0x357615c838495af)) (q (w 0x346c52582a5064d 0x346e09288f49497 0x367609a812f1121 0x367e3d180d30efd) (w 0xb344f488cb06dd 0x1409480fc9b43 0x27044f24da3817e 0x191c5104da585c6))) (q (q (w 0x23a460b87568c8f 0x160c14582a711b2 0x1dfc07e8ce9198e 0x8246218ac1017e) (w 0x1f1c1dc86469583 0xd045608d8111b2 0x21b44008d6f1382 0xc02323c1eb167a)) (q (w 0x8c413c8955017e 0x8542c28ce9045a 0x2b0610481eb1886 0x270456086471149) (w 0x191e40088ed1ade 0x16d436b86f317c5 0x17ec32346d79856 0x27ba323c4950bee))))) (q (q (q (q (w 0x191c41d4ac183ce 0x48c44846478bee 0x257c0c34ce9823a 0x1cea0c3c33311e2) (w 0xf6a478c46f08f6 0x1924616495f80a6 0x36065ea8ce88c93 0x1f1a6d3c8a50efe)) (q (w 0x14b45c74da98352 0x369c61f4b8f8c0a 0x14b439d4da7914a 0x189c5c785469b57) (w 0xfee476834107f6 0x369a5c7c52d1b2d 0x16fc2ec4d978286 0x36b603388909b4f))) (q (q (w 0x30ee28a8c3b0961 0x8aa6d7c0411121 0x7ac3ab8d77054e 0x52c03988909b63) (w 0x18c5904db39b0e 0x10cc1db8c209643 0x7dc35588d8876f 0x365c40089c11b62)) (q (w 0x16842c185568d57 0x297e1a08a5e9843 0x6826d8c5ad0481 0x19c0a94db584f2) (w 0x36cc07688911b6f 0x27bc1204db3924e 0x23a40de86aa9b73 0x3b41748a931842)))) (q (q (q (w 0x1e8c6d9810119d2 0x346443681eb14be 0x45c53a46ab9002 0x346443686ab0f8e) (w 0x36e2355c8551002 0x9dc4e08c811516 0x161453ac231046a 0x36da6d9c1eb00fe)) (q (w 0x1ffa6dbc89119d2 0x249c6db8db981da 0x1e8c35588cf1b52 0x1e8a355c1eb14be) (w 0x36ee4368db78372 0x36f63bf83350682 0x308447486d711b1 0x43c0f58dbd1516))) (q (q (w 0x23b442a85f70efe 0x1b5e2fb88a50bf6 0xe4412089551ab5 0x15644f782d10062) (w 0x32041748a8b05c2 0x16140f58801042a 0x23b436b8dbd12ab 0x23b435585f70bf6)) (q (w 0x191e32385f70bf6 0x1b7a355c11d0dd9 0xba236bc07300ce 0x84a640c0e90656) (w 0x25fc53a4d5b809e 0x16d434f497f83d6 0x29d669786da8d3f 0x15642ab803103a5)))))))))) (q (q (q (q (q (q (w 0xef410282f68063 0xb3c0f2824083a7 0x2c82102c2e305d2 0x203c1c842f78566) (w 0x4a590ccc517fa 0x305a5fec4ef09fe 0xcec4124d2f8516 0x17dc41d4dbf8f16)) (q (w 0x8fa323c6471b83 0x14041fd423f809a 0x370e6be87d887f7 0xe5a6e2c0dd1121) (w 0x25fc610807300ce 0x371e0f589270b06 0x372662b8a8b0061 0x191a3edc7db1855))) (q (q (w 0xa446cd4dcb8bfe 0x2b6e0918ada9b37 0xfa41f684370799 0x2f861cc8be09b9b) (w 0x16140f683ab0ab9 0x37460ae88909b9f 0x15624dac9b50e55 0x48c3554dd38bc2)) (q (w 0x28ce51985648d57 0x1b7a109c2770425 0x21526eac12f026a 0x11e42a64dd7955a) (w 0x47c09486c69bb3 0x37760b081889bb7 0x233a6efc5c30c69 0x3786436862b0a2a)))) (q (q (q (w 0x1cea6f1c2bd13e1 0xf5a6f2c4ed09fa 0x13b439d4de7889a 0x2294528854717a6) (w 0x233c52888a49bd3 0x2f4c293873a9bd7 0x37a66f488ce9bdb 0x22946f48deb1bd9)) (q (w 0x48c36e4de9919e 0x1f42c54deb823a 0x37b614f86b68b17 0x30860ea8c210ff9) (w 0x27da6f7c27904ad 0x2a426f8c1fd0776 0x11745504a9180ba 0xe0c51489229be7))) (q (q (w 0x29d42584df58daa 0xe1c1948ae894eb 0x341a444c3651112 0x18fc606438d871a) (w 0x28bc4324d078606 0x37e612d80b29bef 0x248a6fdc07d0fa5 0x37f630a83810b52)) (q (w 0x155c19c83351939 0x9640fa4c9d8aaa 0x380605082409bff 0x12cc30e851f07a1) (w 0xf461cd82f10962 0x7f608c81fd0f09 0x2a12259c5ff1075 0x248c6d4461d81d2))))) (q (q (q (q (w 0x20041c183891452 0x200430e87a3066a 0x1e162fb88d88c3b 0x2242701c1170f8d) (w 0x52c0f982d100d2 0x1562702c2e905c6 0x1772703c3ab03e6 0xae41d280a708d2)) (q (w 0x29e2ab85550c0a 0x15ac0ea81db1915 0x382e56e88109c13 0x29f45c985e7014d) (w 0x15ec46b40a78b42 0x37a45564e0d9032 0x20ec3bf861d1c1f 0x35e41c14e118bfe))) (q (q (w 0x200459e8e1383e2 0x385470888549c2b 0x23a2708c5ff1076 0x15ac4008571014e) (w 0x207c6d984b29c2f 0xed45ff85ca9c33 0x26944d5828b0446 0xd9418089b306fe)) (q (w 0x355c38285b5024a 0x14f422c839e8447 0x19d436786e90932 0x3a43d184dd1aae) (w 0x4040898e050196 0x26cc4d584b1077a 0x18621cfcdcb103e 0x254450854f0052)))) (q (q (q (w 0x1f1c3ab81f10446 0xe640d481bf089a 0x137424c853d00d2 0x1b3c37487931122) (w 0x32c07680dd0f46 0x2cdc59e88851aae 0x17fc41d839f10aa 0x2294400877f0ebe)) (q (w 0x18ac467862911d2 0x88c2b88e188447 0x38443148de111d2 0x1e143bf8801114a) (w 0x49456942238bee 0xef619a84b2873f 0x233a111c5f70446 0x2e4c15c86d50c3a))) (q (q (w 0x45c3ed44dd9002 0xd2449188550f8e 0x1b541c18a29172a 0x1374474869f119e) (w 0x1e142ff883b1002 0x13761de877f0446 0x23a42a7c69f119d 0x1e1426e86290c56)) (q (w 0x2462111c5f70446 0x32c54244dd8a2a 0x43c26e461d9002 0x1c944f8834910aa) (w 0x13763ab880115fe 0xb8c0af816301f9 0xd84167831915ca 0x7143e384dd0c0e)))))) (w 0x3f60a18495035e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,556753465871342752221904209435695251767302),(16,8117414155484080029829),(20,8154397711225463095432),(24,8560307180278673342613),(34,262470492037476332793527459884),(35,8191210153272226791559),(65,7379454324941129851014),(81,549711271537546043973914738823),(83,633901773564580915199077744802),(88,42041724001879494541936253008205717640),(94,1932058535269662739),(98,1491011),(99,1139548159443837116),(107,163423802254450953630540414980),(115,1153060607928934588),(126,5131927531405228557772307143761945),(132,188022327074841),(133,14647012062339038109700),(134,15089828501747556081668),(138,1540282755445940231),(159,14130714927699797540944),(162,6937396207270597364743598858903577),(179,1139534415682830529),(180,1013428127148531847),(181,138003609215111),(187,11806208975237974040597),(194,122609909424262),(195,58337349278957948676317332),(231,20871757886),(232,968374535467483271),(233,3800421126440300494855),(241,732948758678933967724783665156),(247,99517413433477),(250,810742502202318980),(254,423386197419958279),(258,6936791018916199809172),(259,144294679154188313281223648958407906746374),(264,95668787273862),(265,100067437764742),(269,49186425787276915460773513363131277348),(273,9334921743859576209432),(274,12987016787982040137801),(281,1085464278562291848),(283,1769972931565568044),(285,63475357754257671850197139),(287,999908529354784903),(288,102266259734690),(292,14905446626656816316453),(299,77380587498732848208527522),(302,8892402627796626940069),(308,25635987503),(309,1013428127148482695),(310,170427993677839),(312,959379434061930644),(314,128452426897000134244352014),(317,68009752131199995640766599),(323,3006791),(324,210021687107687),(326,14905446628855839596585),(327,14610330271413866733609),(329,1139527815861141661),(337,277330607695589446404865884176),(346,1085469776657326242),(348,1085473625552068770),(354,959370086871089305),(357,3800466176181140906009),(378,115463853218432584549589014),(379,6383334645262242160775),(382,117111478722707),(383,106115422920873),(384,104465886920854),(388,1107989974220185750),(390,210013029638203),(394,981889732597473426),(395,1153045214564835473),(401,1108003719927357575),(403,869298643609600157),(405,851279847053607069),(407,1139514621251829917),(411,3219781),(418,9298023808193998979227),(422,1396163717603188767),(427,210013029621791),(438,67102467358087024028598414),(439,74356022280282247196229780),(445,207264452108310),(453,80273342496835),(454,262470492295739760873408970758),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(463,9445602261084432228505),(464,1459212463857246212),(465,163281637924902),(473,954875284611965060),(475,34155991718737759120728072),(478,1139516821281374293),(479,12027736546106405347334),(484,113263121064070),(485,117661167575174),(486,117661570228358),(488,275401535553621656889836491536505480757545670023766038),(501,1044949476249747589),(505,15053020595190753755202),(507,923326993851793540),(509,626470505960884272630296707192),(510,932334193106534532),(512,120960574529669),(513,986377388634980484),(514,11208433799),(515,119860593524899),(517,500916249433730844350698202408922258997276),(527,1153060606586691772),(531,138554573168781),(537,1860048774350102601),(538,120960709206212),(548,111225344864159682557190192),(601,12080578645),(606,122060220711062),(609,1013428127551529110),(613,1891563526716874778),(617,77380144848956864553558185),(618,1108007568822427798),(626,98967322140813),(634,1153060607526084765),(645,968391028141875336),(649,14610298741271156064322),(652,238048428613670),(671,8117454704923425013893),(679,8264681839106483478601),(709,4706048929255560774994062778556561),(712,1139514621720789020),(713,626461740068109465145184551058),(714,1387212600152334356),(715,89464347790445215033270289),(717,20771479608898944531284343423091736617),(719,1639378441399271468),(722,132504305901737),(727,1017926228882333860),(728,1135039063399170220),(734,13503521126143398363182),(736,16040706222),(761,1139534415682609309),(782,9445872482560034930709),(795,1751936540138848260),(796,1396146123605008409),(797,1751958533056086060),(798,1787965337157812228),(799,1153027620096827559),(800,1823994134176776196),(801,1842008532686258180),(802,7748447747163028619411),(803,761165517469425716),(804,31435871731111196889497625),(805,31133418915278655752429609),(806,3547445),(807,1860034478551121945),(808,14352044320389790793794),(810,3186967),(811,16321605477540953281576964),(813,3350807),(817,3547417),(819,3318043),(820,3547421),(823,3350817),(824,3252517),(825,1157564208629153856),(827,3449129),(828,3481897),(829,10957834394281592782856),(830,3547433),(831,14499618272979467206722),(832,14794766178158820032578),(833,1139543210366369956),(834,14905446628856040955950),(835,1842030525603495980),(836,14942340130748496445506),(840,103366375415981),(841,31434358953969869062979592),(843,3449143),(846,3547447),(847,508963389251969097),(850,3547457),(851,3252549),(853,6715330999293802741814),(854,2150187984958800258232302042628102),(855,25390246427791075900964868),(856,3318109),(859,34155954825245761330094088),(860,3514697),(862,1878052727834763290),(863,9335065929424987136153),(864,14610298737421724516418),(865,80273342496875),(866,756685010740740136),(867,900800198816596040),(868,954843394345042004),(869,12987016787981905879113),(872,3416405),(873,207264250781766),(874,1139534413736353968),(875,9297920205609078169724),(876,3514711),(878,864771401797632064),(879,1134987379439861884),(881,1080944183911415920),(882,12950091770787864870978),(883,963850593599782998),(885,3514721),(886,819735405523927094),(887,2941225),(888,3449191),(889,3481959),(891,4169432591648816554025),(893,37480722203628425615786028),(894,761192459732680839),(895,80273342496870),(897,945820043848148902110520942636),(900,3481969),(901,684627416702812184),(903,1008886589873487968),(906,3449209),(907,118209782243481),(911,810728206269186100),(912,657604719426961424),(913,124257968619629),(914,7121298999747663904913),(915,1085491219550249096),(924,1896075923242672166),(925,119860593524856),(930,64987400661665223802036359),(931,1085491218744549509),(937,1139543211976859805),(943,548888),(949,815235655193903188),(950,7268841412844082880644),(957,76471679358095996610150430),(962,835669),(968,117112082473093),(969,824242854582845560),(975,76169447826614099730939934),(979,1400679964231917606),(985,905307647808536711),(986,711649014467035166),(993,111230030337156604477898832),(997,423386198091161625),(999,1153060607123661005),(1001,7674633757517367353480),(1003,7674633757517367419025),(1005,3800421132488084480022),(1006,1153060609002791125),(1007,210560637919254),(1008,140752589652175),(1010,1153027620095909937),(1012,1139538264241643693),(1014,116010624778388),(1016,75564874335441879613825181),(1018,508963939410231334),(1020,99516809379987),(1021,188026622558295),(1023,92919001415813),(1025,1153054010859307153),(1030,990910129817165977),(1031,99517144924307),(1037,13577312603838974795817),(1044,7859069664260307075112),(1051,100616454529047),(1056,120960709206217),(1057,900818887359651892),(1064,7010605008561659625614),(1069,131953475838004),(1076,9445872508950126600368),(1081,959366238378991749),(1082,1612350795985772611),(1083,824258248953725061),(1084,129757943062724),(1085,66498779207020608142491780),(1087,9445818456959444811983),(1089,7859263343234412232836),(1090,1139511323186667673),(1091,8892344073304956797065),(1092,77380587377132908483698833),(1093,1139543211977179324),(1094,9445872482560169549986),(1096,80273342496888),(1098,9335065917328345809041),(1104,76473819180408546650243222),(1112,1720515808097435742),(1119,14094442976437827977310),(1125,9076667379610442629270),(1130,10920940888539839766533),(1135,10920940892388331790341),(1137,59847953106113079178043527),(1139,11363487112520941248532),(1143,1540287703718486089),(1144,1013429776952729720),(1145,210013029589023),(1146,74355690229871275607769236),(1147,869294245831483545),(1148,3383639),(1149,31435871762645741338132488),(1150,255044061059611549399232200712),(1151,31133308234815862091358230),(1152,3383607),(1153,154485544902678),(1154,170980568129567),(1155,210014305050686),(1156,1153060609606951132),(1157,92367097765961),(1158,8560239617486827618436),(1159,138003474981012),(1160,9445872506202152935572),(1161,423386197889835039),(1162,3383679),(1163,7822108621017824526366),(1164,51682885484566),(1165,5838921759),(1166,959382182841196677),(1167,1067452076055724084),(1168,1153060609405583580),(1169,869299742987010207),(1170,9445777906967457898660),(1171,99517144965267),(1172,990909030104211609),(1173,110512261243028),(1174,27716730942),(1175,111225640025578959729721392),(1176,6936800029962537058424),(1177,27717787758),(1178,1139543212446990532),(1179,1062973770363863209),(1180,968378385771675798),(1181,1139527817807634633),(1182,999917328266420359),(1183,210013029670967),(1184,689132662241525788),(1185,135802303979668),(1186,869296994543542434),(1187,1153054010859290825),(1188,6198795141428650868776),(1189,7379386762146062336052),(1190,89464532510089730620424200),(1191,689132664657707060),(1192,1153060609002799292),(1193,1153060608666992819),(1194,9334957828188375687288),(1195,8855126288044705611828),(1196,262472003526792244406432153644),(1197,103366241001619),(1198,117110606307475),(1199,12101681162681919782980),(1200,9445872513898734166197),(1201,117111478493331),(1202,42041338537054265271732959858484486208),(1203,869295344739147911),(1204,9445872508951737106596),(1205,141303352131649),(1206,1720437186975481918),(1207,1139527817807241369),(1208,105015844151461),(1209,9445872508949925167261),(1210,9076766473647195152519),(1211,990909029500231833),(1212,20871848040),(1213,855784546259771542),(1214,1139511323186667668),(1215,1139538261221646472),(1216,21542936680),(1217,1441187618913443888),(1218,1139543209829433513),(1219,3383655),(1220,9445872508952140120272),(1221,1008928926910234782),(1222,9445872500154973159629),(1223,9445872508952140120240),(1224,16040648878),(1225,968358042658701342),(1226,689133764974657566),(1227,968374537145335958),(1228,1139534415078768788),(1229,8892235973167320187016),(1230,1153060605781213341),(1231,905307647808536721),(1232,117112082432133),(1233,508963389050642505),(1235,1008928926440472731),(1236,1044959372659728548),(1237,188022998622278),(1238,110511187476615),(1239,86871619936321),(1240,3449175),(1242,14130701413602044862537),(1243,3449161),(1244,3137847),(1245,210560637919270),(1246,51681207705638),(1247,900803498021822473),(1248,1139514621721690274),(1249,13614165527149926465544),(1250,100617461989524),(1251,1139531116677685405),(1252,1139538264241840324),(1253,64986515114354796263473287),(1254,869298644079460514),(1255,1139534963693428900),(1256,59847953106111429574983815),(1257,8892344059559316570269),(1258,9334921796642577686697),(1259,549700692219197857197899096214),(1260,103366375415972),(1261,99136086609449551411879944),(1262,99136086609449551411879961),(1263,8117414171977157157004),(1264,110513200767111),(1265,99135754459968184181399577),(1266,76169411045732989051043988),(1267,75566055071195379098968221),(1268,99517749108884),(1269,71333560125763489279221905),(1270,756683907134595081),(1271,1139538264241578148),(1273,864776896872185881),(1274,105563586043929),(1275,391851654179504150),(1276,188029843808343),(1277,1044959372659425413),(1278,8117414156583860076691),(1279,7674638263315883761806),(1280,8892267487367984693388),(1281,120960574455941),(1282,963862685744357416),(1283,63475173286816934754680979),(1284,959367336615452819),(1285,7859137221553789517971),(1286,4868332964281059952613237246247048),(1287,1135024764445753439),(1288,1139527814250397843),(1289,8117553784115361456276),(1290,999886538451083406),(1291,1108007568553975958),(1292,227059285286982),(1293,1013430876867526815),(1294,120960574455877),(1295,118211795779732),(1296,210012559908895),(1297,89464347903039054343880729),(1298,89464679944432381115809817),(1299,9445602264933125603473),(1300,1153060604975915181),(1301,99136086640974748803276808),(1302,7674638264415529607304),(1303,210014305050718),(1304,34156213156235533949059120),(1305,495453140528119846),(1306,118210789040275),(1307,968374535333118072),(1308,900799093062967305),(1309,869298644079460476),(1310,1153027620231045287),(1311,1139534415078768836),(1312,15200626083974682902576),(1313,968373436022988947),(1314,34155954762190968970354713),(1315,99517748945029),(1316,1612350795985772614),(1317,9445602261084029599901),(1318,13577312604388730921008),(1319,4564094339509986461639155026903182),(1320,1153060607928934601),(1321,76473265944736015861588117),(1322,9445818439364976591007),(1323,1153054010859307215),(1324,1153045214095081631),(1325,1153054010859249871),(1326,10268885125),(1327,1139510222534189209),(1328,968387732828315783),(1329,12617949347),(1330,113263121064079),(1331,9445872497403442208916),(1332,1139543209829392546),(1333,4464580488032411901977),(1334,544992735355199510),(1335,626473226044032464684051505287),(1336,860283745827127432),(1337,75564874335441879278280861),(1338,3468379712770348843016),(1339,7674714824508743729288),(1340,109959283810345),(1341,16913170553),(1342,1153060609606951100),(1343,36573843294899027950469137),(1344,131955623321684),(1345,45944641940083268456448024),(1346,9445872482560035274900),(1347,120960574455955),(1348,959382182505652377),(1349,124807187701924),(1350,9334903781686459678748),(1351,12101951378660031799304),(1352,99136086640974748669255697),(1353,124806717800596),(1354,968391031027835033),(1355,77380587498746592842129556),(1356,1067447680156934276),(1357,14228103288),(1358,1013430327111630998),(1359,9445818463005819019439),(1360,99135754491495030840434705),(1361,8892344059559316725922),(1362,9445840957362778030255),(1363,1153054008711487661),(1364,31133049917342388060471318),(1365,108202919607636519171989542),(1366,86869472370743),(1367,8191210148874180280465),(1368,515043811359123902082040602744),(1369,99517748904069),(1370,1108003720128938134),(1371,1107986125795221654),(1372,8707881124070914588813),(1373,999899734335545494),(1374,855784546394038422),(1375,810742502202318997),(1376,1139538264241578153),(1377,8855121781692070961176),(1378,117112082866324),(1379,8855391997672062066729),(1380,792725353370058887),(1381,9445602257235940229279),(1382,954848893111279751),(1383,1139516821281816738),(1384,810734800721338420),(1385,1153027619761283222),(1386,959382179284066437),(1387,869295344336420894),(1388,100615985504404),(1389,9297875169613139968124),(1390,1080973869852729385),(1391,138004548583588),(1392,9445872506202152796324),(1393,7896021713497137275014),(1394,103366241173637),(1395,99136086640987943144554504),(1396,869296994543485073),(1397,1396149973036556313),(1398,13208364209916567019561),(1399,13208377720715449131049),(1400,210013231210558),(1401,64079746868077093224218708),(1402,1139540462862303411),(1403,1130538760830238870),(1404,1657386792460812336),(1405,1153060607123431581),(1406,968373436358566035),(1407,869296994543140880),(1408,135252682399907),(1409,10921089541962830520356),(1410,1153060607593251003),(1411,7674777876553733906572),(1412,990910129817165981),(1413,1139527817807437981),(1414,887303695062114436),(1415,959366238378950809),(1416,1720435537305067551),(1417,1013430876397756575),(1418,609133602644441524198700105860),(1419,7674777890300112208007),(1420,1004420928095117432),(1421,981897982156210240),(1422,210014304976975),(1423,7674750854955835465861),(1424,7416406362082459566212),(1425,170427993546777),(1426,120960574963733),(1427,1153027620096835647),(1428,968387732626989206),(1429,968361341193584760),(1430,1008928925903593630),(1431,170428262178854),(1432,626455695070067496728996773952),(1433,9298127387684947132540),(1434,869298644079050780),(1435,1139516820879220884),(1436,18858582120),(1437,109962438058089),(1438,1139516820879220900),(1439,9482446177196128600118),(1440,999917329071923353),(1441,5132046386947922168615372374401169),(1442,77380587498732848476881044),(1443,25636462686),(1444,210013029670971),(1445,990910129817288852),(1446,99135754491495030974652441),(1447,108312969494662),(1448,108202919607636518030991401),(1449,19932323944),(1450,968378385771700374),(1451,76170185763930494244798588),(1452,1396172513025007638),(1453,8117535783463230546077),(1454,67705896988974545163960372),(1455,76170591758968490734878868),(1456,8892262985418564313228),(1457,8154420226473410658320),(1458,9445872508950931865769),(1459,65894390187793823386845316),(1460,633901773896662832675353378978),(1461,981902380337037398),(1462,9445602263833748308143),(1463,8191322758107928494200),(1464,1153045214430568593),(1465,968389382095954055),(1466,10921224649951181832200),(1467,7859128224801036189853),(1468,1139532215585316984),(1469,76473265944715673285705885),(1470,7933018794881413316728),(1471,959372835784401053),(1472,31435871654534059164729352),(1473,89464348038150891455676424),(1474,9445818439365111021713),(1475,122060220317767),(1476,122060219670551),(1477,1085487370991116408),(1478,436879402975092761),(1479,9335137992517053178015),(1480,8892262976071775912072),(1481,1153060609002537147),(1483,12618036865012607426579),(1484,1396163717603188761),(1485,2941239),(1486,959366236432547868),(1487,869294244891959444),(1488,1860092761594003550),(1489,8892267488467496321164),(1490,1080983771162443888),(1491,238047958655001),(1492,7859209291242790887558),(1493,968391031363379333),(1494,959382182505652371),(1495,9335178524913699397813),(1496,999917328266616967),(1497,8117490733720443977873),(1498,8892267488468435869836),(1499,626473225859556014000868442271),(1500,6493970066010503446663),(1501,66801010733996155004666020),(1502,31434358953966020570939400),(1503,421967749342159459622661945971799740268548),(1504,4219216619733235869011128433573952),(1505,7084310912915574169664),(1506,12101960385859286540356),(1507,936845489248256133),(1508,131405062922374),(1509,62871669684270893469147278),(1510,999917329071923359),(1511,1013429776953188487),(1512,1153045214564835529),(1513,1153045213558153375),(1514,110513066549381),(1515,9335065917328211591316),(1516,1013429776952729733),(1517,1139534415078654100),(1518,35228598815930195749269674150448988292),(1519,74357239909522245571231881),(1520,127554355568709),(1521,13208364209916567281737),(1522,10330568524683177787400),(1523,855784546259615879),(1524,99516071157893),(1525,9335011874132817518745),(1526,63778253305456582278062212),(1527,122608969900166),(1528,87421443178631),(1529,87421443252359),(1530,118207768756359),(1531,118207768830087),(1532,9445872508950931742893),(1533,10268868743),(1534,1013431426018943123),(1536,1139548159443697837),(1537,98967321780264),(1538,8855193826645483528232),(1539,707149264204210309),(1540,120960574890132),(1541,954862087519248519),(1542,9076653868811560534184),(1543,732917933985560745725237952520),(1544,1860038328989442073),(1545,6493997087608401887365),(1546,120960574963913),(1547,34155954825245761330159633),(1548,99136086640974748669124625),(1549,227054990180374),(1550,67103500272163014082461843),(1551,97318054715526),(1552,1139534961881407600),(1553,9445872506202488479932),(1554,100617462063261),(1555,99517748977797),(1556,1153054010859307209),(1557,1540287703248609302),(1558,1540278906014588953),(1559,120960574963845),(1560,887312492832915590),(1561,7121289985950399873183),(1562,66498779337639292866560134),(1563,999917328669024391),(1564,1108003719927685270),(1565,436896996973273110),(1566,761192459732680849),(1567,110512261243030),(1568,981897982156111924),(1569,100617462030484),(1570,9445818456959444811977),(1571,990909029500035205),(1572,66525352976425),(1573,117112082899092),(1574,118209647943827),(1575,1139548160853287132),(1576,84122707066889),(1577,1153060608667254995),(1578,1720437186975244343),(1579,103366241099924),(1580,1013427027905642644),(1581,7859249834636969386117),(1582,981901280825409620),(1583,1013431976714690761),(1584,8265100717857529208985),(1585,13909313446075121041416),(1586,117111478452371),(1587,111225344864159680946511889),(1588,1108007568553951367),(1589,1135039063399170237),(1590,120960574963917),(1591,855784545857036423),(1592,9445872506202152771741),(1593,905316444102901908),(1594,9445872513898734166173),(1595,86871888756833),(1596,9335178530960543547549),(1597,1697904892972556313),(1598,1108007568822427783),(1599,139102516822221),(1600,6678505071188846551193),(1601,12876304794493026664514),(1602,999917328669073543),(1603,111225344864159681416273961),(1604,210014103412791),(1605,1139543212446990500),(1606,8264988121267559989302),(1607,111225344855152482161532969),(1608,1720428389808480311),(1609,170434436251703),(1610,8892375592454497796232),(1611,9482765981703577444505),(1612,118211795820692),(1613,210014103412795),(1614,76473265998787457525981352),(1615,1139528917520589001),(1616,74357129229057803783684231),(1617,8892253978219175354504),(1618,1139528917520195737),(1619,111225344837137533896237097),(1620,27649843304),(1621,1135026966690889852),(1622,9298172442926567202940),(1623,86871083065409),(1624,9445818463007429746864),(1625,9335137998564367016093),(1626,1139534415213011145),(1627,206716307120201),(1628,1085485721992159433),(1629,77380144848956864486310063),(1630,981897982155882520),(1631,119860593524838),(1632,1085475274483900564),(1633,131949516365897),(1634,12148039828),(1635,792726454291046533),(1636,67103426485186169287098510),(1637,477901681024119832446497955995),(1638,188022998622230),(1639,227054990139423),(1640,76472859994753809337565343),(1641,188022327271455),(1642,99135754595085519656919108),(1643,138553498476640),(1644,103366241173677),(1645,9076766473646994022553),(1646,15033409632),(1647,1139516820879220905),(1648,215421516141055859897210675204),(1649,47833118138393),(1650,981897982156013608),(1651,61147003104704681136571173945312116802),(1652,716156463525953656),(1653,8560149533948669903012),(1654,117110136447123),(1655,122060220457095),(1656,122060220211335),(1657,210014103625815),(1658,1153060609606779053),(1659,1022438075987951764),(1660,6494015113553259995281),(1661,1008926177124515936),(1662,262470492037476332790507159556),(1663,122060220588179),(1664,86871887781905),(1665,8191322755910046236806),(1666,1540282755446333513),(1667,633899656173320000190058741928),(1668,999917328065093785),(1669,990909029500002437),(1670,8117526773515532419205),(1671,8117526774614708363397),(1672,1540282755446349903),(1673,89464348038150891925479432),(1674,111225344864159681416372293),(1675,505136361888344150899965427844),(1676,9335065917328211648674),(1677,74355690229871275607793812),(1678,959374484917608601),(1679,117110606307481),(1680,59243416400319521383055493),(1681,135802303979684),(1682,14610330274165867102252),(1683,4464580496828169379881),(1684,6815127335798129937043953392230409),(1685,702640711069302809),(1686,10268860552),(1687,53499136946026594613534737),(1688,1396172513494884393),(1689,227056735281214),(1690,1139543210030604452),(1691,99135754491495030840434713),(1692,24764162152),(1693,954875284611965077),(1694,66527433572414),(1695,8707908162161353261224),(1696,89464347812967061796225029),(1697,1540282755446136851),(1698,89464347903039054343880721),(1699,1540278906215915527),(1700,7342691439533838475398),(1701,1013431976714641553),(1702,207262103035942),(1703,13577312605488242360365),(1704,1139534415213011140),(1705,1139534415213011077),(1706,100615985504392),(1707,227056735281246),(1708,968361341327933576),(1709,109413622202535),(1710,77380144655278989490208930),(1711,544997684298965086),(1712,1860043277261791305),(1713,626464157218677831915835392145),(1714,4464580491881843449881),(1715,1697913688730034217),(1716,1819512527936544812),(1717,9445872482559229968543),(1718,24093073512),(1719,103366375415977),(1720,860288145685758111),(1721,1139510222869733524),(1722,981897982155915292),(1723,815244451555385360),(1724,869299743725289634),(1725,67706967156864590407270454),(1726,869295345544487036),(1727,77378373736312819101745311),(1728,7416406356585237110904),(1729,792726454291169289),(1730,7416460411876467294344),(1731,761195758468890759),(1732,9335065917327406284959),(1733,9335065917328681509033),(1734,8264965591174996852832),(1735,210014304714799),(1736,626455392838612595821153370271),(1737,824254950418931862),(1738,76472859945206516183203894),(1739,6678482550441326346312),(1740,1157557610485874752),(1741,13577312604388730609711),(1742,824246153117728888),(1743,702645112807268373),(1744,9076622342513583374484),(1745,7822243731756700311687),(1746,475426707971995715189270085780),(1747,77380144848943670346776751),(1748,86869472452637),(1749,8302039255746660786296),(1750,6235688627930359955576),(1751,752181411314696312),(1752,1139541010336301218),(1753,9334957824339279626393),(1754,8191151602079024464014),(1755,85769960562713),(1756,99517144965253),(1757,105563586232345),(1758,1139514621721510008),(1759,9334903780586948034588),(1760,12080291892),(1761,824258248550875200),(1762,6678410487348455309432),(1763,1139543209023971481),(1764,70125519857959036698042532),(1765,92915712581717),(1766,8560253131035562279046),(1767,129755862343813),(1768,5866771765802279403640),(1769,135805256892580),(1770,9297983259302731743356),(1771,100066162311255),(1772,1153054010859290829),(1773,7379521872338403491912),(1774,8117553768172308562060),(1775,141302278127729),(1776,9482765930569507987520),(1777,7121289989798489219217),(1778,1139534415615606904),(1779,12102005421855090458692),(1780,9445872463864243421256),(1781,7084265880767993774144),(1782,34155954825245762470944776),(1783,77380587498734498214191266),(1784,3210062261837581434887),(1785,99135754568056224505733137),(1786,633901772974109457307273543839),(1787,1720480618355867712),(1788,7674638263316420632718),(1789,7674750854406885073041),(1790,5192923331761461956805540697096351),(1791,851279296895164548),(1792,6862963503626974257287),(1793,711634717661126679),(1795,1044959371854258309),(1796,139104395485289),(1797,8855337967673156640840),(1798,1080956277666685030),(1799,77380587048322301895966775),(1801,77378373745326066475770018),(1802,77380587377135658672234616),(1803,5192923316950349756539870892580905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612671,get4 s2612671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a0b1c5f31b3d 0x1e9c17940a78b02 0x29c47485b50633 0x2004111810f03fe) (w 0x385442a44dd9c2e 0x20ea26ec4b309ba 0x137440f85ff12aa 0x88c07e84b289bb)) (q (w 0x236426e862b119e 0x11fc43440fd914a 0x3f61de80fc89bb 0xef62bd8e090ff9) (w 0x1b1a2f9c9231ab9 0x1b3e0098009001e 0x12ca07ec5f701f9 0x187453a46e98bee))) (q (q (w 0x23a230ec10f00be 0x1c24236849907a2 0x1cec368890111f2 0x13b432f865d0cc2) (w 0x151c2a5814709b2 0x1474467816301ce 0x182430e85110a2a 0x223c37483350286)) (q (w 0x88c08780fd00be 0x88e2bb88d882c7 0x384a1e8cb930571 0x2cf4400861d866a) (w 0x3f4111816310aa 0x7ac6e441638dd2 0x1ba419a856b0cbb 0x372c07e8495079e)))) (q (q (q (w 0x23620b1c163103e 0x15bc46c465f9346 0x1e9e40f8dcb0cc3 0x3784434c65f11d1) (w 0x17dc07e81630c52 0x58e2ba886481fb 0x21b24d2c3a51391 0x3f607e89b38bee)) (q (w 0x28b24e4c5a90481 0x1fc412049f1855e 0x28b62df85d28fe3 0x155a53ac1b90f35) (w 0x192a5cacd3f04a2 0x35c40d04bff8772 0x1bbe37785669abb 0x1fc26d8c6071b61))) (q (q (w 0x1fc630c85ad1ae2 0x37262d585090c25 0x378630985e71a7d 0x26e669889b912d9) (w 0xcbc30b8db10c35 0x96612c855a9b63 0x114421985b71481 0x29062808db08b6f)) (q (w 0x142423b80890851 0x5c2284c5ab074a 0x184448417189a2 0x2c360168b0c89a3) (w 0x291a702c2cd10e5 0x4943554e09859a 0x206e2bd881a8d57 0x1372610c1db1841))))) (q (q (q (q (w 0x15b452644dd8c4e 0x344e2ba8d129c23 0x2a4206bc75f01ad 0x298c1024a918afa) (w 0x23d666288f4840b 0x2022356c38f0d59 0x2cdc5984d959b2a 0x28e00580a29663)) (q (w 0xdba0e9c11903a5 0xaec058436f998a 0x22fe2f588be8163 0xeda6d2ccc51b49) (w 0xeec10343b788a2 0x10b62168d10840f 0x102a381cb470e05 0x2594598440b95f2))) (q (q (w 0x2be61a0895a92cb 0x141c17185f10945 0x362a598c34101ee 0xffc0514d11866a) (w 0x36e06d8c1c8147 0x81a058c4710161 0xcbc3f84207871e 0x307602f8be48fe3)) (q (w 0x362e1a080e91285 0x384e03680610d8d 0x33f622b805719f9 0x185c30d86071391) (w 0x36aa70ac32f1393 0x23bc46c4dab8a4e 0x38660e3877e9c2f 0x160449a4e1b919e)))) (q (q (q (w 0x38760e087a2926b 0x3f42598e1f910a 0x215446780fd1c32 0x1e8c30483fa9c43) (w 0x1dfc0d681b90f8e 0x9042f387e887f7 0x9f44e08b9314fa 0x13742d085810ba6)) (q (w 0x189c259880108fe 0xfec07e4e239c42 0x2282712ce210966 0xb3453e82e103e2) (w 0x17644b88abc9c4f 0x1cec2ad846d0b7e 0x242427e84ed0766 0xcfc55b88a10bc2))) (q (q (w 0x1e4c71389c1065a 0x388c2d08e251c12 0x12cc40084950c4e 0x275a450ce2110aa) (w 0x15124ebcd71155e 0x140424085091b56 0x6e40e187a30eae 0x388407e81ad0f8e)) (q (w 0x22844344aaf8efe 0x22865578869914a 0x2edc3f8809b033d 0x11ec39d860502c2) (w 0x2284288854508de 0x1f1c3d187570a02 0x1dfc0d681b90386 0x215425980fd1002)))))) (q (q (q (q (q (w 0x27846e248a19c42 0x2abe0928ad914ba 0x1f1a55ec5b511b1 0x1e8c5578dc5834e) (w 0x12cc42a88a1110a 0x11a434c86901fa 0x37444881f11ae2 0x270417082e315ca)) (q (w 0x14843e381251576 0xb3445088690a22 0x21a6259880110aa 0x21a407e87cb0efd) (w 0x233c1fd84b28f97 0x3f43bf810f1876 0x15c418c43fb90d2 0x2364450c1ff0b6a))) (q (q (w 0x43c1fd88e9103e 0x2554710c8690efe 0x16f24aac4b31b7a 0x37440c54287850e) (w 0x14041a080210f66 0x9e4527402181d2 0x9541638d4b047a 0x25405a8029015e)) (q (w 0x120406e80ed1122 0x23623d9c07b133e 0xd3c527c9bd03fe 0x20042598db3103e) (w 0x3f428a886912aa 0x233c3138e0e9a97 0x352e43483cf1a96 0xd3c4678515149d)))) (q (q (q (w 0x20042598db3103e 0x293e43480fd12aa 0x5840478c5f0011 0x63c0c58ce9032a) (w 0x3a428083410042 0x23e48388d88043 0x1d5a0cac6a1122a 0xdc43d98c5f837a)) (q (w 0x843d188011b66 0x246c3e38a4f1b02 0x21a425989551a96 0x26c470b47b381fa) (w 0x2294434893f0e56 0x233c28a80fd0f66 0xbbc5cd856692ab 0xee42bb8a4f83fe))) (q (q (w 0xfec6e3881f11b2 0x21a41a784b311d2 0xfee3d988a501fa 0x1904110830f0491) (w 0xe741c683d30d7a 0x238c4484249892e 0x62c0c7815d010a 0x5ec3ab87a301d2)) (q (w 0x92424c8a9109b2 0xddc257831b076a 0x19f436889b1136e 0x1cac0fb81f90d4a) (w 0x40408987310e52 0x24640fe893f137a 0x12cc44788e10f96 0x21a448d87c7069e))))) (q (q (q (q (w 0x15f407e829b0b6e 0x7e63d988a507f6 0x12641bb817b0815 0x1b4438486a103fb) (w 0x92634a86991202 0x15f41eb8cfd07b5 0x1b4438681fc873b 0x1aec35a86b90d4a)) (q (w 0x464256838d073a 0x7f614d857d0226 0x19940ba830f02b5 0xe341bb8681017a) (w 0x240412486a10736 0x7f41788df10d36 0xa6c2db81f90a3a 0x223c47086090afa))) (q (q (w 0x246c4aa8539069e 0x229443480fd07f6 0x22941fd87a70f66 0x1db40a940bd8f66) (w 0x27bc2ad83e10756 0x25c42d686150bce 0xe241c1835f1af2 0x7040e3875a82b7)) (q (w 0x20744d1881882eb 0x7f670c80fc83f3 0x1892124ce1f01f9 0x7fc325855f1376) (w 0x215428a834f11b2 0x7fc5de430f81fa 0x7400c830f11b2 0x50c05e817301ae)))) (q (q (q (w 0xd3c48c811905ae 0x3f412488550a2a 0x35e5ff88d8803b 0x3f40e0801d0f45) (w 0x207c46781fd0966 0x7f61c6839c803b 0x26e2124c1ff1551 0x36d41b6430f869e)) (q (w 0x37946d58a568737 0x11e46d5439d89fa 0xe761ce854d0a8e 0x20ea1d5cdab0a91) (w 0x367c06a850114ce 0x7405e80cb0efe 0xfee28c86da87c3 0x1cea1cec39d0039))) (q (q (w 0x16ac04883ab08de 0x2d1430d818f03e6 0x29041a084f50472 0x268a048c8010a02) (w 0x270446c8abb0a22 0x2004166812505c6 0x147425681fc8817 0x26dc6a382f10c46)) (q (w 0x1a8c48088f9122a 0x21541a781770d42 0x1e8c06781fd8816 0x15f425985b70122) (w 0x3f41ce88e90536 0x14e405e80cb1bd2 0x207c44788e1003a 0x69c3d1409187c2))))))) (q (q (q (q (q (q (w 0x3f448d8855110a 0x12cc04887c707c2 0x237c49686748123 0x3f62be891919c2) (w 0xe3400c867b11bd 0x92405c8ce1095a 0x3f428e88d903a6 0x84452857d0b6e)) (q (w 0x215448d834f0f8e 0x238405e8173110a 0x18ac436829b111e 0x24431388e9103e) (w 0x388425982d7003a 0xd3c0ca81768043 0x21b414d8aaf10aa 0x16dc0fe40fd903e))) (q (q (w 0x32c07e88a50afa 0x21b414d888f11c2 0x189c474881f0c56 0x3884259801d0122) (w 0x2f401087a3019e 0x21b401087a31b8a 0x7600e80910c56 0x1a1a010c4831bf5)) (q (w 0x1892048c2970522 0x270410240cf869e 0x2f40658d7281fb 0x720bbc4b3003a) (w 0x2f40bb8d9f1b8e 0x36cc45241958966 0x367c0ca88e90cc2 0x2f46e584b302ee)))) (q (q (q (w 0x231a00ec801003a 0x207205ec8170aea 0x23320bbc56d0aea 0x382a0cac8170af6) (w 0x1f320e9cadd180a 0x149c2a341fd877a 0x119c589424989da 0x762fb801c8523)) (q (w 0xa5e2f085ef0609 0xe364e08b050481 0x3c0098009072d 0x20e42b68832873b) (w 0x8246758302877b 0x76c3068611071a 0x7ac2ac855d1ba6 0x76e6b7833f059a))) (q (q (w 0xf86451856d1139 0x1c7a205c48f140d 0x1512097c135025e 0x140c672449788de) (w 0x38c50844f589e2 0x1d3c44487bc8a33 0x15663f781b70346 0x12a22afc50718e1)) (q (w 0xec44fd860d805e 0x29446d585468c83 0x21b4467862b0f8e 0xe1415582568c97) (w 0x6ac240875684af 0x18ac27c864b0a9a 0x20ca0d5c86d119e 0x17e4412464b8bf2))))) (q (q (q (q (w 0x1e1c28386c88ccb 0x19ee0088007001a 0xc1a343c5f91059 0x20e234ac1d903ae) (w 0x17e43b246998bf2 0x21407a818e8d47 0x1aee04e81a08d6b 0x13f462e46bd8a5a)) (q (w 0x10e405a46db89da 0x156a386c09d0342 0x20c2394c5ab075a 0x37bc1c447a78bf2) (w 0x140c39d47b38706 0x9e412047cb89e2 0x13c42818d7490d3 0x141c0e3879a9113))) (q (q (w 0x13e4280879691c7 0x2556242873e9233 0x132a4dcc51d0995 0x1a244ac84e902b2) (w 0x1a1422b86670d62 0x18642cc8d9b0b9a 0xc6c18f831d06ea 0x27420acc01d0c12)) (q (w 0x31d407d431d80c6 0x305425485e9091e 0xc7e1d3862b09f2 0x27f21bac0e30e3d) (w 0x11bc62e44cb81c6 0x199e28a8c1089d3 0x464179803b0969 0x12d62fc877e8077)))) (q (q (q (w 0x233a342c5790b8d 0x4c1c846b18bf2 0xec41d68407001e 0x27462fc88b49377) (w 0xe821c7c38f095d 0x57436449ef8d52 0x27f60c5818f010a 0x17c2be8a1d15cd)) (q (w 0x181424689e6940f 0x18ac3d94a118a0e 0x95a520c33b143b 0x12344dd4a5786ce) (w 0x13c42818c4094cf 0x18dc32980d89553 0x167469240d98ebe 0xa3c22b85cd0b96))) (q (q (w 0x45431e428f8d82 0x6600c80d8822b 0x23a206cc6570961 0x28843de459d8bf2) (w 0x14843d84653824a 0x3512557c51102ce 0x2540574abb853a 0x2c160398dac95bb)) (q (w 0x244a589c0970159 0x17e4448491386b6 0x1ac63588830968b 0x101c1ca8391147d) (w 0x11e400780090026 0x13e42a687e10fba 0x16a42f94b9b8c4e 0x17ce30b861b0c0e)))))) (q (q (q (q (q (w 0x2b3a4e8c9d11059 0x2ef61c3838904fe 0xe9c2c088791589 0x123425048798b42) (w 0x10e42ec4bff89e2 0x263e2b5898e980b 0xe02608c07f1335 0x111c2994c71857e)) (q (w 0x17ca223c19d0332 0x117444e45f38a0e 0x269c0d0445d8ea2 0x269e04d870d0332) (w 0x156a670c1e505c1 0x33ae0f88bbb9776 0x37f449185eb19c1 0x31c619a82bf18e2))) (q (q (w 0x33863ab805b1149 0x129a67ec0f11509 0x24007839501f6 0x16ac4dd84070026) (w 0x31d62838c749a4b 0x24245b286051375 0x35162f484a096cb 0x2afe2ad8abf094d)) (q (w 0xca456782b91b4d 0x1d3c4918b849a8f 0x1fbc0d181b70f7a 0xb143ba8bbb03e2) (w 0x29f44a885e70bd6 0x168457d879b066a 0x1764238874e9a97 0x27226c0c28b0532)))) (q (q (q (w 0x140c67d49c9959e 0x32ec1204d9b89e2 0x179c3038ac1056a 0xb82560c5830b42) (w 0x32ee0ea81d9066a 0x367e6b88c6f0db9 0x19226d3cac116c9 0xee43244dad83fe)) (q (w 0x1845894db383fe 0x2ba46dac4031627 0xca4567848901be 0x305461784a3161a) (w 0x2ffc30b8c7519ea 0x1ff45d28605091a 0x36f627c854d0f9e 0x13e43028baf0d31))) (q (q (w 0x179c2f48abe9b8b 0x308c3098339066a 0x37145d289bb0b56 0x13e43f04dc589f2) (w 0xf8666183e09b97 0x25840f585eb05c1 0x119c2a14dd1866a 0x37be05f80fa9bd3)) (q (w 0x37c1558b130721 0x128c6178acf161a 0x2ffc30b8cf518ea 0x122439d8605091a) (w 0x13e43f0854d0f9e 0x8245674b139002 0x37c628888ee99eb 0x26ec6928c53147d))))) (q (q (q (q (w 0x101c1ca4c5389f2 0x17a46e4800f1bf7 0x314c51f85190802 0x51a28cc4f91376) (w 0x2fe41c64c538196 0x36ce2bb8db2871b 0x17ca6e4c2ad159d 0xabc5e545f38676)) (q (w 0x1dda705c2391bfb 0x1e32707c79d0376 0x123c5f64e178376 0x386668584a3029a) (w 0x12a4091811d0721 0x1e1a70fcd0b1c32 0xefa710c7610376 0x15841378431050e))) (q (q (w 0x46431282ef1356 0x9be28a8ccd069e 0x387a06cc8df01b1 0x9ba143c0eb0a0e) (w 0xbbe48088f9122a 0x300a1dfc3351805 0x1e240dd876319fa 0x16843e6880b0abe)) (q (w 0x20ac4218de68863 0xae42c083990bb2 0xce43e88de1157e 0x179c4a885a1066a) (w 0x189648486070bd2 0x129c2ec84711375 0x1da43a180f1055e 0xe342c889f5037e)))) (q (q (q (w 0x18943ec882515f6 0x181430f85b30bf2 0x168448489510bd2 0x1ae438889150a2a) (w 0x2f2a312c6030e36 0x310246fc0b304be 0x240619a87d11a8e 0xf440ea8bbb0fa1)) (q (w 0x17ac30f85b30bb2 0x16844808a7d0bce 0x902480c50309e2 0x2e4c2f385eb19d6) (w 0x27470589c114fa 0x6fc0d487430f62 0x1f64412878f1636 0x14f422685f91202))) (q (q (w 0x136428384f10a06 0x1c6c48a86eb0c4a 0x14542d086030e22 0x25442f38c9c8c4b) (w 0x20ca480c5a11212 0x29c59d49ab866a 0x58c0fe85f91356 0x58e21886250aea)) (q (w 0x6820fec28b0169 0x11c439b87330d56 0x129a218c43d0872 0x1e2216fcae105be) (w 0x25bc3c546258382 0x17a40e381c10eca 0xe324b7c5f91212 0x1e1c3ad86ab156e)))))))) (q (q (q (q (q (q (q (w 0x71c0e0878d0f06 0x1c4448a8a21127e 0xec459d85150c06 0x25bc57d82df074e) (w 0x24244a885df0bd2 0xabc46f438d8b42 0x2d8c4e080a508e2 0x1e2c33d88890f06)) (q (w 0x18240da81c10392 0x1e1e2818507003a 0x2740f88e0b0481 0x1e0c5b18bbb08e2) (w 0x7243c5867b1112 0x179c2f581b50382 0x17e43c38a7d1726 0x58c1c685070a06))) (q (q (w 0x58e2d0801d0c12 0xe360b18d4b0d61 0x1d3a358c2af0481 0x6e41a48431176a) (w 0x36044c18377037a 0x1a9448a8a210f7a 0x15fc301871d0e22 0xec44dd889b0b7e)) (q (w 0xb7c3cd8b0d074e 0x20c457d8bf91382 0x24242f486050bf2 0x218c40b87ef0b42) (w 0xb7e18d8163071a 0x382a218c0f110f1 0x2940de874f08e2 0x1e9c4e081a70f7a)))) (q (q (q (w 0x141c2818d9b0f36 0xe3443187ef05be 0x11c46fe42df82c6 0x1ef405281bd0e9e) (w 0x90438889151442 0x20c45dd81f10c06 0x366c3cd80bd0bf2 0x179c2f585070a06)) (q (w 0xb7c53e8b9312a2 0x58c3f7838d10c6 0x6a43d540a58b42 0x1d0c58387b082c7) (w 0x14f40df81a9089a 0x214c66987c485bf 0x1d6c0df8732871b 0x1e2457d8c028f0f))) (q (q (w 0x16462c88dbe92df 0x2a3a4d5c07b07c9 0xefc4054a2188b6 0x342c4f087b4877f) (w 0x1ebc3db875d12c6 0x35e41558386951f 0xaac1b38386960f 0x6a4567873f0f5a)) (q (w 0x17e42c887d1037e 0x24546fb4bf9866a 0x15ec28a86030e22 0x1b4c1dc8864993b) (w 0x21743fd899e999b 0x327664e886a933f 0xefe05283bf17f2 0x38325fccd1d0589))))) (q (q (q (q (w 0x33f441c4cd382ee 0x36c2675c7fd0bf2 0x1d5452bc50714ae 0x6ec0e287c50f42) (w 0x1ff4675877d035e 0x34766a2861699d7 0x2a124fcc9f907c9 0x35163e688071292)) (q (w 0x180c38889151161 0x742fc8d450af6 0x295c39e48b18a2a 0x6ec0e287ab0f12) (w 0x295e3e68763035e 0xd240e282570ea1 0x28bc31187770fe6 0x351e6ab8e0e9a8b))) (q (q (w 0x145448a8d450a0e 0x295c2bd86030e22 0xefc0528ceb1162 0x22c653187d0877f) (w 0x2941df8c9d1015 0xc660ff8318877f 0x7043d08afb0d31 0x112252bc3bf014a)) (q (w 0x141c70f882b10b6 0x1eb43e8878b1282 0x1c64384801d0bf2 0x25bc14d857b0c06) (w 0x295c05281b50382 0x355c3ce4a63877e 0x14543888a6315f6 0x7044b7857b0c06)))) (q (q (q (w 0x1dda531c3bf14ae 0x245428a8a63145e 0x25bc2bd86030e22 0xefc52b81c70382) (w 0x25be3fd814c877f 0x295e1df83350f4d 0x231a531c3bf0f4d 0x68444d85111346)) (q (w 0x1d3c04d8977024a 0x6e40de87bd0eea 0xddc425834906a6 0x298c4e089811306) (w 0xa6c18d81950fde 0x2944668a5710c6 0x1e9a64ec3bf102e 0x3274675c79b15f6))) (q (q (w 0x3c456c4c9d877e 0x6e43de87751a8b 0x260c1bb884b06a6 0x141c3cd8a631302) (w 0x295c431829b193a 0x23340ca88170636 0x38424c0c0a5077e 0x180c46387190e12)) (q (w 0x33f24c1c61b0b32 0x16d418c4a578fde 0x1dd408788c70633 0x15644254a6394ae) (w 0x20c452b877514c6 0x65440b85f910c6 0x33ac1df80a5119a 0x3c468d4559877e)))))) (q (q (q (q (q (w 0xa6c70888c694af 0x3232531c5991a72 0x359c4634c8d81e2 0x19f410d4c9d8c06) (w 0x1ef438e8d711b1a 0x32343ba8ce30c06 0x7c40f98c9d1096 0x179c2f58bbb03ba)) (q (w 0x260c53186150bbe 0x6543f785f91062 0x23342ac829b1302 0x2961df8817014a) (w 0x4520cac02902a9 0x139a088c4b10222 0x1fec70c41159906 0x5ec0bc82da8437))) (q (q (w 0x5ee030814a82f3 0x1c7434e803b0c85 0x1c4447c8d43071e 0x116426f853c8077) (w 0xefe40d88dc871f 0x206222cc09b1c15 0x137e30187111aae 0x2194273c5151ac1)) (q (w 0x12c401c86ac8ab3 0x15c1d04643895e 0x1ab622d89db07ae 0x20aa40dc8ef11ad) (w 0x1e5459889818bf2 0x12a4075879c9307 0x320e07584a894c7 0x1c92646c62910c9)))) (q (q (q (w 0x18a40fc4725859e 0x14e4052880b140a 0xcd434c41f98956 0x18461a4ceb8c52) (w 0x255c162814b0be2 0x40467585f91072 0x1c4447c801d0962 0x18a40df87550c06)) (q (w 0xb141a48724986b 0x183c2fc88390c46 0x24540df8755186a 0x18a43fe86030e22) (w 0x1e845988698858b 0x24b2162c629058a 0x15c573801b05da 0x12c41f9869d0076))) (q (q (w 0x19f438d86b90866 0x180c38888f90e3a 0x52c07888328037 0xe8457380530bf2) (w 0x40400d811b0002 0x196435683bb0962 0x136c32886810d52 0x23e400e838f0352)) (q (w 0x2d1c0a1875f0d72 0x1bac22d853d122a 0x180c38884330e36 0xa5410f401b9346) (w 0xe001823700ae 0xc3368abb0395 0x1d7c6a182ed06aa 0x250462840038326))))) (q (q (q (q (w 0x41d085f915ce 0x19ac19b86550236 0x50c00e81cb0cda 0x1572000c1930202) (w 0xe642cc81dd0b12 0x17455085cd0442 0x353201dc3cf053a 0x23e438e867d0006)) (q (w 0x44414741938e22 0x25040a5411186ae 0x19b411b830d05b6 0x64c08881cb0cae) (w 0x86410b805300ae 0x173457385b9052a 0x454209840f0b8e 0xeec3af871d0c9a))) (q (q (w 0x10cc2588101095e 0x2d1c375845b0a7a 0x1ae438c87090286 0x182400e89150e36) (w 0x15e301871111f2 0x33cc13980030001 0xec02b83ef15e2 0x6c25784b10776)) (q (w 0x19f45a382c508b6 0x1c4448a88f90e3a 0x1c64384871b0d72 0x18a40fc81430c06) (w 0x628a8539014a 0x60008ccd0c05 0x2001c6370d51 0x145440d40018a2a)))) (q (q (q (w 0x18a4301871111f2 0x206200dc539014a 0x12ac3b18a05028a 0x1c6c35c871111f2) (w 0x14544d18e0e80af 0x3dc486411182e6 0x12843ce85890802 0x1ddc69b8a070732)) (q (w 0x1ae429e84d91346 0x116c314871b0dd6 0xf3c29c80a500ae 0x180c00d81110a2a) (w 0x180c38885590002 0x202c314881c8003 0x15e2fc89568037 0x180c38888f90436))) (q (q (w 0x652088c7fd0a2a 0x14f45d2844d013a 0x1ec08884d90a06 0x6fc0d487550f8a) (w 0x180c38d86eb003a 0xe9c5ff86290a2a 0x516075821a8223 0x4443d081938a0e)) (q (w 0x23e431488a30ffa 0x44628a86030e22 0x94412d82df1635 0x7d43c7893b02f2) (w 0x3c407585ed104a 0x2ffc2aa81dd005e 0x160434188790b42 0x44442e886b074e))))))) (q (q (q (q (q (q (w 0x193429c80a50a2a 0x180c38d86eb0e3a 0x11ac67241118002 0x1cf403d89f908ee) (w 0x1e220bcc3a7037e 0x28145ff81790326 0x12ac3e68811074e 0x136c58e864282f3)) (q (w 0xe3c388891511f2 0x64e301871b0dd6 0x26e41a48157088d 0x114c32184c715e2) (w 0x2d1c29c84ab0a7a 0x64c0abc4b10202 0x23e438a87b71aae 0x1c4448a8b470352))) (q (q (w 0x180c38d86eb071e 0x6564bb864a8327 0x55c22689ab0e6d 0x355c0ca84d90a7a) (w 0x64c1d384af076a 0x1bac48a8715071e 0x23e400081110e36 0x6a40df86030e22)) (q (w 0x141c64141578a2a 0x17e44a04193874e 0x27e20cac3a70952 0x2d8c444807b08d6) (w 0x7430481950a0e 0x298a0cac3a711f2 0x14f42e584d90b6a 0xe9c0ca8461053a)))) (q (q (q (w 0x1c2438d86eb1306 0x23e40bc81110e32 0x40ab86030e22 0x17b42ad41118a2a) (w 0x5e628a8d5682af 0x18a40dd877d0eee 0x228c0bc889c832b 0x72e29c80a50c52)) (q (w 0x12c400781010e19 0x358c24683670556 0x1a620fcc507094e 0x1b8c03281f901ee) (w 0x1d5435a84cb0a12 0x714283833b0f8a 0x1ff43d08515035e 0x14e405286290efa))) (q (q (w 0x43c42641f9874e 0x1ddc3258b7f0962 0x72c0fc8d4702f2 0x14e40528001032a) (w 0x180c38888f90222 0x60c5da40018a2a 0x179c67b87f10c32 0x2cc433241838aaa)) (q (w 0x444000876913ea 0x2943148cd28003 0x323443541118a72 0x444405857b0aea) (w 0x629c80a50002 0x1c4447c88ef1031 0x65647787768223 0x387c40881110c05))))) (q (q (q (q (w 0x1e243e6850701d6 0x40da87ab0382 0x45668281148223 0x269a0e5c3b90f39) (w 0x3ac4b741f9855e 0xf5c1ef80530396 0x182429e8115081e 0x1bac35c88f9003a)) (q (w 0x71c3af81c10e36 0x1c4448a8b470002 0x72c25741158c06 0x85e301871111f2) (w 0x99c2de80cf040d 0x1fcc22e87bf1ac6 0xf545a4828d043e 0x2d1c38e867d0772))) (q (q (w 0x113c3018711122a 0x12bc075870108aa 0x113c22a8689042e 0x7040da88f9022a) (w 0x44400081c70ebe 0x180c3888915168e 0x12bc0e081ca819f 0x456301871111f2)) (q (w 0x239c42688851085 0x24fc381837301b2 0x193433e81150c46 0x6d40e389150e3a) (w 0x12c401c88ef07e2 0x180c38888f9095e 0xe60888001019e 0x70401c8507042d)))) (q (q (q (w 0x384c4d340398002 0xabc0928a0b1ae2 0x3ac6b188450472 0x1edc3a482ef0a0e) (w 0x12ac01c87950fc6 0x7040da86030e22 0xe629c80010392 0x24ec03480b1001d)) (q (w 0x17b41cb81f50e6a 0x155407880ef01d6 0x1604341887917fe 0x168401c83a712c6) (w 0x18d400081c90382 0x41b88539014a 0xdc429c80a51bbe 0x23e40ca40398002))) (q (q (w 0x2c60e386030e22 0x160424181830ecd 0x2c43b782ef074e 0x180c38885c30b42) (w 0x7243998761135e 0x71c0e0875b0a0e 0x14e405280390c6a 0xe628a800106e2)) (q (w 0x17e44a440b19216 0x74058881110f2 0x15d4218864a8163 0xe40588b3b0072) (w 0x2058c03919a6 0x7d2058c0b102ea 0x31e407a80f70686 0x1a0c2aa85e719ee)))))) (q (q (q (q (q (w 0x2c42838b3b074e 0x18d401c856b0b42 0x41b88539014a 0x1efc3f98d6a8003) (w 0x1c8415e822a8073 0x1ff43f1846100fe 0x1c00681d503ae 0x35ac3d640b18022)) (q (w 0x3660918014819f 0x2b3a088cacf06fd 0x2d41c48387050a 0x44208ac2bd00f2) (w 0x44615e8079134e 0x1aaa0c1c12506ca 0x24ac3d7815301de 0x1e3442281a900fe))) (q (q (w 0x3ac3eb8d62832b 0x37ac0788c3c8397 0x81e3d888250e86 0x278469680ef0db9) (w 0x217441f807f1256 0x1ea40a28782842f 0xa1c42241458f6e 0x30f210cc7d50f1a)) (q (w 0x30fc3a4879501d6 0x1e5210cc219024a 0x72e3f187490396 0x1d2210dc07f12dd) (w 0x49461e4273987a 0x86c42287490f6e 0x267c07886648437 0x23e40e081bf0e86)))) (q (q (q (w 0x1e3a146c6030e22 0x1f6442e87b1050e 0xa5631484d2850f 0x371c31485f9019d) (w 0x33e00085c31842 0x7040008dc70cca 0x268c41942af8352 0x14e463085f91072)) (q (w 0x343a162c2af0002 0x13641d888730be2 0x17e429e8825040e 0xabc162886b08b6) (w 0x40e081a9037e 0x81e301871b0dd6 0xee43ce8d731085 0x81c2fc89410da6))) (q (q (w 0xf3c3018001003a 0x1fc2c283ec840f 0x2fcc38f42c5874e 0x1eb439f89631a16) (w 0xb7e26c85f91056 0xaf43e98acf1741 0xb143db874900f2 0xb7c29e844d0162)) (q (w 0x6fc157828d18c2 0x1c4400085390352 0x81c301871b0dd6 0x33c13782868163) (w 0x81c05885c31226 0x1a7438888f9122a 0x54a067c6030e3a 0x258c03f8d0b01b2))))) (q (q (q (q (w 0x23436340d98f2a 0x62c26587e31996 0xcec6048d87031e 0x2360a280d901d6) (w 0x14f43ca844d0589 0x35d206cc4d90a0e 0xb1423b8bff08d6 0x9be3ca8735074e)) (q (w 0xff4091820b0639 0x10e421b808501b6 0x26c1538a0d015a 0x72c3a480791ac6) (w 0x9bc0758c090fc6 0x51404682870392 0x2c4067891301b2 0x1c4447c80010a72))) (q (q (w 0x81c301871b0dd6 0x2b5c08887208163 0x4944b380ef01be 0x12ac547821b06ca) (w 0x1d22067c2170286 0xb143f187b70306 0x33c26c853d089a 0x5cc0d481bf032a)) (q (w 0x33e10b85390956 0x21143a480851bb5 0xcec6048273031e 0x2340d9826f01d6) (w 0x23610b80cf01b2 0x72406c82190289 0x2c404681b50382 0x1c6c47c86eb040e)))) (q (q (q (w 0x23600086030e22 0x7540eb8cf90e41 0x2c60088007001a 0x214c41c89571885) (w 0x3666218844819f 0x36e2c6858f0f85 0x232088c5ed1349 0xaf45d0408d8a2a)) (q (w 0x43c1bd8602828b 0x845678b428307 0x18a42c385f30f0e 0x5143c341958ec2) (w 0x17e43b283351662 0x1da400086030e22 0x35940a2c08d0a2a 0x245464841b38a2a))) (q (q (w 0x6ce0d986030e22 0x72e2c283a707cd 0x1dba0ebc58512fd 0xe641d3805311f6) (w 0x7ac2c18d3512fe 0x1df400085f90eca 0x81e0468777011a 0x724399807d03ad)) (q (w 0x81c3bb89a30ede 0x23400085f90eca 0x1b8a0a2c515028a 0x26a2103c06b00ee) (w 0xbdc61942178b0a 0x1ad426582bd0dda 0x2a343d787410a0e 0x43ea883f0f1a))))))))) (q (q (q (q (q (q (q (q (w 0x6bc0dd81c70366 0x1e820d9c145038a 0x1d5210cce2114d2 0xcec4c287c51bc6) (w 0x23bc42e42198432 0x173c5bd40218042 0x1b745e18bc105ee 0x358c70a80f501c6)) (q (w 0xb0438888f90042 0x1d0c43586030a0e 0x8643ec878f0f62 0x6ec0e3808d0002) (w 0x6cc0a281c5035e 0xcec6f140219abe 0x383c43287510f7e 0x23400085150042))) (q (q (w 0x5140e281af038e 0xa0c6ad40218366 0xe9c03f899b07d2 0x15cc2b58845131e) (w 0x1eda046c2bf0c52 0x17e41de41459226 0x214c2bc88448367 0x106420a85548433)) (q (w 0x9ce67b85548437 0x7ac3b783a70d05 0x842b980011b8e 0xa366e38776850f) (w 0x7ac19a8a8b042d 0x15b41f0886b054f 0x219415383e0855f 0x15b43be42a7855e)))) (q (q (q (w 0x2ef460842af8eee 0x51216fc2bf0c52 0x21743148d6b0a2a 0x51601080010ae6) (w 0x18a428a89130071 0x2c6a01cc00110ca 0xb7c49d8bff08d2 0xe9c2e18c21058a)) (q (w 0x157c2418c7685bf 0x1da40ca8629052a 0xe9c2aa85ed05be 0x842b58039028a) (w 0x42e18c210b42 0x516314855e8073 0x383a0cac85d0f2a 0x1cd20a2c865028a))) (q (q (w 0x18a414a855f0906 0xb04241858a85bf 0xe9c16f87b10e86 0x7140a28573032a) (w 0xe40a181bb035e 0x15ac00084ab0b42 0x157c70b40398042 0x213404685a10ece)) (q (w 0x182401c883f167e 0xe62e180210002 0x413781931301 0x70432585730d46) (w 0xe401081c70392 0x234143828c811b 0xe601c81c70002 0xf3400781111275))))) (q (q (q (q (w 0xb145ff83e9086e 0x6ca046c3a700fe 0xe40108001054e 0xf8404682ae8223) (w 0x4440e381458ad6 0x8400084ab0072 0x21942b9885c8073 0x3c1cb85548223)) (q (w 0x10ec00989bb0012 0xa542ea87dd0f9e 0x64e2d082bf0c52 0x29a088c56b0222) (w 0x18a46bc830319ea 0x17bc33285c31842 0x16940ed85550bc2 0x42d08111074e))) (q (q (w 0x44601c80210ad6 0x65624780e50945 0x20aa137c0090729 0x17e4143c8330ae6) (w 0x4bc14b428d8042 0x1d9467187ad1ae2 0x373c2d285550bf2 0x12ac14683a7011a)) (q (w 0x44401c80210ad6 0x42e18c210b42 0xad4104822c8223 0x7ac6b7832d1382) (w 0x15ac0008c210222 0x4462e180390042 0x4be435856d10c9 0xf841d381db0365)))) (q (q (q (w 0xe4010856b0002 0x349c33940018222 0x29440b80bd1096 0x865cd8001118e) (w 0x350201cc3b913c5 0x1a9c23283a10532 0x102433f86c10d9a 0x147c28e83db07ba)) (q (w 0x6ce00087a68223 0xe642a88de70bad 0xc0425382770506 0x178c6b8860f1382) (w 0x295c4f482e30b42 0x1fbc0788b0f0ca6 0x1ae43888915059a 0x29433986030e36))) (q (q (w 0x3dc53a41db8002 0xa360dc88e28507 0xf6c1cc82830952 0x1ef40ed877500be) (w 0x1c4438d8ccf0d72 0x205c44d86030772 0x6cc00080a50ce6 0xa0e1d38c9683b7)) (q (w 0x16841d3858104e5 0x1dd40dc879b01ee 0xa3400080a50ce6 0x6cc0ed82830eea) (w 0x231c05280bd0ce6 0x865cd80210002 0x2afa05ec11111dd 0x6e43ce411184b2)))))) (q (q (q (q (q (w 0x9666b68b5083b7 0x3946c680470e1d 0x212c6bd836501f2 0x14843de81b304b2) (w 0x218c4d185b50a22 0x226c1dc88170c12 0x294466896b0002 0x840e98001118e)) (q (w 0x6ce2da8be2808f 0x32dc3888259930e 0x13e46f8854684e7 0x2604301871111f2) (w 0x372c6e2428383a6 0xa562888546851b 0x217214bc4f91346 0x192a157c86b04e6))) (q (q (w 0xa0e02380210506 0xabe31582af10c9 0x11c01081d30506 0xb7e08783188507) (w 0x16d470887e50c41 0xcd46118599051a 0x1c643848711122a 0x74c02382830c06)) (q (w 0x35e418442ef8042 0x30740a3884d0202 0x17c54b85ad0196 0x20643f9889d0eee) (w 0x180c38e866305de 0x308c2ef85e91252 0x840e98335175e 0xa0e141804709f2)))) (q (q (q (w 0x2194435829710b9 0xabc02380210506 0xa0e023802103a6 0xa5e4c381b31039) (w 0xee400e80bd1071 0x80400f86ae817b 0x2d34512822108ae 0xee45cb805f0072)) (q (w 0x1df46a28698855f 0x2f6a177c8530f8a 0x2f40dc87a101ee 0xbbc02f80390732) (w 0x23e438e867d0002 0x31241df871b0d72 0x1c2414b8d67199e 0x74c30187110e32))) (q (q (w 0x2ec0be81cc817b 0x93c08d84e30172 0x196c33786e1049a 0x8041f986810df6) (w 0x15a46798c87081a 0x38441578c671836 0x2f414d84330b6a 0xefc6248ccf1ace)) (q (w 0x245435c8709052e 0x19f433488f9130e 0x1c74388871b0e32 0x7430483b90c06) (w 0x88205cc1d30002 0x1b3412584630156 0x1034216867f0df6 0x1c246798e11190e))))) (q (q (q (q (w 0x1c6433e88f9122a 0xa6c301871d0e22 0x228c44f80ab8b6a 0x182405c881110e2) (w 0x11c01081d30002 0xac0fa40b98506 0x2f605c864a8177 0xb1c1a0827b0315)) (q (w 0x11bc05780b50126 0x21ec3a8809900c2 0xec43f489bb1522 0x17b42468399075a) (w 0x2f4078892917b6 0xdc427c85890eee 0x235c3f988190506 0x2274301871b0d72))) (q (q (w 0x840e980470172 0x323c5f08d36817b 0xc044ac87fa8237 0x5f61a4834b06a2) (w 0x5641f9851d117d 0x51c0808105021a 0x5f41bb832105b2 0x7840ef8b99109a)) (q (w 0x16dc46988811066 0x41640c805f0536 0x115c082829303b5 0x8840fb81dd0236) (w 0x2f402f8ce3144a 0x23e448a86b90e12 0x1a9434e86630cfa 0x1c4438d87190e2a)))) (q (q (q (w 0x227414d86030e3a 0xa0c05c881911ae 0x74c2c4804709f2 0x300a023c0210002) (w 0x440b84f912ee 0xa5451740b9808e 0x1c4448a84f9103a 0x202c31581770c06)) (q (w 0x201a05ec001102e 0x294c2ad86190b2a 0x41606585ed0bd2 0x4142d5829119c9) (w 0x30245ff81ad0f56 0x193405e83a7182a 0x2e43b186030e3a 0x11c000881709f2))) (q (q (w 0x1e9a05cc02102ee 0x1e9a05ec00112ee 0x2f4307800117f2 0x2940238775074e) (w 0x34a411040bd8002 0x1bec33f824b0d9a 0x38442e5840d085a 0x1c2447c871d0cfa)) (q (w 0x24542da8cf30e32 0x212a082c6030e22 0x17e4418877b05be 0x218c08481050516) (w 0x232443e83cf0c12 0x180c38888f90002 0x446680a512d6 0x8402380bd02ee))))))) (q (q (q (q (q (q (w 0x10c1f140a58172 0x372c6de40bd87da 0x426435877d0c56 0x171c22682890a85) (w 0x1c4438c89150e12 0x1664086c5b50c06 0x30542f481770c26 0x1992084c10909f2)) (q (w 0x424315876912ee 0xa34435410989f2 0x5dc3098599021a 0x43627c8c150bd2) (w 0x12042a285111aad 0x21ac082829d0e86 0x434315885910ce 0x182408486030e22))) (q (q (w 0x13e40bb83cf0002 0x302402b877c8213 0x1ca46ff861880af 0xf941e1800f0b56) (w 0x25dc38f8069179e 0x17a41d38bff1a16 0x13e460a848f0bda 0x4343bc80aa821b)) (q (w 0x18243af80570bf2 0x5dc1e78001003a 0xc2a02bc10909f2 0x2ae1b5820f026a) (w 0x1ff420087f10dc6 0x5660dc87a08237 0x1f146b388530236 0x41208dc603035a)))) (q (q (q (w 0xefc08d829b10ea 0x1c4438c89870e12 0x123c08480570c06 0x30542f185e90be2) (w 0x5dc05c80a509f2 0xf3c01080010c12 0x1f8465f4057808e 0x2ffc31586130b56)) (q (w 0x13e460a85e9074e 0x11c0008057118e 0x2e62fc810c814b 0x10043f880ab0729) (w 0x2e640dc884d0f3a 0x17c42f485e30fe6 0x1efc34e8c15091e 0x180c38e84f9035a))) (q (q (w 0x219402380b90eee 0x383400088c7014a 0x1f42010c0570042 0x3e438540479976) (w 0xd3c17a8c7a80af 0x245438e869d021e 0x39407e40a58e22 0x31bc6c6870f12f6)) (q (w 0x22055c7ef1c0a 0x364205cc46908ea 0x2ae3f780ab06d6 0x3f641c8b3102b1) (w 0x308427c8da7189d 0x161404641058b86 0x306c17685688213 0x46e3398104821b))))) (q (q (q (q (w 0x1ff44358d890719 0x4364c3810c82b3 0x21743f18d890f6d 0x5642da810c82ef) (w 0x12ac08481770772 0xbac00080210236 0x412086c8f906b6 0x2343ba41058c4e)) (q (w 0x5142b981051136 0x9cc466408d8ad6 0x20c40848dc71136 0x8404685f90eea) (w 0x32a208dc4ab0002 0x4046811b021a 0x21aa086c0210956 0x5163fe88391a32))) (q (q (w 0x16d408689b50c41 0x17e408d8105028a 0x842558001011a 0x1f8c68c885c821b) (w 0x259441241599056 0x144455781671b2a 0x5140ac89a3021a 0x41427c85f9042a)) (q (w 0x12ac01081090236 0x241c4ab814e821b 0x5161a78c2b0202 0x252c0f587ed1251) (w 0x24540a241599056 0x516301871111f2 0x5640a28273019d 0x17e400e8109021a)))) (q (q (q (w 0x13e42558001011a 0x33e010811b020a 0x85a084c62b1ba1 0x1df2086cc150bda) (w 0x7ac086876f04e6 0x13e408280cf0eca 0x12ac04685f90236 0x360a046c0210002)) (q (w 0x198c3248be503ee 0x180c44d871d0772 0x315c54580cb042e 0xbfc19a8b5d128a) (w 0x218c2fc883103d6 0x33e00087ef0c12 0x2943de80ab1095 0x180c2fc883119c6))) (q (q (w 0x1e9a055c001019e 0x226c1d38d3503d6 0x2ac2b68573119a 0x7b408640ab8002) (w 0x334456840cf863e 0x42441c88231346 0x367c3d8411b808e 0x35bc29080e5067e)) (q (w 0x20fc4d18c431c0a 0x46c3ec886b104a 0x41427c83b914d6 0x43208dc5f90156) (w 0x516412885d03d6 0x51408480cf1055 0x13e40a185f90236 0x46e010808d0156)))))) (q (q (q (q (q (w 0x4bc1f082a7019d 0x41427c81430236 0x33e010808d0156 0x36660480d91055) (w 0x20ac39f84810395 0x3dc08687948237 0x14c0e1811b03d6 0x306c0dc8147076a)) (q (w 0x12b46ab411b8196 0x96406c811b0ac6 0x17e405280fd0b6a 0x1c743888663130e) (w 0x2ac08284f90c06 0x29604680cf0042 0x81c3718bcf07d9 0x4345ff848f03da))) (q (q (w 0x15b41f083a7182a 0x13e408280a50ad6 0x236010808d0156 0x7ac49485f1161d) (w 0x843bb85f91066 0x404688c709f2 0x13e4084864a814b 0x84000808d118e)) (q (w 0x6e4598879c8003 0x443285f91066 0x165a000c08d014a 0x154c1734021853a) (w 0x7cc1d8855a814b 0x33e314886c8157 0x1cd206cc63b0d15 0x36a07ec1c10392)))) (q (q (q (w 0x2aca06dc8dd08b6 0x122c25d410981f2 0x46e2fa88e4821b 0x22ba097c5f91069) (w 0x46c47041458bee 0x180450b81448237 0x1b0c6a9814482b3 0x22f40ac813b0266)) (q (w 0x516470811b109e 0x22bc0acc9bb1aa1 0x149408d88e10bee 0x46e45e81450a52) (w 0x516099813b0d85 0xd243e081390609 0x163c5a386210a36 0x15cc46941678c02))) (q (q (w 0x5145b384c082ef 0x21045d58c9f09e2 0x51624586010fee 0x180c388891502cd) (w 0x22bc0a2889f02ee 0x23842fa85f711ca 0x4bc46482cd117a 0x46e470884f0236)) (q (w 0x125a097c5fd1041 0x15f422441458a5a 0x2b2c19282b882cf 0x28f20bbcaa714aa) (w 0x1f74244417d84fe 0x13b460a83f907fe 0x151a0e6c8b5091a 0x443041db89da))))) (q (q (q (q (w 0x17e441741e190be 0x76e29281da840f 0xce430d42178c56 0x17dc416424b8b52) (w 0x74417424d9076 0x17e4461424f905a 0x42fc824e84e7 0x2584139882e84f7)) (q (w 0x18ac302821709da 0x400e86c884e7 0xa2600e88b48507 0x20040e68b07159d) (w 0x7430b83390a9a 0x1814276862b04e6 0x22d45cd8b12839b 0x732146c62b0efe))) (q (q (w 0x13b44b0827304f6 0x7363158605042e 0x85e41680011075 0x85c139c5f90511) (w 0xa4630e8b3c84f7 0x31d430987e11a49 0x734148827b09f2 0x2a94567427b8c56)) (q (w 0xa4e31585eb0bbe 0x95c1c28d2f0ead 0x236445288e91af2 0x186c44585ad0efe) (w 0x427c8c150526 0x85c139862b0bd2 0x85e13d862b0522 0x95e3f380011001)))) (q (q (q (w 0x1ce2139c43f1a19 0x85a13dc72b03ee 0x29bc373421784ae 0xc042ef8601017e) (w 0xf44164863f0606 0x18ac0f88d790702 0x2cf401782cd066a 0x18246be8895166e)) (q (w 0x12ea149c21704af 0x3ec4cc42958782 0x101a14bc48b1aa6 0x13e419d841f0fc2) (w 0x1fac3f38d51052e 0x2ea14bc62b0022 0x10a430d8ae10672 0x18ac23983a50b56))) (q (q (w 0xa9e2948de88177 0x1462157c29313a1 0x122c6a98b6f0a52 0x33fc58a42c79186) (w 0x354c28c8529021a 0xb1a16cc6010916 0x18ac0e682d9040e 0x7341498297055e)) (q (w 0x337c1034293842e 0x337c163829705b2 0xa4c10b81cd0c56 0x1b6c2d5861a840f) (w 0x4cc465429798ba 0xabe16689d50b26 0x1f9c3008a4b13a2 0x85c14982071152)))))))) (q (q (q (q (q (q (w 0x180415742078c56 0xa4e2fb8890842f 0x18ac52582170dd1 0x200210bc207092a) (w 0x370c157c7d10bf2 0x85e1b88609042e 0x1dfa163c4410bb1 0x17dc46142d98bee)) (q (w 0x81c176c01d05bf 0x96c69f4217842e 0x14a414a425b8aae 0x7412b84b2852b) (w 0xe5210bc217040e 0xa545d88cff07d6 0x14a430084670782 0x27b44df881084af))) (q (q (w 0x2ee27e80ba85df 0x85a17ac52917a1 0x1faa103c2070bee 0x13e44e842178e2e) (w 0x2b4c09682de85ef 0x81c315815b159e 0xbdc00e8217003a 0x35f4148415b840e)) (q (w 0x56e315860902b6 0x1f9a16fc01301fd 0x336a17bc7eb003a 0x317400e8b6b0c02) (w 0xe441c98395147e 0x1f8420380130012 0x18ac4f08a5102b6 0x14da0adc207039a)))) (q (q (q (w 0x2b3c1cf8ad3025a 0x1f842a6848901ce 0x56c0e6862b0a8e 0x736103889514d2) (w 0x73417bc71705ed 0x410b4305840e 0xc1424a828d039a 0x7360ad82070286)) (q (w 0x73427c82f70521 0x22b210bc2070c56 0x2b1c3a5805d0d6e 0x7444b88b31026) (w 0xa3417688a8851b 0x29a4315888d112a 0x56c0e684f905ee 0x29745ee428d840e))) (q (q (w 0x85c146812d029e 0x140417b888d112a 0x81c0ad81cd09f2 0x3c1e4415b8c56) (w 0x17dc42a41cd886e 0x85e02e8692840f 0x27446e085ff13a1 0xe446a8428d89f2)) (q (w 0x31740078013080e 0x1222148c47b17b2 0xa444e88b9b0f9e 0x15342a387e10a4a) (w 0xa3631586e9051a 0x18404c83c700a1 0xa5c364812b080a 0xa5e294831680a3))))) (q (q (q (q (w 0xa5c17bc5f71bc9 0x13b407682c900a2 0xe0c3d98bd704f2 0x31344588a2907a2) (w 0xb5c35f86d5066a 0x24a028c62b051a 0x2ef4538847b198e 0x55419c8acf022a)) (q (w 0xe241c380b1133a 0x18ac05482bd00f2 0xf2454e80128153 0x8cc60580ff0292) (w 0x26740be8d111736 0x2c6028862b054a 0x153427c84ed05bd 0x2a468880b10912))) (q (q (w 0x18ac02882a5133a 0x4562ff88b48163 0x24845ef41498bf2 0x3fc0908d2d0926) (w 0x13f42a687cf0832 0xa944ce8d110162 0x1c7a058c0510c56 0x48444880ff8bf2)) (q (w 0x3444058814f17f6 0x331c3ff40b180a2 0x18ac152817d0162 0xabc56740b180a2) (w 0x5f6688862b01ce 0x5f462085f90e75 0x344431581db0162 0x6943d140b180a2)))) (q (q (q (w 0x9342fc87570f8e 0x13e428080a91a22 0x14425e81270fc2 0x2c4294854b086e) (w 0x17dc62e40518c56 0x1cec1c880a9947e 0x3c0098407072a 0xbd40ed8a510012)) (q (w 0x4f2028c62b00a2 0x76c05440b18a56 0xe441fe873b0c56 0x1a1a054c62b03b6) (w 0xbd4007413d8bee 0x18ac0ed80a902fb 0x8ce17a84068153 0x8cc054817d0729))) (q (q (w 0x2bda054c62b03b6 0x8ce309817d8bbe 0x243158a510151 0x2a631581db0026) (w 0xe42126c56f19a9 0x20aa13cc13b0266 0x248a146c73f00f6 0xd9449c42af8672)) (q (w 0x7cc54989fa8593 0x17942f884ba85bf 0xe4c1ca84ba860b 0xc5e2fa86de861b) (w 0x211a18ec5f70d91 0xea18fc849003a 0x2040a5403b88be 0xce616982b8866f)))))) (q (q (q (q (w 0x22aa1a5cc0d070e 0x8121abc01d0002 0x41274205939a 0x17dc3f3424f905e) (w 0xa0c2fa880486e7 0x148a1c6c7eb06f7 0x764587438f8dca 0x2fbc260439f83aa)) (q (w 0x122c300812d1682 0x17e458787d08777 0x440ea81d90d92 0x20042fb800d000e) (w 0x10dc1e443bf8ec2 0x241c41b8c1a87ab 0x2c3c1b943e7922a 0xfbe3e881d903aa))) (q (q (w 0x1bfa1f8c1c7077d 0x2e74172440592da 0x7660ea800d03b2 0x1c206c5f51121) (w 0x2242207c00d0022 0x364150437b86f6 0x10566ab86fe81b3 0x11a207c40f1009)) (q (w 0x103c1f887d90bf2 0xd5431043f19002 0x1c0088292883f 0x1f62216c7e7001a) (w 0x13ec2544431808e 0x10ee20b85468867 0x3400a81b9077d 0xb5c21880070022)))) (q (q (q (w 0x13ac2a3440f881e 0x2c22223c5250863 0x1fbc216844f89f6 0x22441c6840f07e2) (w 0xe360068011000e 0xfc627b84eb080d 0x180409c83650615 0x22441c680fe8617)) (q (w 0x3fe0088007001a 0x1bfa1c6c13913ad 0xa4c364440f920e 0xe541c984c08527) (w 0x15b437f442d81fe 0xc3222ec60308a7 0x1a5c17844638a22 0x118e07f846288cb))) (q (q (w 0x103a249c45d1121 0xd3c2498711122a 0x1cac38a845c8927 0x18042314405880a) (w 0x10b222ec4930dda 0x10141a987b50272 0x1bb4300889108ba 0x354418b43538926)) (q (w 0x1f7c4b644058d92 0x26541ad86ec885b 0x357a22ec4ab025a 0x144444886ff0ada) (w 0x3fc1c9845d097a 0x8bb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(1,1463706163987136516),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,25388475337673277540737030),(13,9482765956958927716392),(14,16979255381),(16,89464680084040120937947153),(20,8154397711225463095432),(24,8560307180278673342613),(28,812120101642940573180854870041),(29,61151141169389172906211152665887711249),(34,262470492037476332793527459884),(35,139101174259764),(40,1139534415212847257),(43,64381978300462753186365464),(65,7379454324941129851014),(70,1139527811834110039),(71,210014774894654),(72,15089945617330784911409),(81,8191286701271551254663),(82,8744644003431160627348),(83,77380587593315588282744994),(84,76472860093845647872565441),(85,1062973771169046661),(88,557140423225784329681402740870),(92,1085487370991116421),(93,76472860048806902081421480),(94,1044949476249731207),(98,1491011),(99,1139548159443837116),(103,1157564208629350464),(107,36271353648642479012372521),(108,262462633281657466569179332624),(109,13577884560991651110985),(115,1153060607928934588),(126,85771571437633),(127,163),(130,1139543211977121961),(132,117110136520837),(133,14647012062339038109700),(134,1108007568553976006),(136,4787208281858330549579497157853352),(138,14228062261),(141,7181353014),(151,138549739823144),(158,14228553849),(159,14130714927699797540944),(162,1013430876330254481),(164,1736757),(171,129756533653668),(172,9335065931074389057742),(173,139103321989303),(177,756691605326725149),(179,111225344864155832655675433),(180,1013428127148531847),(181,138003609215111),(184,1004404982089474194),(186,85772108308545),(187,9445818439364506828959),(188,1860048775423991895),(189,689133216293068935),(190,138003139313814),(193,4464580493531110891545),(194,122609909424262),(195,58337349278957948676317332),(201,9335137996364873998505),(202,120960574726291),(213,76472417308890197811265561),(217,13208377720715449393225),(229,7859249834636969582728),(230,981899631423717575),(231,20871757886),(232,968374535467483271),(233,1080973873006977129),(235,1139521218791415944),(236,117110136397852),(237,1153060607929049303),(240,9335016377178527531072),(241,732948758678933967724783665156),(247,99517413433477),(250,810742502202318980),(252,4888615376302194322882468875739272),(254,936828446616649777),(258,7121258459653295325332),(259,12214509622),(264,95668787273862),(265,100067437764742),(267,257513593355211053671976845329),(268,8855337975369738035254),(269,127558517137613),(273,65977744695337),(274,12987016787982040137801),(281,77380587570808036982833302),(283,1769972931565568044),(285,63475357754257671850197139),(287,999908529354784903),(288,102266259734690),(292,1153060607929049247),(293,9445872508950931841197),(294,99136086636478846428848196),(295,1139528365549494324),(299,70125999540869394259697826),(300,15237519568823500070985),(301,8707908162161353228429),(302,8892402627796626940069),(308,25635987503),(309,1013428127148482695),(310,170427993677839),(311,65894242622850079749456006),(312,959379434061930644),(313,67405731970289092424966277),(314,128452426897000134244352014),(316,7932987261437885997188),(317,1724970473886646375),(321,9334710100518767632471),(323,900818889641631796),(324,139102448975959),(326,6641516992599805034512),(327,539068415982747392192498287055545553076265),(328,626465669999504546960073957460),(329,116558031536260),(330,9076811512392852299977),(331,1153045214095073425),(337,277330607695589446404865884176),(339,9445746396616157946057),(343,9334921801041160978591),(346,1085469776657326242),(348,1085473625552068770),(354,959381083329470617),(355,77380144848943670346965168),(356,7932969247040450322582),(357,3800466176181140906009),(364,10201243672),(367,1044952223686230149),(374,16980295765),(375,7379454317793766481929),(378,1153045214095073481),(379,1139534415615606869),(382,117111478722707),(383,106115422920873),(384,104465886920854),(386,122060220711091),(388,1107989974220185750),(389,7932969247040450379935),(390,74357129229031411410845828),(391,4169428083101386858537),(394,981889732597473426),(395,1134987379439861881),(396,4169432591648145350678),(398,954843394345042041),(399,1139528367697477686),(401,1108003719927357575),(403,869298643609600157),(405,851279847053607069),(407,1139514621251829917),(411,495226796243955232257740947588),(412,8892199938873414262946),(418,9298023808193998979227),(421,5192905997879057966404152553963682),(422,1396163717603188767),(425,7932757550916841644097),(427,1139533859148005463),(438,67102467358087024028598414),(439,9076662876011016405140),(441,14228414585),(442,64381941429492603098791988),(445,734167012603887703),(453,80273342496835),(454,549710363957796167558068674705),(455,2150173131189928875084353894891550),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(461,67102467358088673296040078),(462,124809201172684),(463,117110136397977),(464,1459212463857246212),(465,163281637924902),(469,77379554481075717401731192),(473,954875284611965060),(475,4169432582853663203336),(477,7933059328379182063750),(478,1080962874736451636),(479,1335320),(484,113263121064070),(485,117661167575174),(486,117661570228358),(488,77380587593311189900599458),(490,114912388505734),(496,131954818097257),(499,124828343131201107447701574),(501,1044949476249747589),(503,89620466311220),(504,1013431426489106595),(505,15053020595190753755202),(507,923326993851793540),(509,188570405363750),(510,932334193106534532),(512,120960574529669),(513,986377388634980484),(514,557138004673006686138625106004),(515,119860593524899),(517,64381867651527906635710611),(518,80273342496893),(519,14093970071535831883838),(522,15237668204105824084062),(527,210014103363639),(531,138554573168781),(534,4169428083101185531926),(536,1153045214564933845),(537,1013427027301343380),(538,120960709206212),(541,1153045214564851917),(547,1153045214363574485),(548,111225344864159682557190192),(551,1013428127954018461),(553,5387052824449145249897),(556,72845455396146612872118417),(558,64985408165572094997700671),(562,231451358846998),(602,10200981528),(606,122060220711062),(609,1013428127551529110),(613,8117526762517597233299),(616,5645361291824506896504),(618,1108007568822427798),(622,1139543211977023664),(623,6198651006450708234280),(626,98967322140813),(627,1860043277463117897),(628,68010121088617062100770900),(634,9335047913926496157736),(644,1139523419156750481),(645,968391028141875336),(649,14610298741271156064322),(652,633901772974222061043531022488),(671,8117454704923425013893),(679,8264681839106483478601),(712,1139514613868953628),(717,20771479608898944531284343423091736617),(718,16107044917),(719,1639378441399271468),(727,1017926228882333860),(728,1135039063399170220),(736,16040706222),(761,633901773564495342406030581917),(774,990909029164556421),(786,756690505815302184),(796,1396146123605008409),(797,1751958533056086060),(798,1787965337157812228),(800,1044959373129588869),(802,7748447747163028619411),(803,761165517469425716),(804,31435871731111196889497625),(805,12080586854),(807,1860034478551121945),(808,14352044320389790793794),(814,8560244123286015221929),(815,540494084000374857),(816,65978281828425),(817,3547417),(819,1860039978256883737),(824,3252517),(825,1157564208629153856),(827,3449129),(828,3481897),(829,1139532212699037724),(830,3547433),(833,1139543210366369956),(834,111225640025578960065265737),(836,14942340130748496445506),(840,103366375415981),(842,135252212474006),(846,3547447),(847,508963389251969097),(850,3547457),(856,8892168410377017901201),(858,8117526762517462917253),(860,3514697),(861,8191286718314182787217),(862,8301967182756440096913),(863,9335065929424987136153),(864,14610298737421724516418),(865,80273342496875),(866,756685010740740136),(867,900800198816596040),(868,954843394345042004),(869,12987016787981905879113),(871,981897982156275784),(872,3416405),(874,1139534413736353968),(875,9297920205609078169724),(876,3514711),(877,9335065932723455115348),(878,864771401797632064),(879,1134987379439861884),(881,1080944183911415920),(883,963850593599782998),(885,3514721),(886,819735405523927094),(887,1337626270846468134),(888,3449191),(889,3481959),(891,4169432591648816554025),(893,37480722203628425615786028),(894,761192459732680839),(895,80273342496870),(900,3481969),(901,684627416702812184),(902,62568921720526025079791752),(903,1008886589873487968),(911,810728206269186100),(912,657604719426961424),(913,124257968619629),(915,1085491219550249096),(916,1139534964834541732),(925,119860593524856),(930,64987400661665223802036359),(931,1085491218744549509),(937,1139543211976859805),(949,815235655193903188),(950,7268841412844082880644),(962,835669),(968,117112082473093),(969,824242854582845560),(975,76169447826614099730939934),(986,711649014467035166),(997,1139532216055480440),(999,1153060607123661005),(1005,3800421132488084480022),(1006,1153060609002791125),(1007,210560637919254),(1008,140752589652175),(1014,116010624778388),(1018,508963939410231334),(1020,99516809379987),(1025,1153054010859307153),(1030,990910129817165977),(1031,99517144924307),(1044,7859069664260307075112),(1056,120960709206217),(1064,7010605008561659625614),(1069,131953475838004),(1076,860289795288826018),(1083,824258248953725061),(1084,1139543211171717268),(1085,66498779207020608142491780),(1087,9445818456959444811983),(1089,7859263343234412232836),(1090,1139511323186667673),(1091,8892344073304956797065),(1093,1139543211977179324),(1096,80273342496888),(1104,508963386433019926),(1125,9076667379610442629270),(1130,10920940888539839766533),(1135,62871669742819887648219278),(1143,1540287703718486089),(1144,1013429776952729720),(1145,210013029589023),(1146,9076622342513382047892),(1147,869294245831483545),(1148,3383639),(1150,255044061059611549399232200712),(1151,31133308234815862091358230),(1152,77380587593332632524955816),(1153,154485544902678),(1154,170980568129567),(1155,210014305050686),(1156,1153060609606951132),(1158,8560239617486827618436),(1159,138003474981012),(1160,9445872506202152935572),(1162,3383679),(1163,7822108621017824526366),(1164,1139534415614607388),(1165,5838921759),(1166,959382182841196677),(1167,1067452076055724084),(1168,1153060609405583580),(1169,869299742987010207),(1170,9445777906967457898660),(1171,99517144965267),(1172,990909030104211609),(1175,111225640025578959729721392),(1176,6936800029962537058424),(1177,27717787758),(1178,1139543212044132548),(1179,1062973770363863209),(1182,999917328266420359),(1184,689132662241525788),(1185,135802303979668),(1186,869296994543542434),(1187,1153054010859290825),(1188,6198795141428650868776),(1189,7379386762146062336052),(1190,89464532510089730620424200),(1191,689132664657707060),(1192,1153060609002799292),(1193,1153060608666992819),(1194,8892344068355207364624),(1195,8855126288044705611828),(1197,103366241001619),(1198,117110606307475),(1199,12101681162681919782980),(1200,9445872513898734166197),(1201,117111478493331),(1204,9445872508951737106596),(1206,1720437186975481918),(1208,105015844151461),(1209,9445872508949925167261),(1210,9076766473647195152519),(1211,990909029500231833),(1212,20871848040),(1213,855784546259771542),(1214,1139511323186667668),(1219,3383655),(1220,9445872508952140120272),(1221,1008928926910234782),(1222,9445872500154973159629),(1224,16040648878),(1225,968358042658701342),(1226,689133764974657566),(1227,968374537145335958),(1228,1139534415078768788),(1232,117112082432133),(1233,508963389050642505),(1234,1139538264241840329),(1235,4543789646985258791548028705710216),(1236,1044959372659728548),(1238,110511187476615),(1239,86871619936321),(1240,3449175),(1241,12885598272),(1243,3449161),(1245,119861063303365),(1246,51681207705638),(1247,900803498021822473),(1248,1139514621721690274),(1249,13614165527149926465544),(1250,100617461989524),(1251,1139531116677685405),(1252,77380587593326033643094178),(1253,64986515114354796263473287),(1254,869298644079460514),(1255,1139534963693428900),(1257,8892344059559316570269),(1259,549700692145365843257385468049),(1260,103366375415972),(1261,99136086609449551411879944),(1262,99136086609449551411879961),(1263,8117414171977157157004),(1266,76169411045732989051043988),(1267,75566055071195379098968221),(1268,99517749108884),(1269,71333560125763489279221905),(1271,1747442840008957956),(1272,8892267488468435869832),(1273,864776896872185881),(1274,105563586043929),(1275,391851654179504150),(1278,4462655056205404788154478449705044),(1279,7674638263315883761806),(1280,8892267487367984693388),(1281,120960574455941),(1284,959367336615452819),(1287,1135024764445753439),(1288,9335052420825128099997),(1289,8117553784115361456276),(1290,999886538451083406),(1291,1108007568553975958),(1292,227059285286982),(1293,1013430876867526815),(1294,9335065932172424085666),(1295,118211795779732),(1296,99139185734528572896911368),(1297,89464347903039054343880729),(1299,9445602264933125603473),(1300,1153060604975915181),(1301,99136086640974748803276808),(1302,77380144848956864553672879),(1303,210014305050718),(1304,34156213156235533949059120),(1305,495453140528119846),(1306,118210789040275),(1307,968374535333118072),(1308,900799093062967305),(1309,869298644079460476),(1312,9335065932172423872669),(1313,968373436022988947),(1314,34155954762190968970354713),(1315,99517748945029),(1316,1612350795985772614),(1318,13577312604388730921008),(1319,3837386676580274069545),(1322,9445818439364976591007),(1324,1153045214095081631),(1325,1153054010859249871),(1327,1139510222534189209),(1328,968387732828315783),(1330,113263121064079),(1331,117112150016197),(1332,1139543209829392546),(1333,4464580488032411901977),(1334,544992735355199510),(1336,860283745827127432),(1337,75564874335441879278280861),(1338,1008892084880941081),(1339,7674714824508743729288),(1340,109959283810345),(1341,16913170553),(1342,1153060609606951100),(1343,36573843294899027950469137),(1344,131955623321684),(1345,45944641940083268456448024),(1346,9445872482560035274900),(1347,120960574455955),(1348,959382182505652377),(1349,124807187701924),(1353,124806717800596),(1354,968391031027835033),(1356,1067447680156934276),(1357,14228103288),(1359,9445818463005819019439),(1361,8892344059559316725922),(1363,1153054008711487661),(1364,9335047913926496256052),(1365,108202919607636519171989542),(1366,86869472370743),(1368,515043811359123902082040602744),(1370,1108003720128938134),(1371,1107986125795221654),(1372,8707881124070914588813),(1374,8053989487),(1376,77380587638373575728373922),(1377,8855121781692070961176),(1378,117112082866324),(1379,8855391997672062066729),(1380,792725353370058887),(1381,9445602257235940229279),(1382,954848893111279751),(1383,1139516821281816738),(1386,959382179284066437),(1388,100615985504404),(1389,9297875169613139968124),(1390,7674561686727914750087),(1391,138004548583588),(1393,7896021713497137275014),(1394,103366241173637),(1395,99136086640987943144554504),(1396,869296994543485073),(1397,1396149973036556313),(1398,13208364209916567019561),(1399,13208377720715449131049),(1401,64079746868077093224218708),(1402,1139540462862303411),(1404,139100368904339),(1405,1153060607123431581),(1406,968373436358566035),(1407,869296994543140880),(1408,135252682399907),(1409,10921089541962830520356),(1410,761192459464155256),(1413,1139527817807437981),(1414,108313439338637),(1415,959366238378950809),(1416,1720435537305067551),(1419,7674777890300112208007),(1420,1004420928095117432),(1421,981897982156210240),(1423,7674750854955835465861),(1424,7416406362082459566212),(1425,170427993546777),(1426,120960574963733),(1427,1153027620096835647),(1428,968387732626989206),(1429,968361341193584760),(1430,1008928925903593630),(1431,170428262178854),(1432,139102516584605),(1433,9298127387684947132540),(1434,869298644079050780),(1435,1139516820879220884),(1436,18858582120),(1437,109962438058089),(1438,1139516820879220900),(1440,999917329071923353),(1442,80273342496821),(1445,990910129817288852),(1446,99135754491495030974652441),(1447,108312969494662),(1449,19932323944),(1450,968378385771700374),(1451,76170185763930494244798588),(1452,1396172513025007638),(1453,8117535783463230546077),(1455,76170591758968490734878868),(1456,8892262985418564313228),(1458,77380587593326034985533609),(1459,65894390187793823386845316),(1460,633901773896662832675353378978),(1461,981902380337037398),(1462,9445602263833748308143),(1464,1153045214430568593),(1465,968389382095954055),(1466,10921224649951181832200),(1467,7859128224801036189853),(1468,1139532215585316984),(1470,7933018794881413316728),(1471,959372835784401053),(1472,31435871654534059164729352),(1473,89464348038150891455676424),(1474,9445818439365111021713),(1475,122060220317767),(1476,122060219670551),(1477,1085487370991116408),(1478,436879402975092761),(1479,9335137992517053178015),(1480,8892262976071775912072),(1481,1153060609002537147),(1482,8707908162161353302184),(1483,12618036865012607426579),(1485,139104395993301),(1486,959366236432547868),(1487,869294244891959444),(1489,8892267488467496321164),(1490,1080983771162443888),(1491,238047958655001),(1492,7859209291242790887558),(1493,968391031363379333),(1494,959382182505652371),(1497,8117490733720443977873),(1498,8892267488468435869836),(1499,626473225859556014000868442271),(1500,6493970066010503446663),(1501,584376011005927966967250436260),(1503,421967749342159459622661945971799740268548),(1506,12101960385859286540356),(1507,936845489248256133),(1508,131405062922374),(1509,62871669684270893469147278),(1510,999917329071923359),(1511,1013429776953188487),(1513,1153045213558153375),(1514,110513066549381),(1515,9335065917328211591316),(1517,1139534415078654100),(1522,10330568524683177787400),(1523,855784546259615879),(1524,99516071157893),(1525,9335011874132817518745),(1526,63778253305456582278062212),(1528,87421443178631),(1529,87421443252359),(1530,118207768756359),(1531,118207768830087),(1533,10268868743),(1534,1013431426018943123),(1535,139102919499972),(1536,1139548159443697837),(1538,77380144857966263838302384),(1539,707149264204210309),(1540,120960574890132),(1543,732917933985560745725237952520),(1545,6493997087608401887365),(1546,120960574963913),(1547,34155954825245761330159633),(1548,99136086640974748669124625),(1550,84628017435285879810891796),(1551,97318054715526),(1553,9445872506202488479932),(1554,100617462063261),(1555,99517748977797),(1556,1153054010859307209),(1557,1540287703248609302),(1558,1540278906014588953),(1559,120960574963845),(1560,887312492832915590),(1561,7121289985950399873183),(1563,999917328669024391),(1564,1108003719927685270),(1565,436896996973273110),(1566,761192459732680849),(1568,981897982156111924),(1569,100617462030484),(1570,9445818456959444811977),(1571,990909029500035205),(1573,117112082899092),(1574,118209647943827),(1575,1139548160853287132),(1577,1261089810957910024),(1578,1720437186975244343),(1579,103366241099924),(1580,1013427027905642644),(1581,7859249834636969386117),(1582,981901280825409620),(1583,79172890796061),(1584,8265100717857529208985),(1585,13909313446075121041416),(1586,117111478452371),(1587,111225344864159680946511889),(1588,1108007568553951367),(1589,1135039063399170237),(1590,120960574963917),(1591,855784545857036423),(1592,633901773564405263816883191967),(1593,905316444102901908),(1594,9445872513898264404125),(1595,86871888756833),(1596,9335178530960543547549),(1597,1697904892972556313),(1598,1108007568822427783),(1599,139102516822221),(1600,6678505071188846551193),(1602,999917328669073543),(1604,210014103412791),(1605,1139543212446990500),(1609,170434436251703),(1610,8892375592454497796232),(1612,118211795820692),(1613,210014103412795),(1614,67704310478912213662228521),(1615,1139528917520589001),(1616,74357129229057803783684231),(1617,8892253978219175354504),(1618,1139528917520195737),(1619,111225344837137533896237097),(1621,1135026966690889852),(1622,9298172442926567202940),(1623,86871083065409),(1624,9445818463007429746864),(1625,9335137998564367016093),(1626,1139534415213011145),(1627,206716307120201),(1628,1085485721992159433),(1630,981897982155882520),(1632,1085475274483900564),(1633,131949516365897),(1634,12148039828),(1636,67103426485186169287098510),(1641,131952670613609),(1643,138553498476640),(1644,103366241173677),(1646,15033409632),(1648,900799098364567561),(1650,981897982156013608),(1651,61147003104704681136571173945312116802),(1652,716156463525953656),(1654,117110136447123),(1655,122060220457095),(1656,122060220211335),(1661,1008926177124515936),(1664,86871887781905),(1665,8191322755910046236806),(1667,633899656173320000190058741928),(1668,999917328065093785),(1670,8117526773515532419205),(1671,8117526774614708363397),(1672,1139534413736353961),(1673,89464975227449398050234376),(1674,111225344864159681416372293),(1675,505136361888344150899965427844),(1678,9445872497405590012092),(1679,117110606307481),(1680,59243416400319521383055493),(1681,135802303979684),(1683,4464580496828169379881),(1685,702640711069302809),(1688,1396172513494884393),(1689,227056735281214),(1691,99135754491495030840434713),(1693,954875284611965077),(1694,66527433572414),(1695,8707908162161353261224),(1700,7342691439533838475398),(1702,207262103035942),(1703,13577312605488242360365),(1704,1139534415213011140),(1705,1139534415213011077),(1706,100615985504392),(1707,227056735281246),(1708,968361341327933576),(1710,67102135271651103913197710),(1712,1860043277261791305),(1713,626464157218677831915835392145),(1715,1697913688730034217),(1716,1819512527936544812),(1718,24093073512),(1719,103366375415977),(1720,860288145685758111),(1722,981897982155915292),(1723,815244451555385360),(1724,869299743725289634),(1725,67706967156864590407270454),(1727,77378373736312819101745311),(1730,7416460411876467294344),(1732,9335065917327406284959),(1733,1139546507558756505),(1735,210014304714799),(1737,824254950418931862),(1739,6678482550441326346312),(1740,1157557610485874752),(1742,824246153117728888),(1744,9076622342513583374484),(1745,7822243731756700311687),(1746,58035486812987758201766036),(1748,86869472452637),(1749,1013432525396369528),(1750,31435871731111196889522201),(1751,752181411314696312),(1753,3800421132487614603289),(1754,4442283510990026319052137879928964),(1755,85769960562713),(1756,99517144965253),(1757,105563586232345),(1760,12080291892),(1763,1139543209023971481),(1764,9335137974922786513058),(1765,1153060607929000143),(1766,8560253131035562279046),(1769,135805256892580),(1770,9297983259302731743356),(1771,100066162311255),(1772,1153054010859290829),(1774,8117553768172308562060),(1778,1139534415615606904),(1780,9445746397716005118153),(1782,34155954825245762470944776),(1783,6641530511650326749316),(1785,99135754568056224505733137),(1786,633901772974109457307273543839),(1788,7674638263316420632718),(1789,65894242622850078675615876),(1791,851279296895164548),(1792,6862963503626974257287),(1793,711634717661126679),(1794,959367338091946117),(1795,1044959371854258309),(1796,100617461899397),(1800,13577348635934797389872),(1803,819740900598399001),(1805,123155503841345),(1806,85769960824897),(1808,89620667891809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612671 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3410a81c50541 0x91c2aa82370b12 0x116c22485c70b32 0x1b0c1cb85c30d8e) (w 0x1c242da80ff0722 0x1bfc2b686030e32 0x16c15044499122 0x10bc3468b4d07ba)) (q (w 0x104c1238045046e 0xd641aa85c7125e 0x1c2438d86b90b6a 0x13242b686030e32) (w 0x115c228838e808b 0x1161ad84c9008a 0x12640a383d30ac5 0x1c7c0c38d74871f))) (q (q (w 0xe3c06580d501a6 0x10141fb83fd0806 0x1b1433186d1130e 0x1c4c3888cfb008a) (w 0x32dc22483190e3a 0xe441c586c3079e 0xff41a98b1b0956 0xd641aa83f70806)) (q (w 0x22442b6845d0e16 0xd6c3da86ff0b6a 0x12f408086010dda 0x11628880ff0726) (w 0xe4c1c8858507d1 0x35438f40d381fe 0x12946ba86c9030e 0x51c39080cb036e)))) (q (q (q (w 0x198c069805300fa 0x180c18c871d0d8a 0xfdc1fe83910806 0x2c6c2b680ff072a) (w 0xfdc20183fd06a6 0xe4c25e81010f6a 0x114367851101fe 0x3fc1fb840307fa)) (q (w 0x1c2c30086ed06b6 0x105437f889108ba 0x1bfc2b686030e22 0x24cc25d40459122) (w 0x22442b686030e22 0x11407f83950726 0x188a022c6ff0b6a 0x114207407d8fbe))) (q (q (w 0x34e2298890808b 0x180c38889150089 0xc5a022c0d31122 0xff40228b6b0506) (w 0x224407f840307ee 0x28e29680a2808b 0x31a2069c52918d1 0x17ec47640d58a4a)) (q (w 0x23a2141c01d030f 0x83411543178afa 0xd4e2fa87808633 0xe5a1c5c0ef0949) (w 0x12fc63481210f22 0x1b9a1c7c5ed0bc2 0x1b9a1e9c06d00c2 0x2b72202c06700e6))))) (q (q (q (q (w 0x1544252440f80ca 0x17ac30582e28827 0x10be019860c882b 0x2b2224c3a71219) (w 0x2b1221ec0b7087a 0x14bc26a44498892 0x110422284bc88a3 0x117602f8b8288a7)) (q (w 0x118e28284f30011 0x124e24584eb0945 0x2eb224bc4f71bb1 0xd140c74499891e) (w 0x10241d043458312 0x12b629284d48743 0xe2a257c52f1375 0x13cc25143a98752))) (q (q (w 0x12fe1d88d208967 0x1512219c0eb0865 0x177c26b44c989f6 0x124c25685250182) (w 0x34c446d44938916 0x128c013888289a7 0x13ec2198bfb02aa 0x37bc24980fa804f)) (q (w 0x124427584a3185e 0x13562fa883a8927 0x136e1fa83ff0a19 0x138e5b383c10011) (w 0x133421c84171881 0x15461d68c588a47 0x156623d846f1881 0x1c7a2afc4370979)))) (q (q (q (w 0x3ea2b4c12b0242 0x13e44804589800a 0x17d441e458b8c5a 0x17022c5c58b0b1b) (w 0xe022c9c5d3055a 0x164c2ee43398672 0x12be29884ae8b27 0xf422cac24f0b19)) (q (w 0x16321e8c2ad159e 0xef44208cb91552 0x17d448f4287850e 0x2b439f43bd8b86) (w 0x774377821d00ba 0x96c2ab8b9503fe 0x33c41da80491046 0x340c25e8b41071e))) (q (q (w 0xef44038833050e 0xe9c41583b10ad2 0x128c0d4894084b7 0x133441887ad092a) (w 0x122c12d85250a5e 0x6bc3d6425b9376 0x1494297838f9062 0x7fc46a81e28b2f)) (q (w 0x18040808823028e 0x1b0425d84bd0ce2 0xf6c2158455076a 0x198c33e86b91a6e) (w 0x209c301871d0e36 0x20cc143848b106a 0xe9c415805f0732 0x70c4aa854483c7)))))) (q (q (q (q (q (w 0x20c4275858b104a 0x131c403859703c6 0x78e12d87651376 0x40413c8b591045) (w 0x14c41c7425b8fa2 0x96c25e438f8a52 0x1a7435c83db076a 0xa1c301871d0e36)) (q (w 0x20cc1c7805f0732 0x201c1d3882b0762 0x73425e425b83c6 0x155c69f825d0872) (w 0xef461c84530bc2 0xffc12d87650ad2 0xeb41d8848b03c6 0x70441841e3874e))) (q (q (w 0x163465281050f16 0x64c2c6410583c6 0x4160f18105104a 0x64e09c86010989) (w 0x1eb20f1cc891045 0x122c1c5425b9a12 0x15a409e838b8762 0x10dc1278523097a)) (q (w 0x1e2c41881bb0eca 0xe3e09e850709f2 0x16341c78aa90279 0x146c12d438f9076) (w 0x14c4620425b8a22 0xa1c09e43bd8a5e 0xf42215c83b049e 0x32e455443d18c52)))) (q (q (q (w 0x4f441d824f1082 0x210409e44559076 0x20ec127838f098f 0x20ec263824e871f) (w 0xaac04d88de898f 0x131c278813c8a47 0x138c1f144c79076 0x93c09e8c9f074e)) (q (w 0xe3c263883b0fa2 0x76c17a8c40898f 0x20ec127862b0176 0x2ee2638585104a) (w 0x146c25e81390f59 0x37bc25e458b8a22 0x3ea12dc51104b6 0x7fc1468823146a))) (q (q (w 0x1cac3788565037e 0x1e2c011825b0c3e 0x32641d3850707ca 0x216c6e0882d1082) (w 0x1614403842b079e 0x2ec41884c71066 0x20ec12783c108aa 0x2aa442040bb871e)) (q (w 0x96e09e883b049e 0x216a05dc83b0176 0xf0412d428d88aa 0x78a12dc83b049e) (w 0x187c41d824f0b16 0x96c3018711122a 0xa3405d842b1062 0x32d409e40bb9076))))) (q (q (q (q (w 0x2ee41d824f0176 0x2cb203ac07517d9 0x18a44e441e387ea 0x96e12f8092849f) (w 0x72e03583c30395 0x20ac05d84d51079 0xa364cc858c8177 0x26821c7c0ef15a9)) (q (w 0xe2c2b4442b8916 0x20c40d487ac88ab 0x1e2c29283bd098f 0x12844dd83ad194a) (w 0x122c2fa883d1552 0x201c2c1810489ab 0x159c2b181ff10b6 0x35b4082c833050e))) (q (q (w 0x2d0425e8823076a 0x122c55484a109aa 0x17d441e828708aa 0x14a429884c689ab) (w 0xd6c0d087ac898f 0x1bcc39686210692 0x12f41da84430ac6 0x131e419885b098e)) (q (w 0x7fc2aa8583100d 0x20cc1438567020a 0x35b42fa883d0b42 0x131c2f084bd076a) (w 0x122c61c86011046 0x20f4652878b09aa 0x41622a82870bea 0x14c43d6835b1a79)))) (q (q (q (w 0x180441181050a22 0x115424584d51872 0xdd2082c83b050e 0x6ec3c5437581ea) (w 0x17d441e850708ab 0x20c441d81050eca 0x122c146848b0946 0x140c2c6428d9076)) (q (w 0x122c63644c79076 0x13cc4f344c7898e 0x12f40b583c71882 0x6bc3d683bd026e) (w 0x131c146848b06ea 0x16221dec1050eca 0x352426b43c78016 0xef422a44d58942))) (q (q (w 0x31021dec1050eca 0x1d9222ac5250a52 0x286a2b2c1050346 0x1cfc2ac809d0052) (w 0x1d940a381b700a6 0x1c7433180cb020a 0x33222acc2870c06 0x40425e8443142a)) (q (w 0x20ec2b287ad0ab2 0x11541468c4102e6 0x124c26383bd1062 0xef4418810502e6) (w 0x15665e284bc8927 0x20e43d6835b120d 0x1cfc25e8485026e 0xf7c1eb805b076a))))))) (q (q (q (q (q (q (w 0x1c4438d89150d72 0xe64264844d0c06 0x180425088331046 0x13ec1ba80bb18d2) (w 0x20c422a84930f16 0xa1c14684c7077a 0x4143b2848b1076 0x2ee2798ddc80b7)) (q (w 0x277a082c0950165 0xa1e1558ae9064e 0xeca146c3b11695 0x1b22016c02d0842) (w 0xc9e05f8023007e 0xdd6094811f0d91 0xc46188825310d1 0x103a1d9c5f5116d))) (q (q (w 0xd8442843bd88ee 0x15fc30143df95d2 0x108655c8428881f 0x2dc2177c2ef028d) (w 0x17dc476442989f6 0x124e2fa8a9a88ab 0x1b8a263c5f51189 0x318c2074565808a)) (q (w 0x23aa2b3c05f0afe 0x17dc47445698bea 0x584293819a8b13 0x16362fa88208b17) (w 0xcfe0f8833f05cd 0x16ba2cbc5030c31 0x273434845a583e2 0x6b43c145a99af2)))) (q (q (q (w 0x16de2fb88b28b5f 0x204a2dec5f5114d 0x17dc42f45cf8bee 0x38407985648c17) (w 0x1836016855a81c3 0x185e3b8801d0ee5 0x1ef230ec1f1139d 0x155230fc74f0362)) (q (w 0xc5c45246219376 0x23b218bc1d3103e 0x7446146378bfa 0x13cc1e3463f916a) (w 0x190e24684a50942 0x193606f80ef07f9 0x194e27584f719c9 0x1ee202bc0e500ad))) (q (q (w 0x18ac6fa46559236 0xfe42994657866a 0x48c0bd453387ea 0xb8c16880448247) (w 0x1cea0bdc2e903e6 0x67a32cc4eb09ee 0x17dc141465b82be 0x199627c86da8507)) (q (w 0x25ea334c52b1799 0x3c402b466b86c6 0xb7e07c82de80af 0x352164c1390591) (w 0xd8c2d440d58922 0x29e31480a68b53 0x2902336c0ff1581 0x18a42f9466f8a02))))) (q (q (q (q (w 0xa4623782908be7 0xe225fc0f5097d 0x15bc0d940398aee 0x74609481d08367) (w 0x962338ccc51b41 0x18b40bb42598ade 0x11762bb845c82ef 0xa3a177c14305dd)) (q (w 0x85401d428f8afa 0x229c2b988da8077 0x23ac2b688da842b 0x1a063168c288cff) (w 0x1a1e34084cd128d 0x152627785270a91 0x1592225c46d0895 0x5840ae868b8012))) (q (q (w 0x22b42ba88128d23 0x1a5e6bc83028d27 0xba234cc60b10d9 0x2b7c53e46a381da) (w 0xef2353c6290b42 0x189c61143bd8112 0x1aae0718a868d53 0x10ee295843b14b1)) (q (w 0x22b2356c4851745 0x192a357c01d0002 0x1512325c8ad089e 0x236235bc46f0a52) (w 0xf22360c8bb0d5e 0x150c0b584bb08e6 0x5ae2f485df07ea 0x236436085f70c95)))) (q (q (q (w 0x1e5c04687a48793 0x20840008812811b 0xf741d083da8c97 0xf6e29384308743) (w 0x1bda1eec34f0fb5 0x7fc3fa44318ae2 0xe00183a08d83 0x311a1d0c5711499)) (q (w 0x13bc26b46c389f6 0x7cc3f646c982c2 0x201436f8ba9123a 0x3052366c3a70932) (w 0x2082367c48d09d6 0xfb433f85851b5a 0x1b3c65683a70e4e 0x1b4647685f7116e))) (q (q (w 0x10c36685f91079 0x23b42fb88b70da2 0x23aa366c3b5118a 0x16142c088211142) (w 0xe9c3678cad07c6 0x23b42fb88b70d9a 0x8b2366c8c5021e 0x1b460f582ff128a)) (q (w 0x1b4e2fc81eb1079 0x361236dc1ed0469 0x1b5c0aa46e180fe 0x115445b86d799da) (w 0x2b6c0d387c88dc7 0x109621280b28dcb 0x26ec237809f0165 0x23f446d46e989d6)))))) (q (q (q (q (q (w 0x1ba446885170ddf 0x12641558399161a 0x291c36f808110f6 0x12ac402819115c6) (w 0x1b8c0a781011042 0xcc451d8bfb114e 0x14c22a88b71a3e 0x17c452346e382aa)) (q (w 0x1f2456d838f871e 0x115445b81550dc6 0x2fec36f46e3829e 0x1b8c374c2fd17aa) (w 0x53a371c455116e 0x236a372c7a50dca 0x2342379c8210aea 0x28ec4ec41838306))) (q (q (w 0x4ac09086de8e03 0x123427589288e07 0x21bc21786e48e27 0x201401386e3161e) (w 0x231449485f101e2 0x21ba38ac8d1101a 0x1c0c46286e30dca 0x3c40a78155071e)) (q (w 0x1b8e468871509f6 0x1bba36bc0f10dad 0x12643e485170732 0x1c0c36f8adb118a) (w 0x404029838f114e 0x53c5fd81550dd2 0x1b5c41086e301e2 0x5940ae8b5e8a2f)))) (q (q (q (w 0x22da36bc48f0c8a 0x1b9628b86e388aa 0x265a374c12b1359 0xfc18c46ef859a) (w 0x169218cc66b0dbe 0x26a445b466b875a 0x2d6a381c5f70da6 0x7fc51947158a0e)) (q (w 0xebe1d784a88e2f 0x26a2358c2bb0d61 0x1c7e2f6890d004a 0x2802390c62d128d) (w 0x12142a24725810e 0x20b402d85948e73 0x1b6a02dc83b1b82 0x98c54c459580ee))) (q (q (w 0x172c12380d884c7 0x193c38840d98b8e 0x110e2218a64848f 0xb8a327c5f71151) (w 0x24a36dc2d101ba 0xaac53880b50836 0xf4436a441b8472 0x1cfe1e883888dab)) (q (w 0x1d4619a86290fd6 0x16a3aac6271311 0xbfc02d475f939a 0x1dee19a805a8ecb) (w 0xc623c3c34f0e2d 0x310c702870101ca 0xbfe40282ff128a 0x2734102895d16ad))))) (q (q (q (q (w 0x16143684205900a 0x215a18cc001100a 0x1e0436982ff14d6 0x229c1dc82150dca) (w 0xbfe00088db0632 0x7dc4fb83b911b5 0x1b943c0810f05fe 0x3941cb43198002)) (q (w 0x161438185951642 0xa941058319114e 0x229a368c2ff0002 0x81402083191b0a) (w 0xbfc00088050da2 0x82410682048633 0x417f831910ae 0x17c1dc8b80840b))) (q (q (w 0x1b3c65683e485ff 0xc640dd88d08633 0x1e9417f88a7074e 0x1e0441086f316fe) (w 0x7dc38081dd0dca 0x1b7c46d8041009e 0x27344ae82cd15ca 0x37543cf42ff900a)) (q (w 0x68c18cc8570f92 0x20144e68ae505fe 0x215c5bf87a5059a 0xc6217fc6e50f02) (w 0xc04080810914da 0x87218cc857059a 0xbf445346d196a6 0x1b943c0882100be)))) (q (q (q (w 0x1b460fb86d08da7 0x1d62369c6d30dbd 0x14c02c86d31826 0x1e0441081dd0da2) (w 0xa0410786f30dca 0x3945ab405984ee 0x1b4402c82e48da3 0x1f2202cc2cd041e)) (q (w 0x16418c420f8346 0x215c37982ff06c6 0xcc50f405991da 0x4ec59986d105ca) (w 0x1b42019c8c5059a 0xcc18386710646 0x164462848b0c02 0x248a019c857059a))) (q (q (w 0x1f2404a848114ee 0x68c02988a70eb2 0x240c5f28c1d036e 0x201408781bb11a2) (w 0x5a43e440598692 0x6ec0d188a711a2 0x336217fc14700be 0x20141b38923139a)) (q (w 0x1e943728781041e 0x68c59a431981ee 0x248c3e486e50f02 0xc8e40282e313d2) (w 0xc8a369c90305fd 0x19ac00743198632 0x30e43e4892308a2 0x32c3698101020e)))))))) (q (q (q (q (q (q (q (w 0xd243728781100a 0x27340f882e88647 0x2014335c3671246 0xc8c0d187018f92) (w 0x1f22191c6e50f02 0xba40f88923035e 0x1e9422780f711a2 0x1e044028323166a)) (q (w 0x19ac50743238dca 0x1643d24703900a 0x12c438180cb01ee 0x43c178869b0db2) (w 0x1b943c08323118a 0x2bac38040598692 0x25e41a486e50f02 0x17bc2f880590da2))) (q (q (w 0x1bcc41083190bca 0x40c5df40598066 0x344c179824506aa 0x236c02f81ff08ba) (w 0x99c6358581114e 0xba46878a3b0846 0x7cc1d882df0156 0x1c7434e867d09a6)) (q (w 0xb4436f80170c06 0x224c47285ef0be2 0x5e36886e50f02 0x2d4c22e41038212) (w 0x229c179c8db04cf 0x1e0408186df05fa 0x5c17281dd0dca 0x1b4441080330de6)))) (q (q (q (w 0x354069800e802f 0x1e040b4820e81a7 0x35622787a50dca 0x682081cb3905fd) (w 0x41c3e480a10a56 0x28ec06581030202 0x99c0ee82e105ca 0x179446d80d5114e)) (q (w 0xcc37287811042 0x113c3d280590de6 0xd6c36940a1802e 0x312c3e480cb020e) (w 0x28463480d30a56 0x1e04410844f0f4a 0x122c00b80330dca 0x3dc0dd87a48143))) (q (q (w 0x356372878111a2 0x1e0417481dd05e5 0x6ec59a41038dca 0x35464c88a70206) (w 0x1e0441080a111a2 0x28601986f30dca 0x1b943c086f30305 0x1e0436688da81ab)) (q (w 0x28446280d50dca 0x18f414741038066 0xd5406680d10a3a 0x1c241788c1d0962) (w 0x1c6434e866311f2 0x180c1db871d0e22 0x23943e4817711d6 0x17c08788051126))))) (q (q (q (q (w 0x229c0d186e50f02 0x1bcc41080d50206 0x2844628017006e 0x5e37287810066) (w 0x23ac3ac867d0041 0x180c15c8ae90e3a 0x1b943c0880506fe 0xb8c17482cf03ba)) (q (w 0x5c59a87a501ee 0x5e379882100b2 0x23b201bcb2f0545 0x189c4c64059802e) (w 0x3362f1836e8143 0x196a068c4f31425 0x35657482b71246 0x26646a980df0ac9))) (q (q (w 0x13dc1d741038916 0x60e1668b0e82d3 0x6560ca8c2f0db9 0x1592107c06917e1) (w 0x99e107811d823a 0x1592147c3350e7d 0x144a151c0f501c6 0x17ec371410b8216)) (q (w 0xbce4828b22856f 0x9d217fc5270d91 0x9b42dd820304d2 0x39c5d2420386b2) (w 0x22ca136c1db05ea 0x159213ac001003a 0xc665ea8c4d0dd2 0x15a2191cbfb0ac9)))) (q (q (q (w 0xdbe474835584ea 0x15a419a862b04d9 0x167402d836f1182 0x2302136c8e91146) (w 0xf0c1f1435586aa 0xebe1aa88e886df 0x17d45d28c9f11d5 0x159449e85310a5e)) (q (w 0x1b5a258c05b1756 0x3944ae8131066a 0xebc2db805b0962 0x9b447488a30b3a) (w 0x134e6188a1e8963 0xebc18c82f30ef9 0x233425887c51146 0x9b62ce805b04da))) (q (q (w 0x4cc2b28bab0b6d 0x3fc2d48b550276 0x228c02d88e906aa 0x23a42fc826d10a6) (w 0xd562fc805a84db 0x13e027804107c9 0xebe09d81330ac9 0x12c615f85870b29)) (q (w 0x176a19cc3391a0d 0x144e23f82570b82 0x14a4153810d0a1d 0x17044c883f507fe) (w 0xd8c1bc82610bb2 0x11fc316815b1af2 0xab41a543798c02 0xd2c31683868697)))))) (q (q (q (q (q (w 0x274c300862d06f2 0x12c400386010672 0x160428943398c5a 0xce41af83630572) (w 0x1dc215cc0070c5a 0x56c53d43398bee 0xd2c27b87208697 0xd8e1e68d0c86bf)) (q (w 0x11fc31681850a95 0x16041f54185800a 0x9b415c847f030a 0xae62fb8796830b) (w 0xc021bcc5f51955 0xd521f5c041007e 0xcc1aa44b1840a 0x56c17585f50962))) (q (q (w 0x56c26340338696 0xe4c1f140338066 0xd2e09d813304f2 0x3c009839107c5) (w 0x95c1a584ad09c6 0x11fc1b982578c02 0x11fc2c082568697 0xfc42928c4484af)) (q (w 0xa562458295080e 0x95c14a85810695 0x9b431680330c02 0x17dc4564033830a) (w 0x9b41af8032830b 0x16f2019c15b0b7a 0x225c2fc805b17d6 0x2dfc02d42578bee)))) (q (q (q (w 0xd2e5b4805a852b 0xd7e1b281af0f6d 0x1e543a4833b1709 0xd7c31481bb038a) (w 0x9b42de889b0ede 0x5a12bc2570066 0x5e46286e3040a 0x16a46138b3316a9)) (q (w 0x6ec3d28805059a 0x81602d85f5002e 0x17d41afc6e50f01 0x22aa102c05b040a) (w 0x81466b43738bee 0xcd405340338066 0x9b402d8033008e 0xff2019c5f904ae))) (q (q (w 0x1abc45d42058046 0xcd61ab88b884af 0x1121f8c01d1171 0x112258c6b50996) (w 0x9a289cc470d56 0x3cc579456981d6 0x39417345878f2e 0x3dc5cf459585a2)) (q (w 0x4740a7459d80b6 0x16ee48a8c88823b 0x22aa2dec12b0ac9 0x2b9402d43f187e2) (w 0x176e5fb85648b83 0x2ca2269c4d300b5 0x1234259463d824e 0xb8e171805a8967))))) (q (q (q (q (w 0x4765f98be90239 0x11cc2338bcf04dd 0x196e0048dfa84df 0x2962f8849d0149) (w 0x2d405782550125 0x1276007868a84ab 0x13be27f8bfd09de 0x122224ec0130939)) (q (w 0x143488189010a 0x217c00e88608313 0x196e007865a89ff 0x1a2e27885030939) (w 0xa5c14886650a99 0x1a6e5d387308d23 0x30bc26b80c10721 0x11cc24e40c18942))) (q (q (w 0x135e32889ee88e7 0x1aaa328c0e50ff1 0x6e469546c989f6 0x1eac0d6880a8d9b) (w 0x13c426a84a28da7 0x1ac45e344d58c0a 0x1b5e199805a8d63 0x194c379c9bb0941)) (q (w 0x8fe11f83cc8e03 0x1c0e0f8833105c1 0xccc167836114e5 0xd8634d8b108667) (w 0x53a21ac9bb0869 0x17d440f469b824e 0x1cfe2fb864a8e43 0x2b24258478b8bea)))) (q (q (q (w 0x192a3c8c5050112 0x1e2c40a479f8bea 0xe1c6e483828f4f 0xa9c0ed8ce48707) (w 0x205464f84f90c56 0x208424a881f0c96 0x210440a42a78e42 0x207c24a87210c96)) (q (w 0xbcc53087aa8f53 0x6ec40b47ad8ec6 0x141c3c482a70f5f 0x1ece39088210f52) (w 0x1ecc3b188291931 0x125440f864b102a 0xf043a247b38e42 0x2dcc40483a70f5a))) (q (q (w 0x20843d484f50f66 0x1c8432588150916 0xa9c40b8495103e 0xed45248818854f) (w 0x146c3d58127097a 0x180c38889870a22 0xf0640f85c303a6 0x14f426c880d06a9)) (q (w 0x1c6c375845b0782 0xa9c0e988110c06 0xd520e9c81f0b86 0x10c1ea43c19662) (w 0x110c04389ff015a 0x118e231828c87ab 0x207a26cc79f1029 0x71c3b1453d8b9e))))))) (q (q (q (q (q (q (w 0x326465a8949102e 0x12542fa88210bf2 0x1c42153c2a71016 0xa9c26c45bb8b76) (w 0x26642c642a7892a 0x113e227805a89b3 0x28207bc0f700b5 0x3a402d40a188f2)) (q (w 0xe6e04a839a81d3 0x172a168c2d100b5 0x92a23cc5b904d2 0x1b5409e424b8c52) (w 0xd522dcc01d0fce 0x743f38629051e 0x16c63886548b9f 0x743f386290bf2))) (q (q (w 0xee42b98a6a8c97 0x199c2dc83348dab 0x16e625586030e22 0x228439f8d110279) (w 0x43c30485b91166 0x180c3888667066a 0x4f6255801d115a 0x13fc6448561048d)) (q (w 0x29ac3888915027a 0x7445684ab0c06 0x2e4c1968354827b 0xcd431384dd056a) (w 0x13fa123c4ab0596 0x1a4c45982470c96 0x12ac456813d0ada 0xcba09ec01d0fce)))) (q (q (q (w 0x31744b98089176a 0x12143138b8f0a92 0x91e0b989190fce 0x1e5c2c3809513fd) (w 0xb2e23d84e8856b 0x1272197c0e113f9 0x5cc48c81450a12 0x22b21aac527048e)) (q (w 0x22a41aa88971346 0x91c45985110a56 0x211c36a88ac86ab 0x25040cf8771176e) (w 0xd04197818b012a 0x225c12387e700b6 0x22a445a86050902 0x15141658161138e))) (q (q (w 0x17e41aa81731232 0xcf402d4161916a 0x67e0f2805a8317 0x16a0f2c8f700b5) (w 0xb9402d424785c2 0x7be0f7805a85c3 0x16a172c30900b5 0xcc402d4309864a)) (q (w 0x3c6078805a864b 0x16a173c2e700b5 0xb5c07d42e985d2 0x3ce079805a81f7) (w 0x16a06ec0dd00b5 0x3b402d40e581ca 0x3e607c805a81db 0x16a0f4c1e900b5))))) (q (q (q (q (w 0xb7402d42cd859a 0xb3e167805a85bb 0x16a196c32d00b5 0x7c402d41eb83d6) (w 0x7ce0f9805a83e3 0x16a0fac2d703e9 0x24a402d432f8682 0xcf64be805a8663)) (q (w 0x16a1a0c9d900b5 0xcac02d435591ea 0x13a64e2805a8657 0x16a293caa700b5) (w 0x2a5402d45499512 0x16e6514805a8ac3 0x16a325c9e900b5 0x270402d466793ca))) (q (q (w 0x1cfe498805a8d27 0x16a3a2cab700b5 0x2a2c02d479f944e 0x1eb6549805a8f53) (w 0x16a3d9cb0b00b5 0x21dc02d47bf95fa 0x1f0e542805a8f83 0x16a3e8c87b00b5)) (q (w 0x2d5402d47d3901e 0x1f5e59b805a8fab 0x16a3eccb3d00b5 0x247402d42fd85fa) (w 0x1f7e5bb805a8fb7 0x16a3f1cb9d00b5 0x25dc02d47e597aa 0x1fbe612805a8fd3)))) (q (q (q (w 0x16a3f8cc5700b5 0x258402d47f39862 0x1fe6521805a8fef 0x16a3fdcc2700b5) (w 0x1dac02d46bf8d7e 0x1916322805a8ed7 0x16a3fec2d71219 0x203402d47ff9756)) (q (w 0x2036493805a900f 0x16a407c94300b5 0x318402d47538ea6 0x2066626805a9027) (w 0x16a40dcbe900b5 0x33b402d482395f6 0x209e5d4805a904b 0x16a415cd0f00b5))) (q (q (w 0x382402d482d9a46 0x20c6442805a905f 0x16a338c67100b5 0x361402d48339af6) (w 0x20de6cb805a906b 0x16a41cccc100b5 0x256c02d483b9b4a 0x210e6b7805a907b)) (q (w 0x16a426cd1100b5 0x2a8c02d484f97ae 0x216e6bb805a90b3 0x16a434cc8100b5) (w 0x371c02d487194be 0x21d6598805a90e7 0x16a32ec65d00b5 0x2be402d48779b16)))))) (q (q (q (q (q (w 0x21f6703805a90f7 0x16a440cbbb00b5 0xb5c08841d783ae 0x146616b85188223) (w 0x16a055c0ab00b5 0x5dc02d42df85be 0xe7e1cf805a82ef 0x37ba0ecc1d900b5)) (q (w 0xb5c1a2488385ae 0x221616b8dfe868b 0x16a20ac41500b5 0x257402d44998932) (w 0x139616b84e49113 0x16a2d4c5a900b5 0x169402d46578cae 0x108616b84208b4b))) (q (q (w 0x190a19fc33f00b5 0x15c02d464385ae 0x386070805a80af 0x16a1e3c2d7078d) (w 0x42402d417b82f6 0x187630e805a8213 0x16a389c71300b5 0x1bbc02d488d9b72)) (q (w 0x1b96372805a8ddf 0x16a28bc51700b5 0xb5c38f47158e2a 0x1fb63f6805a8e3f) (w 0x16a351c6a300b5 0x60c02d438f871e 0xc6618c805a8307 0x16a1afc35f00b5)))) (q (q (q (w 0x65402d428f851e 0x1d463a8805a832b 0x16a00bc01700b5 0x19ac02d40cd819a) (w 0x16562ca805a8cd7 0x16a368c6d100b5 0x1b6c02d45878b0e 0xb5e16b84488db7)) (q (w 0x16a224c6e100b5 0x47402d405980b2 0x296052805a823b 0x16a328c65100b5) (w 0xccc02d46e18e06 0x16e15a805a8667 0x230a15ac6551151 0x141424e47039bae))) (q (q (w 0x4fc4b6489389e6 0x151c2a68511089a 0x1f8424e413f8b6a 0x1eea073c62b01ce) (w 0x224244ac7b9003a 0x11ca457c06518b6 0xa0405a447388ce 0x5b2458c32b04ee)) (q (w 0x196421a416d899e 0xfe41fa85fb116a 0x233c27082249177 0x188c39786eb1176) (w 0x55e213815689c3 0x7cc07c8035094a 0x1d7a01ac4991122 0x108c2ad44278a46))))) (q (q (q (q (w 0xeb42f882dd094e 0xab45b0833685bb 0x90404983470e76 0x1914189815d02ca) (w 0x24e448880119d2 0x1cea0b2c1bb0f45 0xa5a189c4cd082e 0x22142ad43378c5a)) (q (w 0x128425485ed01de 0x156e0778a028a47 0x18da311c5b50b75 0x2fc64c46458bf2) (w 0x13dc27580130986 0x33c410240bf9082 0x122c1d38ac507ca 0x9b6136886a840b))) (q (q (w 0x138c29480ff0409 0x13ac07f849d08e6 0x32e405f884109ee 0x2fc1bc8658817f) (w 0x210427c84eb09ee 0x81609e83b2817f 0x180a1bcc13d112d 0x130e0ff85751a9a)) (q (w 0x29a397c77b05c5 0x22b2442c77b0fce 0x1dac0a748bb945e 0x1ee43f2820f04ce) (w 0xc64454420f9236 0x34ec173420f841e 0x29c353841d0bd6 0x1dec314895114fa)))) (q (q (q (w 0x10762b98602814f 0x782353c5a10d51 0xd5c000831f02b6 0x19a442b43578956) (w 0x22dc46887c9118a 0x1ec433481e08d53 0x26ea45ec15b10be 0x13e431581db0fc2)) (q (w 0x211c424883f1aa2 0x17e43ea48bd917a 0x22e43de884b0272 0x5a354c6a9117a) (w 0xd5c43784ab0bf2 0x7422a43578d52 0xd642fb835688ab 0xd461a4835106ba))) (q (q (w 0x354461c84ad1375 0x179417043578916 0x51c06582e086b3 0x12f418281010bf2) (w 0x12b615c87a286bb 0x2532354c5fd08a9 0x143c3f041df83be 0x1532287c3f507fe)) (q (w 0x155245eca5b1bca 0xe961d285a30b02 0x23122aac12b0299 0x177c48445a390ea) (w 0x20342028154917f 0xaac1bf48d381e2 0x19e438c8cb691ab 0x226402e857b0442))))))))) (q (q (q (q (q (q (q (q (w 0x1d442634679853a 0xba40ee86791182 0x168a33cc86101e2 0x25c46a841b0bea) (w 0x230c33c874d07a6 0xb3c3738241158a 0x22240f981f10be2 0x3c43f582e905c6)) (q (w 0x25e43088d3102a 0x23141e9c5f51185 0x25e43080970ef6 0x2e62c080b907d9) (w 0x18a41c182af14a9 0xcbc07482e2855f 0x102e168840a8707 0x1eec07886e7132a))) (q (q (w 0x7cc03684be8837 0x1d343dd81230836 0x22e404b81c9036a 0x1e643f580f1004e) (w 0x29fa013c097034e 0x22643a6857f0532 0x17c43738ac50246 0xb8c44481dd03e6)) (q (w 0x230c04b80f105d2 0x2654078814e812f 0x26540a7441b83e6 0x20ac30884c6897f) (w 0x1fb425f83b10156 0x230c04b841b0f5a 0x16c204bc7bb01e2 0x20ac41c82610c22)))) (q (q (q (w 0xb743f683b10156 0x9860f587ad05c2 0x1014130899502a1 0x25c40a87f1101a) (w 0x552013c02701e2 0x9c327409781d2 0x3ac56242619186 0xf0c326815485bb)) (q (w 0x258c03a83a707ca 0x3c40a8440581fe 0x122c20283cd009a 0x3fc03a83a707ca) (w 0x126c0a8441b92c6 0xf9424583cd009a 0x101407f8075074e 0x16ac322404d92c6))) (q (q (w 0x196c20d804d0842 0x17b41d382c5080a 0x1432026c963091a 0x10dc00442c5882e) (w 0x106421b865a879b 0xe9c2c2893707d2 0x3fc03a848d0bda 0xf32202c04d12c6)) (q (w 0x17b41f487fd134a 0x10642918596879b 0x12342f4865b0d16 0x108629186188837) (w 0x1d5c24dc1bf0f45 0x141c2fc84bf919e 0x1c12210c5e90842 0x1d5c14e85cd02f2))))) (q (q (q (q (w 0x207c46788e911b2 0x10842cc85f91186 0x15ac2c0841b08d6 0x122c1d38645079a) (w 0x134137844d00ea 0x10144b1848d01fe 0x5e628384be80eb 0xb140f281c910d9)) (q (w 0x5e63ab88cf02f2 0x9c00085f50a2d 0x105c32d846b02f2 0x13413780750fd2) (w 0x3fc2f8848d0916 0x2c5c24e402792c6 0xe9c36784f7179e 0x258c2b28069182a))) (q (q (w 0x2c5a026c0270752 0x17e42a4407588d6 0x18da0bcc3a7004e 0x11ac25f41e58d16) (w 0x1340bc854903ca 0xe9c01382dd182a 0xf941e181e4858b 0x15940348179058a)) (q (w 0xea41d3854912c6 0xe4a0bcc027182a 0x7961f683e300d2 0x9c1d489631121) (w 0x3c2788636858b 0x305420b8549058a 0xea42c081e508d2 0x3fc1d38963004e)))) (q (q (q (w 0x8fc63b417982f2 0x15242fc817883cb 0x1882013c3a7004e 0x5e6286839d0b42) (w 0x11a40bc84f10c89 0xe9c1f1841708fe 0x2ffc0bc423f8b02 0x32e42c083a7193e)) (q (w 0x8c38f8ac4858b 0x7d203bc3a700ee 0xb1431b41f5844e 0x175a162c5f9017e) (w 0x11046e6825d03ea 0x16843e58b8b005e 0xe9c3228bff10f2 0xb142fc823f0b02))) (q (q (w 0x7d4341863683eb 0x14320fac5f9074e 0x17b403583a50e4e 0x190c562887905ae) (w 0xe9c0fa8005078e 0x3ea0fac581004e 0x12a42f6848f0c82 0x9c1d381f50942)) (q (w 0x325400741f58b02 0x1ff41ca83a500d6 0x100435585ed091a 0x16041d380ff0942) (w 0x11a40e5423f83ea 0x123c32d87fd072a 0x72e2c083a701fe 0x976007846906dd)))))) (q (q (q (q (q (w 0x72c56280e31689 0x8fc28284f304ba 0x72e1d3858103ea 0x13cc0e580770171) (w 0x16041d381f5047e 0x97443e83fc80ef 0x2b1425985ed0cb6 0x160407f80f704e2)) (q (w 0x2e61d380770932 0xf8c250847f02f1 0xe4c1fb83fd072a 0x1dc24c858101fe) (w 0x2f20bcc0b9074e 0x1f6a0e5c25d08ea 0x5e20fac87d0bda 0x1dc0fa83a70396))) (q (q (w 0x6dc3a741798b02 0x72e1a981e50f36 0x1dfc0f2c1bb119d 0x9c0e5823f8f46) (w 0x2ffc36783ff0172 0x31a405e8483099e 0x16040fa84030bc2 0x1284266849901fe)) (q (w 0x5e424683a700ee 0x976013823e8397 0x66c6808c770e9d 0x2e4013825d06a6) (w 0x120c2678bff0d9e 0x123405e84a1099a 0x72c1f4803d007e 0x16040fa81790806)))) (q (q (q (w 0xe9c03b849901fe 0x21bc0e187588397 0x8fc2fa805906be 0x120c0e589a903d6) (w 0x1b3c5ff8403017a 0x126405c81f502f2 0x9c1d380ff00ee 0x123432d40598b02)) (q (w 0xcd466b4077891e 0x5e603588348173 0x72e3078a2d0d25 0x51424e85090c61) (w 0x1f1c36784fb0852 0x6b446787a30eae 0x21b40e381b90386 0x7d6013877f00b2))) (q (q (w 0x1d400783bd0a6d 0x1c8c2e4425d80ca 0x1d5c010829d03ba 0x1cb433e870904ba) (w 0x207c2da8a2f0e62 0x17b42b5858511b2 0x144444884a1017a 0x132436184fb0d92)) (q (w 0x11cc05f88e9074e 0x1dfc02c88cf0d9e 0xed42cd40bd804e 0x2d41f288550516) (w 0x19446c881f0d2e 0x5e42d2804f012a 0xe9c07f80fb1122 0x238444788e9004e))))) (q (q (q (q (w 0x2fc46186cf08e6 0x141b1404f80b2 0x17b42478dab009e 0x15140a285e30be2) (w 0x2fc1d384a10952 0x16446786cf08e6 0x7d41b881ab11da 0x6dc3ab81a30f8e)) (q (w 0x9c3bf80bd0f46 0x2b142728156809f 0xd401480af057a 0xe9c0028071178e) (w 0x11cc0fa83710356 0x196404e80590d9e 0x6dc3ab88cf009e 0x2f43d181a30f8e))) (q (q (w 0x3192014c0270efe 0x9540328565142a 0x19646d5809d0052 0x1f1c3ab804f09ee) (w 0x2f43d181a3036e 0x16446786cf08e6 0x3192014c0270efe 0x19403a403581c6)) (q (w 0x10fc45783e4809f 0x11ac04e8ab101aa 0x144c1de807680e3 0xd403888930942) (w 0x16447483a701fe 0x1f1c0e2875703ea 0xa40dd87a3035e 0x1092014c0270efe)))) (q (q (q (w 0x1d7c21382ab0136 0x1c62d48300806b 0x159203ac3af0fa9 0x16464c87ff01ca) (w 0x2f602c8b3a815f 0x17e42fa86bf0a2d 0x38e05f8b3a81ab 0x2c940a2c73905dd)) (q (w 0x5a42fc80f882af 0x202409d81330d8a 0x14a43d58ce511e6 0x1c4448a85110a56) (w 0x202a0b4c0e30c06 0x194c3c483370372 0xbbc0a284850992 0x32c26c4145817e))) (q (q (w 0x1c743318101028a 0x3543b180e30c06 0x55a0a2c1690916 0x4040a284eb0a4a) (w 0x180c38e86630916 0x2fc06a876301c6 0xf5c2268544828b 0x20440abc4a10732)) (q (w 0x5a427c858c82d3 0x1ae424584bd076a 0x2fc07186030e36 0x14943804145828a) (w 0x51624581450a52 0x51440e80e309bd 0x18ac390882082d3 0x5a428886d30a8e))))))) (q (q (q (q (q (q (w 0x5a606a87630322 0x3041cc81370ab1 0x30624585df0942 0x31a441384d5025d) (w 0x11ec24e80c1021a 0x1f341778a1b089a 0x194c05f88110916 0x55a060c52b0196)) (q (w 0x30408084bd076a 0x2fc408848b0a56 0x5a43d540c18ca6 0x1ae438e86630182) (w 0x1d8c07186030e36 0x128c329814501aa 0x1cf2060c48b0ca6 0x13e41cc8c190d6e))) (q (q (w 0x3042fa88211aa2 0x1c6c35c8145103a 0x3543b180e30c06 0x3063d380bf1022) (w 0x1ad206ac5051765 0x2082071c5070676 0x1eba086c5f50782 0x4be08687890182)) (q (w 0x30440b810d0c49 0x1244918198828b 0x31a42608c390a6a 0x37c0b788bf0256) (w 0x93c251823d1052 0x43424587cd0496 0x74c40e801b0fba 0x4bc3b181451016)))) (q (q (q (w 0x1e2c40a80c1102e 0x58a00dc5f51042 0xed44af40498a62 0x1eac093863d029a) (w 0x193450f83990352 0x6c27a8049186e 0x2cec301871b0d72 0x4343c4812f0ec6)) (q (w 0x30440b87cd1022 0x17d4410878b102a 0xd0200dc81f054e 0x6c29e404983e2) (w 0x214079818e8037 0x43622d86848183 0x11e2097c0610aa9 0x1c643848711122a))) (q (q (w 0x150c0b581cc828b 0x155a0abc5e90976 0x7cc1734163969e 0x5ae303833282d3) (w 0x16b40f88adf0c29 0x5be3bd80ff1246 0x22b409f856d1169 0x22542cc835b0c56)) (q (w 0x11cc30282490c26 0xdc44a3854d04da 0x9c17683cf0c56 0x5e62e788b4827f) (w 0x45c0bc842d04d9 0x152c44a851106b6 0x4fc332846717a6 0xdc401388a9115a))))) (q (q (q (q (w 0x4fe17683cf0c56 0x1dcc30b80010efd 0xb643b8413f827e 0x4fc02880bf02f3) (w 0x16ac17a80a8827f 0x5243bd418f8c56 0x6ae31582f48293 0x2a427e81490c35)) (q (w 0x18ac05f818f0356 0x4fc09e864e8153 0x2a6054863f0152 0x18ac3bd83a71a39) (w 0x146209ec0a909f2 0x9cc07d41498d9e 0x123c1378de918ea 0x1b3c60481490bd2))) (q (q (w 0x13e409e80ff182a 0x18ac09f81430152 0x4543158dca8153 0x76c28c40fb8bf2) (w 0x18144dd8110827b 0x222c62785e70bd2 0x7433282890b42 0x1e8a088c0fb1186)) (q (w 0x362433787c70346 0x2d9431f413f9002 0x7433281110c56 0x1cea088c8c301f6) (w 0x2f2411941498a4a 0x220c3e785a70bb2 0xcec156873b078e 0x1a9c12781db1332)))) (q (q (q (w 0x379408a8d530916 0x3ec054862b1002 0x4462fc811100a2 0x23646d9813f0035) (w 0x230c05488a50efe 0x3ec315813d0bf2 0x287209ec5f9022a 0x144176866501fe)) (q (w 0x18fa09fc0fb027a 0x63e09e80510bf2 0x2ba44cc80df1b69 0x122412d849d00ee) (w 0x63c2a6855b0f9e 0x4fc194833b159e 0x4f402882ed0cca 0x18ac07d811101fe))) (q (q (w 0x3c415a40fb8152 0xbb40238657109e 0x1972088c0fb00a2 0x225c2bf801b0ad6) (w 0x51c06587c2827b 0x1f9c315801b00be 0x2ce44268771112e 0x1dec45a813d0222)) (q (w 0x1ee2065c0a901f6 0x1f9c06581070cae 0x32e08880fb0ee2 0x1fdc302877b01cd) (w 0x254407d862b09f2 0x13e407d877b0c56 0x14a40ab40cb8196 0x16ac24e40e78bbe)))))) (q (q (q (q (q (w 0x3ec3bd862b0c36 0xc34058817c827f 0x2400984070726 0x39c09f85a701a6) (w 0x1fdc30d85df0bd2 0x4443bd80a905d6 0x2a631581db01f6 0xba2058c2d10e5d)) (q (w 0x296c17b40d383d2 0x39e054862b0196 0x1dfc3d181b70ead 0x140408880cb0bee) (w 0x76c073849d052e 0x2a631580a909fa 0xfd45e5809f0481 0x2a417680ca813f))) (q (q (w 0x32e26182568153 0x2a400e834f03c1 0x19b433240cb8196 0x39e313888b14fa) (w 0xc6c0738d331165 0x6c12b86a506ee 0x180c38e87110196 0x4054801d03c2)) (q (w 0x2a400e81e1069e 0x3ee2b9825681cf 0xb2c05a80950ed5 0xa7c3a5885b187a) (w 0x9242fc88731166 0x31ec44a81010c2e 0x95c1dc834d1856 0xa2c38888f90002)))) (q (q (q (w 0x180c38e869d01ce 0x784065801b01f6 0x95a065c0a9003a 0x32c31388b304b2) (w 0x3ec30187110002 0x43c1ee40cb803a 0x12a43b680cc81cf 0x60c0788331085e)) (q (w 0x98c302861881f7 0x2b423d88f104b6 0x1704448410f816a 0x20046c9832b107a) (w 0x1f0209fcc6f059a 0x4fe09f8d9d01e6 0x6c03780631121 0x3d607a8462828f))) (q (q (w 0x12ac1a980010c2d 0x1d8425a85a882af 0x60e2fa877e82fb 0x211a0c7c8430035) (w 0x197c46141ab8bee 0x2a40ad884883a7 0x73e0e782f083c3 0x193c46141e98b6a)) (q (w 0x1fe2119cb9b03eb 0xe4436b830902da 0x1584403839f0fe6 0x2fea0b6c0f10d36) (w 0xec40b6423d81e2 0x9261308561047a 0x1b92125c2350035 0xba43bd825b99ba))))) (q (q (q (q (w 0x233a12ec0ed03e6 0x17d445a42638bee 0x9c624986e484df 0x1c076825d109e) (w 0x103437240078492 0x6a12ec0511032 0xa262bf82738fa6 0xdca14bc6d705d1)) (q (w 0x984124800704ba 0x984003825d119e 0x1d62d48074800f 0x22aa034c06903ad) (w 0x1b920ebc24904c6 0x9763bd82498bea 0x2a7a14fc1eb0035 0x18b4443854d0846))) (q (q (w 0x1f1c1ad84e111d2 0x17d445288550f46 0xab41c442a78ebe 0x2af451842ab8c5a) (w 0x23a418b829d08be 0x164a156c8a50036 0xe8c11042b58ad6 0x91c46c81dd03fe)) (q (w 0xa2c21182cf056a 0x149c1c4854d0482 0xab431688870556 0x1d5c42a87c706b6) (w 0xa9c00d806100a6 0x14ac2928529001e 0x3a40338cf10a22 0x2fec095815303a2)))) (q (q (q (w 0x3402886e90dca 0x75c02886e50bea 0xa5a003c261000e 0xb4417041d781d2) (w 0xa3a153c0dd052f 0x4bc0bd428f8c52 0x2c606e80b08557 0x176c156c1f30d45)) (q (w 0x11c14780b10ef6 0xb16074817a856b 0x4bc0a58ac71605 0x1c7433e82c50256) (w 0x225c45981dd081e 0x6c43a80e910e2 0x6fc3a542c58ef6 0xb1411e8797056a))) (q (q (w 0x1c2fa86e50bee 0x7cc17442c584c2 0x1dec162876b0aca 0x17dc2fa86e50162) (w 0x3c411e84d2858b 0x4f414782c485af 0x1b943bd82d7008e 0xc6209ec2610bea)) (q (w 0x98409e8047051e 0x11e2fb85f50dca 0x11c2fa88730dc9 0x159409586fc827b) (w 0xb16058877b01a6 0xb763cb81a90f71 0x34e06985bd18e5 0x34c07680690ac9)))))))) (q (q (q (q (q (q (q (w 0xb72034c0b10ef6 0x3a429c88130bee 0x1ea4306826481a7 0x3fc619819f0b5a) (w 0x1d944a2419f8ef6 0x1a416280d3033e 0x92407f85391026 0x1c1308047027a)) (q (w 0x1a60338564808f 0x7ac2c18b050469 0x200414740d3901a 0x78c0b88d16827b) (w 0x17c41678043098a 0xe0c155814b03e2 0x1e8c07481d710ee 0x224409585390352))) (q (q (w 0x4f447482ad0162 0xad43ab413d8f8e 0x11c13087a3037e 0x2de40634171800e) (w 0xf40d085311632 0x19ac6ac87c3082a 0x4ac09e817101d2 0x200400380b11122)) (q (w 0x2c60238261055a 0x2c437282d71535 0x5b2058c04704c2 0x1dec3728a9b047a) (w 0x4f640d8756818f 0x31c076869b1b51 0x98405886d70f46 0x2242003c047000e)))) (q (q (q (w 0x682023c1210256 0x109c358853319d2 0xc2436b80070956 0x1e7c317875f0136) (w 0x24a058c77b1002 0x11f42e8807705be 0x9c09180b108e2 0x34c2fd88b5129e)) (q (w 0x1d5c57f879f0c5e 0x200418489230a72 0x126a03bc77b11da 0x1de19280770dae) (w 0x24e4678da90f45 0xc8a058c69f11b1 0x211a063c6db055a 0x1b6c20640d38caa))) (q (q (w 0x75414786e517f6 0x5541748025018e 0x4862fb8702818f 0x50417e850f0a6d) (w 0x1b5c3bd80070956 0x5b631686870d02 0x5b40bb83ef19d1 0x1dec138416d8fca)) (q (w 0x53c0b6856505fa 0x5b65fd87e5018e 0x312c4dd846f11bd 0x1a0b8c713094a) (w 0xa140b8812101a6 0x30c3af8ae90f3e 0x1c25581410022 0x2fec06383090dae))))) (q (q (q (q (w 0x65c1c34011829e 0x4408e88030586 0x12ac0904011829e 0xe3c5fd80808187) (w 0xa0c137408182aa 0x1b9400880818102 0x1c0b680c70ef6 0x1b9404080068023)) (q (w 0x2060b680c70ef6 0x127208ec62d0239 0x1f442a88541013e 0x554389806d00c2) (w 0x20408e80c301a6 0x441be862d01fe 0xc2419286d7000e 0xe3c0344011818e))) (q (q (w 0x9ba034c155104a 0x198432340818186 0x9bc2fb883711d2 0x1c31680690102) (w 0x44063877b0dca 0x30c4008d7e80d3 0x1c2fb8309064a 0x504412826e813f)) (q (w 0x12ac0ea82271596 0x24943af40c3864a 0x209404040d381fe 0x1b9400384ab0282) (w 0xe7c48b40818ef6 0xe1c04081911246 0x223406180d30452 0x1c5fd8155029e)))) (q (q (q (w 0x27c3bd86e5064a 0x46063801100d2 0x1ef43cd81a50e9d 0x245445d406998ee) (w 0x1de03b88ce8103 0x1da04fc283000d 0x31c3bd86e50bea 0x16444d40778022)) (q (w 0x97406340c39156 0x4406386d70126 0x1f94133401180ee 0x24e05e8cd280ef) (w 0x444178793029d 0x31c3bd86e50bea 0x2f60ad82488023 0x2f442381110491))) (q (q (w 0x2f600880f10bee 0x18fc37285fb129d 0x12ac00880f1017a 0x83c42340bd800e) (w 0x31e2e1801101e2 0x368c517827b00e1 0xa0c45580c70a2a 0x3b402285710b6a)) (q (w 0x4406e80f101d2 0x2f40038143077e 0x221412440458036 0x114136809f129e) (w 0xf3c00880f106e2 0x1160a183bf0892 0x255c2fa828f0dc9 0x50c1df894f0d3e)))))) (q (q (q (q (q (w 0x3c445580451296 0xa0c00380bd0022 0x19c00d4007800e 0x27c00388ac808b) (w 0x1f72003c01101e2 0x8c400d4011819e 0x140c278800e80cf 0x14c42978cfa813f)) (q (w 0x327c26a84e2817b 0x363a063c3c50916 0x15e446c40d386a2 0x82419541118ade) (w 0x4761668b010606 0x4860de81a70e6d 0xdd209ec13d1121 0x4a400a876d0866))) (q (q (w 0x69c3ae4141823e 0x16bc3ad416d8372 0x6b43ba416d82da 0x520b8c9af0f7a) (w 0x1e0a0cbc70f0382 0x1dd20cfc1c1036a 0x1ed20bac17514ea 0x3b406e8015034e)) (q (w 0x7562fb87b8834b 0x1ed40de806d0e6d 0x1b439a41d78f06 0x75c0d381b1002a) (w 0x53c5fd8155023e 0x18409084ac802b 0x3c40d28da302a6 0x17dc3a54015802a)))) (q (q (q (w 0x12b40de81218eae 0xfac1b5883b01e2 0x541b882cd00c2 0x1cea030c0151aaa) (w 0xfdc1fe84030bee 0xefc07680dd0ed6 0x35c460741a58286 0xb34274864b03ba)) (q (w 0x2b620ebc71d0cfa 0x5600a8061034a 0xb341f5864b1ae1 0x540748ad880c3) (w 0x54074814e834b 0x1f1c0d8813c83c7 0x5062fb8140827b 0xe3c09081b103a9))) (q (q (w 0x47c09e814100da 0x50c1df81e30252 0x5540d2801502e6 0x1ed200ac01501d2) (w 0x187a09ec70f036a 0x47c09e881b195e 0x47e00a81250252 0x3f43a781bd0f35)) (q (w 0x941ac874510d2 0xefc076814b00da 0x9608f80150286 0x334030823b0e1d) (w 0x50c1df80e90296 0xa240eb840e819b 0xefc030870f00a6 0x226c467801b0286))))) (q (q (q (q (w 0x1d3c0a58c3d00f6 0x94066879b037a 0x14e00a8371023e 0x374030cbf3032d) (w 0x1e6c0de874f00a6 0x541b887bd019a 0x3f2029c025023e 0x3a406e819f00c2)) (q (w 0x14c0a78025002a 0x20c412d4025823e 0x940d381b50f36 0x113c19c4015802a) (w 0x6440b881570ee6 0x752012c1ad002a 0x942fa87c910ea 0x2d3c09a8be6804b))) (q (q (w 0x2824253835906d6 0x13ec07b81d90fbe 0x14e2f18173059a 0x94029833d14f5) (w 0x1ee2fb858680c3 0x55c3b940cd826a 0x5fc23d8adc81db 0x10435e8199001e)) (q (w 0x178c2ef82ff05f6 0xb2c02d40fd812a 0x62c41685f712e2 0x3f41808d7106d2) (w 0x3b400681c30242 0x14c03080cd00f6 0x177c2f1860105fe 0x14e0128173002a)))) (q (q (q (w 0x4842fb816114f5 0x5407681c3004a 0x2b451c821c80b7 0xe5438e802b0cfa) (w 0xa0413b84a70c06 0x3024049808303ee 0x4741818b4f0036 0xb8c1b581dd026a)) (q (w 0x1f7c50482e106aa 0x16c27d80f703b2 0x5cc00a82cd01da 0x35c2015c053004a) (w 0x1a54172805b8fde 0x94029802b0272 0x1ccc0e3874e804b 0x70c0e487748057))) (q (q (w 0xaec31a85b880a7 0x1c2c2fa89cb06be 0x71c1b94061859a 0x1f7c0f7808700c2) (w 0x1a5417287451ae2 0xb3430081390f7e 0x14c015817106e2 0x2e2015c015004a)) (q (w 0x5401580ed038e 0x5470d8025804a 0x120427781888057 0x2f1c356846f08f6) (w 0x14e04d80f3010a 0x18616687fb1b39 0x1ee3e381ad0efd 0x186012801500c2))))))) (q (q (q (q (w 0x1dfc01281c30ead 0x1dfa041c025002a 0x2b72049c025002a 0x275c1f58dab0112) (w 0x200404a87251ae2 0x22439d409b890a 0x178c10882ff176a 0xc0435e813f0bbe)) (q (w 0x2b604d848505ca 0xcac0f7883d1121 0x2b4066c36b1ae2 0x33204dc8010136) (w 0x14c44840ad9002 0x178c1088c1f0476 0x2b41728301027e 0x203a029c09b01c2))) (q (q (w 0xc041f580fd1162 0x162c478805b05ca 0x1f1c4008053012a 0x1840418093035a) (w 0x1dfa012c0250056 0xd02015c7a30372 0x35d404580b312e2 0x2c18a819b0a5a)) (q (w 0xda40068d71026a 0x9446fc400b812a 0x9540208307105a 0x14166800b07f2) (w 0x2540068d71026a 0x32dc6998710800b 0x121424087a10f2a 0x94c12f80b28017)))) (q (q (q (w 0x1e7404a800b000a 0xd240ba81b90d9a 0x940b6800d1ae2 0x2b343254005802a) (w 0xb3400280ed0cd2 0x5b40068d7102ea 0x940158015004a 0x17d40464005802a)) (q (w 0x6e43ce87990bee 0xb94300802b01da 0x940b68135000a 0x415c4005802a) (w 0x4e4172400b8f32 0x17d43d2800b0c02 0x6e400a802502da 0x14e33482b8801b))) (q (q (w 0xae400587e30ccd 0xb340dc800d00a6 0x940ba816d06e2 0x122002c005002a) (w 0x35c42fa835f0d26 0x180409c874505ca 0x5b400283bf01da 0x940158015004a)) (w 0x5802a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,54500457405776322641773450942004379652),(2,12281454644),(3,12953264180),(4,119860593524869),(5,1139528363938881564),(7,119860593524871),(8,9335137989218047819840),(9,119860593524883),(11,9298122889581065871412),(12,25388475337673277540737030),(13,1376296),(14,16979255381),(16,89464680084040120937947153),(19,14295834777),(20,14295834744),(21,85772108496961),(22,116561655931021),(24,8560307180278673342613),(25,869295341517537352),(26,4482927563801006277222981738569780),(27,51509856729003732233087007804929392656),(28,99135717629532080812924953),(29,7464738912278951523074799208570897),(34,84121834545192),(35,968358042658701432),(38,1080987619922878617),(39,932355636938809479),(40,1139534415212847257),(43,959348643239198744),(44,16174981321),(51,1044926384022028328),(52,123155906789520),(56,7121267462454033694772),(58,72543482146124789858730036),(59,8855342466327129546804),(61,86871620124737),(62,51681207705622),(64,1860103201920630868),(71,210014774894654),(72,15089945617330784911409),(75,86321931550772),(79,1139532216055480455),(80,1139543211977195725),(81,8301967165713808564359),(82,8744716073670656098356),(83,76473450376138058185850932),(84,139103321989175),(85,1062973771168653364),(87,968391031362994228),(88,540494084201701449),(92,123159664599136),(93,8080633258427125235852),(94,8265145765949974241376),(95,123709488275657),(96,8117414155483543019572),(97,1085490661941739592),(98,1491011),(99,76472749413385053704609954),(101,76472860089295311148228663),(103,1157564208629350464),(104,8080633274370178130068),(105,14093870985195928944687),(106,7859236316688510255249),(107,36271353648642479012372521),(108,500914421684389411279827512961182669799440),(109,13577884560991651110985),(110,84122639949876),(113,9335011874131072393349),(114,117107988783156),(115,3800421132488285806617),(116,86321931657268),(120,117108257234996),(122,968391031698727045),(123,117108525670452),(124,117107988668468),(125,66498779256571749519794228),(127,163),(129,76473413541208803838730374),(130,7674638255618497020039),(132,117109934825524),(133,2150175607069490846926199471661060),(134,111225640025578960065405001),(135,42041399453605601884095902070009266296),(136,7584161865),(138,14228062261),(141,7181353014),(145,716156463324733575),(151,968358042457481351),(162,1697919188905623599),(163,657605269384003624),(164,8302039254097527931000),(171,83571004596248),(172,9335065931074389057742),(173,139103321989303),(177,8707908162162493898886),(178,85769960824857),(179,111225344864155832655675433),(180,846774596413726772),(181,9334921798840124416052),(183,77380587390649206870106164),(186,123155772538945),(187,8892344059557907259444),(188,14228324376),(189,846758102799622196),(190,869299743725125656),(193,10201571352),(194,14228070502),(195,16912416853),(199,103366374359080),(201,8191322758108935544991),(202,66498779337641488735010868),(213,116560447348790),(217,1612350795918532681),(229,42041724011790268927789950927698673716),(230,981899631423717575),(231,60477300727830),(232,118209782161543),(233,963836298539024457),(237,1153060607929049303),(239,89464532510094128935411720),(240,1139534415145738326),(242,123153355612185),(244,508963386902896662),(248,11611185204),(249,11074052148),(250,14363033686),(252,4888615376302194322882468875739272),(254,936828446616649777),(257,15681453008141989371951),(258,64080484575676366804410393),(259,12214509622),(265,100067437764742),(266,1135017065582633065),(267,257513593355211053671976845329),(268,8855337975369738035254),(269,127558517137613),(273,65977744695337),(274,12987016787982040137801),(281,1139543211977130070),(283,1769972931565568044),(287,123155772539000),(288,102266259734690),(291,103366039732276),(293,1044931881580167208),(294,99136086636478846428848196),(295,9335137989766461898914),(299,139102583201894),(300,1860048775423909961),(304,117658012532788),(305,15033172053),(308,25635987503),(309,1013428127148482695),(310,131948912115776),(313,81373725884456),(314,1139542655241158743),(316,7932987261437885997188),(321,712789),(323,544751954487240799467821211788),(326,990910129816895621),(328,76472860107361394892087380),(329,116558031536260),(330,959372835784204340),(331,90169886793780),(335,11073388584),(337,1080981019094589574),(339,90170222338100),(343,1139543209829220511),(347,16913170517),(348,116558702518300),(355,77380144848943670346965168),(356,968380035039117471),(358,12282388532),(359,12550823988),(360,12013690932),(364,10201243672),(367,127557644099636),(368,97867541938228),(370,1107989974219931700),(371,846774597487591476),(372,103365100077108),(377,53330005188633),(384,104465886920854),(386,122060220711091),(389,7932969247040450379935),(390,74357129229031411410845828),(391,4169428083101386858537),(392,105016045478050),(393,1004424226965930104),(398,954843394345042041),(399,1139528367697477686),(402,106115557072948),(403,954846144130785364),(406,139100906020916),(407,139100905775156),(408,990909030103982132),(410,1139533865389334624),(412,116558434082840),(415,1139508573870653492),(418,623988277804234892915739033653),(421,633901773896662832674883518516),(427,9335160510514854535318),(428,135800693096500),(430,693313525315793320452106166280),(431,138546787024920),(432,495449289015943193),(438,67102467358087024028598414),(441,123159530381408),(444,626461737411345919634829664281),(445,734167012603887703),(453,118211795427461),(454,549710363957796167558068674705),(456,887298196832829572),(458,950348591616016516),(459,124804368744580),(461,549703412597462411641160343687),(464,13577312604388663361577),(469,77379554481075717401731192),(471,1080982120351064196),(473,138552693170260),(475,4169432582853663203336),(477,7933059328379182063750),(479,1335320),(484,139103321694310),(485,117661167575174),(488,1139543209829343394),(489,14362320982),(490,7379593942578301739153),(493,1153045214363558047),(495,477898356109135971996419629198),(496,131954818097257),(499,124828343131201107447701574),(501,104465886683271),(504,1139533865390080096),(505,15053020595190753755202),(507,923326993851793540),(509,188570405363750),(510,932334193106534532),(513,986377388634980484),(515,119860593524899),(517,64381166666242057993084980),(518,80273342496893),(519,206716306792489),(521,1049455825259896980),(526,206716307038281),(527,210014103363639),(533,118211795386501),(536,508963387104223273),(538,990911779219087566),(541,1153045214095057055),(542,932341889620869256),(545,13423403151),(547,1153045214363574485),(549,72846562295392469364818062),(551,1013428127953821748),(552,1108005919286091926),(553,131406069620886),(554,8322211925),(556,72845455396146612872118417),(558,89464311009554755215458329),(562,231451358846998),(585,1736829),(587,1153054010859233485),(590,131956026753228),(599,1004420928699408543),(600,544757999522153730336105742449),(606,122060220711062),(613,8117526762517597233299),(616,5645361291824506896504),(619,262470492258846274375257702404),(621,1135030266232430748),(622,1139543211977023664),(627,1860043277463117897),(628,100616321007668),(639,1139528367697559616),(645,968391028141875336),(671,8117454704923425013893),(676,959382182505422900),(679,8264681839106483478601),(680,123709353992340),(685,120960574496901),(687,999917328803684502),(688,968391031027605556),(690,131951194325124),(691,4464440867097980248089),(692,1013427025019642009),(707,7822090597270244720668),(708,16107044949),(712,1139514613868953628),(714,959370085729984564),(718,959372834509135924),(719,1639378441399271468),(724,869299743725207604),(731,131955623403632),(733,207265324343351),(761,76473450380641657678979229),(773,116561118437440),(782,1139534963693428788),(785,1697919188838391863),(795,16912416821),(796,1396146123605008409),(797,1751958533056086060),(798,968387732626989209),(799,139102583947384),(804,31435871731111196889497625),(806,7859245309593845407878),(807,117661972242518),(808,117108995416116),(817,3547417),(824,1107986123714625588),(825,1157564208629153856),(827,3449129),(829,1139532212699037724),(830,3547433),(831,1135039055815188585),(836,14942340130748496445506),(837,1139542661952872654),(840,77380587521267341569695828),(841,1139514621251829812),(843,74356059173768746019111074),(844,14228652096),(845,118208171548820),(846,3547447),(852,5839167541),(855,139096341921879),(860,3514697),(861,8191286718314182787217),(863,9335065929424986906676),(864,4169432591648615227433),(867,900800198816596040),(869,12987016787981905879113),(872,9298118361792853803060),(874,4464575984432985858073),(875,106115556941876),(876,3514711),(878,864771401797632064),(879,1134987379439861884),(880,106114818875444),(881,16913170556),(882,138548733771828),(883,963850593599782998),(885,3514721),(886,819735405523927094),(887,968374536339898420),(888,3449191),(889,990911779084845262),(891,4169432591648816554025),(893,37480722203628425615786028),(895,80273342496870),(900,3481969),(901,684627416702812184),(902,62568921720526025079791752),(903,1008886589873487968),(905,1013430326977044532),(906,9335020892328060756020),(907,4058752127206357917737),(914,8892267487368790024334),(916,1139534964834541732),(925,119860593524856),(927,6936800013468721676340),(930,1107986125392363572),(931,1085491218744549509),(937,1139543211976663092),(938,9335137999664684212432),(943,869298643609600052),(957,139101174472756),(962,835669),(963,4058752127206559244329),(968,4320660857819920334203549620772977),(980,124807187562548),(982,124805576818740),(985,1139527817807241268),(986,711649014467035166),(991,968361341596360756),(997,1139532216055480440),(999,1153060607123661005),(1000,66498779121447266145042484),(1003,1139516820878950452),(1004,1139516820879081524),(1008,140752589652175),(1009,959348643239198748),(1014,116009483796532),(1018,508963939410231334),(1027,990910129816936500),(1037,84122371399732),(1041,1153060607123234868),(1043,7859209280796557885492),(1046,135802303840308),(1048,1139511321576022068),(1049,67706967008232606685118516),(1056,120960709206217),(1064,7010605008561659625614),(1068,8892344059559316570164),(1080,1139500876215558196),(1082,139102516387892),(1085,139098758209588),(1087,9445818456959444811983),(1088,584376011005927966967048994868),(1096,80273342496888),(1104,508963386433019926),(1118,77380587593328783898837112),(1125,9076667379610442629270),(1143,1540287703718486089),(1144,1013429776952729720),(1151,31133308234815862091358230),(1155,210014305050686),(1156,1153060609606951132),(1159,138003474981012),(1160,9445872506202152935572),(1162,3383679),(1165,5838921759),(1168,1153060609405583580),(1169,869299742987010207),(1178,1139543212044132548),(1192,1153060609002799292),(1193,1153060608666992819),(1204,9445872508951737106596),(1210,9076766473647195152519),(1219,3383655),(1221,1008928926910234782),(1225,968358042658701342),(1228,1139534415078768788),(1233,508963389050642505),(1235,4543789646985258791548028705710216),(1240,3449175),(1241,12885598272),(1243,3449161),(1245,119861063303365),(1246,51681207705638),(1247,900803498021822473),(1249,13614165527149926465544),(1251,1139531116677685405),(1259,549700692145365843257385468049),(1261,99136086609449551411879944),(1262,99136086609449551411879961),(1269,71333560125763489279221905),(1272,8892267488468435869832),(1273,864776896872185881),(1274,105563586043929),(1284,959367336615452819),(1288,9335052420825128099997),(1291,1108007568553975958),(1292,227059285286982),(1293,1013430876867526815),(1296,99139185734528572896911368),(1297,89464347903039054343880729),(1301,99136086640974748803276808),(1304,34156213156235533949059120),(1305,495453140528119846),(1307,968374535333118072),(1314,34155954762190968970354713),(1319,3837386676580274069545),(1325,1153054010859249871),(1331,117112150016197),(1332,1139543209829392546),(1340,109959283810345),(1341,16913170553),(1342,1153060609606951100),(1344,131955623321684),(1345,45944641940083268456448024),(1357,14228103288),(1365,108202919607636519171989542),(1366,86869472370743),(1370,1108003720128938134),(1377,8855121781692070961176),(1383,1139516821281816738),(1395,99136086640987943144554504),(1396,869296994543485073),(1398,13208364209916567019561),(1399,13208377720715449131049),(1402,1139540462862303411),(1407,869296994543140880),(1420,1004420928095117432),(1423,7674750854955835465861),(1427,1153027620096835647),(1429,968361341193584760),(1433,9298127387684947132540),(1440,999917329071923353),(1442,80273342496821),(1445,990910129817288852),(1446,99135754491495030974652441),(1447,108312969494662),(1456,8892262985418564313228),(1462,9445602263833748308143),(1466,10921224649951181832200),(1470,7933018794881413316728),(1474,9445818439365111021713),(1475,122060220317767),(1476,122060219670551),(1478,436879402975092761),(1480,8892262976071775912072),(1481,1153060609002537147),(1483,12618036865012607426579),(1485,139104395993301),(1500,6493970066010503446663),(1507,936845489248256133),(1517,1139534415078654100),(1530,118207768756359),(1535,139102919499972),(1536,1139548159443697837),(1538,77380144857966263838302384),(1539,707149264204210309),(1547,34155954825245761330159633),(1548,99136086640974748669124625),(1557,1540287703248609302),(1558,1540278906014588953),(1559,120960574963845),(1563,999917328669024391),(1564,1108003719927685270),(1565,436896996973273110),(1573,117112082899092),(1577,1261089810957910024),(1578,1720437186975244343),(1583,79172890796061),(1587,111225344864159680946511889),(1588,1108007568553951367),(1595,86871888756833),(1596,9335178530960543547549),(1598,1108007568822427783),(1599,139102516822221),(1602,999917328669073543),(1604,210014103412791),(1605,1139543212446990500),(1609,170434436251703),(1612,118211795820692),(1613,210014103412795),(1614,67704310478912213662228521),(1615,1139528917520589001),(1616,74357129229057803783684231),(1617,8892253978219175354504),(1618,1139528917520195737),(1619,111225344837137533896237097),(1624,9445818463007429746864),(1625,9335137998564367016093),(1627,206716307120201),(1630,981897982155882520),(1633,131949516365897),(1648,900799098364567561),(1651,61147003104704681136571173945312116802),(1655,122060220457095),(1656,122060220211335),(1673,89464975227449398050234376),(1674,111225344864159681416372293),(1680,59243416400319521383055493),(1683,4464580496828169379881),(1689,227056735281214),(1691,99135754491495030840434713),(1703,13577312605488242360365),(1704,1139534415213011140),(1705,1139534415213011077),(1707,227056735281246),(1710,67102135271651103913197710),(1712,1860043277261791305),(1713,626464157218677831915835392145),(1715,1697913688730034217),(1716,1819512527936544812),(1720,860288145685758111),(1740,1157557610485874752),(1742,824246153117728888),(1748,86869472452637),(1749,1013432525396369528),(1751,752181411314696312),(1753,3800421132487614603289),(1755,85769960562713),(1757,105563586232345),(1769,135805256892580),(1782,34155954825245762470944776),(1785,99135754568056224505733137),(1792,6862963503626974257287),(1793,711634717661126679),(1800,13577348635934797389872),(1803,819740900598399001),(1806,85769960824897),(1808,89620667891809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612671 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3623f85810ea9 0x564248001063d 0x24d2012c207108d 0x15942d0858102c6) (w 0x14a42034049872e 0x2d3c1d6835d0a4a 0x16e20686de80a7 0x322c02d40498092)) (q (w 0x16e5a783970aca 0x1c741da866300a5 0x1bfc1cc841d0ace 0xefc2c1801b00be) (w 0x1594448839100b6 0x1bb2024c0490d8e 0xc72029c15b0152 0x1b9a024c8910092))) (q (q (w 0x1261c8804906f6 0x388436e867b1965 0x12438781c70376 0x20142d08293092a) (w 0xe441df81430aca 0xe02024c8910bea 0x159431480ff07a2 0x5ba02dc6df0ef6)) (q (w 0x180418640618c52 0x1ed429a82f30dda 0x15942fc805b00c2 0x3fc20183fd0092) (w 0x437380530e1e 0x100c1fe873b0dbe 0x1a029c0ff07ee 0xff40298cbd168a)))) (q (q (q (w 0x14e07f83f70806 0xe540248b450a91 0x439d405b81fe 0xff420183f70dbe) (w 0x71c385406181fe 0x1b746a8870f00b6 0x1b9c36f804900a6 0x1f8c2c3404980c2)) (q (w 0x16e2988c8480a7 0x2f2030c4390625 0xb3434b40838a56 0x2360ed86908117) (w 0x3ea01ac6d70069 0x15d43c34093800e 0x2b630881ca8137 0x6a05ec2b10035))) (q (q (w 0xa9400d40cd8566 0x3b615e801a81c3 0x6a079c2bf0035 0x161400d40fb8b06) (w 0x476160801a81fb 0x6a08fc2a90035 0x1fc00d407980f2 0x1ce039801a80ff)) (q (w 0x6a037c06f0035 0x1ac00d406380c6 0x486104801a80d7 0x6a094c20b0035) (w 0x7b400d413d83ce 0x506106801a827f 0x6a0a7c22d0035 0x8bc00d41618456))))) (q (q (q (q (w 0xee2e1803a8037 0xb92024c0490525 0x103402441638b52 0x2174013885e8093) (w 0x12ac065833482db 0x52629481488197 0x5be454852b0f71 0x22943ab8ce11455)) (q (w 0x416143810482e3 0x884100801f0005 0x26c433b8b971446 0x26dc01c805f0772) (w 0x144408089d68007 0x30b44778c2b10aa 0x2ca0b9c3b91002 0x12201ec0b7007a))) (q (q (w 0x2fd2059ca09020a 0x1e40a94105808a 0x6260ad876682ff 0x73a06fc0df0091) (w 0x6820c5c35b020e 0x65e25e81918886 0x31a461b809f1241 0x1114602409f8916)) (q (w 0x16841e8809f0a6a 0x6661d88560813f 0xfe01f80431569 0x10e125821300cd) (w 0x5740af8e010091 0x1bea0afc19d0342 0x15dc1d085cb08ae 0xa7c274419b8b6a)))) (q (q (q (w 0x233c25580b8833b 0x67e0318bb88173 0x22a0d0c437058d 0x22e192875f0242) (w 0x6964dd85051695 0x5820d6c0590429 0x1241a58129007e 0x91c07c85eb059e)) (q (w 0x1dec2ca882d05d2 0x1dec30a403f81e6 0x1c444c38aec8363 0x3c00980488397) (w 0x13f427680098012 0x4e294887e801f 0x73e054815b1089 0x217c054815b108d))) (q (q (w 0xa7c056896883ab 0x15720ebc0ff01f6 0x1220ecc0fb053e 0x220f1c74704d6) (w 0x296c00441e7892e 0x79a0f5c43b07b6 0x9920f3ca5b088e 0x7b609e8087019a)) (q (w 0x4f62d6813d0aad 0x7be02280731689 0x1bba06dc0db113d 0x22e2100c1410276) (w 0x2441f942078172 0x71c00287668123 0x22404c849c8413 0x127201ec03d016a)))))) (q (q (q (q (q (w 0x26601e847b08de 0x22105c1f71555 0x6243c0420d813a 0x7b62d681ec8313) (w 0x25a08fc11f0495 0x1dc0a9409780fe 0xbe4188816080ef 0x99420c848682a7)) (q (w 0x2de04380b7087a 0x83e3be85790edd 0x27aa018c7a90061 0x84619781f10b5a) (w 0x4ec1d7805302d1 0x2e1c4ee4053859a 0x84e3b888ab112e 0x159210ac1371941))) (q (q (w 0x22031c06300de 0x2240cf406f89e2 0x3d607a80090092 0x64a098c1310091) (w 0x3bc024419387aa 0x31dc03c850b02aa 0x122c0788c4a81df 0x1e0464f876e82ab)) (q (w 0x328c10680b48443 0x83607f82ae816b 0x328c05a84710011 0x116c65340b5823a) (w 0x1c942988d5c844f 0x3fc09c8471013a 0x16fc10d80088453 0x86e2ee85d50bce)))) (q (q (q (w 0x30bc58c80c716f9 0xa445240c7993e 0x122116c1110457 0x329470e422f851a) (w 0x8d61e488c68463 0x7b211dc34f1a65 0xbc05b41ed8686 0x67c0ae80630092)) (q (w 0xd0c11c8d63031a 0xbe07f8087019a 0x124429781930719 0x189c0f340b781fe) (w 0x286c4e38290819b 0x5760e1875700f6 0x220c6cca50229 0x189c05081db0026))) (q (q (w 0x189c24b88b48027 0x4e2ff80130292 0x149429481590229 0xa2c08787568143) (w 0x1a84382837718ce 0xd3c11d84430b6a 0x215425e88d9045a 0x354c452812b19e2)) (q (w 0x22d405f81031682 0x4c05088e90642 0x168410d40138f46 0x85402440a19212) (w 0x43e1b383848207 0x1d5a0acc1af0f8d 0xa8c1174193838a 0x248c38680f4833f))))) (q (q (q (q (w 0x271c0768063005e 0xbe07f833b0996 0xa8c024853f1695 0x3ec30280a081eb) (w 0x33c12780f31212 0x2b3c60040a181fe 0x17ac16981210482 0xd9409c82c90602)) (q (w 0x7943d141db81fe 0x3fc24580c683cb 0x2c6435d873a818f 0x86e4e383650272) (w 0x8be054815b10a9 0x8e629285290869 0x37a11dc22f0c6d 0x122c2518c2f020a))) (q (q (w 0x14431b40df916a 0x4dc017819280a3 0x1f1c06384cb01ea 0x23a446c85b506c2) (w 0xbe46785070676 0xbc42a81db02b1 0x8fc08a88cf0a0e 0x1f2a017c6370efe)) (q (w 0x28407d85a11962 0x2861b880cf01e6 0xba063c0ff14d1 0x1dfc4678159041a) (w 0x14142798008805f 0xbe017863681eb 0x21b20c9cb610e75 0x8f646781db838e)))) (q (q (q (w 0x1dfa124c0290229 0x2362017c02f047a 0x8f61bf83490d82 0xc2c059841915e9) (w 0x215410d87910112 0x2cac04a83df047a 0x1f1c3ab80e30962 0xcec28381af038a)) (q (w 0x22942be88cf0efe 0x23a431b80ff005e 0x21b408a8029047e 0xbe3bf88cf038e) (w 0x18dc07f85f302b1 0x1dfc467802f047e 0x233c3bf81c710da 0x2260d28008805f))) (q (q (w 0x8ec017c02f0229 0x3fc12040b390da 0x56607f892281c7 0x1a4a0d2c0ff0ebd) (w 0x3fc574421b81fe 0x8fe07f83fc847b 0x35c2120c0ff104d 0x3fc42c424f81fe)) (q (w 0x95607f89d684a3 0x17ca12dc0ff1ac5 0x3fc13c425d81fe 0x99e07f85a884bf) (w 0x1932137c0ff07a1 0x3fc3e8427181fe 0x5de07f817684ef 0xd2053c0ff014d))))))) (q (q (q (q (q (q (w 0x3fc2b4403581fe 0x1c607f807084f3 0x58a056c0ff0159 0x3fc049416381fe) (w 0x57e07f815e8127 0x54a03ac0ff00e9 0x3fc01f415381fe 0x27e07f809e807f)) (q (w 0x2ca045c0ff0115 0x57405940ff8056 0x17fc01785010efe 0x3ba017c63701fe) (w 0x41434582710d36 0x17fc01788b501be 0x270c0b340b3919e 0x37e2be85b503fe))) (q (q (w 0x30e4228868b0de5 0x12bc25040ef8916 0x122c31e84bd0d16 0x12e40c840ff824e) (w 0x16d438b834901fe 0x15f409380ef11b2 0xbc45a88a511d2 0xeea07fc8cf1b52)) (q (w 0x22d407f885503a2 0x1e8c05985ff005e 0x21b2059c2490c6e 0x4a028c02f00a2) (w 0x17fc45a801389f2 0xbc05985fd11da 0x834028c0b300a2 0x12f403085d88167)))) (q (q (q (w 0x11c0d0891108a6 0xe2c13785a104e2 0x31fc39d80b3013e 0x21b402880cf0022) (w 0x18dc01788b50916 0x79c08a40118bfe 0x21b400880510c5a 0xba028ce1d0023)) (q (w 0x45431b84950026 0x4602888cf0022 0x4e02e829d01bd 0x18dc017818d0021) (w 0x48c60388908023 0x14620f80d8805f 0x1760fd8269043d 0x30e204fc13701dd))) (q (q (w 0x952059c23f0256 0x2de29780b70576 0xf9a077c23b119d 0xee42da89870416) (w 0x41614188b481ff 0x230c117854f11b1 0xa431f41238022 0x23b4115863e8257)) (q (w 0x23b443681230022 0x5cc015412391d2 0x35a437a82430db2 0x230c47089070366) (w 0x34820aec77f0022 0x367415183b1027e 0x4d65048063026a 0x4d609a81ed04a9))))) (q (q (q (q (w 0x24460b815d0ead 0x1f1c09185b51936 0x268c28f86890a42 0x2364474877f114a) (w 0x223c47080111186 0x5c409a802a8123 0xee4048872b136e 0x8b407388550a22)) (q (w 0x14843e381230c7e 0x23a43bf88a51346 0x4446188ed11b2 0x95450c86748123) (w 0xe84015824303be 0xc3ab87070336 0x223c02f829b1bda 0x147c28883b908aa))) (q (q (w 0x18fc11680e710aa 0x22944d185210f8e 0x230c47688d90efe 0x23a409180910022) (w 0x1c1468a824c8007 0x115c37a89870d72 0xee42da80030ac6 0x2364452863f045a)) (q (w 0x4446188e911da 0xc008812a8007 0x268c115400391da 0x18fc46c80030a3a) (w 0x4446188e911da 0x9740f240038bfa 0x21b4001877f045e 0x11b41d540918c6e)))) (q (q (q (w 0x24408a412387ea 0x4ae08288c28123 0x2443e381af0efd 0x233a048c86d01de) (w 0x1dfc0488135838e 0x5760158090827f 0x125c6d58a110e75 0x1ec31384f90246)) (q (w 0xc476863f02ba 0x17f409f80110122 0x4402c863e8007 0x4405888c280f7) (w 0xa4048c8a511d2 0x48e00888ed0c7e 0x4431f80a110d9 0x230c47f88d88143))) (q (q (w 0x215209fc8a50022 0x230c28a813f018e 0x48c050807b0022 0x1ee2fe886d11da) (w 0x96a050c0b111d1 0x83431b413f934e 0x4446181170f8e 0x21b406388ec822f)) (q (w 0x24408b88550bfa 0x1ee124886d00f6 0xf62063c15902bd 0x1a3c35982db0032) (w 0x77446c83b91ac2 0x129c1cc80fb0036 0x2d413f844d091a 0x96c03c813f13e2)))))) (q (q (q (q (q (w 0x50c0e48757023a 0x40409184550a2a 0x141c61d81190226 0x1e8c476863f01d6) (w 0x246c3e388a50382 0x1ec00888c30a72 0x7243ab40198006 0x132c06881ef016a)) (q (w 0x141c09180190636 0x1e8c476863f01d6 0x230c48d87c70382 0x35c001807b0022) (w 0x4403d88c3114a 0x44476863f0052 0x70403d40198bfa 0x1b603684d08037))) (q (q (w 0x64a03ccb9101e9 0x2ec1a282bb1946 0x7e205ac00301d6 0x141c12d40bb86d6) (w 0xdc403c80b48227 0x254428407980f6 0x21c448824f01c6 0x2ec0898079010a)) (q (w 0x22d40758a0900da 0x1f1c3ab81250506 0x215400181b50392 0x14e400888c30032) (w 0x6c3d1807b0122 0x6e07780198492 0x1f843e788f10911 0xf6c31b84f90a9a)))) (q (q (q (w 0x233c3d181a70f8e 0x104467340798032 0x1514226824d0b8e 0x147428f86b30e0a) (w 0x4442da82590a22 0x182427c88d903a6 0x1aa445a80790c62 0x230c474888f114a)) (q (w 0x64467801106e2 0x233c026800280f3 0x2e6c31b404d8032 0x1aa413c88b480f7) (w 0x233c00188c300f2 0x6c43680110032 0x6403d88ce8007 0x22d2001c1150006))) (q (q (w 0x4446186a900f6 0x23b4026863e8037 0xe00180110bfa 0xc00c801b119d) (w 0x2ffc02780088007 0x6623580088023 0x6e48485e71915 0x7600e81d507e1)) (q (w 0xa026c0590edd 0x7c57340038bf2 0x95c46d404f80aa 0x56c046874080ab) (w 0x306203cc4950c56 0x1e66a880790732 0x239464480a910cd 0x218203dc58f0236))))) (q (q (q (q (w 0x2454069408583c2 0x75445b40878e22 0x21604288c4811b 0x171c2e4844d03f9) (w 0x2a40ad88528123 0x6240548780816b 0x354c12f83568177 0x25a2069c6011aa2)) (q (w 0x5442b40eb81f6 0x4cc16a88ca802b 0x140c03740ef8c02 0x236c11a879c80df) (w 0x21604288b88227 0x22b208ac08d1155 0x45e44e8055017e 0x6208cc5310d75))) (q (q (w 0xcc422401988ee 0x12bc081411b90ba 0x40e24589bb051a 0x47642e81cf1135) (w 0x23203dc07b1191 0xcd404285f70002 0x4960d6867e8247 0x2c7c02480650079)) (q (w 0x8cc46240198032 0x299c4cc403d840e 0x354004406597b6 0x1eb464540d181a2) (w 0x4ce001829f01f6 0x29e43c68d270f39 0xc3728ca50382 0x56e22c836c827f)))) (q (q (q (w 0x1ec423884af013a 0x37cc0d487431326 0x1e3c301871b0d72 0x4cc53c813f10ba) (w 0x554013800701e2 0x201c0378ca50332 0xc2b083990dca 0x9cc1ac80b282bb)) (q (w 0x66424580f1053e 0x327442540b38006 0x9c0ae8a7910c6 0x201c03780b30d7e) (w 0x57600180070dca 0x57e2da81cb0c05 0x4fc41f886b10ca 0x4fe001800714f2))) (q (q (w 0x233446385b50135 0x57409f88631096 0x2cc35f8027000e 0xc372880700de) (w 0x18040968670827f 0x4b600180f1027e 0x233c003823110d9 0x1b9409680030d7e)) (q (w 0x15fc693412d8006 0xc1978c78827f 0x57419780a482bb 0x413040a58006) (w 0x59e001812d0dca 0x2c446784f90661 0x4cc3f688a511d2 0xc01380f1053e)))))))) (q (q (q (q (q (q (q (w 0x9c06b88a48163 0x20c470e40b18162 0x230c00180b110aa 0x21540518aac8163) (w 0x156c13b8093014a 0x1945ed8999121e 0x3c4058820709f2 0x59c43680031186)) (q (w 0xc00386e5025a 0x8a405b808880cb 0x71c3c040898272 0x6e43d2409380ca) (w 0x1943c088c5089e 0x24e001809311a2 0x16445386d500a9 0x1943c080930956))) (q (q (w 0x16d42dd8602814b 0x23ac02a856d0163 0x15604984ab014a 0x12ac02a80050029) (w 0x12200ac0030126 0x92c02086d1052e 0x3ec07982df029e 0x262a020c003053e)) (q (w 0x136c6e98c6912ea 0x21041d380af01fa 0xc14f848b017e 0xd4368817a80ab) (w 0x65c50d8759026e 0x353c0ac844d08be 0xc29588a70486 0x384422b859e806b)))) (q (q (q (w 0x1be40db82a101b2 0xd411b863b0d1a 0x1f240dd88d1010e 0x1e042da818b083e) (w 0x245409287a511ca 0x32dc38c87090e22 0xa7c2ce8055114e 0x21bc02088eb118a)) (q (w 0xd60018065002a 0x215c300808b031d 0x5443788db006a 0xda01ac003118a) (w 0x7fc34e88e5038a 0x914388891500ba 0x19f402f8d1308ba 0x7aa01bc40f0e3a))) (q (q (w 0x1f2401b88d11b32 0x1a742e181ff0c72 0x49446d840f0e3a 0x543c08059114e) (w 0xde01a8065118a 0x236c475857b02bd 0x2cca01ac035006e 0x180416681630212)) (q (w 0x21bc462803510ae 0x5a01ac003002a 0xd400a886f0956 0x1ac1f440158006) (w 0xe9c05780fd078a 0x18a401f40178006 0x5740ba8769006b 0x168407d8c8b0bce))))) (q (q (q (q (w 0x43b9829f019a 0x2e242b140378006 0x1cac34e86f105e2 0x188c3bb403f8e62) (w 0x1063be8cb70ed2 0x51420f81bf01b1 0x1c2438889150b6a 0x1d6c3bb845b0e32)) (q (w 0xdc405d877510ea 0x1df41078cb70082 0x5c3b78779006e 0x19400a80010ee6) (w 0x15c0ce40378006 0x1dcc01b87670402 0xc00a800100ca 0x15624f82e6806f))) (q (q (w 0x30c0e3803510b9 0xdc14f8495019a 0xd60018017002a 0x228c1f080b11139) (w 0x27c0244057802e 0x20b417487b701f2 0x4743bd82f30b2a 0x5401a805710ba)) (q (w 0xc00b8037053e 0xc02a8618806b 0x16440dd886280ab 0x1dec0ae80cd02ea) (w 0x322c2f385ef00aa 0xa7c2d081d901f6 0x208c3cd40578006 0x1e7202ec0030c6a)))) (q (q (q (w 0x17422787a10c46 0xdc430181b9038e 0x19402b8cc30006 0x17601b8035002a) (w 0x14e431a882313e9 0x116c028406b8006 0x1e743d085b50406 0x36c43a81c50376)) (q (w 0x245438e869d002e 0x180c38c87090e22 0x31a2028c0031986 0x16d40c587bd0106) (w 0x20b4466848b118e 0x3e402487a90e52 0xa7c3bd859505d2 0x286a041c8630006))) (q (q (w 0x21c3d880d9089a 0x16d460c818b083e 0x3544432886b0732 0x1ec04184f90152) (w 0x1c4448a800100a2 0x1c64384871b0d72 0x19402b8cc30c06 0x17401b8035002a)) (q (w 0xc12f8744806b 0x1440ba883e80a3 0x57402a877b0436 0x17842f385ef0762) (w 0x168407d8c8b03b2 0x146001829f019a 0x67408480e50091 0x15600182cd0402)))))) (q (q (q (q (q (w 0x1e3202bc0030411 0x15c425844f0372 0x21d470b40578006 0x15c41f80791096) (w 0x86465b871b0d72 0x14402a884510a6 0x540328017006a 0xb9a00bc003006e)) (q (w 0x3dc19787b30be2 0xa7c0dc800b0006 0x6ec3cc400b8006 0x2c091803590ea) (w 0x5c01b80150002 0x146c518400b8006 0x1d7423085b506b6 0x16c56187330eee))) (q (q (w 0x1dd403780110af6 0x21041d380af0efa 0x1dbc0268221017e 0x5e001801500ca) (w 0x14c410a81310989 0x179c03780ab0342 0x1dec0d889510bbe 0x71c42e862904de)) (q (w 0x16406182f30f6e 0x122c24a80cd0b42 0x71439b40378006 0x2bc037801100b6) (w 0xc64f8841074e 0x15ec2ba88d6809b 0x1360d7804c80a3 0x1c5417385e50205)))) (q (q (q (w 0x16544e3850701ee 0x42c6ab40598006 0x17617580c51142 0x16403dc1bb0f29) (w 0x13417987b70ef6 0x4dc08c40838006 0x3dc3df819f01a2 0x1ec043c0030a0e)) (q (w 0x7c401081590e92 0x1dec3db808303ba 0x19f4026885d05e6 0x180c0e3871d04da) (w 0x86001803700a2 0x1bc008805b00d1 0x21041d380af01ee 0xc05f8c99193e))) (q (q (w 0x180c31181168023 0x44451889b023a 0x5c01b80510042 0x5e0058015092a) (w 0x21142e180050235 0xc00a80170022 0xde00180048043 0x1f5c026c0f900e9)) (q (w 0x2114010803710ba 0xc00a80170022 0x5645c289be8023 0x1d740ee81f1043a) (w 0x1d6c2f381a91102 0x208c4a88a7d12a6 0x4fc3b486290ef6 0xf3c2d0877703fe))))) (q (q (q (q (w 0x15fc301871d0cfa 0x2bbc3bb40178006 0x1df43018711130e 0xe0200bc57f002e) (w 0x5f4314826f0ef6 0x1da2010c0030ece 0x5c3b38021000a 0x13454140218006)) (q (w 0x843be82270ed2 0x1c2400b87670eee 0x15fc00a86030e32 0xc032800b0022) (w 0x3340208766802f 0x5c3ba80bb01a6 0x5e008801500ca 0x86001887513e5))) (q (q (w 0x77422e81bb0f39 0x29f44a985e71102 0x18a43bd882312a2 0x1c7433e81c70042) (w 0xc2d0857f0c06 0x1060e380168043 0x27d400180f70111 0x7143a181af0f62)) (q (w 0x14601083cf107e 0x2db42ec84710e81 0x22040f880e30b7e 0x186c2f3806f038a) (w 0x1dec5c98a7d12a6 0xc2d0862904de 0x16c020805080b7 0x4400580170042)))) (q (q (q (w 0x2b9c3e24021802a 0xc38a80590732 0x434208805c8083 0x1e842da8ae7009e) (w 0x17c22e81dd0082 0x1c6c35c867d0e22 0x1c740e3859105e6 0x1c6438480db0376)) (q (w 0xc1e7857f0c06 0x2b9c1cc87148083 0x10400188d70f3a 0x1c6c35c805f0376) (w 0x214a020c57f0c06 0xc14a87151442 0x14c3008162809f 0x13c0dd80030f1a))) (q (q (w 0x1254020806b0ef6 0x180c38d86b900be 0x5401080030afe 0x860058011002e) (w 0xc0dc88750f35 0x186c2f388808083 0x19cc3bd8a7d12a6 0x11740ee804110c6)) (q (w 0x15fc301871d0cfa 0xe02027c0030b42 0x19cc137877b04ce 0x13c425803710c6) (w 0x5c01080cd118e 0xc00a800b0022 0x1e846998112809f 0xd3c0dc8041089e))))))) (q (q (q (q (q (q (w 0xc2bf86030e22 0x14600188748083 0x25469b85c50121 0xe642da8d130f62) (w 0x1d0c11c819519e2 0x13e46a888650346 0x21ac431878f0076 0x1c7433e805f0916)) (q (w 0x1c64384871b0d72 0xc028857f0c06 0x231c2bf815e8077 0x10401d80a9119a) (w 0x2c0088017002a 0x15a01dc04f0042 0x218a020c003000a 0x106020883f01a6))) (q (q (w 0xc425804d1065 0x13403c80b4809b 0x1ae4032803b0082 0x5c30180210e36) (w 0x5400580110afe 0xd43b9400b809e 0x2c00a80030002 0x6e43cc401180ca)) (q (w 0x1dcc008808510ea 0x19400a80010016 0x2e47680018006 0x4600080650efd) (w 0x4200ac0f90855 0x59200bc00103b6 0x44005800110ea 0x2a46dd40218006)))) (q (q (q (w 0x215401088cf089e 0x2c00080550022 0x113c01540118006 0x1944368017119e) (w 0x59200bc0030002 0x233c1b880cf1046 0x1d2010c003045e 0xd600187d903e6)) (q (w 0x1f1c1088159010d 0x6bc14587570f46 0x236406f80130376 0xa4452805f0ef6) (w 0x2154474822f119e 0x1943bf8021006a 0x400580170022 0x3ec00d400b8006))) (q (q (w 0x46001829f0c4e 0x19447688750055 0x4e001800110da 0x8bc46780210141) (w 0xa445288c30026 0x4032877f11da 0xcb45c940018016 0x133463e400b8006)) (q (w 0xd6415380090092 0x3c405988070332 0xc13087728027 0xc14f8012802f) (w 0x79a009c00302aa 0x4c0c1401b8c5a 0x1d5a009c001002e 0x4040e4814b028e))))) (q (q (q (q (w 0x14541a785f500fa 0x862fa886c802f 0x407882a7002e 0x40c18003053e) (w 0x12c0a840178026 0x94c024804502c2 0x152416783470762 0x1fb41708279054e)) (q (w 0x430480f105d2 0x81c0c18003053e 0x4c2558001002e 0x5e00381828027) (w 0x4e00180010026 0x3240e4806d0ead 0x17941738181029a 0x201c07880f51872))) (q (q (w 0x157a01ac0030916 0x104c2a985d300c2 0x7043d180f5006a 0x7fc2bb8a330b66) (w 0x3c4452804711b2 0x1584403834f004e 0x17d4001848b0332 0x17d400040358002)) (q (w 0x15f437b88d88077 0xec452804191d2 0x4c1e98027006a 0x430485390c66) (w 0x1f1a01ac0010042 0x6f40d3875702b6 0x1e8c0e6844311d2 0x1c4c25e85770dee)))) (q (q (q (w 0x52402388d9089e 0x6642fa88a5119e 0x401382eb02aa 0x4c00083d30006) (w 0xd60008021006a 0x3c401780030815 0x4040e087a30006 0x72403e87c70eae)) (q (w 0x246c28a834f0bea 0x8600080210002 0x14446d58e03096d 0x317a017c4fb0a8a) (w 0x28c1e5844b013a 0x1e8c0d387c71b56 0x1e1c1fd85b3005e 0x12ac46c83b903fe))) (q (q (w 0x2423688a5069e 0x9c01d80030e26 0x8405c80f10aa2 0xec45282230006) (w 0xec4528041004e 0xec4364009804e 0x60c00980350012 0x1b5c06840098002)) (q (w 0x5c00440138006 0x692004c0030002 0x33bc416816101c2 0x5e0018c6919e2) (w 0xd62010c0030b39 0xc50b84bd0482 0x560018014804f 0xec46781c70011)))))) (q (q (q (q (q (w 0x21b40108164805f 0xa7c00488cf005e 0x22017c0030076 0x6c43680359b6e) (w 0x230c474802f089e 0xd2020c0030076 0x230c0178003089e 0x5c01340358076)) (q (w 0x40408387c70a56 0x2cac0cb40178916 0xd241ad87c70a56 0x236400b81e9004f) (w 0x54020803510da 0xa7c00488c3005e 0x5e001803b0052 0x53a017c0030ca1))) (q (q (w 0x3cc16f824b1b5e 0xc14f802f01f6 0x5c0738008806b 0xec46c8029114a) (w 0x3b40a381608083 0x6dc324875703ee 0x23a408888d90772 0x8401a802f0f46)) (q (w 0x229400b804110da 0x2414f803b0052 0x113c09a40178006 0x8600180090076) (w 0x1c945e38b2b018d 0x4c58c809d08e2 0x7143ab82c301aa 0x233c07b8b8d0f8e)))) (q (q (q (w 0x7fc3d186d7089e 0x8443688d90006 0xec00487a3002e 0x2452288d88027) (w 0x229400988e9002e 0x28ca010c03b0052 0x16d4317828b164e 0x15f402f860901be)) (q (w 0x400181ff0dae 0x113c46788a5002e 0x4c47480290012 0xec3d1802110da) (w 0x601d88d90006 0x230c00081bb0011 0x1fd447440138076 0x6e443680270036))) (q (q (w 0x24452857703fe 0x540008029002e 0xec4618013119e 0x2362000c03b11b2) (w 0x5c00480011b66 0x601d8029114a 0x6941f580e102c1 0x5040c7829f04ce)) (q (w 0x1443640098006 0x442a80070027 0x56001803b0efe 0x42444880090025) (w 0x2154166829f005e 0x26001803b0002 0xec000800510a9 0x42451b40058006))))) (q (q (q (q (w 0x1443686e11196 0x215416688c30c02 0x4e00180010076 0x1c200bc00304a1) (w 0x102426b801f16ea 0x1f1c01c8b4d1b3a 0x147429086750d66 0x23a44d183b701fe)) (q (w 0x12540dd88cf002e 0x15dc02f888f11c2 0x4c1dc80150012 0x1e8c46c8029114a) (w 0x144368109052a 0x401d8855059a 0x1cc02140018006 0x7043cb40058092))) (q (q (w 0x387400085f70013 0xc14f835f10e2 0x5600084928027 0x4e00081790026) (w 0x1ee200bc00114f5 0x144428d84bd024e 0x7fc52783b5137a 0x17dc456834f0aea)) (q (w 0x6e00081ab0002 0xd7a00fc0011535 0x4c00d88b50bf6 0x1d5a010c0030002) (w 0x7cc02481c9025e 0xc074887110f6 0x4c00d80211c3a 0x40bc800103ea)))) (q (q (q (w 0x6e21888d88027 0x8600080070c15 0x9e00083390006 0x8600180130041) (w 0xce2014c12900cd 0x21b2010c0010042 0x84017c77f000e 0x86a009c0030026)) (q (w 0x143d48045023e 0xa7c15380fb1916 0xd653d80218006 0x359c35740398002) (w 0x15d4357403b8c06 0x42fa86e30076 0x4c01c80010356 0x115443880088073))) (q (q (w 0xc14f80010dc6 0xc3c35740098bea 0x42fa86e304ea 0xe400481ab0a2a) (w 0x4c0ab80010026 0x260098001020a 0xc004802f004e 0x1e5a009c1c70013)) (q (w 0x43c07140278376 0x9bc314800b03e2 0xbcc3dc877b014e 0x217c1d980030002) (w 0x2400985f70002 0xdfa017c0010356 0xb3c0ac80e301c2 0xe6001829f048e))))))))) (q (q (q (q (q (q (w 0x187413280fd0059 0xe409e85ad017a 0xa7c1d9877b0f52 0xc00082f30f72) (w 0x1c4429d8080805b 0x22cc016857b0c06 0xbc009800110be 0xc0b540398012)) (q (w 0x314c0b480488077 0x84c1828101026e 0x8944ed8511076a 0x1efc00c889700be) (w 0x22cc0a18539138e 0xde200cc0030002 0x8f400c40418d96 0x9c001877b0076))) (q (q (w 0x7143a580411152 0x1ae437580170072 0x180c38e871b0cc6 0xbcc3dc802d0af6) (w 0x4c00088b310be 0x6ac2fb8009005e 0x76c00440138002 0x5641bf40198026)) (q (w 0x7143ab8aff0422 0x1dec0d787c70076 0x640b288ed0006 0x4c00f80130012) (w 0x401882e88013 0xd43b840138006 0x15d469340198002 0x1c42f8019004f)))) (q (q (q (w 0x22b400180010ee2 0x6600088b3116a 0x44007846d03ad 0x2401087750c4e) (w 0xc06e40218006 0xbe00182d0805b 0x7ca018c0030599 0xc3bd40358006)) (q (w 0xee001832e8073 0x86a020c0030349 0xc39f40438006 0x13600187448097) (w 0xb92027c0030f7d 0xc3ec40518006 0x156001875280a7 0xcfa02bc00304cd))) (q (q (w 0xc1af40598006 0x17600186e080b7 0x30202fc00302ed 0xc40d40618006) (w 0x19e001807080cb 0xa7a034c0030159 0xc003406b8006 0x1b600182a6800f)) (q (w 0x672037c003031d 0xc04b40718006 0xe001807680e7 0x1b407e826b0009) (w 0x114014407580d6 0x1b400980050086 0x842c4400580d6 0x38a009c01900b6))))) (q (q (q (q (w 0x9f4017802d00b2 0x137400681e30016 0x22f2005c2630c4e 0x85a006c627090a) (w 0x15dc00687570532 0x2c13185f7114a 0x115401e81ff069e 0x4c02d80090032)) (q (w 0xb6400c80071366 0x17ec00c85890032 0x1e1400c400b8032 0x41b9400b8016) (w 0x3600488cf0012 0x3ac007846d00d1 0x3ec03586270022 0x3c00b88ec801f))) (q (q (w 0x41c232400f801a 0x540074011869e 0x23b402a802a801f 0x22b2009c143004e) (w 0x236400985f70002 0x3c2fa80138026 0x454d800b001a 0x2c006800f0026)) (q (w 0x3e2fb81148017 0x2c2fa80090002 0x21b405481868027 0x400988b50016) (w 0x4095400b801a 0x400585b68027 0x92005c00b11d2 0x2e00580158002)))) (q (q (q (w 0x319c080817f0e95 0x1cb434e870905e2 0x2a0444b8c550e62 0x170c456807507c2) (w 0x22d41a7800b001a 0x43b8808d0002 0x1dfa00bc5f7001a 0x11c0bf401980ea)) (q (w 0x1c14633875700ca 0x14452856b1a66 0x6446c800b0b6a 0x5c436834f0efe) (w 0x16006805b0152 0x16002801f0bea 0x17dc62a816f007d 0x12ac2da856d0316))) (q (q (w 0x340078185069e 0x1400480010016 0x23c00540178bea 0x23b4054886d069e) (w 0x26200cc017001a 0x324c03180490736 0xec4e3804f00c2 0xac29580a90a02)) (q (w 0x70c3ab80110f8e 0x64398872b0d3a 0x23b4054886d069e 0x5c00281430b86) (w 0x22d42fd800d0016 0x26a002c001002e 0x17dc008c8ad1502 0x1400585c30002)))))) (q (q (q (q (q (w 0x3e0048001001e 0x3c002801b0015 0x23b4054886c800b 0x16006800f000a) (w 0x1c0b6400f8bea 0x1200bc0010ee2 0x400788b50bf6 0xc0d387b8800b)) (q (w 0x5c039807f0572 0x81400088970672 0x17dc00088a9112e 0xe002800b0b86) (w 0x1b8a007c0011169 0x400285fb0c7e 0x232001c003001e 0x2c00685c30022))) (q (q (w 0x17dc2fa80010006 0x193a001c0050026 0x29ea005c001000a 0x24000800b0196) (w 0x14000812b0006 0x8c0a94003802a 0x4840268303146e 0xc42fb88ed0086)) (q (w 0x1804038806f00d6 0x54a002c5fb0006 0x4840268303064e 0x1bc03580310002) (w 0xeca004c00300e2 0x445a80090086 0x14001860100de 0x2601b8002800b)))) (q (q (q (w 0xc000805309fd 0x16002800900d6 0x4840b0832700cd 0x442f804101c2) (w 0xc038806f00d6 0x1415b400b8012 0x1dc2002c00b0002 0x24000885f000e)) (q (w 0x2400389b28017 0x29ea003c00b05b2 0x4ec024803500a6 0x174077860100a2) (w 0x217c45488b500ae 0x2400180310002 0x12c01c81868017 0x15c30080510276))) (q (q (w 0xc2fb886d1186 0x22aa005c00b0012 0x17dc00087b9035e 0x1f1c0d788ce801b) (w 0x29ea003c007001a 0x2429c800d803a 0x1c09580010956 0x1e000800b0956)) (q (w 0x3e00480010d31 0xcc02f84e71155 0x1c4400780071166 0x445685750c06) (w 0xe00580050006 0xc6ab85150019 0x22b42ba86030e22 0x400284ab0012))))) (q (w 0x2a001c5f70016 0x400188b50506 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h58 h59 h63 h64 h92 h108 h114 h115 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612671 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4012 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,(R u101 Z1896 101),(R u121 Z3041 121)⟩,⟨⟨Z190,(R Z4089 u115 115),Z190,Z190⟩,(R u85 Z1167 85),Z2055,Z3519⟩,⟨Z512,(R Z1388 u92 92),Z2371,Z3824⟩,⟨Z707,(R Z1654 u92 92),(R u114 Z2685 114),Z3938⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1015 u28 28),(R u101 Z1938 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z343,Z4109,Z343,Z343⟩,Z1203,(R (R Z2164 u108 108) u122 122),Z3614⟩,⟨Z542,Z1512,(R u63 Z2401 63),Z3868⟩,⟨(R Z775 u80 80),(R Z1737 u50 50),(R u114 Z2790 114),Z3957⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z3325⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,(R Z2220 u108 108),Z3665⟩,⟨Z564,Z1545,Z2475,Z3902⟩,⟨(R u16 Z793 16),Z1796,(R (R Z2858 u115 115) u127 127),Z3975⟩⟩,⟨⟨⟨Z172,Z4069,Z172,Z172⟩,(R u85 Z1111 85),Z2031,Z3436⟩,⟨⟨Z491,(R Z4156 u124 124),Z491,Z491⟩,(R (R Z1336 u92 92) u122 122),Z2345,Z3746⟩,⟨Z648,Z1582,Z2613,Z3921⟩,⟨Z897,Z1860,(R u121 Z2936 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R u37 Z1906 37),Z3158⟩,⟨⟨Z288,Z4094,Z288,Z288⟩,Z1180,Z2060,Z3540⟩,⟨Z519,(R Z1392 u92 92),Z2375,Z3829⟩,⟨(R Z719 u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z2698 u115 115) u124 124),Z3943⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1034,Z1957,Z3305⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,Z1215,(R (R Z2169 u108 108) u122 122),Z3632⟩,⟨Z546,Z1530,Z2413,Z3882⟩,⟨(R u16 Z781 16),Z1753,Z2794,Z3962⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),Z3335⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,Z1231,(R u37 Z2278 37),Z3680⟩,⟨Z593,Z1553,(R Z2485 u80 80),Z3906⟩,⟨(R u16 Z797 16),(R Z1814 u115 115),(R Z2881 u64 64),Z3979⟩⟩,⟨⟨⟨Z176,Z4074,Z176,Z176⟩,(R u21 Z1131 21),Z2043,Z3458⟩,⟨⟨Z497,(R Z4162 u124 124),Z497,Z497⟩,(R (R Z1340 u92 92) u122 122),Z2355,Z3758⟩,⟨(R Z665 u69 69),Z1591,(R Z2619 u59 59),Z3925⟩,⟨Z923,(R Z1868 u108 108),(R u121 Z2940 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z985 u115 115),(R u37 Z1911 37),Z3204⟩,⟨⟨(R Z296 u69 69),(R Z4098 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1191,(R u121 Z2102 121),Z3570⟩,⟨Z525,(R u85 Z1475 85),Z2382,Z3858⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1039 u92 92),(R u37 Z1970 37),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,Z1219,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3645⟩,⟨Z551,Z1537,Z2426,Z3886⟩,⟨(R u16 Z785 16),(R u114 Z1758 114),Z2803,Z3966⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,(R u85 Z1103 85),Z2017,Z3408⟩,⟨⟨Z470,Z4139,Z470,Z470⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3708⟩,⟨(R (R Z615 u92 92) u108 108),(R u63 Z1562 63),(R u114 Z2583 114),(R Z3911 u115 115)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,Z2902,Z3984⟩⟩,⟨⟨⟨Z180,Z4079,Z180,Z180⟩,(R u21 Z1143 21),Z2047,Z3491⟩,⟨Z501,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2361,Z3787⟩,⟨(R Z670 u69 69),Z1606,Z2654,Z3929⟩,⟨(R u114 Z927 114),(R u37 Z1879 37),(R u121 Z2944 121),(R Z4003 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4027 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1001,(R u101 Z1934 101),(R Z3209 u122 122)⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,Z1199,(R (R Z2139 u41 41) u44 44),Z3577⟩,⟨Z532,Z1496,(R u63 Z2390 63),Z3862⟩,⟨(R Z771 u80 80),Z1712,Z2753,Z3951⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4046,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 Z1986 101),Z3318⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2213,Z3658⟩,⟨Z557,Z1541,Z2435,Z3898⟩,⟨(R u16 Z789 16),Z1773,(R u63 Z2815 63),Z3970⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,(R u85 Z1107 85),Z2025,Z3427⟩,⟨⟨Z481,(R (R Z4151 u115 115) u124 124),Z481,Z481⟩,Z1305,Z2329,Z3722⟩,⟨(R Z639 u5 5),(R u63 Z1571 63),(R (R u114 Z2591 114) u122 122),Z3916⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1840 u44 44),Z2909,Z3988⟩⟩,⟨⟨⟨Z184,Z4083,Z184,Z184⟩,(R u85 Z1157 85),Z2051,Z3512⟩,⟨Z505,Z1384,Z2367,Z3810⟩,⟨(R u16 Z684 16),Z1634,Z2664,Z3934⟩,⟨Z941,(R u101 Z1891 101),(R u58 (R u57 Z2950 57) 58),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4013,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,(R u101 Z1898 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z191,(R Z4090 u115 115),Z191,Z191⟩,(R u85 Z1168 85),Z2056,Z3521⟩,⟨Z515,(R Z1389 u92 92),Z2372,Z3825⟩,⟨Z714,(R (R Z1655 u80 80) u92 92),(R u114 Z2686 114),Z3940⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1021,(R u101 Z1939 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z344,Z4110,Z344,Z344⟩,Z1206,(R (R Z2166 u108 108) u122 122),Z3616⟩,⟨Z543,Z1513,Z2404,Z3875⟩,⟨(R u16 Z778 16),Z1749,(R u114 Z2791 114),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u101 Z1997 101),Z3327⟩,⟨⟨(R u65 Z447 65),(R Z4130 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,(R Z2221 u108 108),Z3666⟩,⟨Z565,Z1546,(R Z2482 u108 108),Z3903⟩,⟨(R u16 Z794 16),Z1798,Z2859,Z3976⟩⟩,⟨⟨⟨Z173,Z4070,Z173,Z173⟩,(R u85 Z1112 85),Z2033,Z3439⟩,⟨⟨Z492,(R Z4157 u124 124),Z492,Z492⟩,(R (R Z1337 u92 92) u122 122),Z2350,Z3747⟩,⟨Z656,Z1584,(R (R Z2615 u49 49) u59 59),Z3922⟩,⟨(R Z908 u50 50),(R Z1865 u108 108),(R u121 Z2937 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R u37 Z1907 37),Z3188⟩,⟨⟨Z289,Z4095,Z289,Z289⟩,Z1182,(R u121 Z2093 121),Z3545⟩,⟨Z520,Z1393,Z2377,Z3830⟩,⟨(R Z720 u80 80),Z1659,Z2700,Z3944⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1036 u92 92),(R u37 Z1959 37),Z3306⟩,⟨⟨(R u16 Z371 16),Z4115,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1216,Z2170,Z3633⟩,⟨Z547,Z1532,Z2415,Z3883⟩,⟨(R u16 Z782 16),(R u114 Z1754 114),(R u114 Z2796 114),Z3963⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),Z2009,Z3337⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,Z1232,(R (R Z2299 u41 41) u61 61),Z3689⟩,⟨(R (R Z612 u80 80) u92 92),(R u63 Z1557 63),(R (R Z2486 u80 80) u108 108),Z3907⟩,⟨(R u16 Z798 16),(R Z1815 u115 115),(R Z2884 u64 64),Z3981⟩⟩,⟨⟨⟨Z177,Z4075,Z177,Z177⟩,(R u21 Z1133 21),Z2044,Z3469⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,Z1341,Z2356,Z3762⟩,⟨(R Z666 u69 69),Z1596,Z2647,Z3926⟩,⟨(R u114 Z924 114),(R Z1869 u108 108),(R u121 Z2941 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z988 u115 115),(R u37 Z1913 37),(R Z3205 u122 122)⟩,⟨⟨(R Z298 u69 69),Z4099,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u121 Z2106 121),Z3572⟩,⟨Z528,(R u85 Z1481 85),(R u63 Z2385 63),Z3859⟩,⟨(R u16 Z730 16),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3948⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4043 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1040 u92 92),(R u37 Z1971 37),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z403 u80 80),Z4120,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1220,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3652⟩,⟨Z554,Z1538,(R Z2429 u127 127),Z3895⟩,⟨(R u16 Z786 16),Z1760,Z2806,Z3967⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,(R u85 Z1104 85),Z2019,Z3412⟩,⟨⟨Z472,(R Z4148 u115 115),Z472,Z472⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z3716⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R u63 Z1563 63),(R u114 Z2586 114),Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,Z2906,Z3985⟩⟩,⟨⟨⟨Z181,Z4080,Z181,Z181⟩,(R u21 Z1144 21),Z2048,Z3506⟩,⟨Z502,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2362,Z3789⟩,⟨Z671,(R u16 Z1614 16),Z2655,Z3930⟩,⟨(R u114 Z929 114),(R u37 (R Z1888 u5 5) 37),(R (R u121 Z2945 121) u122 122),(R Z4004 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1011 u28 28),(R u101 Z1935 101),(R Z3210 u122 122)⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,Z1200,Z2150,Z3578⟩,⟨Z533,Z1500,(R u63 Z2392 63),Z3863⟩,⟨(R Z772 u80 80),Z1723,Z2768,Z3952⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4047 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u101 Z1987 101),Z3319⟩,⟨⟨(R u1 Z417 1),(R Z4126 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,(R Z2217 u108 108),Z3660⟩,⟨Z558,Z1542,(R u16 Z2439 16),Z3899⟩,⟨(R u16 Z790 16),Z1774,(R u63 Z2824 63),Z3971⟩⟩,⟨⟨⟨Z159,Z4066,Z159,Z159⟩,(R u85 Z1108 85),Z2028,Z3430⟩,⟨⟨Z486,(R Z4152 u115 115),Z486,Z486⟩,(R (R Z1309 u25 25) u28 28),Z2333,Z3724⟩,⟨(R Z642 u5 5),(R u63 Z1572 63),(R (R u114 Z2592 114) u122 122),Z3918⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1842 u44 44),Z2910,Z3990⟩⟩,⟨⟨⟨Z185,Z4084,Z185,Z185⟩,(R u85 Z1158 85),Z2052,Z3514⟩,⟨Z506,Z1385,Z2368,Z3816⟩,⟨(R u16 Z687 16),Z1641,Z2665,Z3935⟩,⟨Z943,(R u101 Z1892 101),(R u58 (R u57 Z2952 57) 58),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R u101 Z1901 101),(R u121 Z3137 121)⟩,⟨⟨Z284,Z4092,Z284,Z284⟩,(R u85 Z1169 85),Z2057,Z3524⟩,⟨Z516,(R Z1390 u92 92),Z2373,Z3826⟩,⟨Z715,(R Z1656 u80 80),(R u114 Z2689 114),Z3941⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,(R u101 Z1940 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z346,(R Z4111 u124 124),Z346,Z346⟩,Z1213,(R (R Z2167 u108 108) u122 122),Z3619⟩,⟨Z544,Z1527,Z2409,Z3880⟩,⟨(R u16 Z779 16),(R u114 Z1750 114),(R u114 Z2792 114),Z3959⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4053,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z3328⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1229,Z2222,Z3668⟩,⟨(R u16 Z570 16),Z1548,(R (R Z2483 u80 80) u108 108),Z3904⟩,⟨(R u16 Z795 16),Z1800,Z2875,Z3977⟩⟩,⟨⟨⟨Z174,(R Z4072 u115 115),Z174,Z174⟩,Z1128,Z2035,Z3446⟩,⟨⟨Z495,Z4158,Z495,Z495⟩,(R (R Z1338 u92 92) u122 122),Z2353,Z3752⟩,⟨Z657,Z1585,(R (R Z2616 u49 49) u59 59),Z3923⟩,⟨Z920,(R Z1866 u108 108),(R u121 Z2938 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u37 Z1908 37),Z3199⟩,⟨⟨Z290,Z4096,Z290,Z290⟩,Z1187,(R u121 Z2096 121),Z3546⟩,⟨Z521,(R u21 Z1449 21),Z2379,Z3831⟩,⟨(R Z721 u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3945⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1037 u92 92),(R u37 Z1960 37),Z3310⟩,⟨⟨(R Z400 u80 80),(R Z4117 u115 115),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1217,Z2188,Z3635⟩,⟨Z548,Z1533,Z2417,Z3884⟩,⟨(R u16 Z783 16),(R u114 Z1755 114),(R u114 Z2797 114),Z3964⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4058 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),Z2011,Z3339⟩,⟨⟨Z460,Z4137,Z460,Z460⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3690⟩,⟨(R (R Z613 u80 80) u108 108),Z1559,(R (R Z2487 u80 80) u108 108),Z3908⟩,⟨(R u16 Z799 16),(R Z1817 u115 115),(R Z2885 u64 64),Z3982⟩⟩,⟨⟨⟨Z178,(R Z4076 u124 124),Z178,Z178⟩,(R u21 Z1141 21),Z2045,Z3470⟩,⟨⟨Z499,(R Z4165 u124 124),Z499,Z499⟩,Z1358,Z2358,Z3763⟩,⟨(R Z668 u69 69),(R Z1601 u127 127),Z2652,Z3927⟩,⟨(R u114 Z925 114),(R Z1870 u108 108),(R u121 Z2942 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,(R u101 Z1932 101),(R Z3206 u122 122)⟩,⟨⟨Z331,Z4100,Z331,Z331⟩,Z1195,Z2117,Z3574⟩,⟨Z530,(R u85 Z1487 85),(R u63 Z2388 63),Z3860⟩,⟨Z763,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3949⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,(R Z1041 u92 92),Z1983,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z404 u80 80),(R Z4121 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1221,(R (R Z2195 u44 44) u59 59),Z3653⟩,⟨Z555,Z1539,(R Z2432 u127 127),Z3896⟩,⟨(R u16 Z787 16),Z1765,(R u63 Z2811 63),Z3968⟩⟩,⟨⟨⟨Z156,(R Z4062 u124 124),Z156,Z156⟩,(R u85 Z1105 85),Z2022,Z3422⟩,⟨⟨Z475,(R Z4149 u115 115),Z475,Z475⟩,(R u121 Z1277 121),(R u101 Z2322 101),Z3719⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u63 Z1566 63),(R (R u114 Z2588 114) u122 122),Z3914⟩,⟨(R u85 (R u65 Z862 65) 85),Z1825,Z2907,Z3986⟩⟩,⟨⟨⟨Z182,Z4081,Z182,Z182⟩,Z1154,Z2049,Z3508⟩,⟨Z503,(R (R Z1366 u28 28) u59 59),Z2365,Z3791⟩,⟨(R u16 Z674 16),(R u16 Z1620 16),Z2656,Z3931⟩,⟨Z930,(R u101 Z1889 101),(R u58 (R u57 Z2947 57) 58),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4030,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1013 u28 28),(R u101 Z1936 101),(R u63 Z3231 63)⟩,⟨⟨Z335,(R Z4107 u115 115),Z335,Z335⟩,Z1201,Z2152,Z3579⟩,⟨Z539,Z1501,(R u63 Z2394 63),Z3864⟩,⟨(R Z773 u80 80),Z1727,Z2769,(R Z3954 u115 115)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z3321⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4127,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1225,(R Z2218 u108 108),Z3661⟩,⟨Z559,Z1543,(R (R Z2456 u44 44) u64 64),Z3900⟩,⟨(R u16 Z791 16),Z1785,Z2829,Z3972⟩⟩,⟨⟨⟨Z160,Z4067,Z160,Z160⟩,(R u85 Z1109 85),Z2029,Z3432⟩,⟨⟨Z488,Z4154,Z488,Z488⟩,Z1319,Z2342,Z3735⟩,⟨Z645,(R u63 Z1573 63),(R (R u114 Z2593 114) u122 122),Z3919⟩,⟨Z883,(R Z1843 u44 44),Z2911,Z3991⟩⟩,⟨⟨⟨Z186,Z4085,Z186,Z186⟩,(R u85 Z1159 85),Z2053,Z3515⟩,⟨Z507,Z1386,Z2369,Z3821⟩,⟨Z696,Z1647,Z2666,Z3936⟩,⟨Z944,(R u101 Z1894 101),(R u58 (R u57 Z2953 57) 58),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,Z962,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121)⟩,⟨⟨Z287,Z4093,Z287,Z287⟩,(R u85 Z1170 85),Z2058,Z3525⟩,⟨Z518,(R Z1391 u92 92),Z2374,Z3828⟩,⟨(R Z718 u80 80),(R (R Z1657 u80 80) u92 92),Z2692,Z3942⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R u101 Z1941 101),Z3304⟩,⟨⟨(R Z349 u69 69),Z4112,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1214,(R Z2168 u122 122),Z3620⟩,⟨Z545,Z1529,Z2412,Z3881⟩,⟨(R u16 Z780 16),(R u114 Z1752 114),Z2793,Z3961⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1080 21),(R u101 Z1999 101),Z3333⟩,⟨⟨(R u65 Z450 65),(R Z4134 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1230,Z2276,Z3670⟩,⟨(R (R Z589 u28 28) u44 44),Z1550,(R (R Z2484 u80 80) u108 108),Z3905⟩,⟨(R u16 Z796 16),Z1809,(R Z2880 u64 64),(R Z3978 u124 124)⟩⟩,⟨⟨⟨Z175,Z4073,Z175,Z175⟩,Z1129,Z2042,Z3447⟩,⟨⟨Z496,Z4159,Z496,Z496⟩,(R Z1339 u122 122),Z2354,Z3756⟩,⟨Z660,Z1587,(R (R Z2618 u49 49) u59 59),Z3924⟩,⟨(R u114 Z922 114),Z1867,(R u121 Z2939 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,(R u37 Z1910 37),Z3200⟩,⟨⟨Z291,(R Z4097 u124 124),Z291,Z291⟩,Z1189,(R u121 Z2100 121),Z3563⟩,⟨Z522,(R u21 Z1455 21),Z2380,Z3854⟩,⟨(R Z723 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u37 Z1969 37),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z401 u80 80),Z4118,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1218,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3641⟩,⟨Z550,Z1536,Z2421,Z3885⟩,⟨(R u16 Z784 16),Z1756,(R u114 Z2798 114),Z3965⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1086 21),Z2016,Z3341⟩,⟨⟨Z466,(R Z4138 u124 124),Z466,Z466⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3707⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u63 Z1560 63),(R u114 Z2580 114),Z3909⟩,⟨Z830,Z1818,Z2899,Z3983⟩⟩,⟨⟨⟨Z179,Z4077,Z179,Z179⟩,(R u21 Z1142 21),Z2046,Z3475⟩,⟨Z500,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2359,Z3784⟩,⟨(R Z669 u69 69),(R Z1603 u127 127),Z2653,Z3928⟩,⟨Z926,(R u37 Z1875 37),(R u121 Z2943 121),Z4000⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,Z995,(R u101 Z1933 101),(R Z3207 u122 122)⟩,⟨⟨Z332,Z4103,Z332,Z332⟩,Z1197,(R u58 Z2134 58),Z3575⟩,⟨Z531,(R u85 Z1490 85),Z2389,Z3861⟩,⟨Z769,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3950⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z3317⟩,⟨⟨(R Z405 u80 80),Z4122,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1222,(R (R Z2196 u41 41) u59 59),Z3654⟩,⟨Z556,Z1540,(R Z2434 u127 127),Z3897⟩,⟨(R u16 Z788 16),Z1770,(R u63 Z2814 63),Z3969⟩⟩,⟨⟨⟨Z157,Z4063,Z157,Z157⟩,(R u85 Z1106 85),Z2023,Z3424⟩,⟨⟨Z480,(R Z4150 u115 115),Z480,Z480⟩,Z1288,Z2325,Z3721⟩,⟨Z618,(R u63 Z1569 63),(R (R u114 Z2589 114) u122 122),(R Z3915 u124 124)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1839 u44 44),Z2908,Z3987⟩⟩,⟨⟨⟨Z183,Z4082,Z183,Z183⟩,(R u85 Z1156 85),Z2050,Z3510⟩,⟨Z504,(R (R Z1367 u25 25) u59 59),Z2366,Z3792⟩,⟨(R u16 Z683 16),(R (R Z1628 u28 28) u64 64),Z2657,(R Z3933 u115 115)⟩,⟨Z936,(R u101 Z1890 101),(R u58 (R u57 Z2949 57) 58),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4031 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1014 u28 28),(R u101 Z1937 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z336,Z4108,Z336,Z336⟩,Z1202,Z2161,Z3613⟩,⟨Z541,Z1511,(R u63 Z2399 63),Z3866⟩,⟨(R Z774 u80 80),(R Z1735 u50 50),(R Z2778 u50 50),Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z3322⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,(R Z2219 u108 108),Z3663⟩,⟨Z560,Z1544,Z2463,Z3901⟩,⟨(R u16 Z792 16),Z1788,Z2842,(R Z3974 u115 115)⟩⟩,⟨⟨⟨Z161,Z4068,Z161,Z161⟩,(R u85 Z1110 85),Z2030,Z3433⟩,⟨⟨Z489,Z4155,Z489,Z489⟩,Z1331,Z2344,Z3737⟩,⟨Z647,Z1580,Z2600,Z3920⟩,⟨Z894,(R Z1844 u44 44),(R u121 Z2935 121),Z3992⟩⟩,⟨⟨⟨Z187,Z4086,Z187,Z187⟩,(R u85 Z1166 85),Z2054,Z3517⟩,⟨Z510,Z1387,Z2370,Z3823⟩,⟨Z702,(R (R Z1653 u80 80) u92 92),Z2667,(R Z3937 u124 124)⟩,⟨Z945,(R u101 Z1895 101),(R u58 (R u57 Z2956 57) 58),(R Z4011 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
