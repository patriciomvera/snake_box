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
private def s2613685 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 103366241173652) (lf 1974385) (lf 141838207991812)) (node (lf 46731190542357) (lf 141300197630113) (lf 3293453) (lf 46731190542357)) (node (lf 87971199090824) (lf 132505178595529) (lf 123154966773776) (lf 87971199090824)) (node (lf 100617059377319) (lf 121510330736797) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 11208351879) (lf 35738222026805) (lf 1859763) (lf 11208351879)) (node (lf 117108525670533) (lf 954875284611965060) (lf 3391797) (lf 117108525670533)) (node (lf 88521357615255) (lf 14295916691) (lf 105563585773596) (lf 88521357615255)) (node (lf 1044931881915941000) (lf 122610245099679) (lf 1044931881915941000) (lf 1044931881915941000))) (node (node (lf 110511187370119) (lf 106115557073053) (lf 141304224653501) (lf 110511187370119)) (node (lf 87421443301523) (lf 8560226109437932765320) (lf 3293515) (lf 87421443301523)) (node (lf 53328528777233) (lf 1108007568553951430) (lf 100066832859176) (lf 53328528777233)) (node (lf 7449485359) (lf 1153045214430625952) (lf 7449485359) (lf 7449485359))) (node (node (lf 6493974569610265067656) (lf 106115691405495) (lf 141304224686273) (lf 6493974569610265067656)) (node (lf 7895918115861830975622) (lf 7449862223) (lf 3342703) (lf 7895918115861830975622)) (node (lf 106113677893785) (lf 53332555702301) (lf 1572928) (lf 106113677893785)) (node (lf 132504104607919) (lf 15638012073) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 9798992004) (lf 1499191) (lf 141303419117745) (lf 9798992004)) (node (lf 86321931657363) (lf 1153027620231053472) (lf 3424537) (lf 86321931657363)) (node (lf 981871590655615122) (lf 123709085556937) (lf 85772107743256) (lf 981871590655615122)) (node (lf 100067236438150) (lf 6510338139) (lf 100067236438150) (lf 100067236438150))) (node (node (lf 13356032135) (lf 68723839311925) (lf 696373) (lf 13356032135)) (node (lf 7822122132367603810436) (lf 118210990497927) (lf 3375425) (lf 7822122132367603810436)) (node (lf 1318945) (lf 1531274456545656852) (lf 1277980) (lf 1318945)) (node (lf 1532077) (lf 53332689952801) (lf 1532077) (lf 1532077))) (node (node (lf 110511187370117) (lf 139100905971885) (lf 1153060609606910140) (lf 110511187370117)) (node (lf 100615985504407) (lf 1695949) (lf 3424599) (lf 100615985504407)) (node (lf 53330676293657) (lf 1108007568553853078) (lf 131952670539816) (lf 53330676293657)) (node (lf 16040583343) (lf 129757943185604) (lf 16040583343) (lf 16040583343))) (node (node (lf 1204243) (lf 106115691307167) (lf 1157563658807279808) (lf 1204243)) (node (lf 13745439023113) (lf 14966972615) (lf 3416479) (lf 13745439023113)) (node (lf 106113677861009) (lf 139103322218715) (lf 131954818023496) (lf 106113677861009)) (node (lf 132504104607917) (lf 1941613) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 13221568645) (lf 1107989974220161190) (lf 2056439) (lf 13221568645)) (node (lf 117108525670547) (lf 46734143692805) (lf 3522845) (lf 117108525670547)) (node (lf 33537319477269) (lf 123709085556881) (lf 105563317338136) (lf 33537319477269)) (node (lf 10920940892388331929608) (lf 6510338079) (lf 10920940892388331929608) (lf 10920940892388331929608))) (node (node (lf 22541666164741) (lf 106115557187741) (lf 17181884648) (lf 22541666164741)) (node (lf 30238650343447) (lf 1646665) (lf 3506497) (lf 30238650343447)) (node (lf 53328528793625) (lf 120960574849172) (lf 105563719991326) (lf 53328528793625)) (node (lf 3288703013) (lf 1585320401457250336) (lf 3288703013) (lf 3288703013))) (node (node (lf 6198790635083801870468) (lf 9298023808194401632412) (lf 25636487262) (lf 6198790635083801870468)) (node (lf 118209782161559) (lf 6241787981) (lf 3318163) (lf 118209782161559)) (node (lf 123705863954589) (lf 14698569883) (lf 123157516910646) (lf 123705863954589)) (node (lf 35737416605737) (lf 129757942939812) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 10403111059) (lf 1581121) (lf 3252619) (lf 10403111059)) (node (lf 1261025489527668744) (lf 62128917192783) (lf 3506559) (lf 1261025489527668744)) (node (lf 99517145063557) (lf 139103053766813) (lf 138552693194836) (lf 99517145063557)) (node (lf 12550840499) (lf 139104396091565) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 9597689991) (lf 12819341499) (lf 2056419) (lf 9597689991)) (node (lf 99516071190661) (lf 117111478853765) (lf 3522857) (lf 99516071190661)) (node (lf 103914654638235) (lf 132506252353681) (lf 138548666662936) (lf 103914654638235)) (node (lf 792726454291169416) (lf 123710025195735) (lf 792726454291169416) (lf 792726454291169416))) (node (node (lf 40134926016521) (lf 139100906021021) (lf 2097384) (lf 40134926016521)) (node (lf 47832447000599) (lf 128107132035271) (lf 3424585) (lf 47832447000599)) (node (lf 18143888220177) (lf 188022797295638) (lf 123155906297886) (lf 18143888220177)) (node (lf 15906250925) (lf 1013431976714698912) (lf 15906250925) (lf 15906250925))) (node (node (lf 9887797121270329483268) (lf 4362592311) (lf 17249050865) (lf 9887797121270329483268)) (node (lf 100615985488007) (lf 14832738501) (lf 3490145) (lf 100615985488007)) (node (lf 106113677910161) (lf 53332555816989) (lf 109964048269376) (lf 106113677910161)) (node (lf 62125695639569) (lf 16175145161) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 15944596496403) (lf 1441187618913386528) (lf 3449251) (lf 15944596496403)) (node (lf 720660063086346376) (lf 53331750363153) (lf 86871082516496) (lf 720660063086346376)) (node (lf 12148056197) (lf 139103322218701) (lf 138553498501216) (lf 12148056197)) (node (lf 1482805) (lf 7584211023) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 99517749035156) (lf 13577312604388730732592) (lf 1106053)) (node (lf 29138736029701) (lf 869299194305052832) (lf 3178773) (lf 29138736029701)) (node (lf 87421711769747) (lf 114912858284177) (lf 1179664) (lf 87421711769747)) (node (lf 96218610196615) (lf 139103053717661) (lf 96218610196615) (lf 96218610196615))) (node (node (lf 13355835527) (lf 68723839311931) (lf 1728691) (lf 13355835527)) (node (lf 117110136348821) (lf 1630279) (lf 3522869) (lf 117110136348821)) (node (lf 122608365609119) (lf 14698602707) (lf 109961632350236) (lf 122608365609119)) (node (lf 385069) (lf 122609976598687) (lf 385069) (lf 385069))) (node (node (lf 110512261111943) (lf 139101174472877) (lf 141304224522429) (lf 110512261111943)) (node (lf 100615582834835) (lf 1044945627757707400) (lf 3342667) (lf 100615582834835)) (node (lf 53330676293661) (lf 999917328870719638) (lf 109962437656616) (lf 53330676293661)) (node (lf 11879702695) (lf 15906709701) (lf 11879702695) (lf 11879702695))) (node (node (lf 7674566190327676371080) (lf 106115691405471) (lf 17248952545) (lf 7674566190327676371080)) (node (lf 7896026205551422750854) (lf 14027448519) (lf 3457393) (lf 7896026205551422750854)) (node (lf 123705863938201) (lf 68725987057693) (lf 138551351017536) (lf 123705863938201)) (node (lf 132503030849681) (lf 16175145161) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 9463472261) (lf 34638307581975) (lf 9445818464107210014928) (lf 9463472261)) (node (lf 99516071190675) (lf 1153027620096835744) (lf 3473689) (lf 99516071190675)) (node (lf 981886983952629915) (lf 132505178579145) (lf 86871619387416) (lf 981886983952629915)) (node (lf 1384489) (lf 6510338135) (lf 1384489) (lf 1384489))) (node (node (lf 1122313) (lf 35738221912093) (lf 2023639) (lf 1122313)) (node (lf 1237015) (lf 118211393151111) (lf 3408193) (lf 1237015)) (node (lf 35736342749213) (lf 120960574963908) (lf 131951865233436) (lf 35736342749213)) (node (lf 1532079) (lf 1585320401457348688) (lf 1532079) (lf 1532079))) (node (node (lf 110512261111941) (lf 139100905971869) (lf 1153060609606779068) (lf 110512261111941)) (node (lf 118208171548823) (lf 1794253) (lf 3490135) (lf 118208171548823)) (node (lf 53330676293649) (lf 14967087323) (lf 1474612) (lf 53330676293649)) (node (lf 8781505959783715618958) (lf 129757943185572) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 1812127763) (lf 105015911309471) (lf 3162371) (lf 1812127763)) (node (lf 1261025489527685140) (lf 16040714439) (lf 3359103) (lf 1261025489527685140)) (node (lf 123708011454617) (lf 123709890977949) (lf 123159530176596) (lf 123708011454617)) (node (lf 8855301943827497320616) (lf 16980517101) (lf 8855301943827497320616) (lf 8855301943827497320616)))) (node (node (node (lf 11074183301) (lf 1107989974220161174) (lf 2023651) (lf 11074183301)) (node (lf 117110136283283) (lf 1459208065542299652) (lf 3309863) (lf 117110136283283)) (node (lf 85835946946058649289785356) (lf 132506252353737) (lf 116558433779736) (lf 85835946946058649289785356)) (node (lf 10920940892388331913224) (lf 6376087639) (lf 10920940892388331913224) (lf 10920940892388331913224))) (node (node (lf 40133852209157) (lf 139101174472891) (lf 17181884648) (lf 40133852209157)) (node (lf 47830836387863) (lf 12101532530700077023300) (lf 3522881) (lf 47830836387863)) (node (lf 35736342749201) (lf 1761367) (lf 109961766567966) (lf 35736342749201)) (node (lf 4094009381) (lf 1585320401323032608) (lf 4094009381) (lf 4094009381))) (node (node (lf 7379454313395251101828) (lf 1564735) (lf 25636487230) (lf 7379454313395251101828)) (node (lf 100615985488019) (lf 14027432133) (lf 3375457) (lf 100615985488019)) (node (lf 88521357598865) (lf 9224371956933029675162) (lf 1490998) (lf 88521357598865)) (node (lf 62126769446957) (lf 1908841) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 14161240211) (lf 1441187619047702576) (lf 3293443) (lf 14161240211)) (node (lf 88520954929301) (lf 53331750395977) (lf 3539327) (lf 88520954929301)) (node (lf 12148088997) (lf 123709890928845) (lf 1753174) (lf 12148088997)) (node (lf 12148170899) (lf 16980484301) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 10134560903) (lf 12685107355) (lf 2056403) (lf 10134560903)) (node (lf 117108257235077) (lf 13490495621) (lf 3244331) (lf 117108257235077)) (node (lf 103914654638229) (lf 8855378520966094717072) (lf 86871887822876) (lf 103914654638229)) (node (lf 1044931881915957412) (lf 123710025195679) (lf 1044931881915957412) (lf 1044931881915957412))) (node (node (lf 40134926082057) (lf 106115557138605) (lf 16980599003) (lf 40134926082057)) (node (lf 47832446984211) (lf 114912455614601) (lf 3457353) (lf 47832446984211)) (node (lf 35736342732825) (lf 188022327394326) (lf 1294366) (lf 35736342732825)) (node (lf 12684992677) (lf 1153045214564941984) (lf 12684992677) (lf 12684992677))) (node (node (lf 86321394720901) (lf 4362592303) (lf 17249050849) (lf 86321394720901)) (node (lf 118208171532423) (lf 15906480325) (lf 3514795) (lf 118208171532423)) (node (lf 123705863954577) (lf 53332555767885) (lf 116561118134336) (lf 123705863954577)) (node (lf 62126769446929) (lf 16175145129) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 46730922074131) (lf 141300197744801) (lf 3514795) (lf 46730922074131)) (node (lf 87971199107220) (lf 62127843385361) (lf 92368640737296) (lf 87971199107220)) (node (lf 810742502202318980) (lf 123709890863261) (lf 1966192) (lf 810742502202318980)) (node (lf 1387141674136010772) (lf 1648379043718479918) (lf 1387141674136010772) (lf 1387141674136010772))))) (node (node (node (node (lf 1204357) (lf 846776247694688404) (lf 141303419347153) (lf 1204357)) (node (lf 46730922074117) (lf 1153027620231151776) (lf 3375385) (lf 46730922074117)) (node (lf 120407194837147) (lf 132506252353743) (lf 131951059927056) (lf 120407194837147)) (node (lf 100616656707719) (lf 9298167940976811278492) (lf 100616656707719) (lf 100616656707719))) (node (node (lf 11208417415) (lf 35738221977645) (lf 1024085) (lf 11208417415)) (node (lf 117110136283269) (lf 47833655336967) (lf 3359031) (lf 117110136283269)) (node (lf 87421577519247) (lf 14430134419) (lf 116558702215196) (lf 87421577519247)) (node (lf 163831125229612) (lf 1008928926708908190) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 84122371432581) (lf 139101174472861) (lf 139104127525053) (lf 84122371432581)) (node (lf 118207768879251) (lf 1044949476249731208) (lf 3391829) (lf 118207768879251)) (node (lf 35736342700049) (lf 1108007568553951382) (lf 123156577386536) (lf 35736342700049)) (node (lf 12819243183) (lf 15906709669) (lf 12819243183) (lf 12819243183))) (node (node (lf 7674638256168252850316) (lf 106115691372719) (lf 17248952513) (lf 7674638256168252850316)) (node (lf 1253401) (lf 14966989007) (lf 3482023) (lf 1253401)) (node (lf 123705863938193) (lf 105181121517887267174711324) (lf 123158724870216) (lf 123705863938193)) (node (lf 106114751766697) (lf 16175145129) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 10000343173) (lf 170428463505430) (lf 9445818464107210014896) (lf 10000343173)) (node (lf 117108257235091) (lf 1613893) (lf 3490073) (lf 117108257235091)) (node (lf 981886983818403986) (lf 114912724066449) (lf 92369177608216) (lf 981886983818403986)) (node (lf 10920688686960707141640) (lf 53332690001951) (lf 10920688686960707141640) (lf 10920688686960707141640))) (node (node (lf 22541666164743) (lf 68723839311901) (lf 2023607) (lf 22541666164743)) (node (lf 30238247673875) (lf 113263121064070) (lf 3440961) (lf 30238247673875)) (node (lf 53328528793629) (lf 120960574963860) (lf 138548935098396) (lf 53328528793629)) (node (lf 12483674284) (lf 1585320401457348640) (lf 12483674284) (lf 12483674284))) (node (node (lf 110511187435657) (lf 139100905906333) (lf 1139548160517701820) (lf 110511187435657)) (node (lf 100615582834823) (lf 1794255) (lf 3539287) (lf 100615582834823)) (node (lf 88521357631641) (lf 14832853147) (lf 105565330604086) (lf 88521357631641)) (node (lf 35737416622121) (lf 127558517031076) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 10134659219) (lf 105015642808479) (lf 3187075) (lf 10134659219)) (node (lf 1261021641035644936) (lf 1712209) (lf 3383707) (lf 1261021641035644936)) (node (lf 1351717) (lf 139103053766869) (lf 1736788) (lf 1351717)) (node (lf 8855234388183685070992) (lf 16175177933) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 13221666949) (lf 1107986125593821334) (lf 2023635) (lf 13221666949)) (node (lf 99516339658901) (lf 13758963909) (lf 3457321) (lf 99516339658901)) (node (lf 85837127663781805736230924) (lf 123709085524113) (lf 123155503644696) (lf 85837127663781805736230924)) (node (lf 128104447402121) (lf 6376054863) (lf 128104447402121) (lf 128104447402121))) (node (node (lf 22541666230281) (lf 103916399665309) (lf 2097398) (lf 22541666230281)) (node (lf 30238247673863) (lf 12101532530700077023240) (lf 3547567) (lf 30238247673863)) (node (lf 53328528793617) (lf 52232641372183) (lf 116558836432926) (lf 53328528793617)) (node (lf 11879686309) (lf 141302345490593) (lf 11879686309) (lf 11879686309))) (node (node (lf 15944059559941) (lf 35738356244535) (lf 25636356158) (lf 15944059559941)) (node (lf 118208171532435) (lf 14832771277) (lf 3408225) (lf 118208171532435)) (node (lf 106113677910169) (lf 1810525) (lf 131953610063926) (lf 106113677910169)) (node (lf 35737416572945) (lf 62129453998121) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 7748434236364146507923) (lf 1441187619047702560) (lf 3326211) (lf 7748434236364146507923)) (node (lf 88520954929289) (lf 62128917192781) (lf 83572547584016) (lf 88520954929289)) (node (lf 99517413499013) (lf 139103322218709) (lf 1835104) (lf 99517413499013)) (node (lf 12550856883) (lf 16980484269) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 11208302727) (lf 9224227824150620029082) (lf 2056371) (lf 11208302727)) (node (lf 117110136316053) (lf 14295867589) (lf 3309867) (lf 117110136316053)) (node (lf 6936696433977169445004) (lf 14430150867) (lf 92369446043676) (lf 6936696433977169445004)) (node (lf 1044928033423917192) (lf 123710025162959) (lf 1044928033423917192) (lf 1044928033423917192))) (node (node (lf 84122371432583) (lf 106115557138589) (lf 16980598971) (lf 84122371432583)) (node (lf 47832447049751) (lf 128106595147913) (lf 3244363) (lf 47832447049751)) (node (lf 53328528777241) (lf 1540282755446259734) (lf 131951999451166) (lf 53328528777241)) (node (lf 15906218149) (lf 9445746397716005126304) (lf 15906218149) (lf 15906218149))) (node (node (lf 95118293082253) (lf 4362592287) (lf 17249050817) (lf 95118293082253)) (node (lf 118209782210711) (lf 5436465223) (lf 3539297) (lf 118209782210711)) (node (lf 123708011454623) (lf 68725987057749) (lf 117660629778496) (lf 123708011454623)) (node (lf 106114751783081) (lf 1908937) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 15944596496389) (lf 141300197728433) (lf 3547567) (lf 15944596496389)) (node (lf 84122707067016) (lf 62128917192721) (lf 100065222246416) (lf 84122707067016)) (node (lf 1368103) (lf 139103322218653) (lf 2064508) (lf 1368103)) (node (lf 103915996995749) (lf 16108085454) (lf 103915996995749) (lf 103915996995749))))) (node (node (node (node (lf 1204359) (lf 103366241058964) (lf 141303419347121) (lf 1204359)) (node (lf 83417800140907063963435012) (lf 9445602264933595480224) (lf 3408153) (lf 83417800140907063963435012)) (node (lf 837756402579759250) (lf 123709085573265) (lf 138548129792016) (lf 837756402579759250)) (node (lf 95668787273862) (lf 1826911) (lf 95668787273862) (lf 95668787273862))) (node (node (lf 13355901063) (lf 35738221977629) (lf 1024053) (lf 13355901063)) (node (lf 6641530511650192507012) (lf 113812943986823) (lf 3522871) (lf 6641530511650192507012)) (node (lf 7010483411371519295630) (lf 1744981) (lf 123155772080156) (lf 7010483411371519295630)) (node (lf 1433773) (lf 1843297) (lf 1433773) (lf 1433773))) (node (node (lf 92919001325701) (lf 103915996946589) (lf 1153060609606910172) (lf 92919001325701)) (node (lf 87421443301511) (lf 181425459019852) (lf 3359063) (lf 87421443301511)) (node (lf 53328528744465) (lf 1108003719927611542) (lf 1376296) (lf 53328528744465)) (node (lf 12819226791) (lf 15637979301) (lf 12819226791) (lf 12819226791))) (node (node (lf 7674638256168252850312) (lf 106115691372703) (lf 17248821441) (lf 7674638256168252850312)) (node (lf 18143619768341) (lf 16040730831) (lf 3449251) (lf 18143619768341)) (node (lf 123708011454621) (lf 123709890978005) (lf 1638472) (lf 123708011454621)) (node (lf 106114751766673) (lf 15638012073) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 855784546461073558) (lf 9445818463007429755056) (lf 11074084997)) (node (lf 99516339626131) (lf 46734412161093) (lf 3522841) (lf 99516339626131)) (node (lf 1286173) (lf 132506252353741) (lf 100065759117336) (lf 1286173)) (node (lf 10920940888539839889416) (lf 6510338127) (lf 10920940888539839889416) (lf 10920940888539839889416))) (node (node (lf 40133852209159) (lf 106115557187765) (lf 16577650871) (lf 40133852209159)) (node (lf 47830433718291) (lf 117661570228358) (lf 3473729) (lf 47830433718291)) (node (lf 35736342749209) (lf 117112082825364) (lf 92369580261406) (lf 35736342749209)) (node (lf 1417261) (lf 12986944728738600452128) (lf 1417261) (lf 1417261))) (node (node (lf 110512261177481) (lf 7084401006900703232156) (lf 1153060608667254972) (lf 110512261177481)) (node (lf 118207768879239) (lf 14631420108) (lf 3277149) (lf 118207768879239)) (node (lf 106113677910173) (lf 14967070931) (lf 116560447045686) (lf 106113677910173)) (node (lf 62126769446959) (lf 129757540286628) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 10403094675) (lf 864796144299262110) (lf 3227907) (lf 10403094675)) (node (lf 1261025489527685128) (lf 53331750412361) (lf 3441023) (lf 1261025489527685128)) (node (lf 99517413531813) (lf 121510733455517) (lf 131955623329876) (lf 99517413531813)) (node (lf 12282405043) (lf 139104396091597) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 13221798021) (lf 1107989974220062870) (lf 2023603) (lf 13221798021)) (node (lf 117108525703317) (lf 14295834821) (lf 3506473) (lf 117108525703317)) (node (lf 88521223397525) (lf 132505178546321) (lf 1245208) (lf 88521223397525)) (node (lf 128104447385737) (lf 6376054815) (lf 128104447385737) (lf 128104447385737))) (node (node (lf 40133852274697) (lf 139100906021045) (lf 2015464) (lf 40133852274697)) (node (lf 47830433718279) (lf 12101532530700077006856) (lf 3178821) (lf 47830433718279)) (node (lf 53330676293663) (lf 188022797295686) (lf 117658348077086) (lf 53330676293663)) (node (lf 12685025453) (lf 1153045214564942032) (lf 12685025453) (lf 12685025453))) (node (node (lf 42333143965709) (lf 4362592315) (lf 210014103650366) (lf 42333143965709)) (node (lf 118209782145171) (lf 15906513101) (lf 3440993) (lf 118209782145171)) (node (lf 123705863954585) (lf 53332555817045) (lf 138550679928886) (lf 123705863954585)) (node (lf 62126769446953) (lf 1974505) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1220629) (lf 1441187619047604256) (lf 3350935) (lf 1220629)) (node (lf 720660063086346376) (lf 62128917192777) (lf 85771570872336) (lf 720660063086346376)) (node (lf 12148121765) (lf 123709890928797) (lf 131956428636256) (lf 12148121765)) (node (lf 12282388627) (lf 1135039063399170220) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 13355786375) (lf 1548349) (lf 1859795) (lf 13355786375)) (node (lf 99516339626117) (lf 14295801989) (lf 3326251) (lf 99516339626117)) (node (lf 8117288054694580748428) (lf 14698586323) (lf 100066027552796) (lf 8117288054694580748428)) (node (lf 1044931881915957384) (lf 123710025097375) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 92919001325703) (lf 139101174472885) (lf 2072701) (lf 92919001325703)) (node (lf 47832446984199) (lf 1044949476249747652) (lf 3260747) (lf 47832446984199)) (node (lf 35736342732817) (lf 135804653068487) (lf 138549069316126) (lf 35736342732817)) (node (lf 15906349229) (lf 1153045214564843680) (lf 15906349229) (lf 15906349229))) (node (node (lf 96217938927759) (lf 4228309023) (lf 141304224686305) (lf 96217938927759)) (node (lf 118209782145159) (lf 7449747535) (lf 3285391) (lf 118209782145159)) (node (lf 88521223381137) (lf 53332555767837) (lf 123158187999296) (lf 88521223381137)) (node (lf 106114751783057) (lf 1908905) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 29139004497941) (lf 141300197728417) (lf 3383707) (lf 29139004497941)) (node (lf 87971199107208) (lf 123709085573321) (lf 109960827043856) (lf 87971199107208)) (node (lf 1324087980348203014) (lf 139103053717709) (lf 138554572243056) (lf 1324087980348203014)) (node (lf 103366241173668) (lf 16040706222) (lf 103366241173668) (lf 103366241173668))))))
set_option maxRecDepth 65536 in
private def p2613685 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e1078417042d 0x85e24484e709ad 0x7bc1094581875a 0x27c0b882068b07) (w 0x161e12f84548b0b 0x121423f84c70679 0x13b4263433d81de 0x129627684a48b13)) (q (w 0x3aa2c5c20d090a 0xfac223458d8172 0x41a2c8c43b0b1f 0x1212037c11700de) (w 0x115208bc3390b12 0x11e6264847909de 0x1326223841b0659 0x22277c4ed09d5))) (q (q (w 0xce22c9c0c1018e 0x2f41cb859588f2 0xd0c20a83488b2f 0x29414c832e8687) (w 0x16661f585708693 0x3fa2cdc411088d 0x9a40d6459d82ae 0x55407f426384c6)) (q (w 0x167e1f3843884d3 0x13b426945a188b6 0x16961d885a389d6 0x12a423f84eb08a9) (w 0x169e26983b089d7 0xf22262c4e90989 0x136c26c45a987c2 0xec42d6c4b10b57)))) (q (q (q (w 0x16962d284548b5f 0x11522d8c5af04f1 0x13b425445b384b2 0x16d61f1843889db) (w 0x6b22dbc4170401 0x96413b45b983ca 0x16f621684368b77 0x10d22dfc42b0869)) (q (w 0x7cc10045c1885a 0x17161f384368b87 0x127a2e3c23f0895 0x10da24fc1a508ee) (w 0xc7419645c98856 0x1736125844a8b97 0xcb22e7c43d0359 0x12c413b45d18706))) (q (q (w 0x6b223dc4d908f6 0x13a425044d9836a 0x7bc12582008943 0x174e21d835289d3) (w 0x173224ec49d0349 0x131c19c45d586fa 0x40223fc4d308fe 0x8522ebc161012a)) (q (w 0x96413a45d9885e 0x177614f832e8bb7 0xf322efc2db07ed 0x4dc28545e1852e) (w 0x4dc12e82768bc7 0x12e627384b88bcb 0xec415a84d789ae 0xf340de83f68bcf))))) (q (q (q (q (w 0x9240d645e98792 0x7bc1014237846e 0x17b621285188bd7 0x6b21f9c3f30791) (w 0x115211cc239049a 0xe442d2424d8b46 0x11dc23a45a584ba 0x6e420385de88eb)) (q (w 0x5cc1e581a1079a 0x9ac0dd81ac88ef 0x7bc2c182030402 0x132e26d84ca8bbf) (w 0x13a22e1c08f0b85 0x16b413a45ef813e 0xbdc1d945f1875a 0x123e23e848e8be7))) (q (q (w 0x90413145f581e2 0x17de0a7828b0512 0x22fcc2fd0761 0x3c2237c47108de) (w 0xd407744718b02 0xe2c1c885368b03 0x17ee0f781fe8a6f 0x129a24cc47d0931)) (q (w 0xf5415a44a788fa 0x128a2fec03b05ee 0x5dc2fd447d88fa 0x69624d81a48947) (w 0x6b224dc4bd058d 0x8d40d644bd845e 0x13942714235848e 0x17fe009820089c7)))) (q (q (q (w 0x10ca300c1bb0401 0x1174219460388b2 0x12ee27284ba8c0b 0xbf427f46078916) (w 0x12b413b460985ee 0x18361fa83ca8c17 0x183e0a4813d0a41 0x11ae236846b0001)) (q (w 0x122c236c4e50929 0x13961af83ac892b 0x1222308c0b501dd 0x139e256848989ce) (w 0xcc078461381d6 0x131a041c0830c2b 0xa7c1e644c789da 0x185e27380ee89db))) (q (q (w 0xec077461984f2 0x181e30380ee8c37 0x115230ec29f0661 0x1d230fc25d0722) (w 0x17d426e46218206 0x188e19085d08beb 0x3fa2cbc25f0b2d 0xd12026c04d02a6)) (q (w 0x8ec25e4625863a 0x184e3098278897b 0x1152313c31d065d 0x84a314c39704ba) (w 0xec0c8462b8192 0x77c25e462d87aa 0xcaa317c289050a 0x18c61ba8435082a)))))) (q (q (q (q (q (w 0x105c22483c503fd 0x18ce21c84350822 0x112420e81b503fd 0x6a413746358372) (w 0x119c2df4637834e 0x7bc2ff85fa8c73 0xc8c1cc83408bff 0x8c412081ac8c77)) (q (w 0x90614683ce8463 0x85231ec3dd086d 0x3fa31fc0270052 0x3c1014641803a) (w 0x161a321c0990202 0xc141df4645872e 0xe641b583ba860b 0x3fc00680fa8c8f))) (q (q (w 0x192e04a82068c93 0x12f413181c30511 0x79c131464d8476 0x72a327c2850516) (w 0x193413181df00be 0x1936327823b097a 0x6b2328c41d0401 0x3c103465384c2)) (q (w 0xfac2244655801a 0x13660e284d88caf 0x7fa32cc09d065d 0x1084101465b8842) (w 0x197e18e86588cbb 0x2330c2d70781 0x864137447588ea 0x9460d5825084df)))) (q (q (q (w 0x852331c1790405 0x19960f78583038e 0x80a137c58304de 0xc07146018c02) (w 0x12d42594005800a 0x199e12982108967 0x9ba0f5c1b503d5 0x7bc10086650bbe)) (q (w 0x19a614b832e84df 0x140a335c4670b81 0x1820ecc57b03b2 0x2a2336c01d0042) (w 0x842337c0070006 0xdd41964671804a 0x90c11981ac8ce7 0x19de008832e8ceb))) (q (q (w 0x19e620a809b0202 0x111a33dc0c901f5 0x18c61ba86310786 0x19f62be822d0a51) (w 0x38a33fc4b304ed 0x160a071c1ef03e6 0x10ac2184681885a 0x1a1621684328d07)) (q (w 0x18aa343c4630b69 0x92431a462b885a 0x18d60ac864e8493 0x1932318c45b0c61) (w 0x19942ef464d82b2 0x623980008bbf 0xb1a239c4bf058d 0x130c16344bf8982))))) (q (q (q (q (w 0x123626d848c858f 0x11ca248c4b50921 0x1344240447389be 0x626880008903) (w 0x169225ac4d1097d 0xf7c23b44bf826e 0xf6414b82c488ef 0x129c10643138626)) (q (w 0x7cc10144a789e6 0x80a261c1730983 0xc8400444d182e2 0x77c0f3865289b7) (w 0x173a26fc28b050a 0x6e6227844b0372 0x77e0f381df0359 0x11520f3c0ad08dd))) (q (q (w 0x107422645a58712 0x193e03e80f08b9f 0x646077820b0321 0x1d2105c1d704f1) (w 0x40c0f9832501aa 0x123c0c84103811e 0x168c1d641918932 0xd5c1c485a50933)) (q (w 0x1696056820c8b47 0xd5c329c3890759 0x1a26051832c86af 0xd64329468b8706) (w 0x1a3603c80008ca7 0x79a17ac2f50765 0x97c10641e7816a 0x7bc100468f8162)))) (q (q (q (w 0x37c06b80088d23 0xc404280f08d27 0x8fc11e852c8d2b 0x1a66177849a8d2f) (w 0xd9234dc23f0bf5 0x11bc267807b00f2 0x114203cc49b08e6 0xb7e1c783b105be)) (q (w 0x221b2c31d0d11 0xec0784451802e 0x133e016861088e7 0xfea308c42f0b05) (w 0x135c15b43fb89c2 0x19a234ec3b109c3 0x12cc13a469f8126 0x122425682748d43))) (q (q (w 0x1a9627785b28d47 0x832273c4e701e1 0x9dc353c4a9094a 0x122c25d82b68d53) (w 0x8f40518690856f 0x126624c84548d57 0x16fa356c4e704ed 0xe2425a46af88b2)) (q (w 0xe2424d46b1871e 0x125407746b3871e 0x12cc0c88276892b 0x6460eb83b109ba) (w 0x193431781c90979 0x6b20e4c1590c6a 0xec20f0c1e903c2 0x18be07881e9842e))))))) (q (q (q (q (q (q (w 0x22270c4e10755 0x8f4103464d814a 0x78e0f180648d6b 0x193235bc31d0691) (w 0x1224305464d8126 0x1aa612c86a88c17 0x10d235cc093065d 0x116421c46bb88b2)) (q (w 0x1afe23285c08d7b 0xd02360c45d0869 0x2c03246c38546 0x119421c400b80ce) (w 0xec2033c3e300cb 0x1392362c14705f2 0x116c21a44e58286 0x12404c81008d8f))) (q (q (w 0x1b2e21686c68d93 0xab2366c3750661 0x7407e46cf803e 0x11fc1d646d1842a) (w 0x1b5602281008da7 0xab236bc0410011 0xd1c1a286d985d2 0x3fa36dc42b064a)) (q (w 0xf40a986dd818e 0xf406780fe8dbf 0x3ec00d81008dc3 0x40413f82068dc7) (w 0xa4a372c011002e 0xec2149c46b096e 0x10ca25bc137071a 0x70c03046e787ae)))) (q (q (q (w 0xc741a346e980be 0x10b433886808dd7 0x2e419c467183de 0x1bbe22e85be8ddb) (w 0x166e1f5859b0d75 0xa0a378c31d0655 0xcaa379c15903be 0xdd422746f5852e)) (q (w 0x91e12384a28def 0x1baa37cc09f0cc5 0x5419640df81be 0x4f41d946fb8656) (w 0x8040f984508dfb 0x1fc0754451840e 0x2041af83288dff 0xe2c12c84788e03))) (q (q (w 0x13961c584e488f3 0xcc22e3c45d0b8d 0x176a381c0a10532 0x1c1611385db8286) (w 0x81a22fc45f0b1d 0x8f4086470782e6 0x55408447098436 0x6f40bd410982c2)) (q (w 0x1c360aa80fa8e17 0x1752387c2450895 0xc1c1df45d588b6 0x1c461ef8438877f) (w 0xba61a282e9068d 0x172a389c42b0689 0x131438047158706 0xb6419747018956))))) (q (q (q (q (w 0x1a9c13a4717865a 0x1c6e09b83ac8e33 0x10e238ec1d504ed 0xf5c21c471f88ce) (w 0xd12391c4630e43 0xd0a013c341004e 0x36e06d82ab8556 0x1c96215831d004d)) (q (w 0xeea393c3eb0795 0x1044318472982a2 0x10c2318c439086a 0x132436684150786) (w 0xdc07744c98ce6 0x1cae1ee84388d9b 0x189a396c38b0b65 0x25c2e8472f852e))) (q (q (w 0xa0e13182828ba3 0x9a398c3010589 0x112a399c4110836 0x198422747358232) (w 0x1cde09782748cc3 0x22c0f9832500e9 0xc841964075818a 0xaae06782aa8e73)) (q (w 0x174a39dc3210cd1 0xb4c1e045d38732 0xcac20d84468e7b 0xfda169c2d305ae) (w 0xc8c01341bf837e 0x114e12c84528e7f 0x16d23a0c3e3086d 0x50c13a474388b2)))) (q (q (q (w 0xd2c15683408e8b 0x1d1e38b8385059a 0x1bc23a4c09d0b95 0xc8c1a2474b852e) (w 0x1d3e20f83c88e9b 0xf223a8c1f70429 0x1c2e20f83cd0e16 0x3fa046c08d0e75)) (q (w 0x334368473b8082 0x1d4e1ba832a8da3 0xe923aac09d0405 0x94c33f43a58596) (w 0x1d5e21786248cff 0x1d6621683d7086d 0x80a3adc42d0c79 0x223aec1730116))) (q (q (w 0x7fa3afc08b0132 0x16e23b0c17303e2 0x92c29045b983ba 0x52c09b84f88ec7) (w 0x178e0a485e28ecb 0x174e1b483230ba5 0xbfe17f8309059d 0x18a2184c0d10685)) (q (w 0x1b02314c4a909de 0x2643314767885a 0x1a8e35180ea8ed3 0x1ab601a81d50d59) (w 0x1dae3aa83c70cb1 0x3c2268c0a509a1 0x116c2df476d806a 0x1dc621182028edf)))))) (q (q (q (q (q (w 0xa823b9c45b0871 0xc8434f477585b6 0xa0e0aa82828d3f 0xf223bbc22f0ec1) (w 0xd6c17a477985ae 0x1dee1c583aa85eb 0xf023bec37d0895 0x97413a42e585ca)) (q (w 0x1e0602381008eff 0x103420782e707fd 0xa8600b82a085cf 0x1c4a1bcc3790cc1) (w 0xb5416943ff863a 0x37e21780de85a7 0x1642206c4590b35 0x1c36d440f86da))) (q (q (w 0x166e00a86e48b23 0x1722330c1450d59 0x7cc3ae46ad87be 0x6460a481908db7) (w 0x1732346c07d0d19 0x113a1b8c43b06e2 0x105c3b542db85b6 0x1c822e6c435082a)) (q (w 0xb6415046e588b2 0xfac20683c90796 0x1c4e08b80ea881b 0xce2390c0b901d9) (w 0x120c043475d815e 0x26436a408788d6 0x31404580fa88d7 0x5543a380048907)))) (q (q (q (w 0xc08086fb01fa 0x8fc0f78417008e 0x2740b88207047a 0x5c626884230692) (w 0x1c1a0ccc1830331 0x6640d644d1813a 0x7cc004803f0b72 0x8ec11781730406)) (q (w 0x5c60b8809d09a2 0x66627c81410a35 0x664096813509ed 0xbf417c8568826b) (w 0xb9617283ba8333 0x2e405d80bf010d 0x940148342810f 0x6c00f834285f3))) (q (q (w 0x15a618382ce89a3 0xb441d646d58622 0x97439b42d18762 0x1cde1ef85bc8e0f) (w 0x1d1e2b884590add 0x187c350c6a109e5 0xb1a30fc13704ba 0x7cc004476b88ea)) (q (w 0xb6a3c1c1ff0caa 0xd4408642db85b2 0x3443ab407380e6 0x4bc0598712821b) (w 0xa3e147876a86a3 0x1d5e14c809b0661 0x18f2120c16d0481 0x9432047858856))))) (q (q (q (q (w 0x2f409b86a8804b 0x52405c86a88c83 0x1e1e18e87528d53 0x1e261ba831d0df5) (w 0x1e2e12e812f04ed 0x7fa2cec0c90b39 0x89424f478d83e6 0x105c0ff478f8442)) (q (w 0x1e4e01482ac8f23 0x1dea2d3c2f70b4d 0x25c07d477b85ee 0x139e27382788f2b) (w 0x96405c84a70b65 0x17ce2fa85f28b67 0x11d2056c0ad01d5 0x1bb22fac0af016e))) (q (q (w 0xd6c1d946ed8b12 0x96c12b849c86b7 0x286050861c8f2f 0x188230ec1610f29) (w 0x52c38e462183ee 0x44608882728e3b 0x13a23b1c23f0ec5 0x9940d64795812a)) (q (w 0x1e66109826184c2 0x1e6e2b2837d0a45 0x44a222c445079d 0x2ec106405980b2) (w 0x44e06080088177 0x3ea201c1d70805 0x89424e479d8156 0xa9419d42218442)))) (q (q (q (w 0x5cc2fd40bf817e 0x9b413581ac8677 0x23c04f8008893b 0xb74163479f8a12) (w 0xec41ab82d10bea 0x39e1c580e7010a 0x1ddc1f085b90341 0x31c07b42dd82e6)) (q (w 0xf6c0cf40c7807e 0xa3e148828e833f 0xa4606980d90011 0xf6e03d808508e9) (w 0x4020f0c1e1050d 0x55c07d4197832e 0x30c00442878192 0x20428a45b9819a))) (q (q (w 0x39c19b45f58a4e 0x39e26585ab0672 0x7bc300879904dd 0xc06680a8866f) (w 0x116c3be44cb80da 0x1df61ef84368eef 0xce23ccc38b0da5 0x2e423cc38b08f2)) (q (w 0x192e125864a8f43 0x1d8432d860d0359 0x6740d081c3046e 0x4ec12c86a28c1b) (w 0x11c01f80088d47 0x25411a82068ec3 0x10e420984768f47 0x1b6c3b083df086e)))))))) (q (q (q (q (q (q (q (w 0x1e962cb853a88ef 0x15d42bd835f0ef5 0x5cc30647a78a52 0xf7c36d87610c1b) (w 0xf9435e447788ee 0x175412586508d7b 0xf2c00a87748bab 0x10942be4015879a)) (q (w 0x1b6e21285568ca3 0x104c20b80150405 0xc9c1ef8173086e 0x15e621285788ec3) (w 0x11742e384110865 0xf2c14a81be8b8f 0x1a1c2098791079a 0x1a1e0b983e70b8a))) (q (q (w 0x1b6a283c04f0a0d 0x1a1c2f685790f42 0x170c02180088eeb 0x1a5c29682dd0b0a) (w 0x16161ae835f0ac6 0x1b4c16e81470a0d 0x2e4212838b0ac6 0x17b42bc85850db6)) (q (w 0x11dc39b86870eea 0xd7c2f842dd8ec2 0x96409f85150716 0x87c11f879f0a22) (w 0x243c184f50986 0x157a283c1730a1e 0x87c11f85270d46 0x130c0ff8077011e)))) (q (q (q (w 0x154400480b903e6 0x130c004451182e6 0x24047851e8987 0x154149455f8f42) (w 0x131408a832900ae 0x137426a80b70922 0x13f41c584e50da6 0x87c3d0835f0292)) (q (w 0x2a403481f303fe 0x1dc193855f021e 0x15e2e1800880ab 0xd7c2e387630a42) (w 0x8fc3c6406986aa 0x13da08ac54d0012 0x4f40a3876300ae 0x1a408a80b90f32))) (q (q (w 0x141c28884c300aa 0x10c025804f0b42 0xf9c0b982dd0c1a 0x11dc39b87610562) (w 0xdac1bd82ce809f 0x13e027854a80ab 0x3ba02bc60b01dd 0xdf43944069856e)) (q (w 0xa141fa8262822b 0x10a402742938892 0xb1417182ae809f 0x104c1e642b78586) (w 0xdae31f800885bb 0x51401b81db09cd 0xc3e18783c0806f 0x16bc0a581db04ed))))) (q (q (q (q (w 0xaca1bdc2fd0296 0xe5c1a842b385da 0x154c365857485db 0xfd6208865686a3) (w 0x154a0dcc1c50371 0x8fc2a54449885a 0x130e2db854a88ef 0x10a423b86330a95)) (q (w 0x11742b044d58ac2 0x51c2c044d589aa 0x85c0a3876c89cb 0x77a27ec1470bf2) (w 0x56426f82890466 0xf7421844df84ce 0x127411b84a28a0f 0x1e2288c6810cca))) (q (q (w 0xbd41ab802d05e2 0x21407786d30762 0x162426984cd091e 0x152a03cc38b0672) (w 0x6ec0bd42f18852 0xa6c0bc83cc8377 0x13362cb85508537 0x153605c838b0b29)) (q (w 0xfca0f0c26303c1 0xfc40d643f3852a 0xf2c16d82a08abf 0x116432b84190792) (w 0x3ba150c3d707d6 0x5fc0c6402d805a 0x96c24987970366 0x3a413b82790002)))) (q (q (q (w 0x1e42588497016e 0x39c354807b010a 0x13540eb843f0292 0xec317407b8716) (w 0x86412740e78292 0x5fe17b80e681d3 0x63601d813b09cd 0x12da0d9c1cf0441)) (q (w 0x16c20e7c5e50b5a 0x7bc3b4424f8296 0x12de2d086868927 0x170a206c3d70819) (w 0x108c19644e78496 0x92c05183830402 0x160622d86308af3 0x180a2c2c03b0e41))) (q (q (w 0x1b410945a187c6 0x8040bb80a9093a 0x7bc21685fb0bfe 0x184c05586648153) (w 0x16da2d6c21f046e 0x10322dbc24b012a 0x14ea206c6bb0826 0x1d6c2b345c3893a)) (q (w 0xa4424e86808b8f 0x16b22f6c5ef048e 0x17b429380a90276 0x3942bb853903ae) (w 0x113a2d6c42d0d76 0x92c1be85fb078a 0x17b622d872a878b 0x135405c84790ae9)))))) (q (q (q (q (q (w 0x15a22f6c5530bda 0x13fc1c383bd05ae 0x54422786610b2a 0x148c3cd824b06e2) (w 0x116c176853304b2 0x135405c84790aca 0x4ec2c5858c86e3 0x2e42f68371077b)) (q (w 0xdc626a855304b2 0xdec055804d0a05 0x15ec29d838b08f2 0x165c12c85750a2e) (w 0x1d0c395845b09ff 0x171c1b884d50aa6 0xc9c206437185e2 0xdc61b885668a67))) (q (q (w 0x52438980ab0a21 0x10b436385450716 0x4541de851c8a23 0x16542a2838708b6) (w 0x150412c80b908f2 0x1354176852f0a22 0xef63ad8540822b 0xdec055804d09f5)) (q (w 0x116c2a2838b08f2 0x15242cb852f0e56 0x14341de82590e86 0x13541b88543022a) (w 0xac4299404d85e2 0x15541c5817e822b 0xbdc2bd417f8aa2 0x5fc2d6838b01ce)))) (q (q (q (w 0x5fe26a82ed064e 0x14a4054821f0319 0x15ec0eb80e50a76 0xbb41938685078a) (w 0x4540bf845b09aa 0x162c2c240a98aa6 0x135405482590172 0x50c33f84dc8153)) (q (w 0x14ec29487a70c56 0xd442bd82f7039e 0x145c3ca857b03ae 0x1354054811503de) (w 0x5fe2a986cb0aa6 0x3dc0bc803d0011 0xf604a864b09ce 0x14a43d3814308f5))) (q (q (w 0x2ac2818153007a 0xe2c23c837b0a76 0x15ec0eb859704b2 0x145c2ba803d89aa) (w 0x2a60bf80a9022a 0x63612c84eb04e5 0x8341db83350565 0x2fc147832906aa)) (q (w 0x162426284b90176 0x12a425584ad094a 0xe4c1ca838704e6 0x15ea05dc259031a) (w 0xf4c10f80bb03ae 0x116c08a84390c66 0x2a626a817f0152 0x151a05dc3d50af5))))) (q (q (q (q (w 0x136178804d0152 0x112c227843d0abd 0x13c02640a98472 0x14ac03c851c809b) (w 0x1dc274843f0102 0xe2c1af86d280f3 0x1dc27480790a12 0x50c0a4850880f3)) (q (w 0x1e605585f500f2 0x10b419b85a109d2 0xbc426a804d00ee 0x147c0438478817f) (w 0x1552042c081010a 0x1ee3d0854100f6 0x10c2043c4ff0a1d 0x92c22c83e307ea))) (q (q (w 0x135403d81f9010a 0x4543a18086822b 0x51402b408789aa 0x21c2ba4035806a) (w 0x15e02682f1017e 0x1164274807904dd 0x9c403b842d0b82 0xc9c150407989aa)) (q (w 0x13540fc80850496 0x1e428b84d500f6 0x13402b82f10aea 0x154c07284fe80af) (w 0x1d6c02b84d50e86 0x334249800880f3 0xbc4138826f0186 0x10b4026807709aa)))) (q (q (q (w 0xf42b3407b80ae 0xf629985470aa6 0x15d2042c11104ed 0x1e4178807b007a) (w 0x204294403d80ae 0x1dc2ea80578a2e 0x1e6178803d009a 0x14ea03dc3a706a1)) (q (w 0x2ac05e80fb02ae 0x75c35380848103 0x1dc04085290af6 0x16dc03d854704b2) (w 0x1e4363872b081a 0xf422d804d064e 0xce201ec2f109aa 0xe5c12e8277098e))) (q (q (w 0xf2026c0b3025e 0x2bc389403d809e 0x1e622d8430809f 0x3aa03dc0910c45) (w 0xe3405983b1042e 0x13b400983308103 0x6cc13b4085853e 0x18a043c79704ea)) (q (w 0x18e08281250daa 0x2f614281b90515 0x1c1a05fc1c50359 0x74c3cb41118c52) (w 0x16c0a88062822b 0x9d408a827880c7 0x4540d18220822b 0x2440044087810e))))))) (q (q (q (q (q (q (w 0x7ec0d88278822b 0xe2c3764125844a 0x63614e82ce82ff 0x68e01782a50679) (w 0x68a016c0b70059 0x194c34c41a3816e 0x16c20d8c2d10762 0xfea0d9c2f703ae)) (q (w 0xfc40f041b9893e 0x716225844f087a 0xa5c1ec874f0cd1 0x173421c41cf87d6) (w 0x78618f832a83a7 0x1fc38941fb86da 0x88605c813d041b 0x7161c1814f0389))) (q (q (w 0x1c3a112c3e30861 0x181c15a42398706 0xa3e20d87528517 0x132203cc41100f1) (w 0xf0c14742a186ea 0x1e41ba86f70896 0x159a03cc3750896 0x9140e2428f8176)) (q (w 0x14a409e8516838b 0xbcc1b083b2854b 0x7360e682768567 0xcb407c83210dad) (w 0xe0c3ab85930eae 0x96c0e640f9812e 0xc6018864e839b 0x9e212dc4ef05bd)))) (q (q (q (w 0x154a115c22b03a2 0x53407c42b58172 0xb4605c86fe81f3 0xb061f082970581) (w 0x1c2a16fc7a10aa5 0x7c15f42ed8136 0xc2c1674327858a 0x1854000430b8602)) (q (w 0x52c27b43298d1a 0x1e4c10743358286 0xcf605286628673 0x10da1a8c31d0681) (w 0xbb419543718826 0x104c2f442ed8662 0x86c08c81068727 0xc6a038c12100e2))) (q (q (w 0x46616582cd081e 0xc6a090c3690dea 0xda416582cd08be 0x10ac2b943958876) (w 0x16621cac3950a0e 0xb2c166831b0232 0x4842b64119887e 0xf408c8507082a)) (q (w 0xedc21d8447072a 0x4661b483bb02b6 0x41c1a180070559 0x1c6225821b00e2) (w 0x10ec1dd87350ba5 0xb34038410786d2 0x4641b483bb0876 0xf42b981070ba6))))) (q (q (q (q (w 0x86c03740718e56 0x10ec18f867306a6 0x10ec225856d06d2 0x1c408c83690776) (w 0x51409784f880df 0x1be1cc806e80e3 0xefa083c2e3059d 0xfe422b4119873a)) (q (w 0x96438c4121871e 0x6a40d581ec82b7 0x5e432e84ec8353 0x105c21183408357) (w 0x86e113861e83db 0x1702114c22904e5 0x1b4070427388d2 0x2ac03b85de81c3))) (q (q (w 0xd1a165c0ef01e2 0x10bc068810d0db2 0xe1c361410d863a 0xda6358879686a7) (w 0xf021c7c3770661 0xeea16dc2db0236 0xddc1b2439586ce 0xd06215834086cb)) (q (w 0x9a1cbc4a708a9 0xe6401343bd873a 0xf163bc85e8877f 0xcba1eac09b065d) (w 0xf8e10383e1878e 0xb9a0c9c4950325 0x6d60d381b5037a 0x1b9a173c2970e15)))) (q (q (q (w 0xf842e443f188ca 0xb9e173866887eb 0x8a21fcc3a10e99 0xdcc187422983ae) (w 0xfee19086b8861f 0x632207c3990e99 0xa641ea43a18742 0xf561b7832c8533)) (q (w 0x15f21c7c097071d 0x4426d443d8b02 0xe3c3718101065a 0xe12008c16306ee) (w 0x186a1c7c2c9059a 0x12a2223c3b1042e 0x105437a44558d4a 0xc05344578862))) (q (q (w 0x139417e81e888bf 0xe8c1d041e9828e 0xd4621583508743 0x11ee1c881310761) (w 0xe92024c0490dad 0x35c10a43a58592 0xb0224ac42f03ee 0x19da160c043054e)) (q (w 0x97c24c409b8136 0x179a24cc12d0722 0xd1c1a282a3070e 0x12ae18e85dc894f) (w 0x2225cc4690b7d 0x1b639283ff00da 0x13161c8824d0e35 0x1b3222fc00708bd)))))) (q (q (q (q (q (w 0x1acc0d84147828e 0x1bec03685ca8363 0x5941dc44c7863a 0x132612c871c8773) (w 0x2fa134c0cb04d1 0x1b3a05fc219036e 0x6de1748347057a 0x2210cc4ed0011)) (q (w 0x82a10cc21902f2 0x128a105c03b0c2e 0x146a15ec261097a 0x4cc29c44a3825e) (w 0xdbc22f44bd8a02 0x135618f832f0656 0x11ba26dc373059d 0x31a272c031005a))) (q (q (w 0x116c15040c782aa 0x1e622d80788543 0xefa0d5c0a50355 0x99415e43bf8646) (w 0x71623081c484cb 0x20201ac1d50069 0x41416740818262 0x7560d38250820b)) (q (w 0x3c407780b507b5 0x3be179835a816b 0xbc23a83db0159 0x15f2056c0b50066) (w 0x2643c040b5884e 0xaf604c820684a3 0x4ec12c86a108a5 0x246048873886b7)))) (q (q (q (w 0xb3a0f1c31903c5 0x191c08c83c10622 0x16042b6411982ca 0x116c08c8573007a) (w 0x44428b411986fa 0x14ec2e88561043e 0xe6c1a782390896 0xb941dd82cf0876)) (q (w 0xf42b6845b06fa 0x46c03c41118ae6 0xb4c08882a100f3 0x15cc01e856d08b6) (w 0x44403c83c08223 0xf42b6837d08b6 0xf42b682a10ae6 0xb4c16d40798ae6))) (q (q (w 0x131c2e5839d059e 0x116c037837d0f0e 0x13ac3c5411180f2 0x15ec1db81db070e) (w 0x97422d83ef05ae 0xedc08383408237 0xbc20b2c2cf073a 0x446088856d0496)) (q (w 0x158429d811b0a2d 0xde40b3815102c6 0x1ddc227841b02ca 0xdf422d806f0222) (w 0x1be03c81190a06 0x190a03cc39b0729 0x4462a585b903de 0x46618f83670de9))))) (q (q (q (q (w 0x96a08dc4b30991 0x58e242848f09ba 0x59604d84230c85 0x1dc20b3c6e30011) (w 0x26e04e809b001e 0x1cea11cc6290efd 0x7bc2ec42d3819e 0xb6e007800885af)) (q (w 0x1c62172c03b08e1 0x97426242238446 0x46e08d84f284bb 0x107c385800f0bc1) (w 0x12c42d5825a85e3 0x10542e2425b8952 0x46e08d872c8633 0x1bf2056c0ad058d))) (q (q (w 0x6221a0c2f706c6 0xddc1dc4189803a 0x7cc0458200869f 0x8fc22e828486cf) (w 0xefc1de82ce847f 0xdcc39e832a86f3 0x4c41c6844686e7 0xe361af857086fb)) (q (w 0x5921cac41504dd 0x7bc3aa40f581ea 0xe6e01e865082cb 0x15fa1dbc0410db9) (w 0xedc08943b9884e 0x80407985828777 0x17040f7827b04fe 0x19c2b340f3885a)))) (q (q (q (w 0x10ac28340678af6 0xf06214856a877b 0xf6e24284a50d1d 0x1b2424182d30011) (w 0xa9e15382be85a7 0x152a1f7c4510c4d 0x6c107441b884e 0x1aac2a5443b803a)) (q (w 0x5d60ba82bc8897 0xd761ae83630a49 0x42227c75d09c9 0x10942b64011812e) (w 0x111c1a9828a88a7 0xa2e01d84a70156 0x16bc2f2435385ee 0xdf222dc1370722))) (q (q (w 0x166c2a5437d8166 0x152c05186b488c3 0x4ec116820a88e3 0x88e12a82228417) (w 0x93a116c11301f5 0x1b8400441db83b6 0x9561f7854a849f 0x1c240048019024d)) (q (w 0x32c32482690906 0x19540b3426982aa 0x175c04a823d0906 0x2ac17443ef82c2) (w 0xf5618f83d488eb 0x8b2100c2010a95 0x8b60a986df08d6 0x120c04a846b02cd))))))))) (q (q (q (q (q (q (q (q (w 0xd42242c15f0a96 0x16c18d4351870e 0x1daa082c105023e 0x47e34a84cf05ea) (w 0xb3a0ccc1990a09 0x11ea17ac36d06fe 0x9361c8825f049a 0x3aa12fc0670ab1)) (q (w 0x12dc20d431b87b6 0x1dcc2be436d8ace 0xdb62b383e706da 0xd121bfc0930981) (w 0x10da192c32501aa 0xa5c1ee832f082a 0xe46215863a868b 0x152a1edc3830e05))) (q (q (w 0x634195423d847a 0x5dc11d81fe8837 0x74e0e9854a82ef 0xbd40c6c18d0de1) (w 0x32e065870c83ff 0x152a176c29705d9 0x28c2a5436586ca 0x129e1eb85c88147)) (q (w 0x152a04ac0950a95 0x7cc2a544b78d02 0x1dc41e3843683e7 0x152c19684150662) (w 0x4ec03f8124865b 0x5be0b7854a878f 0x152a101c2030a95 0x8bc2a544c18b06)))) (q (q (q (w 0x8ee11d854a845f 0x152a04ec09d0a95 0x81c2a54205840a 0x29e0fc80a6840f) (w 0x152a04fc09f0a95 0x22c2a5408f811e 0x24e049854a8117 0x152a04cc0990a95)) (q (w 0x7bc2a540a5814a 0x7f60fe854a83df 0x152a0f8c1f10a95 0x5e42a5417382e6) (w 0x5ee0fc817a82f3 0x152a125c24b0a95 0x177c2a544c58bf6 0x8d611a854a8993))) (q (q (w 0x152a267c5eb0a95 0x19642a544e58caa 0x13a632f854a89cf 0x152a124c2490a95) (w 0x8dc2a544eb8c02 0x9be137854a846f 0x152a276c6650a95 0x198c2a544fb8c86)) (q (w 0x141632d854a89ff 0x152a283c68b0a95 0x38c2a541038206 0x1436308854a81c7) (w 0x152a287c69b0a95 0x1a7c2a545118d22 0xd261a4854a8a3b 0x152a28fc64d0a95))))) (q (q (q (q (w 0x19c42a541c98392 0x14ce364854a8a5f 0x152a123c2470a95 0x1d42a5445188a2) (w 0x150637c854a80eb 0x1c2a2a1c75f0a95 0x1adc2a5454583f2 0x15463a4854a8a93)) (q (w 0x152a0b8c1710a95 0x11ac2a544838906 0x157e3c8854a88d7 0x152a249c4930a95) (w 0x1e7c2a54337866e 0xcee19d854a8acb 0x152a2b4c7a30a95 0x15e42a5456b8c96))) (q (q (w 0xa6e14d854a8af3 0x152a074c1f901d1 0x6ac2a542cb8596 0xf8e1f1854a8357) (w 0x152a0ddc1f90375 0x9942a543fb87f6 0x86610c854a84cb 0x117a26ac1f909a9)) (q (w 0xcf42a5445f83f2 0x946128854a867b 0xbc216bc2d70a95 0xaf42a542f183f2) (w 0x26e04d854a857b 0x152a0b2c1650a95 0x3cc2a542d385a6 0xe561ca854a81e7)))) (q (q (q (w 0x152a11fc23f0a95 0x3d42a5417582ea 0xd9e1b3854a81eb 0x152a173c1f905cd) (w 0xfbc2a5426984d2 0x8b6116854a87df 0x152a2bfc6890a95 0x5dc2a5437f86fe)) (q (w 0x7e60fc82ec82ef 0x1c42176c03b0be5 0x6540c3454b88ba 0x160e07f8215004a) (w 0x15b42c2c03d0ae5 0x42e1a6810a8b17 0x147c10c841f0cd1 0xfec15f82c5003e))) (q (q (w 0x1624244844e8433 0x1e5a1a6c4a9095a 0x126c1a687450456 0xd641c58143096a) (w 0x1a34027434d86c2 0x1e5c0d2802d08de 0x8ac0e6803104ae 0xd3412d81630e8a)) (q (w 0x3ea016c38b0286 0x14cc1db83bb0a86 0xf42be403182aa 0x13e20b8202807b) (w 0xf220b1c4270079 0x69614a83ed07b2 0x5ea115c2270e31 0xf241978013037a)))))) (q (q (q (q (q (w 0x96e209841505ba 0x27426183e3086d 0xb1214ac2010846 0x10d2185c3d90616) (w 0x14324434d809e 0x3c1ee8052800b 0x10e408086e3069a 0xede1ee82c486b3)) (q (w 0xeee0468049052e 0x7e21f1c2d50709 0xeec17f83e307ba 0x25c1a241f9863e) (w 0x41a0fcc31903f2 0xf7420f82c307e6 0xeec024829703f2 0xd12024c08d063e))) (q (q (w 0x18f2024c049013a 0xae417182f50726 0x12437a82d5052e 0x41c1ee82c2820f) (w 0xa6404680090082 0x1041db82970092 0xa6414b808d0012 0x1b5c16241078092)) (q (w 0xa64046800883f3 0x10240cf42b98092 0x96c21b419f8b3e 0xa640fc84e7033e) (w 0xb0c0148049011a 0xa5c08383d90082 0x10142cf40298572 0x18f2020c2970b52)))) (q (q (q (w 0x3402880410826 0xc04167831f0cd2 0xb0c15f82d5062e 0x1061ec8029052e) (w 0x12c00682f10cd1 0x10143414049852e 0x3400982c507a2 0x1b439783d9052e)) (q (w 0xcfc3a0400d8e5e 0x892006c041001a 0xac41b6846304b6 0x102a009c3d9052e) (w 0x4c1c783eb08b2 0xadc15782bb05d6 0xf6414b8041001a 0x6941898384801b))) (q (q (w 0x73c173841f0086 0xc22f84d50cd2 0xf640148297001a 0xc8404280a6801b) (w 0x341958331083e 0x361ec8029052e 0x6940218731059d 0x107c18f85450012)) (q (w 0xa5c19580a10122 0xb02009c00d07b2 0xb3c2a280090602 0x1061ec82970642) (w 0x10e1678301054d 0x12e1e484050b69 0x10c02081150cd1 0x34009838106de))))) (q (q (q (q (w 0xc2a020c29707b2 0x4c1b780410092 0x361ec8297001a 0x4e14d841f0691) (w 0xc9c02583d906e1 0x341fd80130012 0x1432006c3d9052e 0x24c00440138d26)) (q (w 0x15fa020c72f0a92 0x4ac11c404386ee 0xe441df82ac8093 0x176a025c2cd0856) (w 0xa42b640518e02 0x15b2042c5170b0a 0x2462c0808d8852 0x24e09880b10635))) (q (q (w 0x14b2050c33b0a8d 0x14d2053c35d071a 0x6c2058c54f0b0e 0x3ac159803303ce) (w 0x41e24685ab01e2 0xa2208ac6bd0a8d 0x3820cfc1df02b2 0x14bc25b800901a6)) (q (w 0x8bc085807481c3 0x15442288009047a 0x1d604e80cb09d2 0xd2c26184770709) (w 0x5ac00f84d10dd6 0x33c37180fd0c3a 0x154427482d9013a 0x6860d085468217)))) (q (q (q (w 0x4a0d2c4770ca1 0x5cc2a3401384ca 0x15cc31c857482e7 0x73e21182008363) (w 0x6620bac23b02e9 0x126429e41998c12 0xaf20efc5550a56 0x99428641f982f2)) (q (w 0x8e63568572844b 0x1d2112c0d10449 0x34427640758216 0x120c235824e8217) (w 0x1094058416982d2 0x4d41d784d309de 0x1ca053c199014e 0x9a409382830352))) (q (q (w 0xe1c0bb80a704c6 0x6dc26884230646 0x89406780ff0032 0x15f416984830012) (w 0x87200cc07507de 0x5dc0d6407383e2 0x108c03980230396 0x1ccc1a183fd0212)) (q (w 0xaac39f802705f2 0x10ac3c280a7070e 0x5a41f786ef0afa 0xa04079815500ea) (w 0xd9c00480cf04f6 0x642df827f08ca 0x11942e486ef0856 0x7b200cc1690b7e))))))) (q (q (q (q (q (q (w 0xfdc16483a5055a 0x13ec21081fd079e 0x32c0fc827f05a6 0xc04c817508c2) (w 0x1bbc2df84650032 0x6c41d385730472 0x7c0e783468007 0x15f200cc0cf01fa)) (q (w 0x77a00fc4c30d82 0x8e2bb852b06c6 0x9e2a986450a75 0x16ac3bd829506b9) (w 0x9e001802709e2 0x9c261863d0acd 0x1ce3be8546804f 0x7c01180270ae9))) (q (q (w 0x7e40b3401f8a22 0x7e00f816106ce 0x1b8c07d80e30401 0x7c0b580030666) (w 0x1b8c16d8100803f 0x55410081f3004f 0x14e200fc207003e 0x130c1f84075899a)) (q (w 0x1d4001401f803e 0x7243d2844880eb 0xc233843506b2 0x65c1a640a782d6) (w 0x29c233816b0e3e 0x10940e9856c814f 0x2c600f84770afa 0xa065c1a5003d)))) (q (q (q (w 0x29c03a40cf8736 0x159c17b84e080eb 0x14741fd828f051a 0xcb4004802b06aa) (w 0x151c3718101000a 0x1d429b827f02e2 0x29c20080030666 0x14d2001c01f0162)) (q (w 0xd74292854f0932 0x15f411e8003084a 0xe03a801f08ee 0x8f400184650045) (w 0x29c00f84770afa 0x26c02940038162 0xc411686e30202 0x2c4001801f04fe))) (q (q (w 0x11dc229857c800b 0x44a002c01f000a 0x2c413f870d04a2 0x1400180c7003e) (w 0x16065856c8007 0x12dc13f80c3004d 0x14130816503a6 0xe001801f0476)) (q (w 0x15b2002c03f0a8d 0xe001809d019e 0xa00fc0c50b21 0x1ab42a340238852) (w 0xc6377857c8057 0x1a7414684450655 0x67c28181410072 0x90c11981bb04c6))))) (q (q (q (q (w 0x14ec0aa82930cf2 0x14a41c582f70b2e 0xf5c2bd85750ace 0xc42b980030a8e) (w 0x17442098411087a 0x10e41e986c1082a 0x15f2018c57d08ba 0xc42a940398a96)) (q (w 0x15f422e85c10072 0x8e011856d0052 0xe01184270005 0x127a011c19d0a8d) (w 0x9d413c825703a2 0x142a014c1cd0f1e 0x1422018c13b0256 0x1452018c0310946))) (q (q (w 0xe62f18539025e 0xfe0a181370a35 0x2409f804509f1 0x11427b40538a36) (w 0x14c09581330012 0x3ec37181010186 0x10b410a40538252 0x150c265802500eb)) (q (w 0x4a40f78053013a 0x7bc00e8074804b 0x942ce80250192 0x14c2a1828680a7) (w 0x13ac24e4025804a 0x3ea029c1ef0876 0x9404a80758252 0x12f2012c1290222)))) (q (q (q (w 0x24235809b8eca 0x4a406480cd0186 0x4fc29340a7804a 0x13b42b483350a02) (w 0x3dc022800f009e 0x29c01281290132 0x14c3108008808b 0x14e04a80f7072a)) (q (w 0x29c04cc42d066d 0x30e36f80088163 0x4fc28080b10116 0x4a429c80530a4e) (w 0x114053802504e2 0xfc061833480a7 0x1d402280950116 0x262022c0a700a6))) (q (q (w 0x4ac09b8527012a 0x9601280a7008a 0x16c27280630239 0x14e123849c808b) (w 0x18e27a81490a01 0x1d60a2814b0a29 0x2426284d90cd9 0x27c047823500ba)) (q (w 0x854276849d04d6 0x7bc21684b70132 0x29e02984b68117 0x18c01c81290115) (w 0x842045c02500ea 0x127411a800f0dd2 0x13ac100820300b6 0x22c148842d013e)))))) (q (q (q (q (q (w 0x7bc01c807500c6 0x412007c0250252 0xc1c188831500aa 0x27c02d800b03c6) (w 0x3640e1800900be 0x10b4108400b81a6 0x2e0f7826d0016 0x8d4004809f0089)) (q (w 0x2e00580d301b2 0x3c005812f0a75 0x118c21a400b8252 0x9400585168073) (w 0x159427f80088017 0x4cc28580d901a6 0x43c01281ef09ea 0x150400440458016))) (q (q (w 0x11403880d901a6 0x1c2005c1ef0016 0x142a022c00b014e 0x13d425b813300a6) (w 0x1160058025008a 0x170a029c0250a2d 0x6140f5806100ba 0x9c4004801d0042)) (q (w 0x1314047809f0252 0x8542768039046a 0x7bc21684b70132 0x4bc022800b001e) (w 0x4ec294400b80a6 0x2e012800b0a2e 0x1b42007c3a301b5 0xbf40ed4021885a)))) (q (q (q (w 0x1161f28546804b 0x151a029c1e50a8d 0x7742a3405582de 0x1761ef854680b7) (w 0x151a02fc3e70a8d 0x6542a34047808e 0x18e0c0854680c3 0x151a038c1830a8d)) (q (w 0x66c2a34075830a 0x23e0c581868117 0x130204cc18b02f5 0x6f404c409f84ca) (w 0x10e2053c3c9079a 0xc2b040b1808a 0x22062c5170187 0x11c00280610ea2))) (q (q (w 0x1bac174833880c3 0x31e068842f063a 0x108c19080210011 0xaa400d86ea8043) (w 0x32e02f84368037 0x18f410c84130789 0xd42066c29707ba 0x1742de40cf8546)) (q (w 0x59401083e081b3 0x2206dc5bd013a 0x29a06fc36b01be 0x71c04740a7883e) (w 0x7dc06b84950426 0x36e24980da81af 0x16f2031c0630359 0x5cc26740e380be))))) (q (q (q (q (w 0x84405f808a81e7 0xa5c053832a81ef 0x1540d040a787ba 0x156038801d035a) (w 0x22a00bc0170131 0xe7c167405580aa 0x11c004407180f2 0x18407f4005800a)) (q (w 0x4040608004808f 0x56282801480c3 0x306114800b04ed 0x274221801904a9) (w 0x27438b40198aa2 0x4b429840fd863a 0x142a01fc03f0a42 0xa4163410581ba))) (q (q (w 0xa61c482f30752 0x83c0d781f500c5 0x34408240638426 0x12cc23e8124820b) (w 0x4460e081b88213 0x50c2ed81070961 0x12040358058820f 0x42404380eb0652)) (q (w 0xcc259848f0922 0xec431784dd005e 0x89c03f80370286 0x11542ed402f85ee) (w 0x1742194033844e 0x94c0318796806f 0x14a404b851680b3 0x75c17b845a80c7)))) (q (q (q (w 0x86c1d0853a80d7 0xe1c03b80e700c6 0xbdc26386f10b96 0xd542b3808d01cf) (w 0x232075c57b0056 0x3ae1aa80eb0e96 0x106439380170791 0x3aa00bc3eb0b1e)) (q (w 0x3ae213857d0d5e 0x69c22c83d7002d 0x1bc2ba40178152 0x10ac00380d680df) (w 0x2a63b780b4800f 0x3a206bc0eb0aea 0x1b042b040e98c6e 0x35e05a842b01ae))) (q (q (w 0x3ae1cc839d0319 0xb3a084c76f0af9 0xda2089c38106de 0xf1c3a283ad0566) (w 0x123c25084b109ba 0x89c0a48487091a 0x16ac17983b2823b 0x17c40f384b10d66)) (q (w 0x9640a4871904ea 0xecc1778028824b 0x123424784b109ba 0x106a014c2e501e2) (w 0xc7417483f905ea 0x49e131828481e3 0x3fc07d80890009 0x53c02981268113)))))))) (q (q (q (q (q (q (q (w 0x33c1d540538bee 0x123c25d84dd0bfa 0x14ea067c2f70916 0x22093c42b01e2) (w 0xe84192800f801e 0x1c542e5851b05ea 0x3b403b84ab065e 0x4f406781270156)) (q (w 0xec215828b0262 0x234147831d05ee 0x135c1d541278af6 0xffc15183870bfa) (w 0x4ae17b842b0dd6 0x1c9400480d50a75 0xcbc14684e1070e 0x2ac07680770956))) (q (q (w 0x33c14581310256 0xc7417b803b0856 0x49c1dc808d051e 0x159c06b802b0a2e) (w 0xdd4075806c819f 0xc742ba86730f12 0xe7426d80ea80db 0x33c03680b481ab)) (q (w 0x35c3b783c081af 0x8aa067c0b5019e 0x14a417a814308ea 0xc7421585d101ce) (w 0x113206bc259016a 0x107407481e10786 0x174407881ff05ea 0x1bac17484690c7e)))) (q (q (q (w 0x4342de85c1018e 0xc7406b855301a2 0x23406180030856 0x33c01580a90aea) (w 0x2a63c285670af6 0x30e04581890341 0xa601d81490051 0x14a2054c4a70151)) (q (w 0x832063c53b0436 0x85c36240cf8292 0x16c11840d1828e 0x19d2029c5f700a6) (w 0x16e142828900b6 0x35e0a185af0e09 0x312073c38b0065 0xb442a940e9856a))) (q (q (w 0xec426e848f018a 0x1fc04940eb8716 0x14a406285530a76 0xcc2a940938aea) (w 0x15d429485610716 0x202019c0a90ae6 0x1fc2bd853b05ee 0x17c419480588103)) (q (w 0x6cc0178361023a 0x2ac113842d0af6 0xe2c06780b7015e 0x158428b8567005f) (w 0x3ac0ac819880b3 0x15cc29481290126 0x24e3b382710152 0xca017c02f0a2d))))) (q (q (q (q (w 0x4a4294809300b2 0x2d42ba80a90ae6 0x54c01285028067 0x1584113838b018e) (w 0x15cc2ba85290006 0x962bd80330152 0x137c02d84fd0a05 0x158422e808104ce)) (q (w 0x123c1688553005e 0x145c1d8807f09ba 0x2a42b9838b05ee 0x14a401282a50af6) (w 0xbe05a85750ace 0x16f406481b3008d 0x31c06b85530892 0x2a42b9838b05ee))) (q (q (w 0xc2b0857b044e 0x15840a185670a52 0xbc2ba85290006 0x2a42b94025804a) (w 0xce1108552805f 0x11e2be80a90109 0x94017838b0066 0x146400185628067)) (q (w 0x943ad803280b3 0x144c001855a804b 0x14a421380248007 0x2442be40258aea) (w 0x11ea012c025084e 0xe2c29d80b308fe 0x158417b845d00a6 0x15d42b3857d018a)))) (q (q (q (w 0xce05480250ae6 0x15841c1845d08ad 0xcc02f80538afa 0x162c2b84033804a) (w 0x15cc01e803300b7 0x53c05e40338152 0xe0c22e837d0a76 0x15f406282f7048a)) (q (w 0x15cc01285750ace 0xce2b080330152 0x14e01283dd00a5 0xca02fc3db014d) (w 0x15cc01e805b00a6 0x2019c57b0152 0x1624043875d0106 0x137426984b3091e))) (q (q (w 0x5241c581a30762 0x38c16f400185ee 0x14ea029c0010ace 0x159c0a682f7097e) (w 0x105400280cb0202 0x145c03185d100f6 0x43c2ba857d00a6 0x14e18182ce800b)) (q (w 0x1860a680610111 0x2a42b980050049 0x17c2b340058066 0x15cc01283830002) (w 0x15f401980050152 0x53433d40018aea 0x1ac23c853b0aa6 0x14ec320855280bf)))))) (q (q (q (q (q (w 0x17441ed80f90042 0x2ac0a680fa8043 0x159c035805f0a76 0x43c28b80630042) (w 0x15cc012857503ae 0xcc0548001000a 0x15cc01e805b0afa 0x15f2000c57b0152)) (q (w 0x9400083a700de 0x19ac2a94001884e 0x11942b140058ac2 0x342ad402188b2) (w 0xce0588000804b 0x2d202dc163005d 0x17e000803308b2 0x17c07481170c35))) (q (q (w 0x14ea031c02f0716 0x162c2b082a5038a 0x18c05a813101ca 0x92031c0010152) (w 0x18c03385590736 0x9601780010802 0x4031c7230ae9 0x1c418282ce80cf)) (q (w 0x19a037c30f00f2 0xb7c0334025804a 0x1afc012c025005e 0xa2033c5610002) (w 0xa603f8227005a 0x422c8383002d 0x19c01480178a52 0xa605a802f00be)))) (q (q (q (w 0x15d2016c15100dd 0x10b400080290072 0x342b34025804a 0x960468001004a) (w 0xb2002c0050ae9 0x25c030402988c6 0x42138020805b 0xbe00080450872)) (q (w 0x155c01680e70a59 0x942b985190b7a 0x422c80450152 0xb60178033084e) (w 0xb4213840d0ae1 0x155a016c0010562 0x16f4213853f0b2e 0x2a42b9803308b2))) (q (q (w 0xb60168001008a 0xf240da829f0131 0x10c41f584130796 0xf5c012802100b2) (w 0x9400184270002 0x39c00b4003805a 0x422c85c10aa6 0x2a42b98003005a)) (q (w 0x159a001c56d016a 0x109c0018025008e 0x15ca000c00100c6 0x16c00040038736) (w 0x90c131819e8003 0x2200bc6350466 0xc34029402186f2 0x16fc2158018804b))))) (q (q (q (q (w 0x74a00cc57d0002 0x140a016c00108b2 0x15ec29d837b045a 0x41c582590b2e) (w 0xce00080da805f 0x274016802f0aa6 0x15d2016c5730002 0x404e802d0542)) (q (w 0x3942be8019018a 0xb623483bc8033 0xaa41ee801b0585 0x421582970082) (w 0xbe00380de8037 0x145a01cc0a50955 0x6c2b340418032 0x1141a9857a808b))) (q (q (w 0xc74283842b0c1e 0x400d86af051e 0xac2be804100da 0x143c0bc8012808b) (w 0x1bbc02240138002 0x5fc2d340458afa 0xa5c16e80ca808f 0x14e000805d02e6)) (q (w 0x38411b81c701ed 0x10b40f780a101e6 0x166000805d02e6 0x4f42a980470af5) (w 0x159c2ba838b0a52 0x15e40d5805300b2 0x10400c805d022a 0x15f42c080450ae6)))) (q (q (q (w 0x7a428140478002 0x7ec2a980250172 0xa5c1ee82190b7a 0x41c585670af6) (w 0x5a012c5810aea 0x3442b0850308ba 0xec05d80b90322 0x85c165401785ee)) (q (w 0x11242bc82a50762 0xdf429d80170aa6 0xec1c5857b05ee 0x1b9401285750002) (w 0x15cc0208019008e 0x5e2be8581008a 0x423b855f0c09 0x9636a834e8033))) (q (q (w 0x49201cc0010071 0x41bf404180fa 0x11e17d8068808b 0x14e312840f01a9) (w 0x10ea023c139008d 0x1d40458023017e 0x3f401084688047 0x129c28b8435003e)) (q (w 0xc7401c8017087e 0x314138801b0856 0x44a010c5730002 0xc742bf8103001e) (w 0x97429d400f8002 0xc742bf800f06aa 0xd8c02040598002 0x164294867d020e))))))) (q (q (q (q (q (q (w 0x154c2b38575087e 0x10600b80390036 0x154c21f867d02b5 0x1c9400483250062) (w 0xd9402980d50156 0x39400b80410096 0x401c801b0856 0x6fc20380c28063)) (q (w 0xf2c051829d03aa 0x10e4209804f05ba 0x5cc02e80730abe 0x1060008017087e) (w 0xc601080310ae5 0xc421583f10ac1 0x12c032855c8097 0x152025c03107ae))) (q (q (w 0x10e42af827d045e 0x24027c001086e 0x174022855d0356 0x14e00081730056) (w 0x3c29883f508e1 0xa94000831d0146 0x15d417b8353049a 0x10ac18e80e50af6)) (q (w 0x6c01c8567051e 0x3c31c8560801f 0xc4029804b0042 0x102007c5730aa6) (w 0x1e741cb401b84e2 0x28c28b850302be 0x41c5811b04b2 0x14a433e85da8043)))) (q (q (q (w 0x1cb427984b30042 0x40214021887e 0x118c0e985168063 0xe600080210aea) (w 0x15d42cb80290a75 0x5c00d80390a9a 0x442014c259001e 0xe5c11182e103a2)) (q (w 0xec09d835b0c32 0xa42b385290cfa 0x3c21f80390172 0x100412c80170036) (w 0x46417f4029801a 0x414b83dd0432 0x40407a85928073 0x12429d815701f6))) (q (q (w 0x15d400885290cfa 0x10fc28b8021013a 0x400d800f002e 0x28c1ea80248023) (w 0xd41c385290a06 0xe42b385b30416 0x153405c857b0aea 0x440008259002e)) (q (w 0x154c00d800f0052 0x140a00dc0c50023 0x165c068853b0392 0x97c2b084650716) (w 0x2e40088401001a 0x36000800f0036 0x114004804f0081 0x402e81ab02e6))))) (q (q (q (q (w 0x5c21f80cc8043 0x7c437940258002 0xa94051823d0402 0x7a422382530a06) (w 0x2e4072838b0a9a 0x417b837d0a76 0x15ec2b080250ace 0x3c00d800d0042)) (q (w 0xfdc120400d8022 0xdcc09c80470326 0x574294850303b2 0x14ec01881770392) (w 0x165c2098415082e 0xa3c2b384350076 0x15842ba803908ce 0x31405c80210af6))) (q (q (w 0x5c21f800d00c6 0x154c0008011001e 0x1140118008801b 0x7bc19e81730142) (w 0x1d64006400f8002 0x15cc01780d88023 0x40f7833d085a 0x3e02e800e8037)) (q (w 0xe9c00b843f04e5 0x86138800d0022 0x159a00dc01b0019 0xd0428d4023804a) (w 0x125c17b85ab06fa 0x34c0b6818f0af6 0x84400484cf02fa 0x99404f852f01c2)))) (q (q (q (w 0x31401d85610896 0x6c19980210046 0x5c0088025051e 0x7bc19e8033085a) (w 0x26000800d001e 0x199a010c1d70099 0x12c431680c102fa 0xb2c245848d08da)) (q (w 0x145c01d80210a76 0x75c005842d0ace 0x940f7801b0af6 0x3c00b80330022) (w 0x240028001001a 0x812002c00d0412 0x14a404a824b0b9e 0x26000835506be))) (q (q (w 0x15ca006c3570159 0x462e4800f807a 0xf7400887470871 0x10342b74011800a) (w 0x46008857d000a 0x5e2be86af0af5 0x46008803d0ae6 0x109400dc0050ad9)) (q (w 0x6a008c0110043 0x962b980238736 0xa61cd84b90ae5 0xbe01e87850ae5) (w 0x15ca00ac015040d 0x32015c03d0056 0x12c424485ab01de 0x52006c149095a)))))) (q (q (q (q (q (w 0x9a00ac001000a 0x24013c095029a 0x14ec1af83e90a52 0xbdc03583b30806) (w 0x16ac28b801f0ace 0x9dc25784b109c6 0x1e14015828f03ae 0x15f4008840104b2)) (q (w 0x400d803d0ae6 0x4013856a8013 0x10041d38028804f 0x2421f802984e2) (w 0xa004c0110036 0xe9c017843f005a 0x9c400d80110802 0xfc242809a805b))) (q (q (w 0xbe0008271074e 0x7c01780270a51 0x17400a401f8286 0x145a00ac00102e6) (w 0x15f401e8573003e 0x2601680090036 0x2421f80290021 0x262a980c50036)) (q (w 0x16ac2d28121023d 0x12c425284ef0912 0x16ec2d184a9095a 0x7e0eb814904b2) (w 0x243c287a10ae5 0x1440068522804f 0xf44277828d0242 0x9d4220824b0952)))) (q (q (q (w 0x10041d3825908d2 0x410f814904e2 0x5cc02e8015006e 0x15b4212800f0856) (w 0x15b400f8001000a 0x440048005004e 0x3e3c28002801b 0x6a006c00d0aa5)) (q (w 0x64328400f801e 0x6c0b9805d0ac2 0x98a00ac001001a 0x117411f85f70492) (w 0x14ec3288001029e 0x15842b382f7049a 0xbb200cc00f0036 0x14a402b82a506be))) (q (q (w 0x6c07280190ace 0x240088015001e 0x7ba004c553001a 0x425b400d8002) (w 0x4600084c8801f 0x13fa00ac00109d9 0x412340198002 0x9e0008492803f)) (q (w 0xb5a014c00104dd 0x4005402d8002 0x6000810a8017 0x8408480090ae9) (w 0xac00d4009804a 0xa2010c01b084a 0x10bc00680190d26 0xdac18440198012))))) (q (q (q (w 0x24217800d004e 0x19bc00f849c804b 0xa600480050a16 0x5e00d8425002d) (w 0x1274047801f0cdd 0x44007802d002a 0x10bc010800501ba 0x7e29d80118012)) (q (w 0x401283b50b05 0x10bc00680270b72 0x1ac2b340018012 0x15d401080170f0a) (w 0xbe4091853a801b 0x23c014801d01fe 0x414007802d002a 0x841388019085e))) (q (q (w 0x7a007c00d0012 0x36006800f01ca 0x12b424484730acd 0x6403b87850f16) (w 0x16f4000851704e2 0x75c00680070b7e 0x2400580170042 0x16f400080110a76)) (q (w 0x84003800d0b7e 0x142b680030012 0x4c2be40018ac2 0x109400480010ae6) (w 0x230036 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2613685 : (runProg 5 (evenMask 217) (s2613685,get4 s2613685 0) p2613685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h51 h58 h59 h63 h64 h92 h108 h114 h115 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have good : Claims4 f s2613685 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1337 u92 92) u122 122),Z2859,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z472,Z1652,Z3378,Z472⟩,⟨(R (R Z617 u92 92) u108 108),Z2043,Z3909,(R (R Z617 u92 92) u108 108)⟩,⟨Z967,Z2373,Z967,Z967⟩⟩,⟨⟨(R u65 Z126 65),Z1501,(R u121 Z2943 121),(R u65 Z126 65)⟩,⟨Z503,(R Z1760 u97 97),Z3564,Z503⟩,⟨Z751,(R u121 Z2100 121),Z3946,Z751⟩,⟨(R Z1041 u92 92),Z2421,(R Z1041 u92 92),(R Z1041 u92 92)⟩⟩,⟨⟨Z176,Z1540,Z3199,Z176⟩,⟨Z539,Z1867,Z3668,Z539⟩,⟨Z792,(R Z2217 u108 108),Z4018,Z792⟩,⟨(R u21 Z1133 21),(R Z2487 u108 108),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z400,Z1580,Z3305,Z400⟩,⟨Z560,(R u37 Z1972 37),Z3825,Z560⟩,⟨Z815,Z2344,(R (R Z4072 u51 51) u115 115),Z815⟩,⟨Z1217,(R u114 Z2689 114),Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1341,Z2905,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z486,(R Z1657 u92 92),Z3434,Z486⟩,⟨(R Z666 u69 69),Z2048,Z3918,(R Z666 u69 69)⟩,⟨(R (R Z988 u81 81) u115 115),(R u63 Z2385 63),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1513,(R u58 (R u57 Z2956 57) 58),(R u65 Z130 65)⟩,⟨Z507,Z1800,Z3614,Z507⟩,⟨Z777,(R (R Z2139 u41 41) u44 44),(R (R Z3954 u51 51) u115 115),Z777⟩,⟨(R u85 Z1062 85),Z2444,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨Z182,Z1544,(R Z3206 u122 122),Z182⟩,⟨Z544,(R u101 Z1889 101),Z3719,Z544⟩,⟨Z796,(R Z2221 u108 108),Z4030,Z796⟩,⟨(R u85 Z1170 85),(R (R u114 Z2588 114) u122 122),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z406,Z1587,(R Z3314 u127 127),Z406⟩,⟨Z567,(R u101 Z1995 101),Z3875,Z567⟩,⟨Z820,Z2358,Z4110,Z820⟩,⟨Z1223,Z2753,Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1389 u92 92),(R u121 Z2935 121),(R u65 Z65 65)⟩,⟨Z492,Z1727,Z3458,Z492⟩,⟨Z683,Z2052,Z3925,Z683⟩,⟨(R Z1014 u28 28),(R u63 Z2392 63),(R Z1014 u28 28),(R Z1014 u28 28)⟩⟩,⟨⟨Z155,Z1529,(R u124 (R (R Z3099 u108 108) u122 122) 124),Z155⟩,⟨Z518,Z1818,Z3618,Z518⟩,⟨Z784,(R (R Z2169 u108 108) u122 122),Z3966,Z784⟩,⟨(R u21 Z1077 21),(R (R Z2460 u44 44) u64 64),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨Z188,Z1550,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z188⟩,⟨Z548,(R u37 Z1907 37),Z3756,Z548⟩,⟨Z807,(R u101 Z2320 101),Z4056,Z807⟩,⟨Z1193,(R (R u114 Z2593 114) u122 122),Z1193,Z1193⟩⟩,⟨⟨(R u65 Z443 65),Z1606,Z3322,(R u65 Z443 65)⟩,⟨(R (R Z591 u28 28) u44 44),Z2019,Z3885,(R (R Z591 u28 28) u44 44)⟩,⟨Z923,Z2365,Z4122,Z923⟩,⟨(R u121 Z1268 121),Z2794,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u85 Z1475 85),(R u121 Z2939 121),(R u65 Z115 65)⟩,⟨Z499,Z1753,Z3515,Z499⟩,⟨Z700,Z2057,Z3938,Z700⟩,⟨(R Z1036 u92 92),Z2409,(R Z1036 u92 92),(R Z1036 u92 92)⟩⟩,⟨⟨Z160,Z1536,(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),Z160⟩,⟨Z522,Z1850,Z3654,Z522⟩,⟨Z788,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3972,Z788⟩,⟨(R u85 Z1106 85),(R Z2483 u108 108),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u63 Z1560 63),(R u124 Z3301 124),(R Z270 u5 5)⟩,⟨Z555,(R u101 Z1936 101),Z3762,Z555⟩,⟨Z811,Z2333,Z4067,Z811⟩,⟨Z1201,(R u114 Z2685 114),Z1201,Z1201⟩⟩,⟨⟨Z460,(R (R Z1632 u28 28) u64 64),Z3333,Z460⟩,⟨(R Z613 u108 108),Z2029,Z3897,(R Z613 u108 108)⟩,⟨(R u114 Z929 114),Z2369,Z4139,(R u114 Z929 114)⟩,⟨Z1288,(R u63 Z2814 63),Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1338 u92 92) u122 122),(R Z2885 u64 64),(R u65 Z19 65)⟩,⟨Z473,(R Z1653 u92 92),Z3412,Z473⟩,⟨Z645,Z2044,(R (R Z3911 u51 51) u115 115),Z645⟩,⟨Z968,Z2374,Z968,Z968⟩⟩,⟨⟨(R u65 Z127 65),Z1504,(R u121 Z2944 121),(R u65 Z127 65)⟩,⟨Z504,Z1765,Z3570,Z504⟩,⟨Z760,(R u121 Z2102 121),Z3949,Z760⟩,⟨(R u21 Z1044 21),Z2426,(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨Z177,Z1541,Z3200,Z177⟩,⟨Z541,(R Z1868 u108 108),Z3670,Z541⟩,⟨Z793,(R Z2218 u108 108),Z4022,Z793⟩,⟨(R u85 Z1156 85),(R u114 Z2579 114),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z401,Z1582,(R u124 Z3307 124),Z401⟩,⟨Z564,(R u101 Z1985 101),Z3829,Z564⟩,⟨Z816,Z2345,Z4077,Z816⟩,⟨Z1218,(R u124 Z2690 124),Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1358,Z2906,(R u65 Z62 65)⟩,⟨Z488,(R Z1658 u92 92),Z3436,Z488⟩,⟨(R Z668 u69 69),Z2049,Z3919,(R Z668 u69 69)⟩,⟨Z989,(R u63 Z2388 63),Z989,Z989⟩⟩,⟨⟨Z141,Z1514,(R u124 (R u121 Z3028 121) 124),Z141⟩,⟨Z512,Z1809,Z3615,Z512⟩,⟨Z780,(R (R Z2164 u108 108) u122 122),Z3957,Z780⟩,⟨(R u85 Z1066 85),(R (R Z2456 u44 44) u64 64),(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨Z183,Z1545,(R Z3207 u122 122),Z183⟩,⟨Z545,(R u101 Z1891 101),Z3722,Z545⟩,⟨Z797,(R u101 Z2304 101),(R (R Z4043 u51 51) u115 115),Z797⟩,⟨Z1180,(R (R u114 Z2589 114) u122 122),Z1180,Z1180⟩⟩,⟨⟨(R u1 Z417 1),Z1591,Z3317,(R u1 Z417 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1996 101),Z3880,(R (R Z588 u28 28) u44 44)⟩,⟨Z822,Z2359,Z4115,Z822⟩,⟨Z1230,(R u114 Z2790 114),Z1230,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1390 u92 92),(R u121 Z2936 121),(R u65 Z69 65)⟩,⟨Z495,(R (R Z1735 u33 33) u50 50),Z3505,Z495⟩,⟨Z692,Z2054,Z3929,Z692⟩,⟨(R Z1015 u28 28),(R u63 Z2394 63),(R Z1015 u28 28),(R Z1015 u28 28)⟩⟩,⟨⟨Z156,Z1530,(R u124 (R (R Z3100 u92 92) u122 122) 124),Z156⟩,⟨Z519,(R Z1839 u44 44),Z3619,Z519⟩,⟨Z785,Z2170,Z3969,Z785⟩,⟨(R u21 Z1081 21),(R (R Z2461 u44 44) u64 64),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨Z190,Z1553,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z190⟩,⟨Z550,(R u101 Z1932 101),Z3758,Z550⟩,⟨Z808,Z2325,(R (R Z4058 u51 51) u115 115),Z808⟩,⟨Z1197,Z2647,Z1197,Z1197⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1628 u28 28) u64 64),Z3325,(R u65 Z450 65)⟩,⟨Z592,Z2022,Z3886,Z592⟩,⟨(R u114 Z924 114),Z2366,(R (R Z4126 u51 51) u115 115),(R u114 Z924 114)⟩,⟨(R u121 Z1271 121),(R u114 Z2796 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u85 Z1481 85),(R u121 Z2940 121),(R u65 Z116 65)⟩,⟨Z500,(R u114 Z1754 114),Z3521,Z500⟩,⟨Z709,Z2060,Z3940,Z709⟩,⟨(R Z1037 u92 92),Z2412,(R Z1037 u92 92),(R Z1037 u92 92)⟩⟩,⟨⟨Z161,Z1537,(R u121 Z3137 121),Z161⟩,⟨Z528,Z1851,Z3656,Z528⟩,⟨Z789,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3974 u51 51) u115 115),Z789⟩,⟨(R u85 Z1107 85),(R Z2484 u108 108),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z284,(R u63 Z1562 63),(R u124 Z3302 124),Z284⟩,⟨Z556,(R u101 Z1937 101),Z3763,Z556⟩,⟨Z812,Z2340,Z4068,Z812⟩,⟨Z1202,(R u114 Z2686 114),Z1202,Z1202⟩⟩,⟨⟨Z463,Z1642,Z3337,Z463⟩,⟨(R (R Z614 u92 92) u108 108),Z2030,Z3900,(R (R Z614 u92 92) u108 108)⟩,⟨(R Z930 u81 81),Z2370,(R (R Z4150 u51 51) u115 115),(R Z930 u81 81)⟩,⟨(R (R Z1309 u25 25) u28 28),(R (R Z2829 u51 51) u53 53),(R (R Z1309 u25 25) u28 28),(R (R Z1309 u25 25) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1339 u122 122),Z2899,(R u65 Z21 65)⟩,⟨Z474,(R Z1655 u92 92),Z3432,Z474⟩,⟨Z648,Z2045,Z3914,Z648⟩,⟨Z970,Z2379,Z970,Z970⟩⟩,⟨⟨(R u65 Z128 65),Z1511,(R u58 (R u57 Z2952 57) 58),(R u65 Z128 65)⟩,⟨Z505,Z1774,Z3572,Z505⟩,⟨Z761,(R u121 Z2106 121),Z3950,Z761⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2432 u127 127),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z178,Z1542,Z3204,Z178⟩,⟨Z542,(R Z1870 u108 108),Z3708,Z542⟩,⟨Z794,(R Z2219 u108 108),Z4025,Z794⟩,⟨(R u85 Z1157 85),(R u114 Z2580 114),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z403,Z1584,(R u124 Z3308 124),Z403⟩,⟨Z565,(R u101 Z1986 101),Z3830,Z565⟩,⟨Z818,Z2354,Z4105,Z818⟩,⟨Z1219,(R u124 Z2691 124),Z1219,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2907,(R u65 Z63 65)⟩,⟨Z489,Z1712,Z3437,Z489⟩,⟨(R Z669 u69 69),Z2050,Z3922,(R Z669 u69 69)⟩,⟨(R Z1010 u28 28),Z2389,(R Z1010 u28 28),(R Z1010 u28 28)⟩⟩,⟨⟨Z149,Z1516,(R u124 (R u121 Z3029 121) 124),Z149⟩,⟨Z515,(R (R Z1814 u97 97) u115 115),Z3616,Z515⟩,⟨Z781,(R (R Z2166 u108 108) u122 122),Z3959,Z781⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2458 u44 44) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z185,Z1546,(R Z3209 u122 122),Z185⟩,⟨Z546,(R u101 Z1895 101),Z3724,Z546⟩,⟨Z804,(R u101 Z2311 101),Z4050,Z804⟩,⟨Z1187,(R (R u114 Z2591 114) u122 122),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z434 65),Z1596,Z3318,(R u65 Z434 65)⟩,⟨(R (R Z589 u28 28) u44 44),Z2011,Z3881,(R (R Z589 u28 28) u44 44)⟩,⟨Z883,Z2361,(R (R Z4117 u51 51) u115 115),Z883⟩,⟨Z1231,(R u114 Z2791 114),Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1391 u92 92),(R u121 Z2937 121),(R u65 Z70 65)⟩,⟨Z497,(R u114 Z1750 114),Z3512,Z497⟩,⟨Z697,Z2055,Z3931,Z697⟩,⟨Z1025,(R u63 Z2399 63),Z1025,Z1025⟩⟩,⟨⟨Z158,Z1532,(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),Z158⟩,⟨Z520,(R Z1843 u44 44),Z3620,Z520⟩,⟨Z786,Z2188,Z3970,Z786⟩,⟨(R u85 Z1103 85),Z2471,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z258,Z1554,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z258⟩,⟨Z551,(R u101 Z1933 101),Z3759,Z551⟩,⟨Z809,Z2329,Z4061,Z809⟩,⟨Z1199,Z2666,Z1199,Z1199⟩⟩,⟨⟨Z455,(R (R Z1629 u28 28) u64 64),Z3327,Z455⟩,⟨Z596,Z2025,Z3895,Z596⟩,⟨Z926,Z2367,(R (R Z4134 u51 51) u115 115),Z926⟩,⟨(R u121 Z1274 121),(R u114 Z2797 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1496,(R u121 Z2941 121),(R u65 Z117 65)⟩,⟨Z501,(R u114 Z1755 114),Z3524,Z501⟩,⟨Z718,(R u121 Z2093 121),Z3943,Z718⟩,⟨(R Z1039 u92 92),Z2413,(R Z1039 u92 92),(R Z1039 u92 92)⟩⟩,⟨⟨Z172,Z1538,(R u121 Z3138 121),Z172⟩,⟨Z531,Z1854,Z3665,Z531⟩,⟨Z790,(R (R Z2195 u44 44) u59 59),Z3977,Z790⟩,⟨(R u85 Z1109 85),Z2485,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z287,(R u63 Z1563 63),(R u124 Z3303 124),Z287⟩,⟨Z557,(R u37 Z1959 37),Z3764,Z557⟩,⟨Z813,Z2341,Z4069,Z813⟩,⟨Z1213,(R u124 (R u114 Z2687 114) 124),Z1213,Z1213⟩⟩,⟨⟨Z470,Z1647,Z3339,Z470⟩,⟨(R (R Z615 u92 92) u108 108),Z2031,Z3902,(R (R Z615 u92 92) u108 108)⟩,⟨Z936,Z2371,(R (R Z4152 u51 51) u115 115),Z936⟩,⟨Z1319,(R (R (R Z2853 u115 115) u117 117) u127 127),Z1319,Z1319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1340 u92 92) u122 122),Z2900,(R u65 Z25 65)⟩,⟨Z480,Z1656,Z3433,Z480⟩,⟨(R Z665 u69 69),Z2046,Z3916,(R Z665 u69 69)⟩,⟨(R (R Z985 u81 81) u115 115),Z2382,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨(R u65 Z129 65),Z1512,(R u58 (R u57 Z2953 57) 58),(R u65 Z129 65)⟩,⟨Z506,Z1798,Z3579,Z506⟩,⟨Z771,Z2117,Z3952,Z771⟩,⟨(R u85 Z1060 85),Z2435,(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨Z181,Z1543,(R Z3205 u122 122),Z181⟩,⟨Z543,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3716,Z543⟩,⟨Z795,(R Z2220 u108 108),(R (R Z4027 u51 51) u115 115),Z795⟩,⟨(R u85 Z1166 85),(R u114 Z2583 114),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z404,Z1585,(R u124 Z3309 124),Z404⟩,⟨Z566,(R u101 Z1987 101),Z3861,Z566⟩,⟨Z819,Z2356,(R (R Z4107 u51 51) u115 115),Z819⟩,⟨Z1222,(R u124 Z2693 124),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1388 u92 92),Z2911,(R u65 Z64 65)⟩,⟨Z491,Z1723,Z3439,Z491⟩,⟨Z671,Z2051,Z3924,Z671⟩,⟨(R Z1013 u28 28),(R u63 Z2390 63),(R Z1013 u28 28),(R Z1013 u28 28)⟩⟩,⟨⟨Z150,Z1527,(R u121 Z3041 121),Z150⟩,⟨Z516,(R (R Z1817 u97 97) u115 115),Z3617,Z516⟩,⟨Z783,(R (R Z2167 u108 108) u122 122),Z3963,Z783⟩,⟨Z1076,(R Z2459 u64 64),Z1076,Z1076⟩⟩,⟨⟨Z186,Z1547,(R Z3210 u122 122),Z186⟩,⟨Z547,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3746,Z547⟩,⟨Z806,(R u101 Z2313 101),Z4054,Z806⟩,⟨Z1191,(R (R u114 Z2592 114) u122 122),Z1191,Z1191⟩⟩,⟨⟨(R u65 Z437 65),(R Z1603 u127 127),Z3321,(R u65 Z437 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z2016,Z3883,(R (R Z590 u28 28) u44 44)⟩,⟨Z920,Z2362,Z4120,Z920⟩,⟨(R u121 Z1265 121),Z2793,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1392 u92 92),(R u121 Z2938 121),(R u65 Z71 65)⟩,⟨Z498,(R u114 Z1752 114),Z3514,Z498⟩,⟨Z698,Z2056,(R (R Z3933 u51 51) u115 115),Z698⟩,⟨Z1031,(R u63 Z2401 63),Z1031,Z1031⟩⟩,⟨⟨Z159,Z1533,(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),Z159⟩,⟨Z521,(R Z1844 u44 44),Z3632,Z521⟩,⟨Z787,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3971,Z787⟩,⟨(R u85 Z1104 85),(R Z2482 u108 108),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z262,(R u63 Z1557 63),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z262⟩,⟨Z554,(R u101 Z1934 101),Z3760,Z554⟩,⟨Z810,Z2330,Z4063,Z810⟩,⟨Z1200,(R u124 (R u114 Z2684 114) 124),Z1200,Z1200⟩⟩,⟨⟨Z459,(R (R Z1631 u28 28) u64 64),Z3328,Z459⟩,⟨(R Z612 u92 92),Z2028,Z3896,(R Z612 u92 92)⟩,⟨(R u114 Z927 114),Z2368,Z4137,(R u114 Z927 114)⟩,⟨(R u121 Z1277 121),(R Z2803 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1500,(R u121 Z2942 121),(R u65 Z118 65)⟩,⟨Z502,(R u114 Z1758 114),Z3525,Z502⟩,⟨Z719,(R u121 Z2096 121),Z3945,Z719⟩,⟨(R Z1040 u92 92),Z2417,(R Z1040 u92 92),(R Z1040 u92 92)⟩⟩,⟨⟨Z175,Z1539,Z3158,Z175⟩,⟨Z532,(R Z1865 u108 108),Z3666,Z532⟩,⟨Z791,Z2213,Z3979,Z791⟩,⟨(R u85 Z1111 85),(R Z2486 u108 108),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z334,(R u63 Z1572 63),Z3304,Z334⟩,⟨Z558,(R u37 Z1961 37),Z3823,Z558⟩,⟨Z814,Z2342,Z4070,Z814⟩,⟨Z1216,(R u124 (R u114 Z2688 114) 124),Z1216,Z1216⟩⟩,⟨⟨Z471,Z1648,Z3341,Z471⟩,⟨(R (R Z616 u92 92) u108 108),Z2042,Z3906,(R (R Z616 u92 92) u108 108)⟩,⟨(R (R Z962 u17 17) u51 51),Z2372,Z4163,(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z2858 u115 115) u117 117) u127 127),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2613685 ok2613685)
