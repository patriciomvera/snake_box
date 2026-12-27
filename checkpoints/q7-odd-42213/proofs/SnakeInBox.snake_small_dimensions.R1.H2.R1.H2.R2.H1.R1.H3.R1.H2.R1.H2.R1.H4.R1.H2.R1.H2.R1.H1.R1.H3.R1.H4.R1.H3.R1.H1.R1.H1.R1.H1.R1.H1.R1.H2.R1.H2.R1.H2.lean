import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649252048936) (lf 57349) (lf 57349)) (lf 3691405331) (lf 135804653068439) (lf 1153060609606910140)) (node (lf 11745222791) (lf 1548349) (lf 140202699612375) (lf 3522841)) (node (lf 10403094669) (lf 56630687948871) (lf 16711753897) (lf 3260743)) (node (lf 385069) (lf 6375989263) (lf 16175177937) (lf 3244397))) (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (lf 103916265447589) (lf 1794139) (lf 9445881521099734106334)) (node (lf 10134659219) (lf 1564735) (lf 194620404039779) (lf 3408169)) (node (lf 55528894341157) (lf 1646665) (lf 13429788193594314358828) (lf 3359055)) (node (lf 12685025453) (lf 1513271052884099148) (lf 1859795) (lf 3506547))) (node (node (node (lf 4765048839) (lf 139652204838996) (lf 4765048839) (lf 4765048839)) (lf 105015777091735) (lf 68725718556749) (lf 3162371)) (node (lf 117110136283283) (lf 499761) (lf 1062975421309026468) (lf 3309875)) (node (lf 30239724216359) (lf 745549) (lf 1135037413527748780) (lf 3490135)) (node (lf 7449600047) (lf 6107619411) (lf 3080313) (lf 3441021))) (node (node (node (lf 2751537157) (lf 136355548954736) (lf 2751537157) (lf 2751537157)) (lf 1531963) (lf 1810637) (lf 3178761)) (node (lf 118209782145159) (lf 125908377215173) (lf 15504023721) (lf 3277117)) (node (lf 127005875364007) (lf 14832771277) (lf 140203773452495) (lf 3309923)) (node (lf 3288703017) (lf 12544200348022960848916) (lf 16980598971) (lf 1753174)))) (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (lf 12550840499) (lf 9076770979996205891734) (lf 2089087)) (node (lf 14027202701) (lf 4094074925) (lf 17248805073) (lf 3293467)) (node (lf 120956615032972) (lf 12027664488512367419398) (lf 1117024664419893416) (lf 3408201)) (node (lf 1532077) (lf 14966989007) (lf 1007667) (lf 3211631))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (lf 846777897163571364) (lf 6376087635) (lf 9445881518900173848766)) (node (lf 7748434236364146507923) (lf 8523341879) (lf 59930162520133) (lf 3162411)) (node (lf 10773348923201055662084) (lf 44535120437257) (lf 139104396091621) (lf 3342673)) (node (lf 12684992653) (lf 1712335) (lf 17114800375) (lf 3408249))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 9076653869361651925158) (lf 12839492372788973043788) (lf 3252619)) (node (lf 117110136283269) (lf 55530505183301) (lf 56631493189671) (lf 3424565)) (node (lf 56627600613383) (lf 1794253) (lf 62129856897071) (lf 3244381)) (node (lf 11879702671) (lf 14430150867) (lf 17249018041) (lf 3359103))) (node (node (node (lf 9740205152082650513412) (lf 139654620758136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8254890043) (lf 16980353237) (lf 3244303)) (node (lf 117659959222406) (lf 125907840311429) (lf 16711999689) (lf 3408193)) (node (lf 1035927981531660455) (lf 13758931085) (lf 1080995317645164718) (lf 3424613)) (node (lf 11879702697) (lf 972894631594852500) (lf 1144052860663316666) (lf 2031736)))) (node (node (node (node (lf 1089541) (lf 139650057355316) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 119311441764553) (lf 1720444884832075870)) (node (lf 114361021612168) (lf 11658900734477227950124) (lf 1153043565163249872) (lf 3309861)) (node (lf 120958896734348) (lf 127007486189767) (lf 62129722662989) (lf 3539273)) (node (lf 3288703013) (lf 16040845519) (lf 1666398938913718322) (lf 3375473))) (node (node (node (lf 13221666949) (lf 138551887888456) (lf 13221666949) (lf 13221666949)) (lf 846777897163456660) (lf 14832853147) (lf 17249067261)) (node (lf 46732801122323) (lf 11732696719070832541742) (lf 1603340847750594596) (lf 3309867)) (node (lf 125906229469349) (lf 1477224663142154248) (lf 139104396091565) (lf 3424597)) (node (lf 1433647) (lf 1712333) (lf 17114783975) (lf 3506553))) (node (node (node (lf 11208417415) (lf 131956697071716) (lf 11208417415) (lf 11208417415)) (lf 9076653868811560468630) (lf 1810651) (lf 3326211)) (node (lf 5838659603) (lf 55530236715013) (lf 1612345298024710182) (lf 3359031)) (node (lf 10847144907794660253702) (lf 5436448837) (lf 69826438291535) (lf 3211615)) (node (lf 16040452263) (lf 14430134419) (lf 8389615707) (lf 3473791))) (node (node (lf 13490004101) (lf 12819341499) (lf 69825364418639) (lf 3277077)) (node (lf 172041) (lf 1026937276696404100) (lf 16175112393) (lf 3547567)) (node (lf 22542605918217) (lf 1695823) (lf 62129856946225) (lf 3359079)) (node (lf 16174686381) (lf 52232641470535) (lf 68726792364093) (lf 100066832859176)))) (node (node (node (node (lf 2483134469) (lf 125356540198966) (lf 2483134469) (lf 2483134469)) (lf 1387141674136125476) (lf 14564368585) (lf 141304358887615)) (node (lf 3422724115) (lf 12685058221) (lf 140752388292816) (lf 3227943)) (node (lf 29139809902597) (lf 127007486173319) (lf 62129722466349) (lf 3260747)) (node (lf 7315234853) (lf 1712209) (lf 2023603) (lf 3482023))) (node (node (node (lf 2617319431) (lf 126458065109076) (lf 2617319431) (lf 2617319431)) (lf 1396149973036711974) (lf 16846119067) (lf 17249050873)) (node (lf 46732801122309) (lf 139650796044462) (lf 15906676933) (lf 3457327)) (node (lf 125906229436549) (lf 14564270277) (lf 130307497500845) (lf 3359063)) (node (lf 4228243495) (lf 1728595) (lf 16577781943) (lf 3342715))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 136901614280873) (lf 14832804045) (lf 3482023)) (node (lf 47832446984211) (lf 11953868503918762827780) (lf 9076870067985174806694) (lf 3506487)) (node (lf 127005338443943) (lf 7315497029) (lf 13503584176538181550126) (lf 3318163)) (node (lf 1450033) (lf 51132995510293) (lf 8255135803) (lf 1474612))) (node (node (lf 1679501) (lf 16845889723) (lf 17114587355) (lf 3375385)) (node (lf 12550627475) (lf 56630151028807) (lf 15369576617) (lf 3293509)) (node (lf 1333091880732508168) (lf 6375989319) (lf 1657386792662171696) (lf 3506535)) (node (lf 3691421747) (lf 1540278906820018198) (lf 14020088513050138345532) (lf 125355600674856))))) (node (node (node (node (node (lf 155653) (lf 100067638165556) (lf 155653) (lf 155653)) (lf 3959840787) (lf 9076798002144061571270) (lf 1153060609606779068)) (node (lf 13892706439) (lf 4094124085) (lf 140202699579599) (lf 3162395)) (node (lf 12684796045) (lf 47834057990151) (lf 1117024664420122792) (lf 3293511)) (node (lf 483373) (lf 7449731087) (lf 9445818464107209818288) (lf 3309933))) (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 103916265447573) (lf 6376104027) (lf 9445881521099734106302)) (node (lf 10403111059) (lf 4228341815) (lf 15504023779) (lf 3424553)) (node (lf 55528357404677) (lf 44535120453701) (lf 13429734148748914294828) (lf 3178833)) (node (lf 12684992677) (lf 1513271052884099144) (lf 1859763) (lf 3539315))) (node (node (node (lf 9597689991) (lf 125358687682646) (lf 9597689991) (lf 9597689991)) (lf 101717107859607) (lf 1567303803656110156) (lf 3187075)) (node (lf 12147925125) (lf 175926021685296) (lf 1892455) (lf 3326259)) (node (lf 56628003282983) (lf 745551) (lf 1957999) (lf 3539287)) (node (lf 91277957943850287122137102) (lf 5839151123) (lf 3080313) (lf 3473789))) (node (node (node (lf 4899020805) (lf 138554572243056) (lf 4899020805) (lf 4899020805)) (lf 4228358203) (lf 2072797) (lf 3211529)) (node (lf 100065692762246) (lf 117111478853765) (lf 16712081639) (lf 3277119)) (node (lf 127005338427527) (lf 15906513101) (lf 140203773452463) (lf 3342691)) (node (lf 62125695672361) (lf 1531274456545656852) (lf 17114816731) (lf 1867876)))) (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 12148170899) (lf 9076798002144061472918) (lf 69827243663455)) (node (lf 96766553849992) (lf 8389107765) (lf 17248788697) (lf 3326235)) (node (lf 120958896783508) (lf 12027736546106405347334) (lf 1117024664285675688) (lf 3424585)) (node (lf 1532079) (lf 16040730831) (lf 811091) (lf 3244399))) (node (node (node (lf 11074117765) (lf 126457259802696) (lf 11074117765) (lf 11074117765)) (lf 846777897163571348) (lf 8255168603) (lf 9408965512754617893054)) (node (lf 1220629) (lf 8523341871) (lf 55531981545509) (lf 3195179)) (node (lf 10773348927599370608644) (lf 1477224663142154308) (lf 132507057823949) (lf 3277139)) (node (lf 15906349229) (lf 14027432137) (lf 16712130791) (lf 3424633))) (node (node (node (lf 10134610055) (lf 138552827412566) (lf 10134610055) (lf 10134610055)) (lf 9076653869361651925142) (lf 1567320846287667276) (lf 3260675)) (node (lf 954862087049461892) (lf 42336097181701) (lf 61029808136231) (lf 3473717)) (node (lf 56628540203047) (lf 1794255) (lf 69826572574799) (lf 3277149)) (node (lf 16040468655) (lf 14698586323) (lf 1153058410315055288) (lf 3383707))) (node (node (node (lf 11342520455) (lf 139654889193596) (lf 11342520455) (lf 11342520455)) (lf 4228341811) (lf 16980353229) (lf 3358995)) (node (lf 188437) (lf 125908377182341) (lf 16711999657) (lf 3440961)) (node (lf 1035923583082487942) (lf 15906611405) (lf 1144046262788145326) (lf 3457381)) (node (lf 16174686383) (lf 990909030104334484) (lf 2072701) (lf 2064508)))) (node (node (node (node (lf 1409359877) (lf 109963377180726) (lf 1409359877) (lf 1409359877)) (lf 33538661834789) (lf 136903762043093) (lf 1720444884832075838)) (node (lf 114361021595784) (lf 12685107381) (lf 122060556402896) (lf 3326245)) (node (lf 1351717) (lf 127008023060679) (lf 62129722662957) (lf 3162443)) (node (lf 4094042157) (lf 14966972559) (lf 2056439) (lf 3408241))) (node (node (node (lf 13221798021) (lf 139651399532616) (lf 13221798021) (lf 13221798021)) (lf 1499191) (lf 16846151899) (lf 17249067257)) (node (lf 3556941829) (lf 140200551866551) (lf 13134568224772871192612) (lf 3326251)) (node (lf 99517413499013) (lf 1477224663142137864) (lf 132507057627309) (lf 3473749)) (node (lf 3288719399) (lf 16174948553) (lf 17114783959) (lf 3539321))) (node (node (node (lf 13355901063) (lf 136354743648356) (lf 13355901063) (lf 13355901063)) (lf 101717107974313) (lf 139103053766869) (lf 3350935)) (node (lf 3691175943) (lf 55531042086981) (lf 1612349146650951718) (lf 3408183)) (node (lf 10847144912192706764806) (lf 6241787981) (lf 69826438291503) (lf 3244383)) (node (lf 12819226767) (lf 14698569875) (lf 8389615675) (lf 3506559))) (node (node (lf 900812293645844612) (lf 12685107355) (lf 1576312102422495310) (lf 3326229)) (node (lf 153933104447496) (lf 1026937276964839556) (lf 16175112361) (lf 3178821)) (node (lf 26940786647049) (lf 5436465223) (lf 62129856716849) (lf 3408231)) (node (lf 16174686377) (lf 52232641372183) (lf 1711436586065690716) (lf 109962437656616)))) (node (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (lf 1387141674136125460) (lf 16711885013) (lf 140204578824415)) (node (lf 1812127763) (lf 139100905971885) (lf 140752254075088) (lf 3309863)) (node (lf 55528894308389) (lf 127008023044231) (lf 68726792429645) (lf 3293515)) (node (lf 7315365933) (lf 62127843434569) (lf 2056419) (lf 3359091))) (node (node (node (lf 4764803079) (lf 131955623329876) (lf 4764803079) (lf 4764803079)) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 17249050865)) (node (lf 10182981059645083369476) (lf 4228358193) (lf 15906676901) (lf 3522863)) (node (lf 810742502202318980) (lf 13490495625) (lf 139104127393965) (lf 3408215)) (node (lf 3154436111) (lf 5839167571) (lf 16577650871) (lf 3375485))) (node (node (node (lf 2751537159) (lf 136354877866086) (lf 2751537159) (lf 2751537159)) (lf 101717040857256) (lf 16980353237) (lf 3514795)) (node (lf 47832446984199) (lf 11953940561512800755716) (lf 16175128805) (lf 3522871)) (node (lf 100616656707719) (lf 7315628109) (lf 140203907735783) (lf 3342687)) (node (lf 3288719401) (lf 1531274456545771588) (lf 13946306041455445753914) (lf 1490998))) (node (node (lf 13758472325) (lf 12550824091) (lf 14967038159) (lf 3408153)) (node (lf 14698111123) (lf 56630687899719) (lf 16712081609) (lf 3342661)) (node (lf 1333091880732491784) (lf 7449731143) (lf 13577312605488510795824) (lf 3539303)) (node (lf 3959857203) (lf 1540282755446259734) (lf 1711436585126035516) (lf 131952670539816))))) (node (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (lf 11289668611578937106450) (lf 8191327264458147414166) (lf 1139548160517701820)) (node (lf 13892968591) (lf 8389107771) (lf 1144036915530088654) (lf 3195163)) (node (lf 14832279693) (lf 56630151012359) (lf 1080990369708572840) (lf 3342663)) (node (lf 163831125229612) (lf 100949364644900102929432590) (lf 1007715) (lf 3342701))) (node (node (node (lf 10000343173) (lf 116561655005256) (lf 10000343173) (lf 10000343173)) (lf 101716973625493) (lf 6241869907) (lf 9445881521099733975230)) (node (lf 14161207443) (lf 8523341883) (lf 15436906723) (lf 3457321)) (node (lf 55528894275589) (lf 40136939708425) (lf 13429788193594314162220) (lf 3211601)) (node (lf 11611185293) (lf 14027448521) (lf 1728691) (lf 3252619))) (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 105015642742935) (lf 1567320846287716436) (lf 3195139)) (node (lf 14295408773) (lf 1613893) (lf 61029808365639) (lf 3375413)) (node (lf 30239321546759) (lf 181425459019852) (lf 69826572574823) (lf 3178845)) (node (lf 11879702695) (lf 6107586579) (lf 3080313) (lf 3506557))) (node (node (node (lf 40134925950981) (lf 139654083887216) (lf 40134925950981) (lf 40134925950981)) (lf 4094124083) (lf 139103053717709) (lf 3227913)) (node (lf 117657878806662) (lf 125908377247941) (lf 16175128777) (lf 3350935)) (node (lf 127005875298439) (lf 14832738501) (lf 131407143362735) (lf 3375461)) (node (lf 7583703085) (lf 990910679573217476) (lf 17114816699) (lf 1884262)))) (node (node (node (node (lf 1204359) (lf 131953475846196) (lf 1204359) (lf 1204359)) (lf 12550856883) (lf 9076798001593970114710) (lf 69827243532351)) (node (lf 114358739894408) (lf 8389107757) (lf 17248788689) (lf 3178789)) (node (lf 120958896783500) (lf 12027736550504854511622) (lf 1941613) (lf 3457353)) (node (lf 12483674284) (lf 14966972615) (lf 811059) (lf 3285391))) (node (node (node (lf 13221601413) (lf 131954818023496) (lf 13221601413) (lf 13221601413)) (lf 828761849185206420) (lf 6376087579) (lf 141304359002361)) (node (lf 3556941843) (lf 69823216705591) (lf 59930162274341) (lf 3244331)) (node (lf 99517413531813) (lf 12101424440460528091144) (lf 132507057823917) (lf 3375445)) (node (lf 15906218125) (lf 132505178579145) (lf 16712130775) (lf 3449251))) (node (node (node (lf 11208351879) (lf 139652339056726) (lf 11208351879) (lf 11208351879)) (lf 9076626847213796245654) (lf 14832853205) (lf 3293443)) (node (lf 1237015) (lf 55531042054213) (lf 1612349146651181126) (lf 3506485)) (node (lf 56628540137479) (lf 14631420108) (lf 69826572574767) (lf 3293533)) (node (lf 12819226791) (lf 14295916691) (lf 2056315) (lf 3408255))) (node (node (lf 13490004103) (lf 4228341787) (lf 1826911) (lf 3490067)) (node (lf 1543675913) (lf 954875284611965060) (lf 15503794345) (lf 3473729)) (node (lf 1384489) (lf 15906480269) (lf 1974385) (lf 3506533)) (node (lf 11879686313) (lf 990910679573102740) (lf 68727732019293) (lf 2080894)))) (node (node (node (node (lf 2483101701) (lf 116560447045686) (lf 2483101701) (lf 2483101701)) (lf 29140480991253) (lf 14564384969) (lf 1720444884831944766)) (node (lf 1204243) (lf 139100906021045) (lf 140752388325592) (lf 3162407)) (node (lf 29140078370853) (lf 118210990497927) (lf 68727060930637) (lf 3195211)) (node (lf 7315267629) (lf 16040714383) (lf 2023651) (lf 3441009))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 34638307680295) (lf 14967070875) (lf 17249067249)) (node (lf 5704425477) (lf 140200551833775) (lf 1603336999258325028) (lf 3522861)) (node (lf 125906229502117) (lf 13490512069) (lf 139104127590605) (lf 3490133)) (node (lf 4228259887) (lf 1712329) (lf 17114783927) (lf 3187075))) (node (node (node (lf 13356032135) (lf 138553766936676) (lf 13356032135) (lf 13356032135)) (lf 136901614297269) (lf 14832853205) (lf 3416479)) (node (lf 5838659591) (lf 46734412128261) (lf 16040911015) (lf 3424567)) (node (lf 10847144912193109417990) (lf 7315529805) (lf 13503521126143398363182) (lf 3277151)) (node (lf 16040583343) (lf 1744981) (lf 8523833435) (lf 3539327))) (node (node (lf 1155205) (lf 16845873339) (lf 1576329145188302926) (lf 3277079)) (node (lf 155037179535378) (lf 1630279) (lf 16711983305) (lf 3227973)) (node (lf 1333091880732508196) (lf 6376005711) (lf 62129722499121) (lf 3424615)) (node (lf 1080961229026328744) (lf 1540282755446358086) (lf 1711436586065690684) (lf 116559507521576)))) (node (node (node (node (lf 2483200005) (lf 131953610063926) (lf 2483200005) (lf 2483200005)) (lf 1387137825643986964) (lf 16711885001) (lf 140204578824383)) (node (lf 3422740499) (lf 16980091061) (lf 1859683) (lf 3326247)) (node (lf 55528088969221) (lf 1035941177416278150) (lf 68726792429613) (lf 3342667)) (node (lf 90673421238059478307602444) (lf 62127843418185) (lf 2056403) (lf 3391859))) (node (node (node (lf 2617434119) (lf 136353669906516) (lf 2617434119) (lf 2617434119)) (lf 1396146124410372118) (lf 1810525) (lf 17249018097)) (node (lf 12147925139) (lf 516157) (lf 15369543845) (lf 3162419)) (node (lf 1026915284316102788) (lf 7969930299079227113608) (lf 1080994217999302828) (lf 3424599)) (node (lf 7449468967) (lf 6107603027) (lf 2039929) (lf 3391869))) (node (node (node (lf 4899020807) (lf 138553901154406) (lf 4899020807) (lf 4899020807)) (lf 136351858475176) (lf 1810645) (lf 3547567)) (node (lf 10256777044238822162438) (lf 11953940565911115702276) (lf 16711999717) (lf 3359035)) (node (lf 127005875314855) (lf 100344827939109294114897932) (lf 140203907735759) (lf 3514795)) (node (lf 62125695688745) (lf 1531274456545771540) (lf 17114833147) (lf 1638472))) (node (node (lf 13758734477) (lf 16845856923) (lf 17114587351) (lf 3473689)) (node (lf 14698373275) (lf 47833655336967) (lf 16712081577) (lf 3211591)) (node (lf 12416524453) (lf 5302181903) (lf 1657386792661942320) (lf 3178861)) (node (lf 3557187603) (lf 12617996332616565440534) (lf 139105067180253) (lf 136350717116456))))) (node (node (node (node (node (lf 141838207991812) (lf 116560312827956) (lf 141838207991812) (lf 141838207991812)) (lf 12282405043) (lf 9076798002144061571222) (lf 1153060608667254972)) (node (lf 113261375774854) (lf 68723570860085) (lf 17248805081) (lf 3277083)) (node (lf 103364428988556) (lf 56630687883271) (lf 1117019166727536808) (lf 3375433)) (node (lf 1433773) (lf 14027448519) (lf 1007699) (lf 3162479))) (node (node (node (lf 11074084997) (lf 117661166649416) (lf 11074084997) (lf 11074084997)) (lf 103915996881045) (lf 8255152219) (lf 9445881521099197104318)) (node (lf 14161240211) (lf 4228309039) (lf 1876069) (lf 3522857)) (node (lf 10773132750418941878276) (lf 44535120453641) (lf 13429788191944442740780) (lf 3293521)) (node (lf 15906218149) (lf 16174948559) (lf 1126035161941164210) (lf 3375481))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 7010591510958326464662) (lf 1567320846287716428) (lf 3227907)) (node (lf 14295670933) (lf 46734412161093) (lf 61029808365607) (lf 3391797)) (node (lf 56628540153895) (lf 1695949) (lf 62129856897103) (lf 3195229)) (node (lf 12819243183) (lf 12470404365078758055954) (lf 3080313) (lf 3539325))) (node (node (node (lf 4899282953) (lf 138555109113976) (lf 4899282953) (lf 4899282953)) (lf 4094124059) (lf 14832804045) (lf 3326217)) (node (lf 117659959222418) (lf 117111747289221) (lf 16175128745) (lf 3375425)) (node (lf 819750800968704134) (lf 15906480325) (lf 140203773255855) (lf 3391845)) (node (lf 7583703081) (lf 990910679573217428) (lf 16846119099) (lf 1966192)))) (node (node (node (node (lf 9798992004) (lf 136351522422836) (lf 9798992004) (lf 9798992004)) (lf 12282388627) (lf 14564384981) (lf 69826438225983)) (node (lf 114361021612172) (lf 68723570810925) (lf 17248755921) (lf 3227941)) (node (lf 990895282450497676) (lf 118211393167559) (lf 68727060930661) (lf 3490121)) (node (lf 1417261) (lf 13893165199) (lf 679987) (lf 3342703))) (node (node (node (lf 11074183301) (lf 136352864600136) (lf 11074183301) (lf 11074183301)) (lf 846776247694688404) (lf 16846135515) (lf 141304359002353)) (node (lf 5704425491) (lf 69823216672815) (lf 1603340847750594628) (lf 3260715)) (node (lf 99517145063557) (lf 1477220814650114056) (lf 139104396091597) (lf 3391829)) (node (lf 8707709976289488437388) (lf 16174948557) (lf 16712130743) (lf 3473785))) (node (node (node (lf 13355835527) (lf 126459138850916) (lf 13355835527) (lf 13355835527)) (lf 9076653869361651826838) (lf 16980353243) (lf 3318163)) (node (lf 3691175955) (lf 46734143692805) (lf 1612349146651181094) (lf 3522869)) (node (lf 10846928735012546469894) (lf 1679437) (lf 62129856700463) (lf 3342685)) (node (lf 11745419407) (lf 14698602707) (lf 8523849851) (lf 3441023))) (node (node (lf 11342520453) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3522835)) (node (lf 188425) (lf 1026932878649892996) (lf 16712081637) (lf 3522881)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 62129856946257) (lf 3539301)) (node (lf 132503030833321) (lf 1761367) (lf 68727731888189) (lf 98967321215016)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 33538661720085) (lf 16711885015) (lf 1720444884026638398)) (node (lf 1543675923) (lf 16980091067) (lf 140752388325584) (lf 3211559)) (node (lf 55528357437477) (lf 127008023109831) (lf 68727060930605) (lf 3244363)) (node (lf 4094009381) (lf 8781650092566125265038) (lf 2023635) (lf 3457393))) (node (node (node (lf 1543577607) (lf 125358553464916) (lf 1543577607) (lf 1543577607)) (lf 34638307581975) (lf 14698569883) (lf 141304224751857)) (node (lf 5704687637) (lf 105015844192430) (lf 1603340847750348836) (lf 3440943)) (node (lf 125905692565637) (lf 14564270279) (lf 139104127590573) (lf 3539285)) (node (lf 7449485359) (lf 1974481) (lf 16577781975) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 139653278580836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 136901614297257) (lf 16980353243) (lf 3449251)) (node (lf 5838921751) (lf 55531042021381) (lf 15503777959) (lf 3473719)) (node (lf 100617059377319) (lf 6241755205) (lf 13503584177088541343790) (lf 3293535)) (node (lf 16040452239) (lf 51132995624981) (lf 8523833403) (lf 1376296))) (node (node (lf 1417357) (lf 12819325083) (lf 14967070935) (lf 3293463)) (node (lf 155037179789339) (lf 47834058006599) (lf 16711983273) (lf 3260741)) (node (lf 1333088032240467976) (lf 7449747535) (lf 1657386792662171728) (lf 3457383)) (node (lf 1466419) (lf 1540282755446358038) (lf 1711436586065559612) (lf 117659019165736)))) (node (node (node (node (lf 4630683653) (lf 136351656640566) (lf 4630683653) (lf 4630683653)) (lf 1387141674136010772) (lf 1117012018962530504) (lf 140203773386943)) (node (lf 82814444134824463330082835) (lf 16980091053) (lf 6913040483) (lf 3375401)) (node (lf 29140078338053) (lf 1035945575462789254) (lf 13429788193594314358860) (lf 3440973)) (node (lf 11879686309) (lf 1513254010252525640) (lf 2056371) (lf 3424627))) (node (node (node (lf 4764917767) (lf 138552693194836) (lf 4764917767) (lf 4764917767)) (lf 1396149973036613654) (lf 68725718605909) (lf 1157564759124410608)) (node (lf 14295408787) (lf 516145) (lf 130307497435301) (lf 3227955)) (node (lf 1368103) (lf 647245) (lf 1135039063399170220) (lf 3473751)) (node (lf 4228243471) (lf 5704933395) (lf 3080313) (lf 3416479))) (node (node (node (lf 40134925950983) (lf 139653412798566) (lf 40134925950983) (lf 40134925950983)) (lf 136351858458792) (lf 16980353229) (lf 3383707)) (node (lf 118209782145171) (lf 117111747322053) (lf 15504023753) (lf 3391803)) (node (lf 100617059360903) (lf 14027432133) (lf 140203907735727) (lf 3228003)) (node (lf 7583703087) (lf 1531270608053633044) (lf 16980599003) (lf 1736788))) (node (node (lf 148439304364038) (lf 9224227824150620029082) (lf 17114587343) (lf 3490073)) (node (lf 119859250946194) (lf 56629748359175) (lf 16174882985) (lf 3227975)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 1657386792527724592) (lf 3195245)) (node (lf 3959873587) (lf 119311441649815) (lf 1153060609606910172) (lf 138549740404776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x93a436c2fb07e9 0x8c2123c2470b32 0x4ce06181330532 0x8c2127c2070495) (w 0x1852097c0c3025e 0xeec1fb486f8b9e 0x68c0d2810690e3 0x17cc2c383da90e7)) (q (w 0x19643e0873310eb 0x12dc3b4876b0cae 0x185232cc50f059a 0x1efc3b348778b0e) (w 0x86a43dc79310f3 0x21fe0fc887d816e 0x22062d984830805 0x1c1c441c7cb0e71))) (q (q (w 0x13442c6823c910b 0x22263e586d0910f 0x8e2445c7bf0f79 0x4a40c282af0282) (w 0x190c324868d0d5a 0x223600386410c8e 0x1882447c5450c25 0xbba448c5970b3a)) (q (w 0xf941f385290062 0x224e1e585df0bfe 0x424088827301fd 0x225e4418678912b) (w 0x226630a85890475 0x195c32d87cf0db2 0xfda44dc73d0e82 0x11e41a6489d8b1e)))) (q (q (q (w 0xf9a450c47f113f 0x8ea451c5ff0b3a 0x17742ff48a583f2 0x22a61dd83dc914f) (w 0x1eec455c7cb0f91 0x10142cb840a915b 0x102e23d830f080b 0x17cc457c88b0f25)) (q (w 0x127c26648b18aee 0x1f243e587a69167 0x1f2c39648b58b86 0x1efc37448b78e72) (w 0x22ee3db87149173 0xf7a45ec5dd0c05 0x1e6c2c848bf916e 0xa6c301479b8cbe))) (q (q (w 0x1b22460c6310bba 0x1e6439f48c38f5a 0x162c25a48c58eee 0x23263df872e918f) (w 0x1cc245cc8b90d8d 0x161c30848cb8f5a 0xf92467c3f5119b 0x177430048d185be)) (q (w 0x235618a840491a7 0x235246bc2a90c29 0x1f2c37348d588fa 0x22f631888bc91b3) (w 0x1d44342c7b70d09 0x23763e587ba91b7 0x8e246fc5990455 0xfb20ddc1bf0376))))) (q (q (q (q (w 0x1b4411c41bf85be 0x238e0fc821c91c3 0x1dc4472c7cb0f21 0x23a6294860691cf) (w 0x1c6a327c64f0ced 0x6141a286b10eb2 0x23ae2d685ca8cef 0x8aa476c5af0b95)) (q (w 0x23c606088ef8416 0xe0e1be8383119d 0x1aca467c12d0461 0x1ea2359c1850ca6) (w 0x170c479c6c70f7e 0xf9a47bc8e311eb 0x16d412548f98792 0x23f62c684b491f7))) (q (q (w 0xf9a47fc29d0c05 0x67c0c6490188d2 0x24163df86c69207 0x241e235852f0c0d) (w 0x242639a875d0d99 0x24361ef890b843a 0x243e3b587990e65 0x8aa488c4b507be)) (q (w 0xacc0c64913853a 0x236646c87c8922b 0x245e11785a507d5 0x181a48cc75d0e69) (w 0x1eb43d5491b8a1a 0x1bae2e086eb123b 0x1dc248fc8c90f51 0x169412649218f96)))) (q (q (q (w 0x177c21d49238b2e 0x249e2c783de924b 0x172a358c6b10309 0x118c24d49298b52) (w 0x1f2647287c89257 0x118c47f48e58c26 0xf4c07d843a925b 0x24be48f85be87a7)) (q (w 0x932498c87707ed 0x81c48949338b76 0x230e46187c09227 0x1eb43e049358436) (w 0x230e46185f6926f 0x1eea49cc467037d 0xaa411c493b9112 0x1b1c3df86a0927b))) (q (q (w 0x179e2f385a6927f 0x1e224a0c58f0435 0x15544a1c3451176 0x1cf63d6873c928b) (w 0x1c2a4a3c3f50f9e 0x177431049498f5a 0x1f3c3d686d49297 0x25363d286468dab)) (q (w 0x6324a7c0070d5a 0x1eb435149518536 0x254614a89508d47 0xd14003894d0e2d) (w 0x254e0fc8218929b 0x12c24aac7a50e2d 0x81c11649578b0a 0x1cbc3df870892b3)))))) (q (q (q (q (q (w 0x197e32f88e092b7 0x8e2470c58d0471 0x1e4046495d83f2 0xa5c14f818c92bf) (w 0x258e0e7808692c3 0x19424b2c11b0969 0x82c05446518ca6 0x259e2c584ae8ca7)) (q (w 0x1954397876707b6 0x25a644187ba8ecf 0x1b643a0c75d0e81 0x23be05e88ee92d7) (w 0x6324b6c11b02e9 0x30c489496f841a 0x25ce2e785f292e3 0x169a4bac2a912b9))) (q (q (w 0xa2c43f49778bbe 0x25ee145821a92f3 0x25f640c850f1039 0x6324bfc3bb07e9) (w 0x79c0bc49818bca 0x25ae4b5823c9307 0xa2c4c2c5170be9 0x1c3e3ae870e930f)) (q (w 0x1a024c4c5710be9 0xb341ed46818cba 0x232e46587c09317 0x1cd42fb858707b9) (w 0x1b3432b865b0f82 0x191c003465b8d92 0x1cc41ee46478c92 0x86c3e0858f0cae)))) (q (q (q (w 0xf72324c65b0bee 0x192232bc21d0b1e 0x143c41646c98516 0xf3c2f347319052) (w 0x2636033832e8bcf 0x204a364c0b70d91 0x17ca4c7c819059a 0x25bc125499186b2)) (q (w 0xcc178499382c2 0x2656103822885e3 0x264c10682790b4d 0x1a9a4c9c161031a) (w 0x197436d46a78cba 0x5660ac818c8db7 0x1b3a4cbc0b711c5 0xb3c414465d8cba))) (q (q (w 0x253c0c2499985ae 0x266e28685f2929f 0x86a4cec25512b1 0x2dc32dc5890cb6) (w 0x612364c6c90516 0x232c1ee46ad8d5a 0x1614257499f8be6 0x1c5e38b83449343)) (q (w 0x268e14c82930319 0xcaa3cbc7990f2d 0x167c11749a5859a 0x26a60c482b6934f) (w 0x26ae36387bf0cf5 0x25b24d6c8790e11 0x1c3c19549af83ce 0x26ce017822a9363))))) (q (q (q (q (w 0x8724dac1a30455 0x1e6438649b7816e 0x26e64ad83de8e1b 0x93a4ddc2551329) (w 0xb141ef49bd84aa 0x27062c48614937f 0x232433d49c3927a 0x190c3208006938b)) (q (w 0x190e44186c48c83 0xfe2352c7990d49 0x25ac1fc49c7912e 0x272e06683fa9393) (w 0x188a4e6c65d136d 0x26ac10e49cf8bba 0x274e0fc823c93a3 0x8f24eac43d07cd))) (q (q (w 0x17d24ebc3f90b1e 0x46c0bb49d98516 0x27762c485f693b7 0x195436387bd0436) (w 0x1a0e3da86828cab 0x1b1e3ee80670fad 0x169a3dec06713b5 0x12da4efc3cd041e)) (q (w 0x1a7a4f0c75d0eda 0x17ca368c6d10f96 0xf2420349e38a1e 0x9f413d85a693cb) (w 0xd1445d875084f7 0x59c159862a9177 0xfe24f3c18b0bca 0x143c3f149e9819a)))) (q (q (q (w 0x18443e4857893d7 0x27be2e788d693db 0x17d24f8c43d092d 0xb40464935926a) (w 0xb141f640298052 0x27d646583da93e7 0x5d24fbc2cd0bf6 0x1f2c3b249f98d4e)) (q (w 0x27f62c684b093f7 0x1b3c3b489ff843a 0x1f1c3e086f10f5a 0x280603381788d9f) (w 0x1332472c8e50af1 0x23aa501c3f90b16 0x151430848eb882e 0x281e3e4857c940b))) (q (q (w 0x1eb43e74a098c22 0x283620d85ca9417 0x71c15c818903e9 0x61c0c482b8941f) (w 0x2c00480e49423 0x28562b1818c9427 0x17d450bc9370ed1 0x11ec2014a19896e)) (q (w 0x81c4d989ba9437 0xf3c23b84029367 0x37c1e88408943b 0x22dc1ee4a1f8b76) (w 0x23743b84a2190e2 0x127c28784cf0bea 0x82409e82288ee3 0x1efc3b948dd8312))))))) (q (q (q (q (q (q (w 0x14c02a824c9447 0x289e0898230944b 0x19da514c9ad065d 0x1342515c5510aa6) (w 0x1eb43ca4a2d8b16 0x133c3ba8579145f 0x173c2a287709463 0x22a445b83f88ee3)) (q (w 0x1332519c3bb05f6 0xeac24d4a358b0a 0x17e251cc45f146f 0xb4c28d83e11196) (w 0x17e63d6876887c3 0x18023b4c90f095d 0x282c3ba4a3b8a1a 0x28262e78a089417))) (q (q (w 0x1cba3bbc7990eed 0x11ec24c472f9446 0x118424d4a23874e 0x11dc2288494947b) (w 0x290628785f4947f 0x2862521c3990935 0x1cd250cc2cd0a1e 0x1daa39ac50f13c2)) (q (w 0x28bc385476b8f32 0x27862cf822a8e17 0xf7c21e80ab0c06 0x28ec25b4a4587b6) (w 0x8c411581130b3e 0x291e0b082489477 0x17dc49bc9370f55 0x292e2e78a498b7e)))) (q (q (q (w 0x1e9a516ca2d07f1 0x16fc1fd8a4d9106 0x29341fb4a4f85f6 0x21ba528c3bb0b7e) (w 0x103c4f24a53916a 0x94013823093cb 0x289e0558a26804b 0x247e2df891f07b9)) (q (w 0x734122805102cd 0x20ec2a2883882cf 0x20e41dd8844848b 0x211c17d882c94ab) (w 0x1ce64fd873894af 0xbec16683f9096a 0x71c48149fb893e 0x13642cd86229207))) (q (q (w 0x168c1144a598b62 0x29761b1849a94b7 0x1012328c651000d 0x5941264a5f88ee) (w 0x298e1da809094c3 0x2452532c2710571 0x4e41164915856a 0x29a60e8824894cf)) (q (w 0x16d42ee82b50c46 0x93c0e6824c94d7 0x127c26741cd840e 0x291e2dc8a4694db) (w 0x299612781cd14c9 0x1eaa4dac9b50459 0x26e419747ab945e 0x4fc1508246945f))))) (q (q (q (q (w 0x29c62a2857894df 0x93a377c6f10ddd 0x127c2684a73922a 0x181253bc2fb14eb) (w 0x67c0fa4a798b9a 0x81c532822a833f 0x29ce2da8a7294f7 0x181a53ec5cf0bed)) (q (w 0x29ac4a84a7f834e 0x1340454a6b840e 0x340734a81808e 0x14412440e781d2) (w 0x2a0e505861681d3 0x1dd239ac73507bd 0x11b424a47758f5a 0x28861dd8a20950b))) (q (q (w 0x17fa50cc5cf1431 0x173c3094a878972 0x18942af89809513 0x255437a4a8b8c52) (w 0x2a3616d8955868a 0x1302547c50f0a2a 0x2a4e2ff8a918b36 0x189e31385930c51)) (q (w 0x18a641882cd10a9 0xae01581a50279 0x102a0d2c04d12c5 0x16bc4de440b882a) (w 0x235620a88d492c7 0xf824d9c2551365 0x11c41c143e18882 0x264e2dc89928707)))) (q (q (q (w 0x1a326c64d000d 0x192c00346458c8a 0x192e335809e800f 0x27a335c66d013d) (w 0x1aa40c2409f8cde 0x19be35581848cdb 0x6720c2c6af0309 0x1ae40e1419d8d6a)) (q (w 0x1aae35b81c28d53 0x8120e1c6bb0385 0x1b0410246af8d7e 0x1ade35e82048d6b) (w 0x9ba102c6c30409 0x1b7c13746b98dba 0x1aee389834484df 0xd1235ec7150689))) (q (q (w 0x1c6c1a246bf8e32 0xd1638e83448d83 0xe121aec71f06b9 0x1cac1e343858e42) (w 0x1b0e3af84a0878f 0x128236ec7630941 0x1e742c844a18ec2 0x1c4e3cf85908dbf)) (q (w 0x164238ac7a30b21 0x1ee42ed45918f42 0x192e3e5864a8bb7 0xe1235cc7cb0d71) (w 0x1efc13743858f96 0x1b7e3df86de84df 0x1c4a354c7990d51 0x1d7433f47138f5a)))))) (q (q (q (q (q (w 0x19ae3ae866a8cff 0x67204fc6f1013d 0x1bc40e1419d8de2 0x1a563da86948387) (w 0x19b2378c7b50f0d 0x1ed435b466d8f6a 0x1aee3da86ba8d6f 0x1dfa38cc7b70e8d)) (q (w 0x1edc322471b8f6e 0x19be3db866e8c8b 0x199235ec7b70d79 0x1e9434746658f4a) (w 0x1a663d286988d1f 0x1bfa37ac7a50de9 0x1e9435746ff8f4a 0x1b0e3d286c28d5f))) (q (q (w 0x1c0237bc78d0ded 0x1e3400347018f1a 0x6163c68184800f 0x1a2235fc78d0d7d) (w 0x1d6437c46898eb2 0x1c0e3ac87028df3 0x1d3238ec7590e4d 0x1d643ab471f8eb2)) (q (w 0x19363ac864c8e43 0x1a4a360c7590d81 0x1b9434546938dca 0x1a76372869c8d17) (w 0x19ca333c6e50ccd 0x1b9410246738dca 0x1b961a48892840b 0x27fa393c58d0439)))) (q (q (q (w 0x46c25b472b8236 0x46c47e82188e8f 0xf34171800e8e9b 0x1d5e22d83e707da) (w 0x1d660fe81fb129d 0x1d7610f821b0232 0x8b44da80270279 0x241443c874c8ebf)) (q (w 0x17e44fe82188e9b 0x17d43e387c10cba 0x8ea3b0c11b0a1e 0x1dfe3ea87638db6) (w 0x14f43c3c1ab0c05 0xfb41b3859d0f1b 0x1e6622d88a307ce 0x1e762e088f30435))) (q (q (w 0x245447d479f83f2 0x6541ac86768f43 0x202a3d1c4b1096a 0xada3d2c80505f6) (w 0x17744a5862503aa 0x1ed617e86468f5b 0x1ede1fb83fb0786 0x17fa3dcc15b001d)) (q (w 0xe9c248478d8f1a 0x1dac25847bf88fe 0x8642c287cb8d96 0x202e287811b0ec2) (w 0x202a449c2c507d5 0x184a3b0c7610b12 0x166c2e684d90a86 0x23ce0fb823a9017))))) (q (q (q (q (w 0x23ee0e381d30115 0x8244dec02f0451 0x1bcc16c48dd91ba 0x8c4015811093ff) (w 0x12c42c285f2952b 0x253254bc8791116 0x8ea54cc3bf077a 0x69c29e4a9b93fa)) (q (w 0x2324493821a953b 0x196c3244927920a 0x50c0a4894e8c93 0x2a7e2ee86248cb7) (w 0x8ac01781a70279 0x181c301859f0452 0x2a8e09f81749543 0x237610488dd0455))) (q (q (w 0xd12552c0cf0c8d 0x26c07a4aa78a22 0x2aa60a38a6c8137 0x19d2555c1ff129d) (w 0x8ea33ac0dd000e 0x23cc1174aad81d6 0x149a479c0ab01d6 0x8ea557c6c10f06)) (q (w 0x2ace0678ab18402 0x171c55ac6a50f5d 0x2ae62d98a9e956f 0x41a55dc43d1235) (w 0x163c11d4abd81fe 0x2b06254879a957f 0x180a561c113045d 0x6143704ac58bc2)))) (q (q (q (w 0x1c33842918522 0x1b860a384d08ce3 0x31c1f34ac7893e 0xf9a565c4691593) (w 0x15142664acd8192 0x12b42bf4acf893e 0x2b4e2c4823895a3 0x2b5603382cd0665)) (q (w 0x2a9256bc1450479 0x2ec0794aa581a6 0x2266455889895b3 0x20dc56dc5cf1481) (w 0xb41774add907e 0x31c08883eb06d2 0x2b862e985f695bf 0x18aa571c64d0d21))) (q (q (w 0x6dc3094ae58b66 0x81c12e4ae7836a 0x1492574c231045e 0x654575c6bb0efa) (w 0x1c8e35d872295db 0x2bbe2db83130805 0x1bea578c1950a49 0x7c16c8af38ca2)) (q (w 0x2bde317894a95eb 0x1abe13586af0d59 0x3a57cc58d09a1 0x1d9a57dc0e101be) (w 0x2b8257ec51b05a6 0x26842f94aff850a 0x2ea580c51b06a2 0x44c57440bb8ce2)))))))) (q (q (q (q (q (q (q (w 0x2c0e01f84d08ce3 0x2c160db81b314d9 0x12c4583c76b0f5d 0x1332584c49f0b8a) (w 0xf45814b0b86fe 0x2c3615082389607 0x12da587c49f095d 0x1122588c35706b6)) (q (w 0x1afc323874b015e 0x167c30144498e2e 0x1acc3c246bf845e 0x185258acaf11627) (w 0x12ba58bc2a50bae 0xd6c2574b198b1a 0x2c7624f8b029637 0x17fa58fc3c907d5))) (q (q (w 0x19c1984b218a1a 0x2c964d085f49647 0x12da593c033001d 0x5841284b298be2) (w 0x2cb600e81769657 0x2cbe08e806102f5 0xccc598c70f0f61 0x2adc0bd4b338b8e)) (q (w 0x2cd61508614956f 0x12da59bc46d0809 0xd543b34b398226 0xbd459b4b3b86a2) (w 0x2cf62eb8612966f 0x1eba59fc55d1295 0x234a5a0c5c50eee 0x21d2469c29b0a62)))) (q (q (q (w 0x15525a1c35106aa 0xa344a74b458f1e 0x76c0f086b0968f 0x31c14e8ae89693) (w 0xac637182b09697 0x1022371c59b0c55 0x2d362dd831501c2 0x18bc46989150c49)) (q (w 0xef41ed48d38bba 0x22664448898969f 0x12ba5a8c2d1065d 0x146c1a885f3142e) (w 0x2aa41bd84d096a7 0x2bba5aac147093e 0x1842577c4110792 0xd941774b578a86))) (q (q (w 0x3045acc3e707d2 0x26cc09e4b5b8016 0x38a5aec255132a 0x2d7e203840300a6) (w 0x258c5328a1116b9 0x2d8636d877a94cb 0x1afa32fc65f0d3d 0x22ac4e14b63853a)) (q (w 0xf2420983e69387 0x1b1e0b686c696cb 0x10325b3c59f0459 0xd325b4c0cd05ea) (w 0xac0834b6b861e 0x7ac0474b6d845e 0x1b9c444823a83d7 0x2dc6060800e96df))))) (q (q (q (q (w 0x8aa44cc2a91131 0x7542b449bd937a 0x2ae655c894b16e7 0x15e25bac42f0bd1) (w 0x1e5c2588a6d02de 0xc54070840496ef 0x2dee2e7861096f3 0x2df62978465114d)) (q (w 0x2dfe12a8a6b16b9 0x2e0606389a30455 0x2dfc30081a71375 0x95431685dd14d6) (w 0xac2d2822e94d7 0x2e0e382830c96ff 0x2e163fc82531031 0x12ba5c3c2f91615))) (q (q (w 0x1b7a5c4c2c90a36 0xd9c1774b8b8852 0x2e3e0208308971b 0x148c16d86f90f05) (w 0x1db448c83da9723 0xa9c0a582389727 0x2a940a6823c972b 0x2e5e35886ad0c9a)) (q (w 0x2e661bb83730999 0x23a5cdc7890aad 0x922011c0910046 0x12042014b9d82ae) (w 0x2e860cc8126973f 0x2e8e16b80b507c5 0x16fa5d2c5871491 0x11341a64ba7923a)))) (q (q (q (w 0x3fa5d5c4591753 0xb8409e4bad8146 0x2ec61d28498975f 0x22c62a285cf1161) (w 0x27b62a285cf13d9 0x24a25d9c6390b95 0x41404649298c66 0x143c2e788e4820b)) (q (w 0x2ed61dd891e91cb 0x17fa5dbc5b5139d 0x116c1f64bb98c76 0x2ef629485fe9777) (w 0x29825dfc7a90b7d 0x143c5924a618b72 0x2f0e166832e9783 0x12ba5e0c28b1781))) (q (q (w 0x220c4364bc58a1a 0x151c17c84cc978f 0x2f2e2a286169793 0x2f3601984bd0279) (w 0xb6a5d7c2e3175d 0x4f25e7c6410de6 0x29a25e8c22d136a 0xf242044a6983aa)) (q (w 0x2f5605e800e97a7 0x258a5d7cbaf07d9 0x3a610385af01d2 0x19425ebc54b0c21) (w 0x1edc5ecc0d101aa 0xe125edc717068a 0x152c17b83838706 0x13321c2c8ab1106)))))) (q (q (q (q (q (w 0x23142684bdd918a 0x1f263e4857697bf 0x2a7a5f0c2c507c9 0x29a44c04be38b52) (w 0x2f9648a86270c4a 0xf925f3c2cd1221 0x2eba5f4c41905c2 0x103c47c4baf8832)) (q (w 0x2ebe5d7822c97d7 0x280e44189211405 0xcc25f6c1c502d5 0x116c3034bef8e0e) (w 0x2fce505861297e3 0x2f4a5fac76907bd 0x127c2584bf781c2 0x2fee0618bd497f3))) (q (q (w 0x2ff62e788b50c25 0x8ec559814b1555 0xecc24c4aab847e 0x10a41ee4bff882a) (w 0x35c1fc4c018846 0x301652685c29807 0x1e9a603cb070b7d 0x8ec2e18c099112)) (q (w 0x30360fc821a9817 0xf9a607c28b0ec1 0x2c9a608c3e50062 0xfac118822b0416) (w 0x26264c486128417 0x1242593c9090435 0xfb2609c3b3082a 0x12ba171c0c505c6)))) (q (q (q (w 0x125a583c5c1160e 0x305e31d8c15876e 0x1882602cc0507f1 0x170a60cc5b10ab6) (w 0x1ec44a4c1b8f66 0x11ec1d2849280f7 0x2cc6598832e983b 0x307e2ae847f0c4d)) (q (w 0x1362610c5b70811 0x12fc1f54c238ac2 0x309e2348604984b 0x1d0a614c5dd1259) (w 0x27e43b74c2b8ec6 0x30b631c892c93f3 0x1022617c65d0edd 0x101a1c6c407071a))) (q (q (w 0x86a618c5ad0826 0x2f8a619c79b0d8a 0xd941f44be38c5a 0x150c26643e987ce) (w 0x9f413b8624986b 0x30de3a0859084fb 0x101a61cc2a90c25 0x3fa61dc40300a6)) (q (w 0xd9c29e4435886a 0xf242098c3a987b 0x21ec2bb4c3f8b5a 0x2214601487b895e) (w 0xaa411d4885865e 0x126a621c1f91883 0x12e45dd45818b02 0x14bc1774bbb9146))))) (q (q (q (q (w 0x2dcc3124c458a52 0x311e2d48b738c42 0x1dec624c6db1279 0x302e2c48c0a9897) (w 0x3136115817d045d 0x313e2c9859d1875 0x124a52eca5d0c0d 0xb841f64c518756)) (q (w 0x31560e3858298a7 0xf7a492c4771249 0xaa41614b27964e 0x11e42f1843a98af) (w 0xf942ce85fe8877 0x261262cc35f06c6 0x35c6214985851a 0x31760d5853e98b7))) (q (q (w 0x15f262fc3cf1875 0xa2c2fd4c6183ce 0x319614e88e898c7 0x141a633c075020d) (w 0xc742014c6982da 0x31b61e7840698d7 0x31be302850d0afd 0x10f42368399092d)) (q (w 0x31ce31d88e898e3 0x17fa63ac5bb04a1 0x31de2ee85290c5e 0x2c8263cc1bd0aad) (w 0x1b7a63dc4af087a 0x116c1f24c7d842a 0x116c31888a698ff 0x320e0ae824c9903)))) (q (q (q (w 0x55259fc47f167d 0x11b424b4c858d32 0x3226129822a990f 0x322e129813112b1) (w 0x422646c89d0479 0x922647c46100f2 0xeec6024c918b72 0xbec0b8832e980b)) (q (w 0x108c1a24c9394ee 0xabc33b4c9586b6 0x6f40a74c97855a 0x2c1a64cc4cd09a2) (w 0xd5c1954b078a1e 0x326e28a839d0be6 0x327605880b90ca1 0x327e1e680c10ca5))) (q (q (w 0x328608d828b0a4d 0x249622783cf1249 0xe94651c3ab0699 0x2ede48a8bb6994b) (w 0x222406b889d0475 0x9c40c64ca79106 0x9c630185ff0356 0x2e7a3acc7590435)) (q (w 0x17da5cfc5b3079e 0x14e42604ca9851e 0x234622c88d09957 0x2b5c0944cad8b42) (w 0x1ab4326868f01b6 0x6642fd4caf8d62 0x75c1ca85689963 0xa3c65882189967))))))) (q (q (q (q (q (q (w 0xfe2658c88b120a 0x1b6c441823d0082 0x32d606d87b30f4e 0x27ea65bc3730615) (w 0x1f3c30a49fb8776 0x107449447138e26 0x32ee21e8a4a9973 0x12c265ec2cd0969)) (q (w 0x23341fb4cbf8a1a 0x33062d2822c919b 0x330e2e28c090479 0x273a662c16d04b9) (w 0xcaa663c55b0b62 0x2a0c2674cc986b2 0xaa436a86129507 0x332e2ce840c8dab))) (q (q (w 0x300a666c4171251 0x17d2667c6df0e76 0x1eec5204cd18a46 0x246a669c5cf0f36) (w 0x6b429e4cd58502 0x2ac4f941ad86da 0x335e47a821893e7 0x1b7a66cc3890935)) (q (w 0x106424d4cdb8baa 0x11f424a4cdd8766 0x297622f8a5c99bf 0x33861e4840f1201) (w 0x5d2671c3af0935 0x282c5024ce58582 0x3a612a80e89417 0x331a618c3c91861)))) (q (q (q (w 0x10646564cc78c5e 0x1efe31a87be995b 0x30721b0c36118b1 0x16ec5fb4c1d882a) (w 0x1b9622986e497ef 0x2bf23abc4190ead 0x16d44694afd8882 0x2d4e1a98b5291a7)) (q (w 0x328255cc5b31571 0x164c4054c59832e 0xe1623883849017 0x29925f2c5b517c9) (w 0x26d45d74a6584aa 0x2d6e1e68b5a975f 0x2c0259dc3531675 0x11045a14b0186a6))) (q (q (w 0xe161cd83849687 0x432532c5af14c9 0x2592650c36506d2 0x118c6324965893e) (w 0x1afc2ce8c2498cb 0xa7423486030c0e 0x5f409e4c25818e 0x69c1f5822b0066)) (q (w 0x1afc303859d0b3e 0x11a4063829d11fe 0x339e63e83de82fb 0x4421b6c36d0a79) (w 0x33a630381ad835a 0x33ae2e289270f51 0x98c04b8b03129d 0x5d410e8219036a))))) (q (q (q (q (w 0x1a9c32e895d047a 0x33b60a381f90db6 0x33b40ba81930431 0x51c0fc86a70cba) (w 0x70432f817499db 0x197e5548147160a 0x7c58180970c99 0x222410e84b5047a)) (q (w 0x1a8434f890510f2 0x51c08d849f03f2 0x33b4009821c99df 0x1c52676c1f90cba) (w 0x193416c85d1077e 0xc941ac857115e2 0x12d425887a3002e 0x5d401d8ced0ede))) (q (q (w 0x1be43be8cef02ee 0x13445aa86b10cda 0x7e432f849f028e 0x1c5232fcaa90236) (w 0x1c521e2c5d9078a 0x1bd42e982d91532 0x2bae1ac871715d6 0x1c5432083bd13fd)) (q (w 0x197c57585d9078a 0xc941ac8571032a 0x33b43b784b50962 0xec0ba8aa916aa) (w 0x127c0a384d102ee 0x1ab42898556878b 0x1b743cd45d98f16 0x27fe092821c8e2b)))) (q (q (q (w 0x3052575c6311295 0x242410f4ced8c6a 0x180421e828107ba 0x2c07f49098bfe) (w 0x33be015813d021e 0x33c62ef845711fd 0x23b2679c3670c0d 0x220c64648ed84aa)) (q (w 0xed424d4c8d9112 0xf0c06883f899eb 0x12d267cc2fb19ef 0x28ca67dc21d185e) (w 0x23842674cfd81ae 0x6d60db81b511c3 0x127c67fc2fb0999 0x340e1dc88929a03))) (q (q (w 0x169a682c0d701e5 0xd32683c5dd0b6a 0x342e2278d0988be 0xece1d984190921) (w 0xfda686c58b123d 0xc044a64d0f81a2 0x21c41fa80d11a23 0x1af43a884749a27)) (q (w 0x345e17d83f89a2b 0xb2468cc511095d 0x3245b84d1b8b16 0x16cc1e7840c96e3) (w 0x364100823c9a3b 0x11044c883da9a3f 0x2d1a690c88b1192 0xf741ed85f7003e)))))) (q (q (q (q (q (w 0x15625a3c88b1192 0x6440954d23837a 0x170464687a69a4b 0x255c5204d2781ae) (w 0x16c450a84d89a53 0x336666c8494942b 0x2a62316c62d1295 0x14541ee83e3059e)) (q (w 0x118c3024d2b8be2 0x16cc23e840c9a5b 0xebc23084969a5f 0x6cc0de857c9a63) (w 0x2f5e2c38bd69a67 0x125a69ac40f18fd 0x1caa1d2c3a508fe 0x1ea432e8d3790f2))) (q (q (w 0x34e605b85c50f66 0x15dc2be8195155d 0xf1e21483c69a77 0x17da644c2071911) (w 0x2dbc1614d3d851a 0x10125b7c2a903f2 0x185a69fc05100aa 0xc4c50e4a07940e)) (q (w 0x11bc3084d418b6e 0x302c3094d438baa 0x351e382830a9a8b 0x19da6a4c2d507bd) (w 0x1ec26a5c46f08e2 0xb0a4d8c5c31362 0x21f26a6c7c70dde 0xea41a6487d83f6)))) (q (q (q (w 0x1d9c3d44d4f8762 0x193434d81509aa3 0x193434d814e9aa7 0x210c08d87f69aab) (w 0x356608d88189aaf 0x259425883590a49 0x19826adc11b093e 0x4a2330c0690c82)) (q (w 0x1a640a74d5d95c6 0x11c430b4d5f8d5a 0x358e20b8bb29ac3 0x133a5f3c49f17cd) (w 0x1b6c490823d0b1a 0x33ca6b2c7b30f4e 0x46c10e436586ca 0x359e2cf85fe99e7))) (q (q (w 0x110a514ca29095d 0x35726b4c6bb0e8a 0x357610c821b003a 0x152c30883750aed) (w 0x1ebc3cb87a71156 0x11c417b83f49ad7 0x35be12989949adb 0x25ba6b8c1b70aa9)) (q (w 0x1e8612387a102ae 0x25324b7c9150c55 0x16e46414d73858e 0x7e406b823a9907) (w 0x197446486569aeb 0x136232bc7b30f52 0x46c0bd4d77827e 0x1c5c37f830a9af3))))) (q (q (q (q (w 0x171455a81789af7 0x35f60a3895c956b 0x3ca6bfc5cf111d 0x1a040794d81816e) (w 0x361628b86769b07 0x5e2693c1471a4d 0x66c32f4d87828e 0x7e46be8219055a)) (q (w 0x1a7c4908889120a 0x46c35088790962 0x27e4258465f893e 0x3626307823e93f3) (w 0x32326c5c2fb0655 0x19446a34c8d81ae 0x94417a89ca9a8f 0x1b7a4e5c5b909b2))) (q (q (w 0x3641fb46c38d86 0x363e22e84969b1b 0x1ecc3d386db1385 0x364655f8c029387) (w 0x220c3d986db01ae 0xf2469a4d938f4e 0x116c1e48c109a6b 0x365e10382489b2b)) (q (w 0x29d46ccc3f3047d 0x12c416b81269b37 0x65c0cd84b09b3b 0xa0c14486b29b3f) (w 0x22e645c82c29b43 0x368e0fd81fd0cb5 0x1b6c0a38af91279 0x2be63d389210f66)))) (q (q (q (w 0x28b26d2c2cd12c9 0x1ab2516c30701b6 0x36a60938da78d1e 0x36ae2e8843f0be5) (w 0x1b6c0a38d9b1a4d 0x349e3d389210f66 0x366e4d2856f1a01 0x5d26d6c06702f5)) (q (w 0x1b6c6cc4daf8cb6 0xaa43d98af91386 0x1acc3c749c3828e 0x36c62a486769b33) (w 0x35726d9c5cf0be9 0x35f410d823b012e 0x2614520814d03f2 0x1b6c2e7828b12ea))) (q (q (w 0x1f3444587d50cba 0x1a6a6dac2a91afe 0x87a6dbcc990c9a 0x17e45bb4db98226) (w 0x1eec3e087c31242 0xaec4474b77893e 0x1e443e88a410af2 0x1dcc49087771116)) (q (w 0x36ee2e785450a1e 0xcaa6dec0b7124d 0x19da4d6c4af135a 0x1dfa6dfc5130a22) (w 0x35c4f7889b113a 0x232c4c5477f8552 0x251c502489b8be6 0x251e3858b229197))))))))) (q (q (q (q (q (q (q (q (w 0x33fa6e0cdbb159d 0x232c3e7858b0eea 0x370e17d8545140a 0xf726e2c11b0431) (w 0x35345204dc78772 0x35fc46c82c29b93 0x373616683de9b97 0x2e5a6e7c2a11ae9)) (q (w 0x4ea6e8c0b3015a 0xa0410d413b805e 0x12d45d084ae9ba7 0x37560fd82189743) (w 0x375e32886fb05b9 0x376605b82cd124d 0x2d3a6edc46f1299 0x377e1668ddd887e))) (q (q (w 0xbec1e0846f07e9 0x45c0f0817a9bc3 0x1c8e39183a09bc7 0x379606880af01e5) (w 0x379e08e82d70969 0x37a60a4830714e9 0x191c23784710e2d 0x33ae05b8cea9bd7)) (q (w 0xfd26f6c2a51679 0xcca6f7c37317ae 0xed42494df180ce 0x37d60dc81789be7) (w 0x37de35681450c8d 0xb0a6fcc1e70afd 0x108c2f94dfb83ce 0xa1c2fa4dfd8ba2)))) (q (q (q (w 0xa843134dff8ba6 0x380e1aa85269c03 0x2a94702c54d0d59 0x3826129824e9c0f) (w 0x191a705c1930ced 0x173c5024e0d8026 0x127c1668b069c1f 0xa340f282c29c23)) (q (w 0x15f40ca85769c27 0x385e01d86469c2b 0x275e01d803913ad 0x9b407b4e1981ae) (w 0x386e337869684db 0x15da70ec3530afd 0x222c28a85f306a6 0x387e3d787970f52))) (q (q (w 0x542710c54517f9 0xa943584e1b9c36 0x28d44474e238556 0x389658e8c04946b) (w 0x1d72713c3bb1a41 0xd12714c21f022a 0x1bac1614e2b86f6 0x38be2c284ce9c5b)) (q (w 0x2572718c545140a 0x28b2719c2c302de 0x7042674a2d829a 0x5143264e358372) (w 0x231e16688c69c6f 0x32dc185837b0af9 0x34406a86450dfa 0x32de1dd887107ea))))) (q (q (q (q (w 0x38e602d80d501e5 0x38ee01d804102f1 0x2f641fc8e3d8616 0x38fe35e83450dfa) (w 0x39061bf83750af9 0xd5c65b8c011c7e 0x32de1dd83dd07be 0x38fe438837907f1)) (q (w 0xfe2721c631153d 0x39165ec8651060e 0xb6c723c423169d 0x3012724c6fb068a) (w 0x5241838179006e 0x392e2e287b30d4e 0xb0a726ce231ac1 0x393e35a826b04ca))) (q (q (w 0xb4c1ed8c95095d 0xfe41bc842b0e2e 0x23241dd80eb10e2 0x1e9c44187a910f2) (w 0x191c727879b0b8a 0x1bbc1dd8e450c9a 0x17143d388830f66 0x127c72580af016a)) (q (w 0x2174614885e992b 0xb4c58d83da9853 0x29d41bd85569637 0x2bc4584816f14da) (w 0x392e58287850f1e 0x39461a2846f162d 0x5bc53685510d62 0x1e147258af11612)))) (q (q (q (w 0x76c0f08e450c9a 0x118c5b14af19bd2 0x3ac71f4b638c76 0x1ac457f843f0e2e) (w 0x220c1dd864d0c8e 0x1e6a71fc0af016a 0x393c2238e4b884e 0x220c722864d0e9e)) (q (w 0x111c35d87449ca7 0xfe460083791cab 0x1bbc72980d110e2 0xd5c10888830f66) (w 0xeec1ef82d707ba 0x37a424f87a91192 0x394e2e287a71242 0xd1468983011615))) (q (q (w 0x248444183bb1c8a 0x19dc28e8b089617 0x28aa72bc14302e2 0x395c5368175022e) (w 0x24842e7879b0406 0xfe41bc8d15093e 0x2c2c0688de510e2 0x1a9c34083bb087e)) (q (w 0x37a424f88830f66 0x394c2e287a71242 0xf7c16b83dd06ae 0x17143d488c90776) (w 0x395e1bd8b7a9ca7 0x389272cc47107ea 0x2bb45844e25860e 0xfe40b98c0106f2)))))) (q (q (q (q (q (w 0x2bc40688de510e2 0x248444187b30d02 0xf741ab87a71156 0x23241dd83df05ae) (w 0x1e6a576c5c50f52 0x2c243d185ed0406 0x21c41fc817306f2 0x10fc58580d11bca)) (q (w 0x1a0424f8de915da 0x248444188790f66 0xb5c1ee83570f4e 0x1ea446483bb07be) (w 0x1f920b9c1db0b8a 0x5cc3f242039ca6 0x111a0b9c20303ce 0x2f6460082038e9e))) (q (q (w 0x1e9c44183f907ea 0xeec1ee83df06ae 0x111a3d1c7a91192 0x32dc3f34aed8686) (w 0x220c3d986a709ca 0xb343d787970f4e 0x23241dd83df05ae 0x2c2e26185c50f52)) (q (w 0x32de22383430615 0x2f64382874f0f46 0x1ecc34080f301aa 0xeec1ee83df06ae) (w 0x1f9a729c7a91192 0x5cc58581e709ca 0xf7c16687dc82e7 0x17143d488c90776)))) (q (q (q (w 0x199c034417382e6 0x5cc3eb4b0b868a 0x76c71f8af082e7 0x2c6c64a81e703c2) (w 0x8441dd849f1bd2 0x1ea444588791192 0x1e9c45589211106 0x5cc05780b50b8a)) (q (w 0x194471d83f895e3 0xde41854c9597b2 0xde471e4e3b87f2 0x3ac1dd887107f2) (w 0x1a9c1dd8c950e0a 0x17143d388830f66 0x21c272dc0af016a 0xbdc1a2842301d6))) (q (q (w 0xb344c58b3b131a 0xeec64a8e5b15aa 0x1ea446487b30d4e 0x1ec438787a71106) (w 0x397605780b50b8a 0x5dc0898b630fd5 0x2944730c0ed1cbf 0x2ac2e287b30d4e)) (q (w 0x39966b88b3c9cc7 0x398c71d80ab1cc1 0x1914382869702aa 0x1ecc35383bb0ca2) (w 0x2d42e287a71106 0x1ab271dc1db015e 0x184a730c78b1cca 0xd146b88b1b0b0a))))) (q (q (q (q (w 0x1ea443c88c90f1e 0x1af2731c7a71156 0x9bc3c4858d1636 0x3d459e85d70aaa) (w 0x2324731868b0d66 0x1e9c45587a910f2 0xfe40208e5e9637 0xeec71d80d500b6)) (q (w 0x1e9c44187b30d4e 0x38ee72e80ab0b8a 0x76c0f080d51c7d 0x397e2e88a489c7f) (w 0x2c6c68a4e63887e 0x2c6e15f82c11cc6 0x38fc43883f906f2 0x222c1dd8e3b15fa))) (q (q (w 0x17143d388830f52 0x76c0f0856d015e 0x1ca41d04e3b9cba 0x263417e82f70ca2) (w 0x38ec56a82cd1676 0x17143d8870f0f52 0x38ee2b680af016a 0x294271fc1e70fcd)) (q (w 0x108c2244e5d81d6 0x2b544c582fd1676 0x1c3c3d488c90776 0x11261bc80b50f62) (w 0x218c0bb829d0ce1 0x351c0f3805b0082 0xfe41bc84491cb6 0x1a9c1dd85bd01d6)))) (q (q (q (w 0x17143d388830f66 0x397405780b50156 0x19c60b98af11c76 0x396c64a8ddf0689) (w 0x23243d986a70776 0x2bc05a87a71106 0x38ee2e287a915fa 0x79c0f081db1635)) (q (w 0x3ac1fc83791c76 0x1ea41dd867115fa 0x2bc2e287a71106 0x5ce0b98af11cba) (w 0x1c141a28ddf0615 0x17d2578c6510ce3 0x5cc3eb4b1b8a3a 0x51c68f894c82e7))) (q (q (w 0xb3416b8e191af6 0xf7c6828c0106ae 0x1ecc34086db07ba 0x300c1bc87a91192) (w 0x220c06b88710776 0x2c2271dc5c50f4e 0xaa42ec86ad022e 0x2aa432382a3054e)) (q (w 0x1e9c4908de91a4e 0x112459d8af08bb3 0x1ea44648d4715aa 0x2d41bc87b10e1e) (w 0xafc0bc4449815e 0x11240a2805b047e 0x38ec05a80af0bb2 0xde43d986a70db6))))))) (q (q (q (q (q (q (w 0x35c43883bb1806 0x11262e287a71106 0xb3416b8e191615 0xf7c6828c0106ae) (w 0xeec601837907ba 0x2aaa2ecc0d710e2 0x11243eb4d27854e 0x9ac35a417382e6)) (q (w 0x5ec0d9815484d7 0xde435d444982ee 0x300422387a30e8a 0xeec1ee83df06ae) (w 0x3ca3d1c7a91192 0x38ee5ec865100b6 0x16c1fc804102ed 0x1d142234e5b81aa))) (q (q (w 0x4ac0c186b49cbb 0x1a4421384490f36 0x19c17b8bdb0d2e 0x2f3c322864d0dba) (w 0x35406880d717b2 0x39961ab888307ea 0x2194632c63b18c9 0xa74733c8bd10ae)) (q (w 0x132c0f382bf0c2e 0x5c010817702f6 0x32da734c2fb179e 0x1a5c34d87190e06) (w 0xb3c00b80210892 0x8442f58e691cca 0x220c1dd83f51156 0x10f406a80d101ae)))) (q (q (q (w 0x174c6684cb786ae 0x10fc35d86770efa 0x79c0f087eb19a3 0x5dc0bd82c10286) (w 0xc045e780170042 0x17d2734c35705f6 0xd0c2238e6b8ba6 0x1c0c291830b0cde)) (q (w 0x79c0f087190e36 0xb040d986970d36 0x840bb844902f6 0x39a473282cf002e) (w 0xf741ef8357196e 0x23243d986a70422 0xeec1fa87a91116 0x35c2e287a71106))) (q (q (w 0x1c6652880d501a2 0x4ac0bc818102a9 0x399a65bc4491a4a 0x1c62733c29d08c6) (w 0x1c66528817301d6 0x34473282fb179d 0xd5c44183f501aa 0x2c8c1ba83449ccb)) (q (w 0xfcc0688bd9179e 0x399c23886ba9cd3 0x17ac223874503ce 0x1aec6688e5c9cdb) (w 0x19b404d86b899a3 0x17d4291877d0d06 0x13343f5858d0b0a 0x78415f8cd106fe))))) (q (q (q (q (w 0x248473682c103ce 0x5dc44581b307e6 0x5c353802102f6 0x300471c83571cd2) (w 0x1e9c3d8870f07be 0xf743d9868102e6 0x17143d488c90776 0x399c3f546b98e32)) (q (w 0x784291866f1cd6 0x1af423882c103ce 0x1ae422486970e36 0x5dc0d980d71116) (w 0x5c353802102f6 0x38e41ee83571cd2 0x1c6460087b30d02 0xf7c0b987b10e1e))) (q (q (w 0x17143d488c90776 0x19c0308a8c8d73 0x1ae41fc80f306f2 0xf741ef8c0106ae) (w 0x1ecc34081730776 0x1e9c44187a91192 0x3ac35cc7190b8a 0x19446928e5a8e37)) (q (w 0x184a64ac693192a 0xafc0bb85d70996 0x33463488d251692 0x1e6c0cb860d0585) (w 0x5ec72784c90256 0x351c3488cd102f2 0x33461bc88ab0c9a 0xafc0f3868f1cc1)))) (q (q (q (w 0x38f40c881db1a4a 0x22ac66883071cb6 0x325438283f906f2 0x11d4668c0f11106) (w 0xd4c6f8875b0dde 0x2d40578c95068a 0x8440b987b30d4e 0x220c38d83f906f2)) (q (w 0x1c6421183bb0f4e 0x1ec438786b907b2 0x5146a34e3d8b8a 0x37c415489c3047e) (w 0x1ec438786db06a6 0x108c23a8e3d07b2 0x1d6c38c83f906f2 0x2d4057871b192a))) (q (q (w 0x1a9c3d388830d72 0x8440b985c50f66 0xfe41bc83450776 0x2d4057871b192a) (w 0x1a9c3d388830d72 0x8440b985c50f66 0x38f638c84230776 0x32da727c29d1179)) (q (w 0x191432686970d22 0x392403382fb05fa 0x334265bc4750682 0x1bbc2378345058e) (w 0x220c64a83f906f2 0x1ecc35380b5015e 0x32dc1dd85c50f4e 0xfe41bc87a91192)))))) (q (q (q (q (q (w 0x2d40578c950eb6 0x1ecc35387a71106 0x351a65bc3bb0b8a 0x8fc0a28345058e) (w 0x1b6c23782a91386 0x220c1fc83790f66 0x270e1dd85c50f4e 0x2d240bd81130459)) (q (w 0x19343cd81f703fe 0x19c17d82fd0dba 0x11d41a0842b1c92 0x32dc119825d1386) (w 0xfe41bc80ab0b7a 0x1c6c64a875b0e32 0x220c35c80b5015e 0x5cc3d986a70f4e))) (q (q (w 0x232471e83db0422 0x5ce1dd85c50f52 0x1ae60bb8d2502f1 0x1c6600b8325179d) (w 0xde400b83251519 0x1f5a38dc3f901e6 0x300438d417382e6 0xf741ef835710e2)) (q (w 0x132c11f49c38776 0xa246ad4c959a8a 0x26ba65bc11b043e 0x7ec65b82890cb6) (w 0x1e6c3ec811b043e 0xd0c2138d47093e 0x17c410f4cb7888e 0x1f6469c811b19a3)))) (q (q (q (w 0x1a9c1668cb71a4b 0xd5c06a88790cba 0x1ea446483dd07be 0xfd471d87850e9e) (w 0x3443d388830776 0x17143d9868114a2 0x16e42da885e996f 0x6e41614d39849a)) (q (w 0x84c3588b491402 0x111c213879b03f6 0x1a0471d874f0dde 0x112408a864d0942) (w 0x191434b8bcf05f6 0xfd406a80d10e32 0x399406b83571106 0x1ea446483df07ba))) (q (q (w 0x17143d387b30d4e 0x2f6a38cc3bb14a2 0x2f3c17b8719087e 0x294406a80d1196e) (w 0xd5c3d3888307ea 0x23241dd83dd07be 0x1f6238cc5c50f52 0x1ecc32e82c1043e)) (q (w 0x5c010817b0b8a 0x1a9c1dd83df0e32 0x17143d488c90f66 0x32de05b87d88e33) (w 0x171238cc1730e32 0x39a438d4d5b8f46 0x349271dce391106 0xeec1ee87b30cba))))) (q (q (q (q (w 0x1ea446487191ab6 0x38ea692c1730b8a 0xf741ef83571802 0x1ecc3408d250776) (w 0x1c3c3d387a91192 0x1c6638c85c50f62 0xd1235ac64d0d69 0x11bc23885cf1c4e)) (q (w 0x5ce0b987d89a4b 0x87a38cc719016e 0x840bd81730582 0x1c6405a806107be) (w 0x1ecc32e86a70776 0x5ce2e287a91192 0x87a38cc2f70689 0x38aa6adc2890242))) (q (q (w 0x388c30a8617084e 0x356c5ec8e2b8c9a 0x3441ab80b705ae 0xec0344e3b81aa) (w 0x2f641fc80f31c7b 0x5cc3eb46678cce 0x2c6e1468b1a9c93 0x1ac20b7c16f14d9)) (q (w 0x13143cd4e5d83fe 0xd0c2138d430616 0xa147354e619156 0xb3c17b894c9ccb) (w 0x38ae3288e2a9ccf 0x39a618081430ced 0x2f2a642cc850d59 0x92a537ce3114de)))) (q (q (q (w 0x92e2c985cd166a 0x181c35f850d1671 0x2cb60098b2c9673 0x38c6009801d02f5) (w 0x24b62ee86311259 0x15da736c6970891 0x87a737c37306f6 0xd12738c1150512)) (q (w 0x6540bd4e738baa 0x17541bd8e549ceb 0x149273bc6150c2e 0x46c395821f0336) (w 0x39e62a686168a4b 0x46c0fc81151119 0x9ac1bd86c0911b 0x9ae2c489c10c22))) (q (q (w 0x39ee2eb82630c29 0x7740bc81bd0af5 0x1bdc17b82da8af7 0x111c3a2874b0d76) (w 0x12843cd46f786ae 0x39f62da82508e97 0x39fe0f181dd0d59 0x1c5a740c35b0a4d)) (q (w 0x36ba741c441087e 0x37526d7c2890506 0xcfc5764dd5850e 0xf7c1ab8bce95db) (w 0x9a42ed4e8587ba 0x118c3f54269884e 0x16d448a8a9e884f 0x2ef42ff881d0a6e)))))))) (q (q (q (q (q (q (q (w 0x36e454945db8bba 0x31cc31d8a938502 0x2a4c4744db98a52 0xbf47334a938a52) (w 0xd6c70e4e67858e 0x18c43f64e1d9caa 0x39042118e1c9d0f 0x3a26109879a9c3b)) (q (w 0x1c52745c0d90cd5 0x8f411d81470c1a 0x2c4421184468e2b 0xbf402f832e9d1b) (w 0x3a460a384d29d1f 0x1d2a749c63b0fcd 0x1a42305c60b0a8a 0x18ec40e474b8df2))) (q (q (w 0x16c42b18aea9d2b 0x36606c8ab09d2f 0x4aa558c1ff0f35 0x174c5584e998332) (w 0x3a6e1bc8d149563 0x5ca74ec2a70d61 0x814560417382da 0xdc0bc420592e6)) (q (w 0x6f40dc8bfc9583 0x2d8e5b1881c9d3f 0x2bc1698e450689 0xeec5d183dd07b6) (w 0xdfc5a088b29747 0xf6c1698d1506f2 0x85c2fd4ea18776 0x247e05b891e9d47)))) (q (q (q (w 0xcaa752c1f91969 0x3272753c37906ea 0x22dc68b4ea99d4a 0x10ac5c38d14916f) (w 0x8243d64eab8b0a 0xeec75445998b32 0x3ab65818c989d53 0x302a757c4ad0251)) (q (w 0x3ac671385fb057a 0x3ac2759c03b07f1 0x23241ed83591116 0x162410c4eb18776) (w 0x3ac606b8eb09d6b 0x1f6a75bc2531c91 0x349c3564eb99806 0x794289857e9a4f))) (q (q (w 0x191c1cf81ff1a4e 0x127c71287290f36 0x13fc42e88631c8a 0x129c4c5862909da) (w 0x1e5c49087b30db6 0x1e9c44180d70f5e 0xf6c5da801f015e 0xeec2df87a91192)) (q (w 0x132435986dc8c53 0x347c36f82a70952 0x300a04cc09901b2 0x16fc3d3888306f2) (w 0xc8c2be44a98776 0x6f46a38af10a46 0x191c5a38aab0f02 0xaf4160823f0082))))) (q (q (q (q (w 0x34f406b83f90132 0x34542158dfd1cc6 0x1ecc36d87db0952 0x1ebc3cb87a71106) (w 0xeec46483db003e 0x1ea44458aff176a 0x13e43f840998b7e 0xb1c75888191026)) (q (w 0xf6c0b9809905a6 0xeec2df87a91192 0xbec270885c8133 0x18a442a84f91062) (w 0x300c1bc8d150856 0x26441081730ffe 0xeec2df87a71106 0x215427c88308953))) (q (q (w 0x1ffc25482d3058e 0x1ea446483db0132 0x2660b983bb0b7e 0x12a614182890d61) (w 0xcc416d8ea10fc9 0x2f640768c830df6 0xde41ba83f9019a 0x1c3c3d388831a2a)) (q (w 0x23241ed801f0f62 0x2ed41dd85bf0f52 0x18a604c8eb7040e 0x18d42a1857710a1) (w 0x8c40968be512de 0x17ec2e685b50502 0xd441ac8e2710ae 0x3924645862905a6)))) (q (q (q (w 0x222c5da80ab08da 0x23241ed87af0f2e 0x81c1dd85bf0f52 0x8aa314c0991d6e) (w 0x1ea444585f70502 0x2ed40558eb70b7e 0x264314842b040e 0x26465b8bb48133)) (q (w 0x2663f6892d0fd6 0x12d2314c2fd07f1 0x2dc4064aab893e 0x232465b83dc95e3) (w 0xeec04c85c50f52 0x349e2a186268133 0x3ae2314c0db0c51 0x17143d388830776))) (q (q (w 0x11042118d1506f2 0x23fa712c7eb0132 0x177404c843d0c62 0x143c25b4e259c4a) (w 0x4fc26987e49cc7 0x334490824d1906 0xdfc2e28c050f4e 0x11042118d1506f2)) (q (w 0x3adc72485b50132 0x24545ce4ea1840e 0x24544d188ce973b 0x3a8471248cf856a) (w 0x18c44608be49d43 0x230675b87eb040e 0x23025a0cb4114d9 0x10f42368e251d42)))))) (q (q (q (q (q (w 0x110468a48c18132 0x23043ec4e258846 0x3641368e8a9183 0x8741ef80210c8e) (w 0xeec75281f91d52 0x1ecc32e86db0f62 0x9b634587a91192 0x270a745c211196d)) (q (w 0xf7a2ecc5d901ae 0x11d41ab875b193a 0x1d2264ec4231a2a 0x3274576874f04da) (w 0x23241dd8ea50846 0x1a34094426d8f52 0x19042568199193b 0x87c2c480210bea))) (q (q (w 0x3540688ceb0f3a 0x222c750c173016e 0x1ecc3d48c050cba 0x34541bc85bf0516) (w 0x26422088c10846 0x19b40a981c2980b 0xb0415e82890d2a 0xdfc3a281fb099a)) (q (w 0x1c9c10f83790702 0x472a8447043a 0xf7c3d183570042 0x1e9c32e88c91242) (w 0x2dc2e287b30f52 0x108c0b983bb180a 0x9b21c0c8c10132 0xe042e08099180a)))) (q (q (q (w 0x4c46b740999182 0xe0624f8c9884db 0x294204cc0990fd9 0x1a5c1c0472781ae) (w 0x1e8648a87a08f47 0x194425582690f35 0xf7c10e821b13fe 0x4cc5ea88ce84d3)) (q (w 0x1e84127824d02b6 0x39243ed85b5040e 0x1f6404c8a51019a 0x230675b87da8f43) (w 0x26439387a10fb2 0x18c431a88628f43 0x19741458ea097ab 0x17143d4888b0f66))) (q (q (w 0x35be0108e84980b 0xf7c1ee821d04d2 0xa24090821884d3 0x5fe022817e9d43) (w 0x1f92754c0b70f41 0x150c09f815d099e 0x16d448a8bb704a2 0x15e2758c58d03ee)) (q (w 0x193435881df0a92 0x1f8c73782d71a8e 0x14c429b818f0fce 0x248413481fb1d62) (w 0x1f8a134c50d07be 0xb343f28eb189c2 0x18c4453826905f6 0x19740668e490fd6))))) (q (q (q (q (w 0xfc3d787970f66 0x1e9c44183f5180a 0xeec1ee843d07be 0x3442e287a91192) (w 0x1e8475487db14a2 0x26604c87270132 0x1fb2134c2d71299 0x81c64140998132)) (q (w 0x30160dc81508f43 0x1762754cbd91a49 0x1b6c34088c91106 0x17143d987a90f4e) (w 0x25444ca45d982e6 0xf6c0f28e1c9d73 0x1e3c69282d50aaa 0x1a7435e86450cde))) (q (q (w 0x7fc02081510d2e 0x8ec11f84cb037a 0xb561dd83f91a8a 0x199a6b9c2cf1ae5) (w 0x5cc1dd83d905ae 0x2bc05a86508ccf 0x2ed4333871a9d77 0x349423787b30d02)) (q (w 0x389c1dd87a71106 0x2642e785bf0f52 0x2a3457f82048ccf 0x199c05780b507b2) (w 0x3494238846f1116 0x1ea471383bb0f4e 0x81604c85cf0b7e 0x1c6e1ef82cd1385)))) (q (q (q (w 0x1f9275ecebb1b99 0xf7c75d830709da 0x349446487dd040a 0xeec3d3888307f2) (w 0x81604c85bf0f52 0x1f8c10282fd1d79 0x232469287db1916 0x220c1fc8e490f52)) (q (w 0xeec04c85bf0f4e 0x3af627c8818840b 0x244c42e4ebf85a6 0x244c42a4ec18f42) (w 0x244e48987ea9d87 0x81610287db1d6e 0xb5c75ecebd1025 0x3aa475d83df1ae6))) (q (q (w 0x1ea446483bb1a4a 0x264238846f0b7e 0x3872762c0d501a2 0x2ce40938e950322) (w 0x182a59cc8211d1a 0x2d8c117857703ee 0xd4c59c88190262 0x182e41083db06b6)) (q (w 0x182c6b98ebf1025 0x19343a783450d1a 0x3aec231829d0c82 0x3952305c821016a) (w 0x2d8e1ef8b3986ae 0x3b143058ebf976a 0x5cc1dd80d101aa 0x1e9c3d488791192))))))) (q (q (q (q (q (q (w 0x39242df87af0f2e 0x81404c847108de 0x1ea405a8ea88c17 0x3b1e10280990b7e) (w 0x3aa416b8c8b0fc5 0x23241dd8ec707be 0x81404c85bf0f52 0x3afa305ce490c16)) (q (w 0xeec102860b01d6 0x11bc2df87a91192 0xb52102c09908e2 0x220c3d488c902e6) (w 0x1ebc3cb87a71156 0xaa406c847108de 0x2642df87b30db6 0x182e4d1822e85ab))) (q (q (w 0x81610280d705a9 0xfe4333832501e5 0x1e9c44187b30d02 0x1ea446483bb07be) (w 0x18fc24b42d58b7e 0xc964cc83b509fe 0x13e424e8c991055 0xa042fa850d0982)) (q (w 0x320c192813104da 0x2f646b982071d6e 0xfcc06880d51d8a 0x17ac2e782d5019a) (w 0x222c30481730b7a 0x10f423687a71242 0x1b0434d8345058a 0x11c42378bb506ae)))) (q (q (q (w 0x23241dd80ab07be 0x395404c85bf0f52 0x11c42378bb506ae 0x23241dd80ab07be) (w 0x176404c85bf0f52 0x81672482050156 0x1f9216ac54d0c25 0x161444743258f42)) (q (w 0x2d45ec45d999fe 0x173c713843f068a 0x23241dd83df07b6 0x26452885bf0f52) (w 0x2ac76087da8ccf 0x232406688c107be 0xbec33383bb0f52 0xeec6b683f514a2))) (q (q (w 0x2642df87a71106 0x1ad436e8cda8ccf 0xb3c1668e6717b2 0x1ea417d866701a2) (w 0xfc4558b171c92 0x1e9c44183bb07ea 0x2641028a510b7e 0xeec07583de8ccf)) (q (w 0x29442df87a91192 0xf645a34999840a 0x2741354b47812e 0x10fc6bd84c50dbe) (w 0xaac1bd8b47176a 0x173c5298b7b1c4e 0xfc4558b170f52 0x1e9c44183bb07ea))))) (q (q (q (q (w 0x27604c8a510b7e 0xc0424f8cdb1745 0xeec6458ec11d86 0x1e9c44187a91192) (w 0x230405580cd0fb6 0x220c1dd83f507b2 0x2642df87a714a2 0x392404b801f0d6a)) (q (w 0xfd401f88ab162e 0x16fc3d388830776 0x266404e809914a2 0x206a04bc2050cce) (w 0x672135c81309da 0x1adc357877d0a3e 0x350c50284c50dbe 0xaac15e82bf0baa))) (q (q (w 0xc941808e771caa 0xeec16b80210036 0x394a00dc357162e 0x198c7308d1300d2) (w 0x194432286b50e0a 0xfd401f88ab162e 0x6763d388830776 0x1ecc3d4801b1d79)) (q (w 0xeec1fa8e491156 0xb5c06687a71106 0x25c5da8357033a 0x8145288667013a) (w 0x26640b980990b7e 0x28142ea8e548037 0x13cc135881d0602 0xb5c00d8b851d6e)))) (q (q (q (w 0x39244558173033a 0x220c1dd83f514a2 0x199c04e85bf0f4e 0x25c5da8357040a) (w 0x294406889990132 0x1f641028727040a 0x232465b83de8037 0x8441dd85bf0f52)) (q (w 0x66410c40978036 0x184c2b882c2813b 0xa2c2fa89871c46 0x35c4161419d8b9e) (w 0xe9c24b42058c26 0xb0a192c63b04d7 0x66429144c595ce 0x6742fa821f095a))) (q (q (w 0x1bbc00d83d90516 0x22ac44587b30cba 0x389c36087830f4e 0x11c42e785bf0f52) (w 0x147e04b809908de 0x87c0cc80211d5d 0x15e2333c28b0bea 0x147c48f46af8a9a)) (q (w 0x2ce228fc3bb0036 0x25c04c847108de 0x3a2c5da451f8a3e 0x3a0a28fc01b0a3e) (w 0xf6c05880b90c8e 0x1a3c33346b587be 0x173c44583d91d06 0x22ac5bd837b0d6a)))))) (q (q (q (q (q (w 0x232444183f5007e 0x2e44a746678776 0xf746548e7b0162 0xfc0e086671496) (w 0x220c45583f516f6 0x1e9c32e88c91116 0x16fc52887b30f52 0x5cc1dd85cf14a6)) (q (w 0x5ce28f801b0132 0xaac5ec8b451a85 0xb3c1ab8e770dee 0x15fa333c2fb059a) (w 0xaf415f821f0332 0x39dc33380d11c56 0x26416783231ada 0x1ecc32e835707b2))) (q (q (w 0xfc3d787971156 0x16fc3d3888307ea 0x6c28f8a510776 0x8415e821e8ccf) (w 0xeec71d80d11d0a 0xd5c73b803f07b2 0x197400d80990cce 0x22ac3d488c90f66)) (q (w 0x16fc3d3888307ea 0x5cc28f8a510776 0xaf410d4097812e 0x184430b85890133) (w 0x6c04b891e82e7 0x65c094401b8776 0x147e10e821b012f 0x2f3a333c3530655)))) (q (q (q (w 0x8741ab80210956 0x138c3f346b587be 0x1f744fd8a190fca 0x44c3f18281019a) (w 0x322c1158a7b0a02 0x1f642d7899d040e 0x2ac35bc6090fd2 0x244c3ec47278036)) (q (w 0x1c9e05587271183 0x9240ab89a31911 0x81c43485b5119e 0x247e275885e9227) (w 0xad442b883313f6 0x55c0e68249019a 0x8ac28081131346 0x322c48985af133a))) (q (q (w 0x1fa2489c01b040e 0x35432649998036 0x23164628ace9433 0x1c9c3ec80ab1225) (w 0x21e46ce83de8e4f 0x1adc4604a519192 0x5fc07246b78036 0x268c0ab8249038e)) (q (w 0x5fe11385af040e 0x1f92113c0bd07de 0x1f745f388c189d6 0x44c1dd87e30a02) (w 0x1adc11389bb04da 0x29ea113c9990e4e 0x89c126815b17f6 0x26642d782070c12))))) (q (q (q (q (w 0x5fe05e817e844f 0x247c5f385011065 0x394074891510ae 0x26ec1368113025a) (w 0x2f41dd83ef02fe 0x5fc3dc824c82ff 0x89c48980bd0186 0x26642d782070e4e)) (q (w 0x89e6b983de82ff 0x1f6235bc0a101c9 0x1cbc567417f82fe 0x95c129880e8e4f) (w 0x29020bfc01b02fe 0x18a475d472f915e 0x2324692874107be 0x1ee61dd86d30db2))) (q (q (w 0x25fa457cbdf1805 0xedc24d49139d56 0x25fe1698e54923f 0x22de1dd88b71315) (w 0x232433f87411385 0x2fba5a3c6d30db2 0x2ef25c2c38505ee 0x14dc0c64ba38c76)) (q (w 0x2f3e1a48484976b 0x278a1fec2f507f9 0x244c3cd4bdf9342 0x244e3b288831242) (w 0x207417d872707bd 0xeec409881b131e 0x121624284908e4f 0x17fc1a3834906c6)))) (q (q (q (w 0x15bc1954c838f1a 0x2912654cd01095e 0x12d251dca3b121e 0x370440e4a459726) (w 0x206c17d88211036 0x1d8c3e34b939026 0x173c52082a901ae 0x333a3b1c85d10b2)) (q (w 0x300a667c8630b9e 0x333c56787790e82 0x334c4184779893e 0x127c3bc82fb14ae) (w 0x8b414081f70ec6 0x8ea3b1c3ef0462 0x1ccc3dc876b1632 0xaa406b83df0efe))) (q (q (w 0x217442c82cd0a1e 0x300a3bcc3bb1056 0xbec1ef872d1106 0x29423dcc3bb059a) (w 0x1f340f28d250d26 0xaa430988e50efe 0x20b439885cf0a8a 0x1de424f87b91062)) (q (w 0xeec3b18b928ef3 0x1c9c1dd87788ec7 0x5b427e87630156 0x35fa393c99902fe) (w 0x1f4c27e88510552 0x213c17d8c030e82 0x1c9c414881910aa 0x13ac4cc817f0776)))))))))) (q (q (q (w 0x3b41ef47279332 0x1db444189191a2e 0xbec2578a290eca 0x13ac4be881b093e) (w 0x2084409898f09fa 0x110448947638776 0x1f9c28789f7095e 0x7dc3f2849f05f6)) (q (w 0xeec118822d0502 0xaf411d4779859a 0x35c2578b250b1a 0x300a3dcc8590a1e) (w 0x1dac3e287b905f6 0x1ccc48c86db1106 0x2ac1ef87370e5a 0x1de616683bb0ef2))) (q (w 0x21e438687771951 0xbec68b873b0e7e 0x217443180d7093e 0x13f41dd82cd0ef2) (w 0x1f8c27587630fba 0x1c9e4cc817f0e4e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,8120885333),(17,114361021612165),(18,846777897163235461),(20,114362430898309),(21,125355601207437),(61,8117549289860844634245),(75,10773348932546904498180),(76,1387143323403567124),(77,155037179535383),(78,11363685274753373192237),(79,130869245464505973024653331),(93,3099287203109908037636),(108,1396163717401862163),(115,14362787991),(116,1121500773102297223),(130,995409876858552456),(151,846777897163497605),(153,101167217877125),(157,810742502202318997),(172,1040433780048076967),(179,105014636109975),(183,108202919603131817482592293),(185,115463779539564123392483348),(190,1153060608130326709),(191,824251646380515380),(194,220455974060076),(206,1000371018179327176932072497205),(207,1080961229026295973),(210,13825794191),(214,8855504633851362640020),(218,108210298300736012535848998),(221,1396146124410445839),(223,8117540287063462060180),(225,130870278536229392593764366),(230,9076626847213997645974),(245,1085481871150792844),(257,1837536823929946188),(258,63478060952964682481458105457817665596),(261,544758000333941088814342766726),(275,6896242120141338596751410060214278),(290,8855473099851636269140),(291,855785096552431766),(293,945862056898437423727169757278),(295,9076653869361651949718),(308,250091091902885959773685170182),(309,1153054010657964239),(310,1031427681043259561),(311,126035017979635242799349786),(312,9445872513898734149806),(317,1108009767241474203),(318,9445881518899099820187),(328,4575067281746565644332),(344,14757962747159199006766),(362,14093884496544566591535),(369,990910679573143685),(376,1026937276696404133),(402,1139543211775852751),(418,224306412503116),(430,126941195970631135958433804),(432,9445872495206566863053),(434,1153060606586691772),(438,1080994217999040653),(448,886453927976558133305177079814),(449,68629144009654251201440942259461283910),(450,15237582624165011775561),(454,9076770979996205965462),(466,1153061707105034441),(473,9445818455310043095241),(482,59488956659663841706005026728650768388),(483,14757823148216879308818),(489,1126021967399051411),(496,309521885785468468857410125844),(500,972894631594926228),(510,12618469214426065682454),(514,999917878962077846),(517,118211393167510),(531,1810556),(538,122608030015634),(541,1148538865957093530),(548,732949363068065805943653335046),(578,633902075021209525613533724878),(592,222108194734179),(596,222105442885678),(610,115464222261428487344062511),(655,762659319474213650280250245124),(658,60487095108641117244522027164792856596),(701,911213333594141958286417928200),(704,1153054011664597208),(712,1927607717301207090),(716,77380661434346622783234227),(748,7748766872050630666602402118443070),(749,633902378470199081030495633462),(755,9076816018191838306482),(764,3449189),(773,815249400767217812),(787,1153061708313116862),(788,12617964804669790674951),(790,9408979025203304448222),(800,213856219611140),(801,2810165),(802,216055242866692),(803,218254266122244),(804,4612100396326377136148),(805,124824616366432827151122451),(806,222652312633348),(807,3318039),(808,224851335888900),(809,7748447747163028619411),(810,15385147558008749203476),(811,13909259409475521249300),(812,37783101282031965672382500),(813,31131979875570177766735876),(814,3547445),(815,89767428043307229095829545),(816,2656511300495478931460),(818,3252489),(819,12101482989454908506180),(821,129660319644891343849947155),(822,213858904293420),(823,216057927548972),(824,67797524113811792242408695652181139462),(825,3350805),(826,3173083187703512612868),(827,3320765255823988736044),(831,3514649),(832,3547417),(833,3186971),(834,3219739),(836,3318043),(837,3350811),(839,3252517),(841,3350821),(842,3186983),(844,3252519),(846,3350823),(849,3449129),(850,3481897),(851,3547433),(852,128452426897000134244352014),(853,126941269622481847775969294),(854,217707194990636),(855,13577375657532561162287),(856,222105241501740),(857,224854020571180),(858,3791545928077335452654124830787228374283730950),(859,117657878831238),(860,732948758531360015135107252228),(861,213861052039244),(862,216060075294796),(863,77380587498732848476881044),(864,222657145061452),(865,126045163959114853190877234),(867,13422108681),(868,68725651447861),(871,14056905428455328612372),(872,2548009),(874,1400689311288770615),(877,3547447),(878,224307217989731),(879,1878068121400131634),(880,13208332681418425950249),(881,9408947493957323702462),(882,77380587593325485431103688),(885,2629753),(887,3547457),(888,3187055),(890,3252549),(891,307039356319764443414311510020),(892,3318085),(895,3252551),(896,3285319),(897,3318087),(901,3023177),(902,3481929),(903,3514697),(905,38387896219722907459764274),(906,562214267069036816479660004715971211501590),(907,217709342736460),(908,15052948535947314143303),(909,6937425968303602832920812238061588),(910,3318097),(911,3318109),(912,3318111),(913,504452641725202508),(915,41875306751846115557663518459486183476),(917,107605761626495690282967060),(919,13614260143428863828028),(920,8855464086055177527368),(922,309519165702374335941162860564),(924,2924887),(926,3449175),(928,3514711),(931,13134568224770857803817),(933,2662693),(934,15385039458423552778281),(939,1139527817203187846),(940,762589200042650530362150666244),(942,762589200042650530363560067078),(943,68915560935102388437680265),(944,4612194980714644938793),(945,41875732751777270182895628775615799350),(947,15385071001765033975876),(948,1535786853340037188),(949,3481957),(952,38388006967746293205008422),(954,3449191),(955,3481959),(959,572025878461734967),(963,9445872513899875238061),(966,77380587633869427754893516),(971,3481969),(972,77380587588826833606058132),(973,1860053722890649650),(974,544968543817842708),(975,544968543952085012),(976,8523224525002711048342),(977,970653193461077826065112825862),(978,8486403092793753395252),(981,3088753),(982,77380661434359819607163062),(986,14647106647829904506884),(987,119998505593084561550655492),(990,10920927395334150496294),(991,1148550410896343247),(996,1724940787072729168),(997,1391671665264181284),(1029,115461677079162465094197310),(1078,12618036868861838114889),(1079,1720444885033271358),(1080,1540282755446382614),(1081,95118830026900),(1082,114860497212369227316109380),(1083,1720444882952806462),(1084,3416421),(1085,34156213174253781957345348),(1086,1387155418501308469),(1087,1387155418501275701),(1088,9408812373322977894598),(1089,3383639),(1090,26297162171447533185196040),(1091,108210298300744259275636758),(1092,3383607),(1093,3416445),(1094,51510160846302823079829717666335080452),(1095,14093884496544566927422),(1096,1153061708313116883),(1097,990909030103941189),(1098,990911774722244748),(1099,2810137),(1100,1860056471401062422),(1101,309521886043794948981476966473),(1102,1540282755446104086),(1103,140202699505868),(1104,17114587340),(1105,77380587570808037050065044),(1106,1396149973036736534),(1107,1153061709319864540),(1108,1531274456680013844),(1109,3383679),(1110,3137917),(1111,31133455808773400576843814),(1112,38388006967749042118557776),(1113,1612349146651205702),(1114,3137657),(1115,31133566511758590756855830),(1116,169878707732528),(1117,192970331111500),(1118,140204712886460),(1119,1544781406935744532),(1120,16711491686),(1121,1391681012522254396),(1122,12655038453846748471366),(1123,13134536690778379984932),(1124,3416405),(1125,314473646385412919117069566022),(1126,115465033918161135642271766),(1127,77076068485431715834437780),(1128,972894631594926281),(1129,9408979020803646873781),(1130,1148536115969572999),(1131,1720444884831944759),(1132,3137857),(1133,2875675),(1134,8412562077158187901096),(1135,1112492474403037332),(1136,108210298332287599078989862),(1137,1387138925356941332),(1138,38388006967750141495722032),(1139,3023207),(1140,9445872508951536042172),(1141,140754200223928),(1142,1153058408301519029),(1143,103366442524819),(1144,959370087072440467),(1145,93698687811147172499873813),(1146,2531449),(1147,544965795038658580),(1148,990910679707459732),(1149,105015105650824),(1150,1603336997244919844),(1151,1153060609606779061),(1152,1139529467276443796),(1153,105015844151461),(1154,3416373),(1155,1153060609002676412),(1156,5192923331761277002917761473871892),(1157,1535756613347213332),(1158,25692699239112873404039188),(1159,2924885),(1160,30528992889958886600376340),(1162,140200551833772),(1163,66498779274588898083504276),(1164,3514709),(1165,1153060607593250925),(1166,3449209),(1167,140753663394008),(1168,3383655),(1169,950360688727212182),(1170,139102919516314),(1171,15384967400829514850324),(1172,140204444418232),(1173,140754468667600),(1174,17114833077),(1175,2793593),(1176,115465033918152339079282710),(1177,7932928714643804045462),(1178,37783433354932895502188564),(1179,3121529),(1180,972894631259349140),(1181,3121463),(1182,1396185707164614694),(1183,2531625),(1184,1387154318989631508),(1185,201766424133708),(1186,33854018585810625662386222),(1187,1661872247864344617),(1188,3449161),(1189,9445881522749001547998),(1190,3320765255821304053764),(1191,2140029502323630850052),(1192,139100905971886),(1193,1387141674270367780),(1194,178676679950412),(1195,1603349094557589540),(1196,828762948898160788),(1197,2793801),(1198,1396149973036736550),(1199,114362967769224),(1200,16980091054),(1201,1121500773102297238),(1202,13134545706772720951337),(1203,1603340847750471748),(1204,3121495),(1205,1544764912113598486),(1206,10920927384338698674214),(1207,77078245480485829779841196),(1208,1139511873076895877),(1209,1711437685778645084),(1210,1396185707164639270),(1211,9335160511064878760114),(1212,1387177410411552821),(1213,1387177408264028180),(1214,8855464076159572877366),(1215,37480427069240642818916421),(1216,140204578291884),(1217,1333127614860410888),(1218,1711436586065731629),(1219,14020088513050473570349),(1220,7748821341412801999240958117904433),(1221,12544240884268099321929),(1222,1477220814650114089),(1223,8412616117598292582454),(1224,14020088513049064480837),(1225,571996610207115187458072174742),(1226,846777897297813668),(1227,1387155418165714980),(1228,16643711061),(1229,1711498158918287452),(1230,1121496924677243028),(1231,37783433354950489835978772),(1232,1603349094557589572),(1233,12685058222),(1234,12101519022650443767878),(1235,1130506872711053460),(1236,105015575691437),(1237,2531609),(1238,32644723813294625893433412),(1239,10920981453922841731110),(1240,544979540276461636),(1241,1121499673590669445),(1242,828761849185280148),(1243,1387155418031472676),(1244,1481731012152557588),(1245,1121499673590669476),(1246,846777897163571333),(1247,1531332180906229780),(1248,1720444882952634419),(1249,846853755896494440585397190676),(1250,2793753),(1251,1265559329550417942),(1252,26297162157928486757777430),(1253,56829324605287432133439569433671221335),(1254,1950105371452784676),(1255,9445881522749001547966),(1256,1265540635704983572),(1257,1396146124611698710),(1258,972894631594459229),(1259,103374594950219899986845703),(1260,1711436586065690677),(1261,10920927384338228887560),(1262,1711436584052031539),(1263,9224480046622218576019),(1264,1130506872912519316),(1265,14020088513050473963612),(1266,1108007568553975958),(1267,631423777755100320911433457798),(1268,1540314091527749702),(1269,125352715100269),(1270,38388006967749042118574128),(1271,1720444885033271351),(1272,140752388227165),(1273,990910679572062229),(1274,1715922041267961924),(1276,32644723813277031559643172),(1277,31133566489239492302766102),(1278,1603340847750209572),(1279,11363649242107861958661),(1280,1333105625097642022),(1281,15237506057473788264470),(1282,14093884496544566927454),(1283,38387564232372776082063408),(1284,38388006967750141026107440),(1285,13245334269153927553118),(1286,1153058410315030712),(1287,1144046259566682280),(1288,17047216301),(1289,14362534021),(1290,77077544414117043620905126),(1291,3121509),(1292,1824005679384510468),(1293,9076770979996205965510),(1294,1108005919353659590),(1295,972895730301067411),(1296,3468402264857574031380),(1297,1153054010255270095),(1298,9076694401758298259591),(1299,846777897162416149),(1301,38387490413869084560539692),(1302,13209409044479287418887),(1303,25692699261640218597556232),(1304,34156213174254881468710950),(1305,31133234447846165530722324),(1306,945894393560868001294238400574),(1307,1153042465383096521),(1308,1153060607324954825),(1309,42540427780268103842932283846404227140),(1310,140751985574093),(1311,140752186966231),(1312,14020088513050473963580),(1313,140752254074961),(1314,30528992921485734199197732),(1315,8523251547150365376687),(1316,563017031751532604),(1317,572025880273715260),(1318,3088727),(1319,4464575988282216226838),(1321,572025880273731646),(1322,1035945576267300947),(1323,8855401035659521876039),(1324,77380661366797577248817318),(1325,1022420481855627428),(1326,1153060607324954812),(1327,986407080079966358),(1328,8523224525002509566087),(1329,110512730914952),(1330,76775977050998992453042326),(1331,8449437547608159715461),(1332,9076874545743393079471),(1333,77078356174455570743861416),(1334,1612349146651205670),(1335,7748766889280406320438368174661726),(1336,13577375657532561612848),(1337,9408668240540769550486),(1338,1612345298226036774),(1339,13208332683068834390054),(1340,1139540462862303355),(1341,76775866172376166591283348),(1342,1711437685778513980),(1343,9445872497403912102053),(1344,96768231571591),(1345,38387453520385336395939878),(1346,140752254074975),(1347,9445872513899338367173),(1348,1720444885033402430),(1349,77380661402831873436532908),(1350,30226466255621554296102916),(1351,309519165997544756919897989124),(1352,1130533264211607716),(1353,6247616059698279057990599152410644),(1354,68916889132204192324452500),(1355,15385147566807594008612),(1356,3136320334185749331972),(1357,881507003707162507061395488790),(1358,1080994217999302821),(1359,9445881522749001416894),(1360,633901773084911518939671339176),(1361,1333157302144147492),(1362,218256749289476),(1363,15053052130835049431118),(1364,13208364209366676987945),(1365,1603338098971279396),(1366,1396149973036711957),(1367,37480722248671019093557292),(1368,15237573608719084118071),(1369,170428463505427),(1370,544961945942671368),(1371,544961945942654984),(1372,633902378470248625024578281678),(1373,1153060605445120093),(1374,8043627195131824849036),(1375,1396161518378606614),(1376,10920688686960707035143),(1377,846776247694557221),(1378,1153060607593251003),(1379,13208332683067693391913),(1380,990910679573217461),(1381,1139529467276443829),(1382,8117540287063797440645),(1383,13208440776058035019846),(1384,111225344823614089892069413),(1385,1396183508611162150),(1386,12101519022650443767849),(1387,11437229051169969717255),(1388,693329840980653567016228159492),(1389,14020097521898996146236),(1390,940910600596194861120471334972),(1391,68916889244808477935108277),(1392,1711436584052031547),(1393,161079661477892),(1394,9408965508355497582782),(1395,1720444884831576111),(1396,9150431836806961201300),(1397,1148557009711120606),(1398,191323345494095),(1399,1040453574143418569),(1400,1080962874132307989),(1401,178671847522308),(1402,25390246441303524251942918),(1403,9408979023553701462238),(1404,13909417045359224873001),(1405,118209782145156),(1406,1878069770868924493),(1407,208915598639163),(1408,14021128846212858519629),(1409,1612345298024325127),(1410,1612345298225864751),(1411,4612231016111485501508),(1412,544994935452770340),(1413,222852783929080315118608236548),(1414,1396220891536703526),(1415,1603340847884836932),(1416,1603336998922854436),(1417,200664764760108),(1418,307042983687456031321362907180),(1419,210015244501051),(1421,1711436586065633325),(1422,1612345298225651719),(1423,990910129817288852),(1424,1153060609606778989),(1425,1477224663142154281),(1426,114861087508179586625601596),(1427,25692699239116721896177684),(1428,107599010086635118155767844),(1429,74357461157846294518423702),(1430,1333088032240345093),(1431,1333121018260430853),(1432,1697897196391268360),(1433,544979540276445192),(1434,1720480069539807326),(1435,972895727079120967),(1436,558497487125069893),(1437,1878056575655616589),(1438,1720444884026376251),(1439,9445881522749001572559),(1440,544996034964398118),(1441,14021056788617746849869),(1442,15053047628335000698926),(1443,11474325221644538396692),(1444,222105241526313),(1445,9335169511114757439652),(1446,7969961829224622252167),(1447,1531274456948449348),(1448,12101519016052702380037),(1449,4612235513113841639501),(1450,13208332683068297371689),(1451,1720506457818873950),(1452,68916741670855888258367620),(1453,8412688192242479177875),(1454,75264044833085625088704680),(1455,74357129233564152391712914),(1456,2941239),(1457,841836706845966408847008055316),(1458,1121517267924459668),(1459,1130504673687797908),(1460,9076798001593969074199),(1461,981902929958609095),(1462,68915708509054978114142356),(1463,4685743240939995267094),(1464,117110136283270),(1465,633902378359595187678180262094),(1466,1144052860663341242),(1467,115154353777909426801123369),(1468,8191327264457543311495),(1469,1720444885033402462),(1470,9445881522748665798861),(1471,68916557090809215412502669),(1472,959367887847833774),(1473,15053002578593220976646),(1474,38387564128782288004128776),(1475,13208332681420103868489),(1476,13134644785966536564809),(1477,15385134050510751096882),(1478,1067478469435760772),(1479,12027664488512367419431),(1480,277331515718200808123054522372),(1482,1396172513025081391),(1483,6287802010311564371225781291073540),(1484,1612345298024800335),(1485,14462814868921438027822),(1486,631423775762676315618001911977),(1487,1148538315999994054),(1488,881501563282706316697627066372),(1489,1139548160853319900),(1490,563016480049487932),(1491,3448953),(1492,121510330745036),(1493,14832804046),(1494,119859250946199),(1495,544758000001881679439592751252),(1496,1153043564894740681),(1497,1139547611432943800),(1498,1139541013222080686),(1499,9445881522748464226476),(1500,1139548160853377244),(1501,77380587539282839658471572),(1502,9445872513900143747292),(1503,3407993),(1504,114861087508182335404671029),(1505,12101519022649973981192),(1506,1603411766250586180),(1507,15237474527328594444361),(1508,13208377720165357969481),(1509,14093884491596093440062),(1510,108313439436965),(1511,1144036915261587661),(1512,68915560935102388437680260),(1513,9076770979996407218326),(1514,141304357945456),(1515,14093884491595489370191),(1516,224855966539780),(1517,846779399948766841137961443332),(1518,1544795152240623686),(1519,940942028867029695485570678852),(1520,990910679573217349),(1521,1148557009912316094),(1522,77380661294714143680905388),(1523,31133566480230643780583444),(1524,1031445275242807497),(1525,120960709206164),(1526,1035925232349929606),(1527,1855527031841275912),(1528,1153060608667197628),(1529,1616862093402554430),(1530,32644723813297375276466196),(1531,7969961830873688367239),(1532,1603340847884836900),(1533,12147925126),(1534,572025880273862718),(1535,1153054010657923273),(1536,1531276106215890964),(1537,1540278906820018231),(1538,10847144917140509089798),(1539,2924665),(1540,3088695),(1541,554009278781251606),(1542,1387141674270367764),(1543,563012082606710825),(1544,990910679573217413),(1545,9445818455310043111625),(1546,140753663410396),(1547,139104395968732),(1548,9445881521099398504670),(1549,3539065),(1550,120960709157065),(1551,1153061708514320574),(1552,8523368657784919343254),(1553,77078097838972647616594086),(1554,1153060608197435573),(1555,1139548160517644476),(1556,9445768893167844687974),(1557,1544768760739938326),(1558,139105000169653),(1559,2924853),(1560,1121518367436087446),(1561,36875853429412795251048468),(1562,1612420065151172678),(1563,1544801748974714930),(1564,1720444884832075831),(1565,9076798002144061571207),(1566,1080994217999245484),(1567,1121518367436087431),(1568,1396185707164614678),(1569,1396185707164639254),(1570,9335137999112780685444),(1571,633902378359608698477062373582),(1572,1950128461331185702),(1573,1616862088905768998),(1574,846776247694729364),(1575,1130525566757953671),(1576,999920078052499657),(1577,8449599696438547783828),(1578,77380144857966262831538351),(1579,1441221703773904944),(1580,110016271317446433922424869),(1581,1396185709312139317),(1582,1135039063399170237),(1583,9076798003793396162695),(1584,1657386792661942313),(1585,1711436585126035509),(1586,139104396026037),(1587,103364428988549),(1588,1117019166727536681),(1589,4990042282019735149658621567631494),(1590,9076798003793396162710),(1591,911200342696493439755529879600),(1592,140743864459345),(1593,1139543212245614780),(1594,7932955736241568268438),(1595,1148557009375502556),(1596,13503584177088541343783),(1597,881490688558824548731148017732),(1598,126035018141776923609833493),(1599,1139529467276443844),(1600,140204713017557),(1601,5192925808548567145361564820504790),(1602,30829748465705265861550086),(1603,140752254009439),(1604,846777347407683732),(1605,1031424932129874068),(1606,1860038328989442086),(1607,13758578836),(1608,8523251547150365376678),(1609,7261914757906635710466344683380773),(1610,7748648029807154386458399899836438),(1611,38386715538020300621275180),(1612,886453927976544622506294968326),(1613,940933566386332928225162371142),(1614,14315123785353289572356),(1615,959366236768223379),(1616,112713163833498),(1617,119860794867913),(1618,14631444681),(1619,1860038328989499447),(1621,8449626711987856973988),(1622,124808865620169),(1623,421966752096624259329823143097241952206852),(1624,15385147558008279416877),(1625,131957436235919),(1626,13909236889828251287559),(1627,12080291861),(1628,140204444295352),(1629,995365345026842684),(1630,13134536697925339783204),(1631,1603411766250586148),(1632,950360688592978068),(1633,544965794837348374),(1634,136351858475049),(1635,1148557009375518910),(1636,12101555048698482335814),(1637,9261373532570748764310),(1638,140204444410040),(1640,93091900287288364071419924),(1642,1153060607592603709),(1643,544968543817842724),(1644,140752254075087),(1646,1153054010523689161),(1647,1153061707105108183),(1648,139102651064468),(1649,1153054010523713741),(1650,1333099027558088740),(1651,8458606640825314068308624958464037),(1652,77380587588826833874288788),(1653,544982288719904821),(1654,140203907596508),(1655,4624934149143260406514033687306388),(1656,140754468692149),(1657,11363649242107862130708),(1658,140752254075081),(1659,188022327394323),(1660,1540287703248609299),(1661,30528992813381748808515604),(1662,31133234447846165530992660),(1663,13208364209366475923529),(1664,13208364209366677250121),(1665,990909025942659141),(1666,1261055728110698504),(1667,9408979012556504359090),(1668,139103053758670),(1669,16980353230),(1670,544989986912116756),(1671,1540282755446358035),(1672,255042852133805447216663412740),(1673,56826586140754261115400559110198968324),(1674,567505785891438668),(1675,12618036865013211799574),(1676,13134590742771008118852),(1677,13134590742770001485897),(1678,9408839397120100843670),(1679,1396163716931960851),(1680,15385147574503101579341),(1681,13503584176538181550119),(1683,1153061707239112815),(1684,940942028867029695485570416676),(1685,56494725401866776300593047678365106182),(1686,139105000063164),(1687,1148536116573946006),(1688,140753663410381),(1689,1657386790648406055),(1690,139102651064516),(1691,126041880375618785197236244),(1692,55617340012335922936791142),(1693,7464233777429770628539699872514124),(1694,1711436586065559597),(1695,999917878961823879),(1696,1040451924943102153),(1697,1720444884026613847),(1698,115457101791187840623108118),(1699,30830486416546749686530052),(1700,12544168821175965876229),(1701,38386900045993434027507756),(1702,209461126332464),(1703,1786065),(1704,13909331475868269846596),(1705,30829305680793252013326340),(1706,16322195845417701916852228),(1707,8412679160296561352741),(1708,8412534982434108022821),(1709,1387164214124453908),(1710,6247229764068414440926157362839558),(1711,17531416839961858464342022),(1712,14093884489945752133694),(1713,1139547611432935608),(1714,13909340484164552802326),(1715,1153060608667254963),(1716,418884249006489676),(1717,13909417055807471452239),(1718,12618144951404268740681),(1719,56494218272293882079912856748747276294),(1721,27203967239142594794635270),(1722,1396163717401862197),(1723,9076870067985174806567),(1724,10920927384338698674184),(1725,30830929165428868883472390),(1726,11437445230550093045801),(1727,14093884498193834369086),(1728,1261054628464869384),(1729,238045743972360),(1730,309519165997544756920166334510),(1731,10920936392637465042952),(1732,93696436993080272397582358),(1733,12101528030949210136644),(1734,12617996332616565317651),(1735,140752388268240),(1736,103374594950228149008785430),(1737,1697904892972613687),(1738,1139529467410686085),(1739,9076653869361651949734),(1740,201764276387884),(1741,59489605721532378967909051999172763718),(1743,1603336999258267693),(1744,224854221955118),(1745,31131795439656287464644612),(1746,107598198429891477224464425),(1747,161082346160172),(1748,17531343052985563626119172),(1749,1711436585126027349),(1750,1333105625097642020),(1751,6003848276767061554015248245211140),(1752,279808000370424894123485380652),(1753,1711437685778645052),(1754,4686036006804967055413),(1755,7261357683376656168054850616082436),(1756,762647537650246963435265237012),(1757,13245334270803194994789),(1758,1878047778421571637),(1759,34156176249234388490338350),(1760,4686036006804967432262),(1761,38387896287281850478157897),(1762,11363649245956354228265),(1763,1531339877957410836),(1764,37783433377473434231472176),(1765,38388006967746290587762736),(1766,12544240880419607224340),(1767,1396220893684228149),(1768,6287802010311564384738779330871317),(1769,1387212592636117012),(1770,1387177408666705956),(1771,30226244885681618611650564),(1772,15385039467770274086965),(1773,314465485176787228646323568644),(1774,1531292598890307652),(1775,12544348975607361216585),(1776,12618144960200965808201),(1777,1333121018059104264),(1778,1261055730123956232),(1779,13134536697925339521029),(1780,13208332683068834127879),(1781,38386900045993431342825476),(1782,210015244632123),(1783,945889557857589533980372901967),(1784,1477224663142137897),(1785,122060556402889),(1786,10920756244804012417032),(1787,143617668984422448746939432964),(1788,1657386792527724585),(1789,1441214007326769193),(1790,1711436585126060123),(1791,1711436585125765173),(1792,1153061708313116735),(1793,13429788191944442781740),(1794,14610393325660497461292),(1795,314470926228329126479993692164),(1796,9076653868811761819798),(1797,27203708975711765798461486),(1798,1787940598146211846),(1799,14093884498193834369118),(1800,37783396483986388941447241),(1801,1441220607819104301),(1802,1657386792661942317),(1803,1787968085936906244),(1804,12618969110134265028615),(1805,30829748429675369062522886),(1806,13577362146732807004208),(1807,13909408048608216727629),(1808,4686036011203685048382),(1809,222109872152620),(1810,4649142508761272459342),(1811,15385147574503235821645),(1812,93089501958331363368271878),(1814,66524614721584),(1815,1612356293946564646),(1816,1333091880732368901),(1817,792375319181330021054232731685),(1818,1612345298024652847),(1819,14942110420226847948804),(1820,1261055727171174407),(1822,9740205169127161143300),(1823,16106528809),(1824,1657386791655301168),(1825,1148557009710989502),(1826,123625283092460846325055492),(1827,1531276106215891012),(1829,15237452008780970213426),(1830,122115601665567492397457452),(1831,140204712886453),(1832,123324527485169476584439867),(1834,558497487125069900),(1835,14093884498192559104071),(1836,115465033918169381509677135),(1837,103374078441400680801665031),(1838,1819484489450373164),(1839,563016480049553468),(1840,562200638770314880980657405223815474462726),(1841,13134644792563807584292),(1842,208915598770235),(1843,27204041057644087159070738),(1844,2089311044680134223620899460161575),(1845,1711436585125773371),(1846,970634455073768626038872539142),(1847,1657386792527716423),(1848,1387137825308483604),(1849,1837538475210555468),(1850,10920963408737201324040),(1852,14093884491595489198127),(1854,9408695262138332397718),(1855,1783487578738401321),(1856,13429788191944442880044),(1857,1783494178157273166),(1858,6896266878942124277306173086023684),(1859,17249050750),(1860,124826092322162294972129317),(1861,5704687637),(1862,107607237438079183904022564),(1863,12101455965657785245703),(1864,13208364209364596613161),(1865,17249050736),(1866,1157564204669861942),(1867,1148557008704356527),(1868,10773389486384832880644),(1869,567505785891422279),(1870,1819488887966720044),(1871,572025880273346599),(1872,1387164214124494893),(1873,114852565035847539832954901),(1874,13909236889828251312135),(1875,1477232909882040388),(1878,886453927976544622506294968343),(1880,15503532132),(1881,12617964804666367746055),(1882,1387176309222187044),(1884,9334881264245931360420),(1885,224855832305670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c23bccebb0689 0x300c1ef8ebb05ee 0x110444189190c52 0x398c32c87650eda) (w 0xeec06b89fb10b2 0x19664cc84eb059a 0x35c4fd84eb10b9 0x26640bf87630cb2)) (q (w 0x184a32cc7270226 0x22ac3cd84cf046a 0x15145fc87651242 0x1046a34235893e) (w 0x1b6c441823f1806 0x19c606b876f0eca 0x2a5c3b1c6d30475 0x398c25883d90b1a))) (q (q (w 0xeec05780b50ce2 0x38f4601467181ae 0x35c33f874101e6 0x1b643b68a9a8f73) (w 0x199439a82d70f72 0x11c4338899f1d06 0x173c11a82a90efe 0x199606b816d0776)) (q (w 0xd1474182d31489 0x2bc05a8ebb0c8e 0x19c471283dc8ce3 0x21c451683011bfa) (w 0x248448c87c31806 0x1d943b6876b1106 0x13ac415849f17f2 0x20b406b87310cca)))) (q (q (q (w 0xeec32c88131062 0x1c9c089899902fe 0x18c2a68d528cb3 0x22ac07986290c26) (w 0x1cdc39686811106 0x360c3a1466581ae 0x1c9e07b809e8ce3 0x266427e86590fc5)) (q (w 0x2ac14e8a3a8cb3 0x24843868d9a8e6b 0x2fd41ef872d0e66 0xbec27e881d0e6a) (w 0x18e4275881b093e 0x19923dcc2cd0776 0x2acc11d823f0b12 0x1cdc36d80d70552))) (q (q (w 0x1cd41ef8c2902da 0x17ac1dd84fd10b2 0x199631c84eb059a 0x2ac2868d670459) (w 0x232443c83df095e 0x22dc39d8113087a 0xbec06b8c0313f6 0xeec31c8665093e)) (q (w 0x5fc3dc82cd1332 0x2782332c6591332 0x1cd60558c2d053a 0x20cc3dcc5dd1859) (w 0x143408982349227 0x167c2e686070452 0x18e42318c2d053a 0x20b4275882b0776))))) (q (q (q (q (w 0x1994409891309fa 0x8d632c899902fe 0x11c469d832901e5 0x21442a28dc31a86) (w 0x17ac61685cd09fa 0x1cfc3cb87430d02 0x213c68b87410fa6 0x215a332c0d709d6)) (q (w 0xf7c1ab86650f72 0x345c39d88c919fa 0xeec06b84eb109e 0x8d441488190e6a) (w 0x13dc4cc817f0cb2 0x1624309417f9332 0x8d636d88ab0476 0x21ba32cc1b10319))) (q (q (w 0x1cec72246658556 0x15240a584ce9227 0x278628a8d84933f 0x5fe4cc850102fd) (w 0x27de22884610699 0xf6a0bfc17f0fb1 0x31ec1ed47698ed2 0x28ee70c80f29453)) (q (w 0x5fe0bf82591331 0x29162bf83770af1 0x1f62528c299045d 0x177c1a6417f82fe) (w 0x258258cc78d1537 0x16c45754b9383aa 0xb343b44c298ac2 0x1cec4648ce68ed3)))) (q (q (q (w 0xb341dd8d1713f6 0x85425a4c7b893e 0x232443c86df07be 0x11c401d8d7a9953) (w 0x1cec079887107f2 0x1312667c3bb0cf6 0x4943ac84c58556 0x1cdc32e821f1ab6)) (q (w 0xf7c49386e90f9a 0x21c47378e2499a7 0x1b2c441879707f2 0x345266dc21b0d8a) (w 0x1e5c1fc88711cde 0xeec3dd87c31106 0x27642c48cda99cf 0x2dc14583bb19ce))) (q (q (w 0x5fc364843f0882 0x339e0ef86ae99b7 0x352c33b830307e9 0x86c0fd8ce70eb2) (w 0x33f602e80f28607 0x5fa692c5011059 0x4941814d3b816e 0xf843678d5b087e)) (q (w 0x220c3cb8d3b0c92 0x1f1c3dd87c30cba 0xa2c1dd85cf1482 0x2b3a181c50f02fe) (w 0x3a2439643e185f6 0xd12367c3df1222 0x15c44ec4d6797b2 0x253617e894c9ae3)))))) (q (q (q (q (q (w 0x360e23a86470ea5 0x36161fc8e9b10e1 0x220c33f89191385 0x21fc4e1c6c50d9a) (w 0x3676360819c9b37 0x366a70cc021124d 0x20aa6cdc0b701ae 0x3a712c4eb0a02)) (q (w 0xfcc2684e2b944a 0xbec5018bee9c77 0x10fc33b4bef8a8a 0x12ac1ef4e3d8882) (w 0x2c4e58985229c93 0xbec436858517b9 0x17b42574bdd9b86 0x127c1668c7b116e))) (q (q (w 0xeec68b873b10f2 0x39be140887e9ca7 0x1f9273bc4fd1331 0x29da729c7e31ca6) (w 0x1f9409f8dd90ee6 0x394c066824d0fc6 0x5fc3ee828b04ae 0xb3459381f70b5e)) (q (w 0x5fc14580b710a2 0x140427b84eb0776 0x16345934e539332 0x1f8c28782cd17ea) (w 0x2dc73b83bb1ca6 0x5fc145899909ee 0x2fd64cc85010fba 0x336c729c0d70fb5)))) (q (q (q (w 0xc0e3f383030a1e 0xc0c6cd84f71031 0x2fd40bf828b1332 0x2162181c7eb1cee) (w 0x20a25fac4fd09d6 0xc1c6884cdb8a02 0x366e0a6894e9a23 0x39de30285350699)) (q (w 0x1a0e07b86830d19 0x1b6c32e80990475 0xf7c4bf83dc9cf7 0xb4c134497f9192) (w 0xfe401086f684d3 0x1d0410e83df07ba 0x1b4c36c89051192 0x1bde0fc83bb0476))) (q (q (w 0x4a2615cc2b10e1 0x1c9c3224e899b4e 0x27fc03486630d0a 0x2c9c39b82830cba) (w 0xb5c585406987be 0x19ec079806905a6 0x334a034c0b712fe 0x198e2c685890d9e)) (q (w 0x339a342c1fd04d2 0x191c1a286ad0a22 0xa0c32e89ff0ca2 0xf7c59387370512) (w 0x1e4c068826984d2 0xeec342897f00d2 0x2dc18185eb02da 0x3acc079406982fe))))) (q (q (q (q (w 0x1b3e06a867b0e76 0x1c9e1ef8b3907b9 0x359a585c64d1c45 0xcac197839d00c6) (w 0x35cc1ef87330e1a 0x3932593c0d10776 0x2ce4223854b0e3e 0x87c1cf8ad099a7)) (q (w 0x388c15e82bf0e3a 0x334c1a185d50c2a 0x356c1ef82cd05a6 0x197446487970fa6) (w 0x1d0c39d873f0e82 0x17ac1dd88711442 0x1f4e0bf80b70606 0x1a144bf879304d1))) (q (q (w 0xb5c5ec820284d3 0x2dc1dd83df07ba 0x358415d857c8407 0x22ac3cb821b1bde) (w 0x1cb4399865d1106 0x152c19f82030e6e 0x1f4c06880d504d2 0x5fc18185eb016e)) (q (w 0x77c0e142038776 0x1ac4711837d02a6 0x1a5c6ad83f51a26 0x1914326865d0e7a) (w 0x184416b87d50f9e 0x80c2c481fb0cc6 0xeec134833f0a96 0x2dc18185eb02da)))) (q (q (q (w 0x35406880d702fe 0x388c38941c38fa6 0xb341ee8d5b0d6a 0x80e1ef82d70c9a) (w 0x1b144418e6107e9 0xb5c5ec87050406 0xeec1ef83dd059a 0x175406a80d1016e)) (q (w 0x27fc58586148407 0x1cb432e88ab1ab6 0x34405b82030e6e 0x281a101c5d501aa) (w 0x388c0ef854d073e 0x144c3e542698d62 0x1ca41348d5b0242 0xb3416b8bd90c9a))) (q (q (w 0x80c2c681fb0cc6 0x3540e183430682 0x2dc1dd87d301a2 0x25fc3b141c382fe) (w 0xeec238846f0552 0xa8c74e420383f2 0x11bc15486f684d3 0x118c4b088bc86fb)) (q (w 0x249c6b7821e8cc7 0x2ce2342c9051192 0x197443f46b586f2 0x21c461582bd0e86) (w 0xdf237bc0d703f2 0xc0a101c0d70406 0x310a1bec9990c72 0xe7472a47138db6))))))) (q (q (q (q (q (q (w 0x1f2e2a28bdc8ec7 0x2d8a3e9cbf51331 0x345c519873b1192 0x127c28f497f8776) (w 0x1a4434d8c990b1a 0x1c3419780630c9a 0x1cb4399865d1242 0x3546b983df0e6e)) (q (w 0x25fe17d897f01a2 0x5fc0b683bb0fa6 0x11c41818d3b0bd6 0x17ac0bf820308de) (w 0x21423e9c3031a76 0xf7c16684fd09ee 0xbec1fa873b1192 0x26641dd87d317ea))) (q (q (w 0x13f469247d39a76 0x80e10186f6940f 0x1f4e4cc87d3140d 0x2662503c2c10afd) (w 0x11c4237897f1182 0x17ac0bf816d0776 0x213a4bfcd3b0606 0x266427b84eb0386)) (q (w 0xeec4bf87cb0fa6 0x23141fc497f8fa6 0x336c03480d5060e 0x1f4c4cc83bb09ee) (w 0x357a034c46f08e2 0x1a471248c583ca 0x336a034c99912fe 0x1f4c4cc84f70386)))) (q (q (q (w 0x5fa034c97f00d2 0x34ec18185eb0406 0x21e4514406980d2 0x31ec39d85cd1192) (w 0x127c16683bb1a2e 0x32a42e68a288387 0x3ab2101c8c910f2 0x35432687730d36)) (q (w 0x70c092820301a2 0xeec5f382cd093e 0x1f8a0e1c2fb016e 0x23040e1820389ee) (w 0xc0c4cc817f02da 0x14043ee41c386fa 0x70e4cc81c30fa7 0xf7460086b51805))) (q (q (w 0x1b64464874107be 0x2a7c1508d750da6 0x1bdc23687ed0b52 0xeec03481c3016e) (w 0x266418185eb02fe 0x1974737406986fa 0xfdc21e87430c06 0x70e05b83bb1442)) (q (w 0x1b1416b89210789 0x127c32f821d19f6 0x2232181c1f90236 0x25ac1fb437d8232) (w 0x46c166890c8cbf 0x1bde48583dc8d6b 0x29ba446c2a91af9 0x248445583f7019a))))) (q (q (q (q (w 0x12ac3fc48c19106 0x3cc4cb83df02e2 0x1644340865d1192 0x17343a1873b0e82) (w 0x7e40e188710cbe 0x70e05b83bb01ae 0x12ae35a858d1221 0x246466782d307bd)) (q (w 0x16464cb86cd120a 0x2d1c482811b132d 0x2dc06b8d750da6 0x46c35a85909217) (w 0x7e406b80b70776 0x1a040b880f28b23 0x270c32f8743132e 0xeec06b81f910e2))) (q (q (w 0x19c4438465f816e 0x5ec34c8e7e8d6b 0x1c5433c490d8892 0x4540b886b301e6) (w 0xab4157823d132e 0x7e44858b471386 0x5c605b83bb01ae 0x12aa38ac3f3164d)) (q (w 0x197a255c11b059a 0xc0c2c8417182e2 0x19c468b4303816e 0xc0a32fc0670b23) (w 0x5c60b881c308de 0x1ccc32e876b0e55 0x143439541c38e6e 0x1cec303865d10f2)))) (q (q (q (w 0x28841fb843d0e86 0x197410f43038776 0xc0c43882810e86 0x335439543038236) (w 0xac4d34671843e 0x25ae4d580f29217 0x21e41ee8abb0e55 0x232a4bfc9051192)) (q (w 0x21fa4d3c5850992 0x63204bc997012e 0x1e1429249ab8a62 0x7f432e876b1c8a) (w 0xf7437b87370e66 0x127c48882d305ae 0x149605b83bb0236 0x258414f855f176d))) (q (q (w 0x270e20e882a8def 0x1b2c286876b17f1 0x242608d821f1212 0x5ec74680ef0605) (w 0x3914326874f1692 0x1b3c0fe81fb0a4a 0x30cc44186a50ed6 0x1b14365890505ae)) (q (w 0x242410f89110b9a 0x17ac1dd811b093e 0x1f72510c0b70502 0x29be3f48a2989f6) (w 0x193432d8b4913f1 0x39c44db828303fa 0x2fe43b7865d043e 0x149421e86070a1a)))))) (q (q (q (q (q (w 0x127c48882d70bd6 0x1a8408d873b1cb6 0x1f72292c3bb12fe 0xa945154a9f89ea) (w 0x12aa55dc6150c22 0x37ac1fa4b27816e 0x1a0444186cf1bca 0xeec39b872d1192)) (q (w 0xeec5938a6e8e5b 0x1f5c27787d90fc6 0x158c4b04a6f8fd2 0x1e4c2bc4b27976e) (w 0x2d8e14f8b269673 0x28e25eec4e90fb9 0xa04484882b1386 0x1fb42ee88bd0f1a))) (q (q (w 0x2f9e5ee84630776 0x10742ee8a390f19 0x118c5f3882910ae 0x1a6c38e839e97cf) (w 0x5541ee83530a96 0x1abc6fc89af0af2 0x1a843c986cf0386 0xeec303897f0a1a)) (q (w 0x387418141c383ce 0x24640bd83dd01de 0x1b2c36686a50f2e 0x5c40e18281043e) (w 0x46c0f385eb0776 0x130c274882d1052 0x14920b8cbe708c6 0x2ce20e1c8591442)))) (q (q (q (w 0xc0e303897f0a1a 0x7f45678d431a21 0x1b1461989211156 0xa04484821f0b9a) (w 0x244416b82d30606 0x46c1dd849f0a8a 0x336454d430383ce 0x20ac4e18c831472)) (q (w 0x118c1f781c30606 0x5c43f18be70c12 0x5c63eb80b714de 0x24c04681c903e9) (w 0xc0e32684a88387 0x5044d786d112b9 0x18e40b84525854e 0x1abe2f08bb482e3))) (q (q (w 0x242629a846b0bfd 0x25fe06a805b0d69 0x2aba0b8ca9f02e1 0x31842bc89c386aa) (w 0x1f542c68c489443 0x5c43ec4a839506 0x2a6e1b1878c82e3 0x13741dd84ab0fc5)) (q (w 0x181a59cc0b7153f 0x1abe4b086030d5e 0x37943ae82830cb5 0x79c033897f1402) (w 0x197473886a70d02 0x23241ef82cf0e86 0xeec17d83f50e76 0x25fe33181b10fca))))) (q (q (q (q (w 0x2f8c5dac1d50cc5 0x1f9c4bf846d0c5a 0x2ce43f680b70b52 0x2a6c2ff462d8fae) (w 0x213c3e5885092ff 0x1e5c7388a209537 0x79c39b87330cba 0x63429d86069443)) (q (w 0x2884393453b92c2 0x151454d847108de 0x12ac2f5884f10a2 0x11bc5e344ab8776) (w 0x22a471484470d8a 0x191c39684a90e92 0x34416382cf0c9a 0x6c42c88a2f01aa))) (q (q (w 0x216435782fb00ce 0x12ae25585eb0776 0x1cb61dd87cb0fc9 0x1a04367871501e5) (w 0xeec39387371192 0x19c396847108de 0x12ae23184ab0bd6 0x12aa0d1c1a30981)) (q (w 0x12ae05b862d153e 0x1f5a316c42d01ed 0x29bc3ec86390956 0x118c357417182e2) (w 0x1b3e4a38c608957 0x86238ac5471b61 0x85c6d7472d822a 0x28862b088909153)))) (q (q (q (w 0x86a02fc05f02f1 0x22e60fc82a91172 0x3502537c1150d61 0x120468e4a9b882a) (w 0x2ce62d68d62953f 0x1e825e3c40f1b29 0x18c459f47a184a6 0x2c560ca8b14967f)) (q (w 0x1bda4b7c5b512dd 0x81c2cc46f78c5e 0x233e12988ce8b33 0x92a0dac14b0369) (w 0xe6c5c2424b8b3e 0xf1608d83c4970b 0x22a25f1c3751bdd 0xa7447748a99c62))) (q (q (w 0xd9c19c82ee97cf 0x12fc105800907ce 0x167c30285a507d6 0x31c11884690456) (w 0x13ec29e420b853a 0x304417786030356 0x165c1f283670972 0x164c22d85ff0836)) (q (w 0x5f219cc639141a 0xae4074417d984a 0x29ac5ae800f030e 0xa745f3897111ba) (w 0x34121b3c4dd04aa 0x10745d944b980ce 0x126a25fc2550b5e 0x1ee43f6453d994a)))))))) (q (q (q (q (q (q (q (w 0x118c55047b982e2 0x12fc3ee4a6b853a 0x2a1443844bf82e2 0x51c11f86d90e82) (w 0x35c15484630fca 0x1f6c274841d0c72 0x2a0c5e546d98fba 0x12fc36c4a838a8a)) (q (w 0x29aa25fc7d70f72 0x1b6631b825509de 0x3194190898f145d 0x1b64271881b05f6) (w 0x280236cc0670776 0xcbc09f87110d4e 0x34406a8d73049a 0x1f2c2c8846f019a))) (q (q (w 0x79c5c287e505f6 0x16bc10383670fce 0x1b6403383bb04aa 0x399c1ef43678fb6) (w 0x222444180d91806 0x19ec33c846f1192 0xaa406b84b90d6a 0xd9e1dd806706ce)) (q (w 0x1f5a2c8c9c30af9 0x2b8c093436786ce 0x1ee41b384be8d6b 0x10743ee436782e2) (w 0x181c2f089aa897f 0x31da36cc9610c06 0xd9a388cb3f1a16 0x3444268436780d2)))) (q (q (q (w 0xd9e1b387e88f73 0x26ae2c9859f04a1 0x270e2a585451a8d 0x352a517c19b0af1) (w 0x1342550cc61073a 0x36642ac4ae396c2 0x2d8608c821c8ab3 0x19da5d9c47f1761)) (q (w 0x16344e44bf58baa 0x12a2457c0d7115e 0x149629289af1c6e 0x1afc2f081a719dd) (w 0xa740d3ccf10c0e 0x2ac31c8463185a 0x181a4d7c17106ce 0x118c14e86bf0976))) (q (q (w 0x5c41b380ab0c72 0x69c47f4171935e 0x34b20d3c29d08c6 0x118c0d681111216) (w 0x69e0d3863b053a 0x223a0b8c1710fd1 0x32dc1b341ad9c5e 0x23fe29a88a08d7f)) (q (w 0x1afc12c873506cd 0x77c359417182e2 0x5c43f4436783ca 0x2b140c641718036) (w 0x166c30146bf92a2 0x60c1418d5c8e6b 0x26be22d8cdc9217 0x46c48288790ce1))))) (q (q (q (q (w 0x2b1627187e88ce3 0x356c10f81250eb1 0x30ae06a83f6984b 0x19c2624c9051a6d) (w 0x19c0bd86a108c6 0x46c41e88250c72 0x33641b08b1898f7 0x106c31c845b0936)) (q (w 0x1f9c0f3817118f6 0x1f5c3f484e90fc6 0x552562cac50fb2 0x177c3c64b198072) (w 0x32a612d83389907 0x2b163f484dd1589 0x32de05f83cd1201 0x1f7a017c02f07d9))) (q (q (w 0x1e1c4534ccf82e2 0x1cac42847878bba 0x7ec10e472b901a 0x5840c6490d921a) (w 0x336e45e87ec99a7 0x5843574cef88b6 0x7dc08d8d390fc6 0x33bc140821b043e)) (q (w 0x1ecc32e84c308b6 0xe646fc872a8d5f 0x264c24b85310a6e 0x167c125824d08da) (w 0x1cd4301850d0b3a 0x21e43d9865d17e2 0x1e5c3d388ab0f52 0x92e22d85b90f5e)))) (q (q (q (w 0x7dc126816112c1 0x1abc12582810436 0x1f7c2dc87b30cba 0x552125c5bd04be) (w 0x1a5c508820d0cb2 0x4fc3228247049a 0x79c0bd81790232 0xaac16a420d8fce)) (q (w 0x18c431d820c848f 0x97c3d986a70986 0x1122106c5b90b7a 0x1a9c48644498232) (w 0x83412546598cba 0x170c3d986811c72 0x33407780d102e2 0x33d2106c7d9158a))) (q (q (w 0xde46a3424b8832 0x163c0fe889d07f2 0x1f7426f87e28d5f 0x1974357821d0236) (w 0x19c71c87a71106 0x1a0410680f300c2 0x2b1426185c30f66 0x872106c7d70fb2)) (q (w 0x204c35784df1ab2 0x130c077806700c2 0x1932357c8030fe2 0x19643ae84a90232) (w 0x136c255881d0362 0x1ea426186711032 0x1fc44018e7108b6 0x31620d8c7b30cba)))))) (q (q (q (q (q (w 0xb0c6738d3306aa 0x1e1434b8e2302aa 0x4645ec86450c9a 0x79c32c882302f2) (w 0x3440d88e950c62 0x38e473886af01e6 0x8343f88803102a 0x197435386810dde)) (q (w 0x1e5c3d388830f66 0x130c56285c30f5e 0xb9426041b182e2 0x6442bf420d8a6a) (w 0x61415846598332 0x114c232834c8563 0x1cae0ef8c248d5f 0x6c439ac4eb0fd1))) (q (q (w 0x243623486029007 0x352a4c9cb150961 0xb5425a84b106b2 0x16242c682131382) (w 0x35846a18aa68427 0x191c356854d19ce 0xa0c10989ff17b2 0x12d606a80d11ab6)) (q (w 0x35425a872b0585 0x21e43d9865d0dde 0x1e5c3d388ab0f52 0x2c9a25ac5c30f5e) (w 0x177431885ff0356 0x7ec10941ab917a 0x6aa109c21f043a 0x12a461241ab88b6)))) (q (q (q (w 0x77c2a686aa8e57 0x19a40a9807f0e56 0x247432686470d36 0x31ba03fc7b30cba) (w 0xbd419382c11016 0xf0c0fe83f90436 0x1ecc32e84c300fe 0x1ebc3cb88ab1106)) (q (w 0x30920a9c7a7070a 0x1aae1558669857a 0x1fc0a981fd1ba5 0x84c079801500ba) (w 0x1ea443c84c3096a 0x19746ad86811156 0x16fc3d383850f66 0x3cc02e86aa80ff))) (q (q (w 0x2640fb8251019a 0x6ac3f6807f0542 0x1f7c3f387dd0fc6 0x16e40b6817108c6) (w 0x1a0427684e702ba 0x13842df87b30cba 0x1fe3ec88030362 0x4944ff82d111f9)) (q (w 0xf0468d871682a7 0xbba0d8c3f70f6e 0x1fc3ed421386be 0xa041608c6e80ff) (w 0x200e0fd821a896b 0xa8426c85a31921 0x233443b82f50a86 0x220c45583f707f6))))) (q (q (q (q (w 0x1c4c3d945a38b72 0x1eca405c0d70b86 0x35c0fc85c31cf6 0x2a9e03f87d911fb) (w 0x1cd2562c0bf001d 0x31ec41b4735954e 0x1fd441d84dd03ce 0x1fa427184e90672)) (q (w 0x1cd403f823304b6 0x32a258ac171154e 0x201c553880f0466 0x1fc39a8b1502e2) (w 0xa240f288b880ff 0x201e275825a8e6b 0x116c2ef8d4f092d 0x1e341b18496954f))) (q (q (w 0x116c55383638bfe 0x139c23684a7154f 0x2c9e2e187e8962b 0x31be3cc84190fb9) (w 0x314a63dc3870699 0x31bc3ee8c538832 0x2c547584c6f88b6 0x17345ab89ca962b)) (q (w 0x22ac59a859b0b3e 0x2c9a4e5c5cd1106 0x272e3ed89cb0f4e 0x272c3c68347179d) (w 0x33a414f829702b2 0x116c30483ef154e 0x139c03f84e10156 0x1d1c3eb4159962a)))) (q (q (q (w 0x1f5a14bcbf10a1a 0x21e414b82810e9a 0x16741f582c50fc6 0x116c2e187a906c6) (w 0x37c43ee42978fd2 0x125c14fc3990fae 0x116c2ce83eb058a 0xb0c307857886c7)) (q (w 0x14343eb87e703ce 0xd8c30185ff0502 0x1ebc377870f0f2e 0x2ac2e187b30f62) (w 0x1fa426f846d08b6 0xa5e23680ab052e 0x11b414b845b182d 0x3ac2d1429780fe))) (q (q (w 0x272e500813f06c7 0x1f740f3811b1b59 0x10643eb87e70fc6 0x1e642e187b30d4e) (w 0xd32553c7e90156 0x5841b14b1585ca 0x170c3d387db0956 0x168a1b1caa70fd2)) (q (w 0x5ec0b08b491432 0x46c0338b170db2 0x1f5c3f187dd0fb6 0x136c03f80ad0166) (w 0x22ac3d986a708b6 0x1fa427285c30f4e 0x1fc12f829706c6 0x5660b887df02b2))))))) (q (q (q (q (q (q (w 0xccc19882c91299 0xd8e681832e852f 0xd1432882fd07f2 0x1f8c0788297073a) (w 0x220c05680b30156 0x3ac3d8870f0f4e 0x13b43ee84e10b86 0x118c23784710fce)) (q (w 0x13840d887e2852f 0x1f9c3ee80eb070a 0x220c3d488790166 0xa5c27685c30f4e) (w 0x2a820d8c7e900fe 0xb0c15582a50c1e 0x3c40bd8217022a 0x1f5c3f387dd03ce))) (q (q (w 0x1e5c3d986a70dde 0x79c4e542978f5e 0x1a9c3eb87e70fba 0xa5c2e187a70f66) (w 0x27a449142978b86 0x130c01a81651a8e 0x2ac3ab44ab8772 0xd341b884aa8b47)) (q (w 0x240416f83cb0b46 0xa5c190841907da 0x118c05680b30156 0x1e9c441825f00fe) (w 0xd642bc42978b86 0x1edc747860f1a96 0x137c356864d1026 0x206415582a51c46)))) (q (q (q (w 0x85c08d81150586 0x3ac0f380f102f6 0x1e5c14b881d0fe2 0x1bbc35388830e1e) (w 0x1ecc3d387b10f5e 0x1fc05680b30b86 0x18ec66781b10fd2 0x137c3cc415982b2)) (q (w 0x191473641b18832 0x12ae37982dc852f 0x1f622d1c351065d 0x202c3f4415982b2) (w 0x7c00e84b28db3 0x7fc6a988091b7e 0xb5423784e10b1a 0xbf411d823f01b2))) (q (q (w 0x21e44558899070a 0x1ea43d38d930db6 0x302c26185bf0f66 0x12ce0b680d70552) (w 0x12ce25984ed1009 0x36471881450175 0x1ecc36d86a7047e 0x12cc3f785c303ce)) (q (w 0xaa406b8171101a 0x1e246f1866e8177 0x2014404855500ce 0x139426d81ff0282) (w 0x8ec11f8d4508e2 0x1b6c35388ab1132 0x1fbc2e187b30f4e 0xaa405d856d09ce))))) (q (q (q (q (w 0x1fc26186d9101e 0x32ba05dc15901ae 0x1e620acc11b022a 0x12ce31c841b09ba) (w 0x138c05d807f0156 0x12ca05dcccf0176 0x6ac3f644b389c6 0x56236cc7db0176)) (q (w 0xbf41b1415983f2 0x8640ac8d531d4a 0x2cc05580f1057a 0x1ec4387865d015a) (w 0xa8c0fc80d7047a 0x1ecc36d8d75054e 0x11a426187e90b7e 0x5c43ef86d900fe))) (q (q (w 0x20cc74381b086c7 0x6c605d807f0156 0x11a420c8c530f31 0x1b640d588128db3) (w 0x1fc05581b10c62 0x6c61e9834c8357 0x1d320d5c3630355 0x200435382c50a4a)) (q (w 0x1ecc3d483ed10ae 0x170c20c8c5309da 0x31ba292c8691066 0x6ac23485250c62) (w 0x2ec1b180ad0166 0x1b620d5c07f0156 0x6ac432882d0c62 0xd8c03f80bb0156)))) (q (q (q (w 0x1fb20d5c1710fbe 0x14bc44f43638176 0x16c46408c19167e 0x6ac31d83630bba) (w 0x205437b890686c7 0x11b423c8ca7069a 0x306459f87a70542 0x170c2ee85b1198e)) (q (w 0x18ec1b1883d1082 0x2ee05d81710356 0x2ec03f80ab0965 0x2ee3ec807f999e) (w 0x6ae23783c107ed 0x15fc2be85191c09 0xd8e38b8e7f073a 0x2572292c3c31b19))) (q (q (w 0x15a36cc2af0282 0x1d5e18c84d9072a 0xd32405c0db15ad 0x126c66c86e5075e) (w 0x248e4fe8dc4901f 0x2ac449494d8236 0x87a449c6710e9a 0x2d124e5c74d13e6)) (q (w 0xbbc63f49e98d66 0x27f666c834c93e7 0x286610f81fd15e9 0x2a8622983cb07c9) (w 0x2a9e0fc81471985 0x169a56bcd650b89 0x61c4d44af58796 0x8f42c58ae29353)))))) (q (q (q (q (q (w 0x22be457858f1392 0xfac3a3c2c50e8d 0x203a4e4c59d0a1a 0x2ee2407c45b19ba) (w 0x37142ce858d197e 0x46c43c845b1126 0x2fc44e4860295c7 0x19c40558ae30502)) (q (w 0xf924e4c87908b6 0x30bc10f4ae38b3a 0x130409d83ea966b 0x2d1623c8c188277) (w 0xd324e4c9051391 0x1b9637288a30a5e 0x1ecc31386db1b9d 0x9cc0c685c50abe))) (q (q (w 0x9ce1e584790876 0x2df41a6847919d9 0x1bdc3ed4b4988b6 0x1bde3f6845b117a) (w 0x1fb422d847f0649 0x116c60889f2864b 0x22be06b88ae93e7 0xbec4574b57828e)) (q (w 0xa846934bb9828e 0x35c3d38d931406 0x27464e884b8979f 0x31fa4f9c59d13e5) (w 0x2fc43018b8d0b3a 0x203a5c6c2230192 0x3364372480f8836 0x116c5c646e588b6)))) (q (q (q (w 0x25fc1b089f29817 0x116c5dd436188b6 0x2a1c5504bbb8836 0x24241a64a878bbe) (w 0x306658a8c7f0b3a 0x30a2617c0ab01e5 0x2cc0a94c2988fe 0x220c23683fa98df)) (q (w 0x2f3e06b87a7179e 0x243263fc47f0931 0x24363eb8dc50502 0x163c654cea11abd) (w 0xa042868922995f 0x177408d8603114e 0x15140b78bf89247 0x24843d4887914e2))) (q (q (w 0x32fe3d787970f4e 0x2144406892310c9 0x28142c388c09247 0x370c2c387ca9183) (w 0x281657186028f97 0x1f6a56bc14715ad 0x15e42a189cf0b6a 0x15f2453c8a70a1a)) (q (w 0x273e2a28a711c06 0x224c4a6859d1641 0x2dfc088489390f2 0x28643a6494d95be) (w 0x22ca50cc11b1b8a 0x204256fc5470602 0x2b8e089811b1696 0x2c8630881c10aa9))))) (q (q (q (q (w 0xbec1dc8be1065d 0x322c4094b4b90da 0x1af40de8b9a96ff 0xb725cdcd0114ee) (w 0x2f86198832b002e 0x330e05980ad0ca1 0x94c14d8b9d12a1 0x13325cec5b5040e)) (q (w 0x82a663c58b07e2 0x22ac4604cef84a6 0x44c16289169183 0x18142868b09095e) (w 0x23043d34917893e 0x26be31d89ae9183 0x1c8a678c2fb1319 0x27243f14cf586a2))) (q (q (w 0x1f642e387a90c76 0x33c43ee4d038fae 0x68c09d4d11858a 0x4ec68887e48277) (w 0x2e8c2cd859d0fae 0x1c3c681852918e6 0x4ee22d85c70f62 0x2e6432d86511ca1)) (q (w 0x37a453b8de305a2 0x4ea0d1c351093e 0x18ec66e863b02fa 0x7e4486413b88b6) (w 0x17743c38bb70fe2 0xf8468088010a86 0x1fcc3f787fb0ff2 0x24843d9865d08b6)))) (q (q (q (w 0xb4609d85c10f4e 0x248a1b0c3610935 0x197435388510346 0x24843d488790f66) (w 0x68e2e087a71156 0x1bec16e811b0fb1 0x5ec0a480210ca2 0xd440d181e702f2)) (q (w 0x19c67c8cf11646 0x1ecc353817105f6 0x1ec438787a71106 0x2b445441a38b82) (w 0x20a40f386711126 0xb440d1882d100a 0x1ecc3d486a70cba 0x5f422d813b0b82))) (q (q (w 0x52408c8dd68347 0x79c500817b0fb2 0x33c459183510fce 0xbec67c87d700ce) (w 0x1ecc35384a702e2 0x1ec438787a71106 0x1f7409d81a30b8e 0xb465ec86fa8347)) (q (w 0x20020d1c17d0345 0x14a63fd87f9159e 0x215c0338ae302f5 0x79c3d986a70b7a) (w 0x1e9c49085290fce 0x68c31882fb0b8e 0x6646d647ef8276 0x31846a18355155e))))))))) (q (q (q (q (q (q (q (q (w 0x15141f0838514e2 0x14a43f381e70fde 0x1a9c49088ab0f2e 0x171c3d987a70f5e) (w 0x18c409d85eb05f6 0x37b473445298346 0x144456784cf1a86 0x32fc49088ab0a26)) (q (w 0x127c2a285c10f4e 0x1fcc41688291066 0x68c318813b0a52 0x15f41aa86bc8a53) (w 0x53c0f2869714e2 0xa9415582a91abe 0x350c2c2803d111e 0x151467f8a0309a6))) (q (q (w 0xbec3fd8801070a 0x375a3f7c8ab1242 0x5ec1ce81490042 0x19c6788b231402) (w 0x1f9c0f382fb19f2 0x220c38787970fde 0x1e9c3d887af0d4e 0x18c40b885c70f66)) (q (w 0x1c941cf47ef894e 0xd545f187f18d7a 0x350c5388c611127 0x1ebc44188ab0f2e) (w 0x15140f385c70f4e 0x1fbc3f9882d1066 0x4ec0d186310a52 0x14443f841a38fca)))) (q (q (q (w 0x38d2294c5790afa 0x224c2be47ef8b1a 0x1ebc3cb888314e2 0x1e9c45585451a86) (w 0x16f428147f18b8e 0x10644fe45038276 0x14d420c82e11542 0x68c5f4859d0bfe)) (q (w 0x1fb2281c50308b6 0x18c43f381e70fe2 0xc8409d87d70a06 0x2f3a09dc7e50346) (w 0x7f432241a38f4a 0x18340a786df0d2e 0x2afc68b45039c6a 0xf0468d8d148bff))) (q (q (w 0x29dc11b8a4f1a2e 0xaa4432883315be 0x248444187a910f2 0x5f2306c5c70f4e) (w 0x8435a47a58c76 0x2fe458782c30322 0x320445e850d0502 0x79453846b588b6)) (q (w 0x350c1838d5f1b7e 0x1e5c5678adf14da 0x1e9c3d789211156 0x1fc615582a50a8a) (w 0x35c1548c951b25 0x1e9c45587b30db6 0xc1c2c48ca89127 0xa9453688b30c22))))) (q (q (q (q (w 0x2c7465746118556 0x197426583fb07ea 0x1e9c49088830f66 0x357c0598d5a9153) (w 0x22cc66383070a06 0xa9424f860f14da 0x3444a745038556 0x24c42a98ea1163a)) (q (w 0x197430b8b171382 0x22ac49088830f66 0x2cc4ff490d8f4e 0x1ecc32e89c1121a) (w 0x20ca486c7a71156 0x2e5a491c63b1692 0x3a844918cf918de 0x1ecc32e86db03f2))) (q (q (w 0x1e9c44187a910f2 0x248e4d783250b8e 0x68e3d281a31021 0x18ec4d782a31246) (w 0x1e9c490849f1c6a 0x68a491c6f70b8e 0x1ecc36d89af1aea 0x1bdc491863b0b8e)) (q (w 0xd3413986f68347 0x2df445e87871012 0xc940d188570f4a 0x2c2a0d1c63b08b6) (w 0xfdc44e83c31d42 0x1934075872a84e7 0x1344183827301a2 0x1ecc32e86111152)))) (q (q (q (w 0x1e9c45589211106 0xa9424f85c71126 0x2cc35542738556 0x197428182730002) (w 0x1e9c49087a90f66 0x305a139c5c71126 0x171c486832588da 0x2d42139c27308b6)) (q (w 0x5f43ec450380c6 0x68c0b682730c76 0x19320bec7e30276 0x86c13480ad0166) (w 0x28b40fc82bd1d42 0x22cc1838d548347 0xf0c687427394da 0x19a605986688c23))) (q (q (w 0x1aae0fe80ad0131 0xc1c355866904e5 0x9ce24f8e351166 0x11a414e80c7122d) (w 0xbec67c8db68cd3 0x1ecc32e81a28d57 0x171c3d389211106 0x21e4334880c8347)) (q (w 0x1b7a37bc5c70f52 0x14941008d150856 0xb6437986410786 0x2c3c17d834f0042) (w 0x14345e7878d17f2 0x21e40b88c810c62 0x28b422d849f0f52 0x1e9c4908adf1106)))))) (q (q (q (q (q (w 0x19a440842d98b8e 0x1ea443c86f705b2 0x106456542d98b8e 0x16742ee860d1022) (w 0x68e0be81a305b2 0x9cc2a18bb70fb5 0x1e9c49087b30cba 0x5b431887870b8e)) (q (w 0x68c3f6845b0276 0x1f645ce87da84e7 0xb663f6845b117a 0x68e09d81a304e6) (w 0x1f6c5db8cb3011d 0xa041b682c303b2 0x18c445e878712fe 0x1ecc37785dd1902))) (q (q (w 0x1fb4139c45b0b8e 0x171c3d986db1aea 0x1ad21b6c1a302fa 0x28b43d488790dde) (w 0x2acc3d388831242 0x10ae2e387b30db6 0x20cc306c4191be5 0x329c2ff846d0856)) (q (w 0x220c3d986db01ae 0x10ae2e3845b0f4e 0x9cc4118cef1021 0x5b40d1836d0856) (w 0x68e3f1817d0276 0x224c0b687f10fcd 0x2c1446242738b8e 0x29b459e83070a52)))) (q (q (q (w 0x2b7c56783e11a86 0x5b413987e70a8a 0x224c3d787971156 0x9ce2e387a71242) (w 0xdb606a83071405 0x5f40d182730fc5 0x23042df417d8276 0x1af428c8a708347)) (q (w 0x53c6af869703ca 0x280c269803d029f 0x350c49082fb070a 0xaac15288ab0a8a) (w 0x1762139c5bf0f56 0x10ae2a289211156 0x183c1fd427384e6 0x1e9c6c988831406))) (q (q (w 0x360a28cc0d70b8e 0x280c05983c106fe 0x23f45168c03149e 0x33e417d892101ae) (w 0x14a62e387a71106 0x320431888ff0bb5 0x35722ecc45b10ca 0x33fc1b681e50b1a)) (q (w 0x2edc48a8543114e 0x22f43c382810fb6 0x1e5c32e845b0c62 0x248467c84a70f5e) (w 0x171c3d987a71106 0x17fe0fd890a8bb7 0x14a42ec85db0fd9 0x3062294c16d09e6))))) (q (q (q (q (w 0x10641708aa1074a 0x14a422d86310fba 0xe963f6817d0276 0xb2e1658063065d) (w 0x35743be82bb139d 0x29c215dc5ff0cda 0xaec0f28289013a 0x133c2c68585111e)) (q (w 0xaee2a285ff029e 0x86c28f82670d05 0xc0fe80ad013e 0x1644673409f8cba) (w 0xaec0c0c18103be 0xc041f8809f04cf 0x220c32e8a03119a 0x129c3d787971242))) (q (q (w 0x1ecc36d8c5b02da 0x22ac2a28d4306da 0x99a04fc5c70f4e 0x99e2a28d430602) (w 0x223c23882ab029d 0x13342c2858b134e 0x3442ff826709a6 0x15141b68d43013e)) (q (w 0x17ac1d28c5b0fce 0x5f427984a702da 0x1ecc32e86db0276 0x1e5c3d388ab1242) (w 0x191204fc5c70f5e 0x11d468a87510596 0x280c1fd83c106fe 0x248406b8a2d1806)))) (q (q (q (w 0x53e4418cf905f6 0x1ec438787a705b2 0x393c41942678b8e 0x4c43ec42bb900a) (w 0x99c27c82ba8597 0x2dfc402426788b6 0x13e440242bb98a6 0x1f9c13982bb018e)) (q (w 0x1e9c04f82671126 0x13cc22d816d0b8e 0x27e3f2813b02fa 0x2a74117413b8176) (w 0x99e53f86be82fb 0x99a139c1e71b59 0x69c09d426792a2 0x171a15dc13b018e))) (q (q (w 0xa7466d42d99b26 0x15521d2c13b08b6 0x315c337878f03ca 0x54414086970d3a) (w 0x7dc0ff81bd189a 0x8ec6a284710082 0xaa444c82d9047e 0x27c26180d7074a)) (q (w 0x1bbc15d816d0276 0x1e9c45587b30db6 0x16e46cb41518b8e 0x32243ed42d984a6) (w 0xaec09d8151053a 0xaee0ae82d882a3 0x54609d80c702a1 0x4ea16cc2eb0981))))))) (q (q (q (q (q (q (w 0x4e416c43a5853a 0x19c71f817a85b3 0x171c3d986a70fae 0xe946398ae90226) (w 0x54409d845b0b7a 0x13843ee813b018e 0x54426f809f02a2 0x2484355409f813e)) (q (w 0x203c3fe413b9106 0x2d2a0a8c63b013e 0x2724384873b150a 0x18ec22d841b0fc6) (w 0x27c0a887e900ce 0x203c28241518a0a 0x54442d83a58c72 0xe944174151813e))) (q (q (w 0x5463ec809f02a2 0x1e621d2c09f0fd1 0x106c19c8c0b0dca 0x29e20a8c151074a) (w 0x388c16186130502 0xe6c28685130d82 0x31842bc8d43073a 0x1ddc37787910fa2)) (q (w 0x15141f0877b1242 0x216c430886903ce 0x18c441788530ffa 0x116c0a886390c76) (w 0x302c05d4151813e 0x18e420d83390966 0x54604f87e902a2 0xe9623e84150805)))) (q (q (q (w 0x2442259c1e70af1 0x46c1668cfb0b1e 0x155649b85c08a53 0x16461e4840f0805) (w 0x10322ecc0cd01e5 0x25041ee45db8772 0x7fc4f085f48bff 0x19a60a08df68c1f)) (q (w 0x22ac3e38d710c25 0x86c45c86c50cba 0x148a341c5cf03f2 0x162c1fa469d86b2) (w 0x15e2355cb9906ea 0x2a9411e46b58a1e 0x7e405680b30cd2 0x24643a0871a8d7f))) (q (q (w 0x2ae2372c3bb0cfe 0x301c58746f78c62 0x1cae22784948e37 0x1a162c781fd0d09) (w 0x2c3a02ac05504a1 0xb34587474190f2 0x1e3671786128f0f 0x1e962518cd309b1)) (q (w 0x1eae20a847b1761 0x16dc20185a109b1 0x1ff6604895c8fe3 0xd32402c5b315d5) (w 0x11dc39548098762 0xe962d983a4901b 0xc7a407c00901c5 0xc1c457431f87fe))))) (q (q (q (q (w 0x48c25843ff829a 0xa341428d4a8247 0x16cc23e8e429023 0x1e1c39c886c90b7) (w 0x5bc25847398776 0x1f343e788790eea 0x127c707854513da 0xa3c396416f8a1e)) (q (w 0x224e2d283e88e5b 0x2a244cc0c717d5 0x2a61e8820f01be 0x227615485cf1b91) (w 0x2e9c3e08c071649 0x205c0b88814914f 0x1acc3c285269153 0x174c2e889e08a4f))) (q (q (w 0x22e614582c2915f 0x335a45ec1e71b95 0x162c6e648c18516 0x108c1fa48c58a52) (w 0xd5c33348cd8782 0x23f61ad8d688ccf 0x201245dc8bb08e5 0xaa46a2480588fa)) (q (w 0x242e0f3889c91ff 0x12b41f6843d0bf5 0x14d4260490d858a 0x248e2308c50922f) (w 0x24c60a682ff09a5 0x28da49bc3bf07b9 0x2e941ee494188b2 0x25fe1568b3c929f)))) (q (q (q (w 0x21d2462c0b71189 0x103243ac2c70a2a 0x2e3c26649a781c6 0x17bc3ce49af899e) (w 0x190c60145ef8b12 0x272623e89e48c87 0x15e24e7c3b10935 0x143c2a285cf0e5e)) (q (w 0xd8622d83608e5f 0x27f623b844d0929 0x22621ecc3d90bf5 0x262462b489988ba) (w 0x30aa4c4c5cf0552 0x110c32683c108de 0x1c7c05980b7015a 0x28de01c80f2945b))) (q (q (w 0x12ba536c40f06c1 0x10fc2fb491b9236 0xc8e19184ae94ef 0x2f2a43ac44110e9) (w 0x2d432648b5916a 0x1bfc4d74a79815e 0x2a160338d8094ff 0x261c14781211d69)) (q (w 0x2a8620d8928953b 0xeec25c89c51b99 0x12dc10b8b24938b 0x232443c888b1b9a) (w 0x151467f4ab9859a 0x13640ae850a957f 0xf046fe83f49597 0x2c1623d8c3a95c7)))))) (q (q (q (q (q (w 0xfe2585c4771875 0x10e41a64b498b0e 0x2d2e25183170b4e 0xb6457484db18b9) (w 0x2d462518c8b0272 0xfac2ce83cb1ced 0x20f411282210d5e 0x9ea357c1710176)) (q (w 0x1aba5bfcc9f079a 0x6343d28565162a 0x1abe2dc85e10bbe 0x4d435784bb184d) (w 0x4c6098825d0442 0x1caa12ec5e315e9 0x152c5bd46af8c62 0x16143b4472b9c82))) (q (q (w 0x2bd62f987698b0e 0x328a5c7c0ad0c89 0x125466c849b08f2 0x21fa5ccc41d0c66) (w 0x3712321c3bb0c86 0x2776482888b13ba 0x1e6620d8bbb0f31 0x232443c88c707b5)) (q (w 0x18c02e813a918f 0x2e765dc88328277 0x27e60a3849f13f1 0x27425d1c14713a5) (w 0xcc01749d183f2 0xce0f38174805f 0x29025d8c1e71171 0x1f0c10c8bb78b12)))) (q (q (q (w 0x2fe43b7876b0cba 0xc5c50d476f8a1e 0xbbc1f24a1b8b6e 0x2f3e22c8ce29777) (w 0x2f8e05080a3020d 0x19a2218c43101fd 0xde46bd4c07850e 0x302e0fc88c09813)) (q (w 0xb72615c4190925 0x13f41b04c4d86a2 0xa042c5891a98a3 0x232443c8dbd07be) (w 0x1d8e1cd87629237 0x1242636c47718d9 0xf9a637c3a70c7a 0x1174615445588aa))) (q (q (w 0xf3406083e69857 0x64c0c8821e98e7 0xd24230807a9903 0x75e0eb808680f7) (w 0x1e1a5f9cbf31551 0x2882644c7c10bf2 0x162c44d4a218c66 0x278c3e085f9095e)) (q (w 0x1da444d4c8b8b9e 0xa141468e3c8ed3 0x79c472889d0a96 0x152c71e489b8552) (w 0x29fe53f86ac992b 0x1b6c0a38ad317e5 0x2a0a3bdcaa90ef6 0x2382541c2a9028e))))) (q (q (q (q (w 0x29b2569c6db0eea 0x1c2c6fc4a6d8c72 0x2fce65d84968e17 0x144c538819117f1) (w 0x17e419188b28a27 0x127c3dd87c11242 0x17e618d8bf68647 0x19a2587c50f161d)) (q (w 0x2b4c3e74bf783fe 0x15fa569c6130faa 0x44c55b4ca383c6 0x2e7c62f831c9953) (w 0x317e2aa8972973f 0x191a0ebc39503ad 0x2202657c06300ba 0xe2c1c388819122))) (q (q (w 0x24844558a349977 0x24bc4a74a358a8a 0x253e00f8a8c925f 0x2bda37bc47d0ded) (w 0x2bde2ae84830b66 0xc32590cb210c29 0x32fe19583330076 0x331e05a8a9907b5)) (q (w 0x932610c31b1841 0x83e2dd820f01be 0x36a23a0c7410f25 0x2840074cd39b3e) (w 0x12da618cc3f1862 0x117424944b7832e 0x2dce2f18b72987f 0xdba175c2eb163d)))) (q (q (q (w 0x2df2295cb150a56 0x7544a54b1f8c5e 0x9c62ee862504e2 0x104c6088c3116c9) (w 0x222c592494b8792 0x7542b54b7d90f2 0x15143a085788ad7 0xb41b482ec8e83)) (q (w 0x143c4b38dcc805b 0x259e43c88c9059a 0x15e40de839b0ced 0x30c60f38a011be2) (w 0x11c4711835b0d81 0x2dec30985f50bee 0x197445587c71a86 0x2e3a66bc5cf0d8a))) (q (q (w 0xdcc3554b8f8166 0x26142c4872c8d57 0x1ea444587b30cba 0x5e42a18d7699b7) (w 0x1482671c1e718c2 0x92a290c66d0efa 0xd04222424b88ba 0x75412844458896)) (q (w 0x33be09c800e8897 0x2cc60338b310b89 0x1f9a112c2250151 0xf3c4bb4cfb89b6) (w 0xd34174891692ef 0x391c38b49178272 0x2cc44008caf0c2a 0x2324197832b0736)))))))) (q (q (q (q (q (q (w 0x1c3c3d388ab0f52 0x2d3a680c5c70f62 0x185472088bb1c3a 0x34043f9883303ce) (w 0x1ebc46488ab0f2e 0x1fa42e387a90f4e 0x24204ac095058a 0x6340e987f38762)) (q (w 0x25426081351206 0x1cc15085cd04f2 0x169c683834f0a6a 0x37c1e8834d18ea) (w 0x17ac4bb8917001e 0x137c10384a30b72 0x135c17a84e109ba 0x33ec1f783170636))) (q (q (w 0x9e609a8a50812b 0x169c07c85e9122a 0xf4405e865318ea 0x81c25185b901be) (w 0x13041b588948a6b 0x3c09c82e90186 0x135c25180790a6a 0x14d604a83490636)) (q (w 0x26f40188c5d0981 0x83c715813914ce 0x136c10384a30b72 0x10bc08449bd89ae) (w 0xb401885a70872 0x4e41a684c1079e 0x137c10384a30b72 0x1302016c535062e)))) (q (q (q (w 0xbb41e88b4b044a 0x128c2dc802d001e 0x26f418d84df040e 0x8ba016c0950a6a) (w 0x12ec62e803197f6 0x136c1038535005a 0x3132016c0950636 0x840cb812b0e96)) (q (w 0x1c3c1618dad1646 0x1ecc3d886ef0d4e 0xa840f38b310b8e 0x81c10880df18ea) (w 0x65c6d9883e812b 0x348c210812b122e 0x1bec37886bb0d26 0x31341ce839b0de6))) (q (q (w 0x28046d68b230af2 0x222c38787970a1a 0x1ec43d784c10d4e 0x171c16287b30f52) (w 0x130c25381e71662 0x4e400882110946 0x209441e8095001e 0xc5c67d802d0fea)) (q (w 0x137426f84a70636 0x4626b82f509c2 0x1aec5ec83c107f1 0xe741cd86f30df6) (w 0x36b45918021189a 0x1ec435388830e1e 0x2cc42e387b30f4e 0x20d417a802d83ce))))) (q (q (q (q (w 0x129c3fa8825107a 0x4427084dd09be 0x1ecc3538dac812b 0x6c2e387f7104e) (w 0x89626e87e88257 0x894176c01b0fc1 0x209a04ac011012a 0x135e3fb88491662)) (q (w 0x20ec423801b10c1 0x137426d8011012a 0x1f5c01687dc8023 0x137426f84a70fd2) (w 0x441ea82f509c2 0x11741f5402d99f6 0x8ba04ac22f097a 0xf456c44bd818e))) (q (q (w 0x15e40de8155000a 0x1bec28686950ce6 0x8462684c10de6 0x28046d68b230226) (w 0x1a04353870f0f2e 0x171c3d987b10f5e 0x135c0f38067058a 0xb43fb8849104e)) (q (w 0x128c26184a70466 0x138426e84df0422 0x33ec00883d505ea 0x10bc1b5834c805b) (w 0xfaa217c2eb05b2 0x327c5a582e508ce 0x169c217800f01be 0xc6c18b83c916e2)))) (q (q (q (w 0x128c2dc8011005a 0x103c50f4011840e 0xdac62e402d8022 0x4e416c822f0bfa) (w 0x186c2b542eb85d6 0x103426c8c750722 0xdae2dc80e102ca 0x3a175c0c905d5)) (q (w 0x169c1b582eb005a 0x81c25185b90792 0x8ba016c01109b6 0x112a175c1350536) (w 0x16e40c687a502c2 0x9e41b5c011040e 0x16e4060820716fe 0x29a43d2442f8946))) (q (q (w 0x23c44da8275031a 0x277c0608011040e 0x20b2225c4a30b72 0x363c1cc8c611be2) (w 0x18fc21983eb058a 0x3041e685e916ea 0x1e5c3d8870f04ea 0x8341a644d78f5e)) (q (w 0x1f5a29ac5df041b 0x159429a8b2709ae 0x13642a1818d142a 0x138421780110486) (w 0x9d426f84db09ba 0x88425185b913be 0x6a404544d78896 0x2c03984d70342)))))) (q (q (q (q (q (w 0x112c12184d903ae 0x3400884a30b72 0x25426f84e1085e 0x30606083cd040e) (w 0x9e20d0c5e51429 0x1c3c14f41a9840e 0xb142e387b11b1e 0x17a45ba843307d6)) (q (w 0x81c2d384e109be 0x136c31f85b90946 0x9d404a427989ba 0x169c00881a104f2) (w 0x2562dc84a3040e 0x1e9413a8cef045d 0x6a404a84d502ca 0x81c2d380c10022))) (q (q (w 0xfaa04ac5b90946 0x159458a834d08ca 0x178417587a5031a 0x169c00880950bbe) (w 0x8942dc84a3040e 0x31745d68c8e812b 0x2c5411084c1041a 0x9cc3ee41a98796)) (q (w 0x1ecc35387d70fce 0x8bc08982250b8e 0x63453485650352 0x128c2dc87a506d6) (w 0x136c27084df040e 0x182a04ac0950022 0x19c0f38ab70226 0x6a63eb87e70fba)))) (q (q (q (w 0x138426d84df040e 0x83611280950316 0x8863fb8983108d 0x834139c1351955) (w 0x83606384a305ca 0x15aa13ac9150ad5 0x363a12ec34d04ba 0x213404f82798c7e)) (q (w 0x1a640aa8220853f 0x211c1b180670302 0x9e404f87f7104e 0x2ff46f686130baa) (w 0x1a9c4558797053e 0x171c3d987a70f5e 0x4c44a884bc82ab 0x212400882070416))) (q (q (w 0x55413c84dd005a 0xdc41c885610716 0x8cc15081d504ba 0x138410384c3094e) (w 0x150c01a820d09b6 0x128c2dc816509b2 0x137c26e802d0022 0x6a40338c2e805b)) (q (w 0x1ecc34087d70fba 0x252098c7e90b8e 0x4c40c3818b018e 0x137c26e84e109b6) (w 0x5940168251019a 0x252016c2070b72 0x2d441178537052a 0x3c064813905b2))))) (q (q (q (w 0x81c251820d005a 0x2982016c0c109ba 0x34bc2f4409581c2 0x2a42d3827b0872) (w 0x7544d140a987a2 0x4fc11784d904a2 0x2a40958a010226 0x1a9c0f382070b72)) (q (w 0x1f82054c5bf0f66 0x128c00d80a901be 0x33ec00884e109be 0x3c070812a8153) (w 0x81c1168a670226 0x4ae07087e08183 0x4e426081d70051 0xe64286812b001e))) (q (q (w 0x13642a18c610af2 0x128c2dc80c10486 0x79c00d801109be 0x33ec2df87af0f2e) (w 0x942060c0a909c2 0x4fc3ab84d904ea 0x5ec0ba800f00b2 0x16e40898139026a)) (w 0x4426d82070946 0x257 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(8,1040457421360128181),(13,8120885333),(17,114361021612165),(18,846777897163235461),(20,114362430898309),(21,125355601207437),(22,1040457422299652277),(23,990910679572848773),(24,846776247694688390),(25,1333127614860410916),(42,74356280566225577106915463),(47,10920801280799883444231),(52,11342110805),(61,112709875155077),(63,1139537711398051893),(74,8523364137141049639047),(75,762659319474357768217977749508),(76,1387143323403567124),(77,155037179535383),(78,11363685274753373192237),(79,139102516093015),(84,343043011959809200616876913888081140588585),(93,139103724535895),(96,343043011959809200616987598856123025268777),(108,1396163717401862163),(115,14362787991),(116,1121500773102297223),(130,995409876858552456),(145,13134568224772871004165),(149,49186121647692183860724859328505708585),(151,846777897163497605),(153,101167217877125),(157,1022569605905532875518377263113),(167,124833692506832999490854967),(168,9335079439123485098071),(169,107605761594955099728412677),(172,51509349549918677013035279974718914564),(179,105014636109975),(183,38388006967746293205286953),(184,16979255381),(185,115463779539564123392483348),(190,594282856124428834031961260180),(191,92914571714612),(194,220455974060076),(206,1000371018179327176932072497205),(207,1080961229026295973),(208,77078282306413384107917478),(209,455617247499285302854078414935),(210,13825794191),(211,1139536062198382740),(213,1540300897656692758),(214,945894393560868001294238335014),(216,9224371956932157210771),(218,13209264929289064030255),(221,1396146124410445839),(223,8117540287063462060180),(225,8855373998672353263752),(230,9076626847213997645974),(235,16040190086),(245,1085481871150792844),(257,16711491684),(258,63478060952964682481458105457817665596),(261,139102516609205),(263,968375087236694163),(265,1026935627428962436),(274,15504023672),(275,6896242120141338596751410060214278),(282,130881457555906122228359190),(290,8855473099851636269140),(291,1720444884832100399),(293,17181614281),(295,9076653869361651949718),(307,9445872497403442348197),(308,222105577119788),(309,1153054010657964239),(310,1031427681043259561),(311,126035017979635242799349786),(312,9445881522749001416924),(313,8449626711987857039533),(318,9445881518899099820187),(328,4575067281746565644332),(331,6003845798770920023015486570676228),(344,4648863265240792809516),(349,1040435979809628329),(357,125905424130100),(360,178676478173188),(362,14093884496544566591535),(369,990910679573143685),(374,14362288213),(376,1026937276696404133),(385,2250741493062791380996),(399,8486479664990051819654),(401,115154243088435036375621705),(402,139104395952223),(412,139104932765880),(418,224306412503116),(430,126941195970631135958433804),(432,77380587588826833606058184),(433,8032745365302539670057424236527657),(434,1153060606586691772),(435,224857711657009),(437,69823915529300741966889110),(438,1860047126156468231),(446,6287861431433450082987026082316294),(448,886453927976558133305177079814),(449,68629144009654251201440942259461283910),(450,15237582624165011775561),(454,9076770979996205965462),(466,1148536116573970630),(473,9445818455310043095241),(482,7261835529744121302002566739337220),(483,14757823148216879308818),(489,1126021967399051411),(492,114852565035843692616187925),(496,108203546837467422882717769),(500,972894631594926228),(510,12618469214426065682454),(511,56630687752199),(514,999917878962077846),(517,118211393167510),(531,1810556),(533,124826276857168573095288894),(536,121508518387858),(538,122608030015634),(541,1148538865957093530),(546,191323345494100),(548,6004321182253595136336352428212229),(554,986407079945846932),(578,633902075021209525613533724878),(592,222108194734179),(596,222105442885678),(597,14315123807345938309124),(601,1657386792662171689),(602,111230510583068041811722301),(603,13134568224770857869357),(604,10330568534580795875348),(607,16711884872),(610,14094753694022032130095),(641,1477236208014245893),(649,111234310058345647269781549),(652,4686017986907825815607),(655,762659319474213650280250245124),(656,37480832969673354212917292),(658,1540282755446136851),(659,37480722248663321169739820),(660,30528992889953937791459348),(661,4888627757517009094939016997478540),(669,9445872497405053059246),(670,1153042465517404361),(682,3121273),(684,38085258954455229361668140),(693,1144046262788145343),(701,911213333594141958286417928200),(704,1153054011664597208),(712,1108007568553976006),(716,9445881522747390468275),(721,12101428946259380060168),(748,153941761490952),(749,9076798001593164415059),(755,9076816018191838306482),(759,4612240027708249514004),(764,8523368657785120546951),(767,102770058275970783923052564),(774,122060556378313),(775,63140865403075485482535976146993307694),(776,188022797295635),(787,1153061708313116862),(788,12617964804669790674951),(790,155037515333659),(800,213856219611140),(801,3210116313280722427957),(802,216055242866692),(803,218254266122244),(804,4612100396326377136148),(805,124824616366432827151122451),(806,222652312633348),(807,3318039),(808,224851335888900),(809,7748447747163028619411),(810,15385147558008749203476),(811,13909259409475521249300),(812,1657386790648389669),(813,31131979875570177766735876),(814,3547445),(815,31133049957880831081103380),(816,2656511300495478931460),(817,17114833070),(818,1720444885033271343),(819,1477231810236194886),(820,17531453724441157293981700),(821,129660319644891343849947155),(822,213858904293420),(823,216057927548972),(824,1032519373351505834276999733268),(826,3173083187703512612868),(827,3320765255823988736044),(831,3514649),(832,3547417),(833,314474553079592963810383011860),(834,8458012418422933911043585872134150),(836,3318043),(837,3350811),(839,3252517),(841,3350821),(842,3186983),(844,3252519),(846,13429734148748914237484),(849,3449129),(850,3481897),(851,3547433),(852,128452426897000134244352014),(853,13209409044479287631951),(854,217707194990636),(855,1148557008100352216),(856,222105241501740),(857,224854020571180),(858,13577366650333441073200),(859,117657878831238),(860,732948758531360015135107252228),(861,213861052039244),(862,216060075294796),(863,983018085083682111700768989205),(864,222657145061452),(865,126045163959114853190877234),(867,13422108681),(868,68725651447861),(871,4169459600602734051369),(872,2548009),(874,1400689311288770615),(876,11437553313092724973609),(877,3547447),(878,224307217989731),(879,1878068121400131634),(880,13208332681418425950249),(881,9408947493957323702462),(882,15827698275144519827476),(885,2629753),(887,3547457),(890,3252549),(891,9408979020254428192974),(892,3318085),(895,3252551),(896,3285319),(897,3318087),(901,1481746407060275241),(902,3481929),(903,3514697),(904,1148557009711145189),(905,1950128461331210262),(906,34156250045217882449068076),(907,217709342736460),(908,15052948535947314143303),(909,544994935452770372),(910,3318097),(911,3318109),(912,3318111),(913,504452641725202508),(915,102763269865144461029916692),(917,115465993148861216151167024),(918,11363757328498919055401),(919,38388006967746293205008432),(920,8855464086055177527368),(922,4685981931720245878804),(924,32644797613789417134792777),(926,3449175),(928,38387564223370526038982704),(931,13134969048988199067689),(933,2662693),(934,15385039458423552778281),(940,762589200042650530362150666244),(942,762589200042650530363560067078),(943,68915560935102388437680265),(944,4612194980714644938793),(945,4575301488171192819785),(947,15385071001765033975876),(948,37782916814591228576940105),(949,3481957),(951,37783101291044111051563044),(952,38388006967746293205008422),(954,3449191),(955,3481959),(956,3320796782122099712006),(957,38387453520386983515840553),(959,572025878461734967),(963,13134568225872584286281),(966,115465624213971494951698470),(971,3481969),(972,9445872513350320693396),(973,1860053722890649650),(974,544968543817842708),(975,544968543952085012),(976,1040432131384615062),(977,970653193461077826065112825862),(981,140751918457033),(982,77380661434359819607163062),(986,14647106647829904506884),(987,119998505593084561550655492),(988,7261357683377394186456379252948996),(990,10920927395334150496294),(991,1148550410896343247),(996,1724940787072729168),(997,4685981958111276752969),(1001,16711491656),(1015,1612345295675744303),(1016,71939609662750368669941926),(1017,112711754170504),(1022,1697891148070559782),(1025,1387141674538803220),(1026,140204713033943),(1027,1121523313224892596),(1028,14631444686),(1029,11437373169107428777991),(1030,1153060607526371543),(1031,100065692762245),(1032,38388006886672702141603886),(1069,140204712845502),(1078,12618036868861838114889),(1079,1720444885033271358),(1080,1540282755446382614),(1081,95118830026900),(1082,114860497212371975625351241),(1083,1720444882952806462),(1084,3416421),(1085,34156213174253781957345348),(1086,1387155418501308469),(1087,1387155418501275701),(1088,633902377916765230322947842246),(1089,3383639),(1090,26297162171447533185196040),(1091,108210298300744259275636758),(1092,3383607),(1093,3416445),(1094,11437553339481138307113),(1095,14093884496544566927422),(1096,1153061708313116883),(1097,972894631259168916),(1098,990911774722244748),(1099,2810137),(1100,14430150837),(1101,2576175538829464554207687490256937),(1102,38388006967745190941876272),(1103,140202699505868),(1104,17114587340),(1105,77380587570808037050065044),(1106,1396149973036736534),(1107,4612231013362706186300),(1108,1139528367697477686),(1109,3383679),(1110,3137917),(1111,4612240023311276949550),(1112,38388006967749042118557776),(1113,1612349146651205702),(1114,4686017992406457892926),(1115,31133566511758590756855830),(1116,1441220604396478512),(1117,427891448395448396),(1118,38388006967746290587762729),(1119,1544781406935744532),(1120,563016477431971876),(1121,1391681012522254396),(1122,12544240880419003080745),(1123,126034243351505880654315556),(1124,3416405),(1125,314473646385412919117069566022),(1126,1540282205959020614),(1127,9408699765738161119380),(1128,972894631594926281),(1129,9408979020803646873781),(1130,1148536115969572999),(1131,1720444884831944759),(1132,3137857),(1133,2875675),(1134,8412562077158187901096),(1135,1112492474403037332),(1136,108210298332287599078989862),(1137,1387138925356941332),(1138,38388006967750141495722032),(1139,3023207),(1140,9445872508951536042172),(1141,140754200223928),(1142,1153058408301519029),(1143,103366442524819),(1145,93698687811147172499873813),(1146,2531449),(1147,544965795038658580),(1148,990910679707459732),(1149,105015105650824),(1150,490943492714561614),(1151,14093884495994609393686),(1152,1139529467276443796),(1153,105015844151461),(1154,3416373),(1155,1153060609002676412),(1156,1153060609606852813),(1157,38388006967745190941876265),(1158,7707850503865366739109016880250917),(1159,2924885),(1160,30528992889958886600376340),(1161,125743375140492324460707844),(1162,140200551833772),(1163,76473007717344430653874309),(1164,3514709),(1165,8458398706495535794414775813185556),(1166,3449209),(1167,140753663394008),(1168,3383655),(1169,122060287877321),(1170,139102919516314),(1171,15384967400829514850324),(1172,140204444418232),(1173,140754468667600),(1174,17114833077),(1175,4612231004565539356692),(1176,13208364209364797939719),(1177,7932928714643804045462),(1178,37783433354932895502188564),(1179,1531274456545263635),(1180,972894631259349140),(1181,3121463),(1182,1396185707164614694),(1183,2531625),(1184,1153040266158514377),(1185,201766424133708),(1186,33854018585810625662386222),(1187,1661872247864344617),(1188,3449161),(1189,1121518367771648213),(1190,564567156693426008650593665172),(1191,30226466255621554296102933),(1192,139100905971886),(1193,1387141674270367780),(1194,178676679950412),(1195,1603349094557589540),(1196,828762948898160788),(1197,2793801),(1198,1396149973036736550),(1199,114362967769224),(1200,16980091054),(1201,1121500773102297238),(1202,13134545706772720951337),(1203,126035128889805807785943060),(1204,3121495),(1205,169876023050248),(1206,10920927384338698674214),(1207,9408965508355497320620),(1208,1139511873076895877),(1209,1711437685778645084),(1210,1396185707164639270),(1211,9335160511064878801074),(1212,1387177410411552821),(1213,1387177408264028180),(1214,8855464076159572877366),(1215,1720444884026351671),(1216,140204578291884),(1218,1711436586065731629),(1219,14020088513050473570349),(1220,945901049773382152848377610295),(1221,12544240884268099321929),(1222,1477220814650114089),(1223,8412616117598292582454),(1224,14020088513049064480837),(1225,59153161108548706944126578513578147876),(1226,846777897297813668),(1227,1387155418165714980),(1228,16643711061),(1229,1711498158918287452),(1230,1121496924677243028),(1231,13208377720165357772847),(1232,1603349094557589572),(1233,12685058222),(1234,12101519022650443767878),(1235,609133602644441523650286469254),(1236,12819284141),(1237,1130507972356915350),(1238,32644723813294625893433412),(1239,886463599641378489965073776712),(1240,544979540276461636),(1241,1121499673590669445),(1242,828761849185280148),(1243,1387155418031472676),(1244,1481731012152557588),(1245,1121499673590669476),(1247,1531332180906229780),(1248,1720444882952634419),(1249,314470926228392185669124931588),(1250,30528587061584316315541524),(1251,1265559329550417942),(1252,1148553159339843734),(1253,69292256807205571728195901653097193508),(1254,1950105371452784676),(1255,140752254075085),(1256,26296830048980065459666964),(1257,1396146124611698710),(1258,972894631594459229),(1259,103374594950219899986845703),(1260,1711436586065690677),(1261,10920927384338228887560),(1262,126035128835757662777286697),(1264,37783101318059662709833774),(1265,14020088513050473963612),(1266,1108007568553975958),(1267,631423777755100320911433457798),(1268,33854018585804027250196524),(1269,125352715100269),(1270,38388006967749042118574128),(1271,1720444885033271351),(1272,140752388227165),(1273,76473819383089774087209160),(1274,1715922041267961924),(1275,1810638),(1276,32644797613767974040444964),(1277,31133566489239492302766102),(1278,1153041915627364565),(1279,11363649242107861958661),(1280,1333105625097642022),(1281,15237506057473788264470),(1282,77380587498748243787415740),(1283,1657386792527724605),(1284,38388006967750141026107440),(1285,13245334269153927553118),(1286,1153058410315030712),(1287,1144046259566682280),(1288,17047216301),(1289,14362534021),(1290,77077544414117043620905126),(1291,3121509),(1292,69292256512535942771689632878729437190),(1293,1040450275608510671),(1294,1108005919353659590),(1295,972895730301067411),(1296,9408961000907579482319),(1297,1153054010255270095),(1298,9076694401758298259591),(1299,846777897162416149),(1300,16712081480),(1301,38387490413869084560539692),(1302,1002834799664626950784156082197),(1303,13577312605485356417069),(1304,34156213174254881468710950),(1305,31133234447846165530722324),(1306,15237582624166085443646),(1307,1261029337617039367),(1308,1153060607324954825),(1309,846844688952788766475017158663),(1310,140751985574093),(1311,140752186966231),(1312,14020088513050473963580),(1313,140752254074961),(1314,1657386792527716400),(1315,8523251547150365376687),(1316,563017031751532604),(1317,572025880273715260),(1318,3088727),(1319,4464575988282216226838),(1321,572025880273731646),(1322,1035945576267300947),(1323,8855401035659521876039),(1324,77380661366797577248817318),(1325,1022420481855627428),(1326,1153060607324954812),(1327,986407080079966358),(1328,8523224525002509566087),(1329,110512730914952),(1330,76775977050998992453042326),(1331,8449437547608159715461),(1333,9445872501801690243240),(1334,76473745650163271981506760),(1335,14905230449475850674213),(1336,13577375657532561612848),(1337,9408668240540769550486),(1338,1612345298226036774),(1339,14020088513048997437500),(1340,222656809050118),(1341,76775866172376166591283348),(1342,1711437685778513980),(1343,59485184131476656944752196224475840556),(1344,96768231571591),(1345,4685981958111276490793),(1346,10330559527381406916630),(1347,77380587539282839859822805),(1348,1720444885033402430),(1349,77380661402831873436532908),(1350,30226466255621554296102916),(1351,309519165997544756919897989124),(1352,1130533264211607716),(1353,6247616059698279057990599152410644),(1354,68916889132204192324452500),(1355,15385147566807594008612),(1356,3136320334185749331972),(1357,127008291610825),(1358,114859316620751259287593005),(1359,1148538315932745878),(1360,140204444393656),(1361,1333157302144147492),(1362,218256749289476),(1363,4464575966839457521686),(1364,13208364209366676987945),(1365,1603338098971279396),(1366,1396149973036711957),(1367,37480722248671019093557292),(1368,15237573608719084118071),(1369,170428463505427),(1370,544961945942671368),(1371,544961945942654984),(1372,1032479775680821736645954445365),(1373,945824577910272770929064509484),(1374,8043627195131824849036),(1375,108203546837467422681391177),(1376,10920688686960707035143),(1377,846776247694557221),(1378,117107988676740),(1379,13208332683067693391913),(1380,990910679573217461),(1381,41211057936378048837614619307072340151),(1382,8117540287063797440645),(1383,13208440776058035019846),(1384,111225344823614089892069413),(1385,38387896273771049448300582),(1386,12101519022650443767849),(1387,4464607518425262399510),(1389,14020097521898996146236),(1390,940910600596194861120471334972),(1391,13208377720165559361615),(1392,1711436584052031547),(1393,114860570999345522087223366),(1394,9408965508355497582782),(1395,1720444884831576111),(1396,9150431836806961201300),(1397,1148557009711120606),(1398,191323345494095),(1399,1040453574143418569),(1400,1080962874132307989),(1401,178671847522308),(1402,114852565035852490252918857),(1403,1148557009375387855),(1404,13909417045359224873001),(1405,118209782145156),(1406,1878069770868924493),(1407,208915598639163),(1408,14021128846212858519629),(1409,1612345298024325127),(1410,9076770979996205965447),(1411,4612231016111485501508),(1412,544994935452770340),(1413,9076784491345179459719),(1414,1396220891536703526),(1415,13134644792563942072388),(1416,1603336998922854436),(1417,33853944789819433645621292),(1418,1031444175731146949),(1419,210015244501051),(1420,10847144912193109417993),(1421,1711436586065633325),(1422,1612345298225651719),(1423,1148557009375371469),(1424,945896811412547764048678862926),(1425,1477224663142154281),(1426,114861087508179586625601596),(1428,107599010086635118155767844),(1429,74357461157846294518423702),(1430,1333088032240345093),(1431,1333121018260430853),(1432,544975691784421417),(1433,544979540276445192),(1434,1607818055877165076),(1435,972895727079120967),(1436,139104932782264),(1437,1878056575655616589),(1438,1720444884026376251),(1439,1148557009711145167),(1440,544996034964398118),(1441,14021056788617746849869),(1442,9445881521099398504667),(1443,11474325221644538396692),(1444,1540298698364862486),(1446,7969961829224622252167),(1447,1531274456948449348),(1449,4612235513113841639501),(1450,13208332683068297371689),(1451,463918595073040425),(1452,68916741670855888258367620),(1453,8412688192242479177875),(1454,75264044833085625088704680),(1455,74357129233564152391712914),(1456,11363433067675876753413),(1457,9445881522747994513591),(1458,1121517267924459668),(1459,1130504673687797908),(1460,9076798001593969074199),(1461,981902929958609095),(1462,68915708509054978114142356),(1463,4685743240939995267094),(1464,117110136283270),(1465,633902378211994207992644591822),(1467,115154353777909426801123369),(1468,8191327264457543311495),(1469,1720444885033402462),(1470,15385147566807593812028),(1472,959367887847833774),(1473,15053002578593220976646),(1474,4685981949314176983048),(1475,13208332681420103868489),(1476,13134644785966536564809),(1477,15385134050510751096882),(1478,42540427879314188609704111068891488405),(1479,216057591799814),(1480,277331515718200808123054522372),(1481,139104261497021),(1482,1396172513025081391),(1483,6287802010311564371225781291073540),(1484,140204444451017),(1485,59485508672314747789346716269643661385),(1486,76774168810668620150923305),(1487,5172623584951930333818784113606856),(1488,881501563282706316697627066372),(1489,11437445226701668032534),(1490,563016480049487932),(1491,3448953),(1492,121510330745036),(1493,14832804046),(1494,119859250946199),(1495,544758000001881679439592751252),(1496,11806479219254102499369),(1497,1153061706836598985),(1498,140204713042111),(1499,14020088508101865996339),(1500,463918595274367017),(1501,564567156804165031984178462852),(1502,9445872513900143747292),(1503,3407993),(1504,114861087508182335404671029),(1505,12101519022649973981192),(1506,1603411766250586180),(1507,139102651064453),(1508,13208377720165357969481),(1509,14093884491596093440062),(1510,108313439436965),(1511,1153054010255253709),(1512,68915560935102388437680260),(1513,9076770979996407218326),(1514,141304357945456),(1515,14093884491595489370191),(1516,224855966539780),(1517,846779399948766841137961443332),(1518,16711999560),(1519,940942028867029695485570678852),(1520,812186592452325406393152118854),(1521,103364227653772),(1522,77380661294714143680905388),(1523,139100570427539),(1524,1031445275242807497),(1525,120960709206164),(1526,1035925232349929606),(1527,314470925933311839435676106760),(1528,1153060608667197628),(1529,77379443746523544093139004),(1530,38387933023129165116063788),(1531,16624611785777595736539140),(1532,1603340847884836900),(1533,12147925126),(1534,572025880273862718),(1535,1153054010657923273),(1536,1531276106215890964),(1537,1540278906820018231),(1538,10847144917140509089798),(1539,2535452245765937192140834678652932),(1540,30831113686912801507434502),(1541,563016477566214180),(1542,1387141674270367764),(1543,563012082606710825),(1544,990910679573217413),(1545,9445818455310043111625),(1546,140753663410396),(1547,139104395968732),(1548,77380587539281740146843854),(1549,3539065),(1550,120960709157065),(1551,1153061708514320574),(1552,8523368657784918950023),(1553,77078097838972647616594086),(1554,93091014622874453569339398),(1555,1139548160517644476),(1556,140204712976591),(1557,122060086575305),(1558,139105000169653),(1559,153941627289608),(1560,4103783616178762953055988166668384165341528105),(1561,36875853429412795251048468),(1562,1612420065151172678),(1563,1544801748974714930),(1564,1720444884832075831),(1565,9076798002144061571207),(1566,1080994217999245484),(1567,122060287942864),(1568,1396185707164614678),(1569,1396185707164639254),(1570,9335137999112780685444),(1571,633902378359608698477062373582),(1572,15385071001762416369684),(1573,1616862088905768998),(1574,11953940565911451246596),(1575,1130525566757953671),(1576,633901773859710814227600572585),(1577,1031445275242733716),(1578,77380144857966262831538351),(1579,1441221703773904944),(1580,110016271317446433922424869),(1581,1396185709312139317),(1583,572025880273846364),(1584,1657386792661942313),(1585,1711436585126035509),(1586,139104396026037),(1587,103364428988549),(1588,1117019166727536681),(1589,4990042282019735149658621567631494),(1590,1108005919353659542),(1591,9187564038278109397199),(1592,140743864459345),(1593,990910679572979859),(1594,7932955736241568268438),(1595,1148557009375502556),(1596,13503584177088541343783),(1597,119860794851527),(1598,126035018141776923609833493),(1599,1153061706836607183),(1600,1387137825576951828),(1601,77380587588826833874542796),(1602,30829748465705265861550086),(1603,140752254009439),(1604,14056905429558061867081),(1605,2576175538829722844657366747127876),(1606,1860038328989442086),(1607,13758578836),(1608,8523251547150365376678),(1609,7261914757906635710466344683380773),(1610,2576175538829833489089161882615852),(1611,38386715538020300621275180),(1612,886453927976544622506294968326),(1613,940933566386332928225162371142),(1614,14315123785353289572356),(1616,112713163833498),(1617,13577312604387119833129),(1618,14631444681),(1619,1860038328989499447),(1620,743160462191173640),(1622,124808865620169),(1623,218257957208073),(1624,15385147558008279416877),(1625,131957436235919),(1626,13909236889828251287559),(1627,139102718173331),(1628,140204444295352),(1629,77380661294731738014687439),(1630,13134536697925339783204),(1631,812187196989031197201966637124),(1632,950360688592978068),(1633,224853684822022),(1634,136351858475049),(1635,841827035144207538489986818054),(1636,12101555048698482335814),(1637,9261373532570748764310),(1638,140204444410040),(1639,16980279383),(1640,93091900287288364071419924),(1641,59152694578453411121672414852381188100),(1642,1153060607592603709),(1643,93394205601235258371964972),(1644,140752254075087),(1645,13909408043656387338281),(1646,1153054010523689161),(1647,1153061707105108183),(1648,139102651064468),(1649,61150492008485134181330549415197614088),(1650,1333099027558088740),(1651,1657394489444892719),(1652,77380587588826833874288788),(1653,544982288719904821),(1654,140203907596508),(1656,12101528030948740333609),(1657,11363649242107862130708),(1658,504452641725202501),(1659,188022327394323),(1660,1540287703248609299),(1661,15504023664),(1662,1261048029314711559),(1663,13208364209366475923529),(1666,1261055728110698504),(1668,139103053758670),(1669,16980353230),(1670,544989986912116756),(1674,567505785891438668),(1675,12618036865013211799574),(1676,13134590742771008118852),(1679,1396163716931960851),(1680,15385147574503101579341),(1683,1153061707239112815),(1684,940942028867029695485570416676),(1685,56494725401866776300593047678365106182),(1687,1148536116573946006),(1688,140753663410381),(1689,1657386790648406055),(1690,139102651064516),(1694,1711436586065559597),(1695,999917878961823879),(1698,115457101791187840623108118),(1700,12544168821175965876229),(1701,38386900045993434027507756),(1702,209461126332464),(1703,1786065),(1704,13909331475868269846596),(1705,30829305680793252013326340),(1707,8412679160296561352741),(1709,1387164214124453908),(1710,6247229764068414440926157362839558),(1711,17531416839961858464342022),(1712,14093884489945752133694),(1716,418884249006489676),(1717,13909417055807471452239),(1718,12618144951404268740681),(1721,27203967239142594794635270),(1722,1396163717401862197),(1724,10920927384338698674184),(1726,11437445230550093045801),(1727,14093884498193834369086),(1728,1261054628464869384),(1730,846789071355323762020052467734),(1731,10920936392637465042952),(1732,93696436993080272397582358),(1733,12101528030949210136644),(1735,140752388268240),(1736,103374594950228149008785430),(1737,1697904892972613687),(1741,255033179546521786635035754500),(1742,63478344906699133715529002164150698037),(1744,224854221955118),(1745,31131795439656287464644612),(1746,107598198429891477224464425),(1747,161082346160172),(1749,1711436585126027349),(1750,1333105625097642020),(1753,1711437685778645052),(1754,4686036006804967055413),(1756,762647537650246963435265237012),(1757,13245334270803194994789),(1758,1878047778421571637),(1759,34156176249234388490338350),(1760,4686036006804967432262),(1762,11363649245956354228265),(1763,1531339877957410836),(1765,38388006967746290587762736),(1766,12544240880419607224340),(1768,6287802010311564384738779330871317),(1770,1387177408666705956),(1772,15385039467770274086965),(1773,314465485176787228646323568644),(1774,1531292598890307652),(1775,12544348975607361216585),(1776,12618144960200965808201),(1777,1333121018059104264),(1779,13134536697925339521029),(1780,13208332683068834127879),(1782,210015244632123),(1785,122060556402889),(1786,10920756244804012417032),(1788,1657386792527724585),(1789,1441214007326769193),(1790,1711436585126060123),(1791,1711436585125765173),(1792,1153061708313116735),(1795,314470926228329126479993692164),(1796,9076653868811761819798),(1797,27203708975711765798461486),(1798,1787940598146211846),(1799,14093884498193834369118),(1800,37783396483986388941447241),(1801,1441220607819104301),(1802,1657386792661942317),(1803,1787968085936906244),(1804,126033652911562739270451205),(1805,30829748429675369062522886),(1806,13577362146732807004208),(1807,13909408048608216727629),(1808,4686036011203685048382),(1809,222109872152620),(1811,15385147574503235821645),(1813,74356280539203979342659716),(1814,66524614721584),(1815,1612356293946564646),(1816,1333091880732368901),(1817,792375319181330021054232731685),(1820,1261055727171174407),(1821,108202661326193491427246103),(1822,37782363340203724858834988),(1824,1657386791655301168),(1826,123625283092460846325055492),(1827,1531276106215891012),(1828,102762421355449467036540948),(1829,15237452008780970213426),(1833,12214525975),(1834,558497487125069900),(1835,14093884498192559104071),(1836,115465033918169381509677135),(1837,103374078441400680801665031),(1838,1819484489450373164),(1839,563016480049553468),(1841,13134644792563807584292),(1842,208915598770235),(1845,1711436585125773371),(1848,1387137825308483604),(1849,1837538475210555468),(1850,10920963408737201324040),(1852,14093884491595489198127),(1854,9408695262138332397718),(1855,1783487578738401321),(1856,13429788191944442880044),(1857,1783494178157273166),(1858,6896266878942124277306173086023684),(1860,30225285519868054475153412),(1861,5704687637),(1863,12101455965657785245703),(1864,13208364209364596613161),(1865,17249050736),(1867,1148557008704356527),(1868,10773389486384832880644),(1871,572025880273346599),(1872,1387164214124494893),(1873,114852565035847539832954901),(1874,13909236889828251312135),(1875,1477232909882040388),(1884,9334881264245931360420),(1885,224855832305670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc149829906d5 0x1a9c05480c10256 0x79c10385bf0f66 0x137c3ee40a999f6) (w 0x279a054c0a90183 0x31d426a816508fa 0x81c2dc836b122a 0x2a43eb412b89c2)) (q (w 0xb43ef40a989c2 0x34ac3f540a98152 0x150c15085790586 0x4fc1cd84d904a2) (w 0x3cc5008ce3007a 0x79c10385b900ce 0x1ecc35386810dde 0x1ebc3cb87a91192))) (q (q (w 0x1f7c3ee80ab0b8e 0x9cc1dc89be8263 0x158430e834d0b4e 0x2ff44008a9f0256) (w 0x136412885430542 0x1ea44648bfb02ca 0x1ffc00d85bf0fee 0x128c2dc81310fea)) (q (w 0xb400884df040e 0x2a405584e119f6 0x33436380f28257 0x4c62e387b30d02) (w 0x2a409587d70156 0x2a611284e109be 0x4ae0b082431d71 0x13642b289510061)))) (q (q (q (w 0x3c09c89170256 0x128c2dc897701c2 0x4ae0548011040e 0x79c6d6829d1585) (w 0x2ac0b88847104e 0x1a9c10381310fbe 0x1fda098c5c70f66 0x4c40aac7f502e2)) (q (w 0x136c26f812b0263 0x894054802d09c2 0x4ac06f81308257 0xb427084db09be) (w 0x1f82095c2250152 0x5d63ef813182e2 0xd3414d836504e5 0x1784243847b06d6))) (q (q (w 0xf4450f85a7081a 0xb4095817512ee 0x128c10380a90022 0x15ac12841818b72) (w 0x245c007816509b2 0xb4095817512ee 0x81c05484db0022 0x6a60c085b90946)) (q (w 0x20ea0eac4b310c9 0x184c2ea87270966 0x122c30241d583aa 0x7543eb420d8c02) (w 0x143425d822f0156 0x9444a882a1041a 0x81c2a184d50aca 0xee42ce83710bd6))))) (q (q (q (q (w 0x1ea446485b9081a 0x1ebc3cb87a71156 0x6a423d84050b8e 0xb4054812b02ea) (w 0x894270801109b6 0x3c09c8030805b 0x13640b0816512a2 0x81c0548011005a)) (q (w 0x24b40c085b90946 0x5c442440118152 0xc64611402d907a 0x171a018c1650b72) (w 0x2512054c2cd1aa2 0x6dc2b8837f0846 0x1bbc16186150c26 0xd6c3d388ab0f66))) (q (q (w 0xa2c53e85cf13b2 0x275a095c7a91116 0x1e9c44187b30db6 0x60604f87de8273) (w 0x17d4102835b1285 0x17dc21185cf1496 0x222c3d986ef0b9e 0x17043d388ab0f52)) (q (w 0x6a65fe8a5306fe 0x22ca0eac58f0c51 0x2722102ca7518f2 0x301411e420d8b66) (w 0xefc6e642218476 0x1a34348864114f2 0x9c2112c05d00c6 0xf8a12ec4630c62)))) (q (q (q (w 0x2d43234273998e 0x18aa13ace83015e 0x9e62e68585186a 0xa3416181950be9) (w 0x25cc1aa8cc8832b 0x1c3c3d4888b0cce 0xc7a13dc5bf0f62 0x11e4357429580a6)) (q (w 0xa7e2318c168537 0x2c2a16cc41911a1 0x18e43cc42e5879e 0xc6623f8a2085d7) (w 0x14ea18fc4831975 0x114c543436b88d6 0x1ee005807a8723 0x6821e6c4831101))) (q (q (w 0x7e41e241a18b36 0xfae16688c6878b 0x2532217c5b91595 0x19c09d4433818e) (w 0x112e4828a188277 0x6fa232c0b71235 0x72404341bf817e 0x1faa043c093011a)) (q (w 0x253c1ee41c982e2 0x178c5a2446b87b6 0x114467644a38c6a 0x16d448a8a8a8967) (w 0x11ae713846a8977 0x1e3c590846f0689 0x108c2fb44bd9ce6 0x5c441b44d78ba2)))))) (q (q (q (q (q (w 0x14d631e891e89bf 0x14de24d8cd91011 0x1f41b7c53306dd 0x118c14e81108a77) (w 0x2c00680728acb 0x169e2e789e28ad7 0x99613282630475 0x30ea2f0c2a915a5)) (q (w 0x2fc22f4c5b308fa 0x30241fb45fd8c76 0x3ca300c0d71806 0x169a305c061016a) (w 0xedc0f5461b9136 0x5c404f883883d7 0x126c51f8d4e8c3b 0x206a339c4630937))) (q (q (w 0x149c2bb46af8b76 0x100c1d5831c8d8f 0x164c1a38491189e 0xde472b43ab8b3a) (w 0xddc1ba8b7a8de3 0x6240c581f486ef 0x6e40e084d28317 0xcc4626832e8383)) (q (w 0x1e6618f84988eaf 0x1e961dd88bf1a2d 0x2b523ffc3bb1b99 0x62407f470b8e16) (w 0x1dee2a2877a9003 0x1b4650086d1047d 0x241467980b30789 0x1b5c3bb86a50da6)))) (q (q (q (w 0x225c54243c5847a 0x33c2352c3bb1a2e 0x273236bc3bb1372 0x231429487370b1a) (w 0x202605b85298236 0xb8a430caf30ead 0x2484443488188ba 0x17143d987a70db6)) (q (w 0x11345f44887828e 0x1bbc71948978796 0x1e44630489b8db6 0xde01b81389167) (w 0xf741de83bf1ae5 0x81c499413987c6 0x16940be8c26917f 0x10641f389390b3a))) (q (q (w 0x5f60638469053a 0xf8c6e6835b1531 0x1f146d54469859a 0x373437e89190d7a) (w 0xf42658a99061a 0x2cbc4c6839d0736 0x15fc500857901e6 0x19ec35087090f26)) (q (w 0xb344b3850f03ce 0x39ac61848c580ce 0x1c3c166850f10ea 0x1dac3e188790f26) (w 0x231e3b689191bbe 0xcc2468cebb1705 0x1e2c35e8caf0b46 0x28722abc5570f12))))) (q (q (q (q (w 0x18d41d945a3863a 0xa946a68e6a8767 0x290c6fc46bd850a 0xa1471e83da8f13) (w 0x12bc3b688c71232 0x6f426c8a99093a 0x4fc17a80410a86 0x28046f1898d0d6a)) (q (w 0x1a843848793165e 0x127603381e70a1e 0x1db62a48143099d 0x1e2e1648b011665) (w 0x1e4e44488831b21 0xfb2463c46d0efd 0x29e435842e785ce 0x245e6448af491e3))) (q (q (w 0x1e141a285231b55 0x16fc5268d169237 0x24ce03c808e923f 0x134248dc6b31235) (w 0xee42c5823d16d2 0xa9c33649438b1e 0x5c0108ab6929b 0x253e28b8ca2802f)) (q (w 0x26946e682f50bb5 0x1ec438787a91192 0x254603183328bb7 0x17d24bbc0d319f9) (w 0x260e1ce8515140e 0x2dca4d2c225024d 0x22ac47f49b98696 0x323247fc5c50f4e)))) (q (q (q (w 0x1ecc36d87a71b12 0x11fc13549bd81ae 0x1ff63fe85c084d7 0x26424dfc3790999) (w 0x2c141a6435786ae 0x191c1b1499185ca 0x272620789fc86c7 0x175c0ff82ad04dd)) (q (w 0x7560ea880a939b 0x21fa26fc09f09bd 0x226c4a948f591ea 0x2f5c64b489b8cba) (w 0x1c400749d790ee 0x287c19e8b7900e3 0x277e18983b5082a 0xb9a4f3cc21001d))) (q (q (w 0x8045fb42e788b2 0x286624089b893fb 0x2592510c0c51589 0x51c1e24965858a) (w 0x7e403f80d71072 0x22a43fa8835106e 0x3b40bb43c58422 0x1a9c32e837d11c6)) (q (w 0xab406780d30db6 0x17143fe8aa70f66 0x6d435447f5828e 0xabc0dd85530296) (w 0xd661ac8b908377 0x10f42f8874707d9 0x8f40dc8d9a8d53 0xf723a3c1f9114a))))))) (q (q (q (q (q (q (w 0x11f425d4a439c7a 0x15562aa8db2949b 0xc3e187847b072d 0x195a528cd811081) (w 0x6c4204657816e 0x31b45b54a69909a 0x16ec20a80df143e 0x2a1e23b8c12943f)) (q (w 0x20e2553c4191271 0x87a561c8450036 0xa3c6d98ac58332 0x187630e88449597) (w 0xf8a26fc4df1085 0xa0c43e495b92b6 0x86c0568d5c95a7 0x18e420b880c95b3))) (q (q (w 0x2bce2c489d8901b 0x1aa23b4c50f0ed1 0x21e454b8c490156 0xc5c1e646a98236) (w 0xec451e43cd8ac2 0x2c16108825a947b 0x24643b587c51649 0xa343594b0b8e66)) (q (w 0x163c2c389349643 0x2c2c6e649358516 0x86a585c50f059a 0x303c3eb4af395e6) (w 0x2c9627584dd0fc6 0xac4d188fb148d 0x81c4ce822b0ebe 0x23ec4d1475f84aa)))) (q (q (q (w 0x240c04548fb8206 0x23ec4ca88dd0056 0x1145fd80e904aa 0x1d7c5fd8a610096) (w 0x2c943ec8255040e 0x1d7e27587db09ba 0x237620b880d0a6d 0x23ee31c8463104e)) (q (w 0x79c33886a11af1 0x18e447d806708c6 0x267620b867291f7 0x18e447d80b7106a) (w 0x23ee27480bb0fb2 0x23ec23188dd1085 0x55246ec0bb0c72 0x137431c88dd133a))) (q (q (w 0x5563af87eb09d6 0x13740aa825514d5 0x1fac31c87db09d6 0x13a453641558ebe) (w 0x79c3508dac91bb 0x210c6ab88270ce2 0x2ac3ec88dd0fee 0xbac22d815111da)) (q (w 0x13a431c81550836 0x1f6c26e875f0fd6 0x24144e5415589d6 0x10f44ee46718236) (w 0x3aec38c46718ce2 0x5560aa87e68e33 0x279a3afc2b5148d 0x222c69448dd95f6))))) (q (q (q (q (w 0x41a47dc50f10f2 0x95c3eb49cb8862 0x279e05b87de84af 0xe820aac4e302a9) (w 0xbdc75d87291602 0x1f144c68ad51d1e 0x1ccc48c870d0ed6 0x29864d181108f8b)) (q (w 0x220c33f8a3b0c01 0x1b34220843f1112 0x2dc43f86c90d8a 0x1fac14583bb01ae) (w 0xbf43bc460182e2 0x19c38588850736 0x1da421f84410a1e 0x19fe0b887eb0776))) (q (q (w 0x19da35ac1e70d69 0x7e44bd47799686 0xa2c49a8b0a92f7 0x2f7a49ac0b70a1e) (w 0x28ee28788791116 0x104e1e4841307c9 0x9a406d801d0c99 0x347c10c821b1d42)) (q (w 0x1b6c32e895d047a 0xaa434140db83f2 0x203e005880e94d7 0x28ec4b383d71571) (w 0x2e3412d43d78a1e 0x116c175833909ba 0x554119863909d2 0x186a12dc41b09c6)))) (q (q (q (w 0x79c15488e50a9a 0x8ec4fe823e8c37 0x143c1668b7c93fb 0xc36186832c94db) (w 0x864196c28f180d 0x11561e584549573 0x143c5be890d11f5 0x255c4ec48fb9116)) (q (w 0x58e0b18a14921b 0x255e36d8e0713f9 0x222c11d82d50c1d 0x1b9c37488891156) (w 0x183e15485cf0586 0x58a305c60b13f9 0x58e4d182990526 0x43c11788011799))) (q (q (w 0xfb4177836902c6 0x43e0048c73018e 0x58e5ac85a517a1 0xd1c1af85c90909) (w 0x22641f6845505de 0xbbe00484dd018e 0xbba1afc5c90929 0xd7a177c7d909d2)) (q (w 0x231c249435f8712 0x211a1b4c7eb02aa 0xda43fb88431216 0x1fac27184eb02aa) (w 0xd341af82810fda 0xf2c1e482e7045e 0x2b34064802f0b4a 0x137463982ef001e)))))) (q (q (q (q (q (w 0xbbe3ec84eb04b6 0xd1c18c8c111775 0x11f43f0431989ba 0x84c06383ec868f) (w 0x18cc26e83470922 0x16841fe810e868f 0x31c5ac88930772 0x43e06b87911106)) (q (w 0x2284087850f0f11 0x43e3f1846d08f2 0x1f5a1afc6330929 0x137431984eb021e) (w 0x3c0aa87eb068e 0x138c1af87e718e6 0xd32087c4eb04b6 0x2b3406483cb05ce))) (q (q (w 0x13a41778319021e 0xbc660410f8fb2 0x183a017cacd0192 0x31c0b140c983ce) (w 0x13ac26e810f005e 0xbe22e84e90fb2 0x26340a2839b11a1 0x1c340798a0115aa)) (q (w 0x1cdc39986810d4e 0x43e0f38067059a 0x1f8c166867f1389 0x262a0b1c4dd02aa) (w 0xbf43238e830f8a 0x2d4057888505ee 0x21444e282cd04b7 0x5c43f583bb02c6)))) (q (q (q (w 0x1f7c033815509ba 0x58e27487dd005e 0x1f1a173caa513f9 0x1af4472828d12ae) (w 0x79c154889d0c36 0x28fc6a7849885df 0x2cba18cc63308fa 0x186c17787c70d4e)) (q (w 0x55439883190fda 0x20b40f388251052 0x286c52e834c85df 0x18e414e8c2d0b3a) (w 0x209c17787eb101a 0xd1e4fb849485df 0xd7e31983cd08fa 0xe7430d888b0939))) (q (q (w 0x143c472870b0a96 0xda60f382cd0552 0x10141ed80cd021d 0x286c18b847b0772) (w 0x203424d843d1a12 0x130c1b487eb0c72 0x1f9c16681550b56 0xbbc3f087e30fda)) (q (w 0x13743f0835f0fbe 0xbbe2878c8a821f 0xbc2748163021d 0x18e4339402f8fb2) (w 0x13ac01787d6821f 0x58e2ea88ba805f 0x105c017c4e3005d 0xb4c4fa89e286d3))))) (q (q (q (q (w 0x12fc01743898882 0x19c12d89c4879b 0x1c6212dc2cd0776 0x377c3ff8c030c52) (w 0x19e44648afd1106 0x262a1fec3bb0cf6 0xbdc1dd87ff04ea 0x16345d0427585fa)) (q (w 0x3a0c3b4825b0442 0x29e432386910d36 0x35c26180b5015e 0xbf417b82cd0776) (w 0x1ccc3b587370db6 0x2c2a12dc15504ea 0x138c3fd850f140e 0x2714079832700d2))) (q (q (w 0x9d4399879704b6 0x35c1e683fd0776 0x65c4d2425b82aa 0x21e47318a6d110a) (w 0xb3439f870d131a 0x1cec46487ff016a 0x9d61dd80d707f2 0x9d427184eb0ff5)) (q (w 0xfe439f870d131a 0xb341dd80d704b6 0x289a12dc155079a 0x29b44b38e630502) (w 0x1f8213ac2cd10f2 0x4c43f5425b84b6 0x13743f1825b0263 0xbc20d87df06d2)))) (q (q (q (w 0x96e16682ee805f 0x24f2177c54b13c1 0x1fc3f043699c36 0x105c017807f8422) (w 0x214440487fa879b 0x33cc075823c87fb 0x1a8434f89051112 0x121603381f913b6)) (q (w 0x172a24ec96b19e5 0x55411985ab100e 0x18e41e6802f0422 0x310a25fc7eb079b) (w 0x12722d5c5cf0daa 0x8f22e4c0b300c2 0x7e436d865d1572 0x116622c834c8b97))) (q (q (w 0xf2450d8bab1295 0x1276033849c8c1f 0xa2c05b86830fcd 0x3ac389461b8552) (w 0x20ec3418add0f8e 0x138c14582a90c36 0xbc1e687eb02aa 0x186c1af87ec8c37)) (q (w 0xa2c535435f882e 0x11f405587ed0fce 0x117430784e316ca 0x554017841706be) (w 0x1f8426e83cd0fd6 0xf0c316864a86bf 0x274408c81590f6e 0x1ab435886bf0d12)))))))) (q (q (q (q (q (q (q (w 0x222411e81411106 0x35a20acc1f901ae 0x2ac43ab83c105ee 0x193432084a10de6) (w 0x4642fb8515015a 0x174c43e8dff181a 0x202c0ac82871baa 0x222c444870d0e5a)) (q (w 0x19ec33c867d120a 0x35d21e1c06703f2 0x12aa307c8890546 0x128461b44ab8d76) (w 0xf0426b864d07ee 0x1d143ab844305fa 0x5e2250c5f70de6 0xbf40a28b230aea))) (q (q (w 0x37fc28a84a10c82 0x183c3dd869f0e0e 0x19c0fc82870ba6 0x2cc05680d7150a) (w 0x1d5a250c3c30972 0x39fc37a864705fa 0x19a434f870702f2 0x36b2307c06702b2)) (q (w 0x78c08a872d127e 0x2a14056860e83c7 0xf0c25084b90166 0x130c0fc80d703c6) (w 0xf0e017835f02aa 0x13741e184eb0ff1 0x128627587d68787 0x273c24a8cd9113d)))) (q (q (q (w 0xa1c05686688c1f 0x12140f185c9093a 0x7e41e184a10ec2 0xbc0aa835f01ae) (w 0x78e1e687eb17ba 0x276147809d0be9 0x5660fc872d02b1 0x25144ec835b14f9)) (q (w 0x11bc23881b71116 0x316c3bf85ab0da6 0x173c06b828b16de 0x78c0aa802f0986) (w 0xf0e1af84bf0fda 0x106c22e84550a6d 0x20ec05583c30c66 0x128442883fd093a))) (q (q (w 0x7e427184eb09ba 0x78c0aa80d7005e 0x138c416402f86be 0xbe27481e3005e) (w 0x5565cc8bb313ed 0x1f620f1c41d0c66 0x22b456d425984b2 0x86a1e1ce0f06bf)) (q (w 0x24144458b7d07b2 0x15fc1a98714879b 0x2edc1e643d98af2 0xca1e6c50f1116) (w 0xa8c4a64033828e 0x12162d68a1c87fb 0xf9224ec5b31371 0xd2464143e5962a))))) (q (q (q (q (w 0x16a423c89b88943 0x14545f044bf805e 0x72c01144dd8a1e 0x114e22984a089c7) (w 0xc5c2c1852d0a0d 0x17344cd44a1870e 0x6fa274c6210b06 0x22a0dfc4670822)) (q (w 0x2cc079441183ae 0x534478446780c6 0x11c46b4414d8296 0x1064652849289d7) (w 0x39244db4507912e 0x1ecc32e858d0b16 0x14de05b87a91192 0x16a6048802300e5))) (q (q (w 0xc222d5c4d708e9 0x8d43d345c986e2 0x1f6211ac2a90f66 0x31c3ec461b9132) (w 0x18b623d8c6e8c53 0x188e2af8c550c45 0x1f62324c28b0c91 0x12045cf464b92c6)) (q (w 0x26cc3ec46738696 0x31e0638a608cf3 0x9ec1fd8cf71bb5 0x1534573857c8cfb) (w 0x7ec56d8ad88cff 0x1a0e2e78987050e 0x7f405680f70cd5 0x191c344846f07e2)))) (q (q (q (w 0x1a0c35686b10f6e 0x261c33e83270cfe 0x19743d8805d0b9e 0x220c3d4888b0f66) (w 0xe143d787971156 0x146207bc5c50f4e 0x664538432785f6 0xd5c1ce833287e3)) (q (w 0xa6614c87d88a33 0x1f62096c12d0fb1 0x8b43ec42298452 0x4ce09987d8845b) (w 0x1f62127c24f0fb1 0x9543ec422b8456 0x8be11787d884ab 0x1f62118c2310fb1))) (q (q (w 0x844065412f825e 0x30e06187d88197 0x1f6205ec0bd0fb1 0x94c3ec42238446) (w 0x81e10387d884a7 0x1f62104c2090fb1 0x4d43ec42938526 0x97e108825e826b)) (q (w 0x1f6214ec29d0fb1 0x26ec3ec466b932a 0x1a264b887d88cfb 0x1f6234dc9a30fb1) (w 0x26d43ec4025804a 0x1afe53d87d88d3f 0x1f6236aca730fb1 0x299c3ec41cd839a)))))) (q (q (q (q (q (w 0x1bd652d87d88de7 0x1f62385c8f30fb1 0x2ba43ec471391a6 0x1cc65ae87d88e33) (w 0x1f6239bcb5b0fb1 0x3a43ec47459702 0x1d8653287d881d3 0x1f623c4ca950fb1)) (q (w 0x2ebc3ec47b796da 0x194e32987d88f8b 0x1f623fbc9590fb1 0x2dc43ec47f998ca) (w 0x1ffe70487d88ff7 0x1f62400c92d0fb1 0x1e843ec45998b32 0x201e1088af08f43))) (q (q (w 0x1f62136c26d0fb1 0x237c3ec480b919e 0x224e47787d8901b 0x1f62105c20b0fb1) (w 0x2f9c3ec41a7834e 0x2ee10880ba912f 0x1f62108c2bb0fb1 0x10cc3ec426784ce)) (q (w 0x10ce47687d88577 0x1f6244ccbd10fb1 0x443ec48ad97f6 0x15962b287d88023) (w 0x1f6245fc8bf0fb1 0x33043ec48c796ce 0x5f60be87d8919f 0x1f6213ac2750fb1)))) (q (q (q (w 0x31c3ec48d19592 0x20f40178838818f 0x21bc1bf88ba8fb3 0x1caa469c5cf0c26) (w 0x1ebc3cb87a71156 0x237e55280f28e57 0x23b605c811911ed 0x1ea405c8e19043d)) (q (w 0x22ea477c7b30cba 0x45410f48f19802 0x3fc21a89b891e7 0xab6156837c9217) (w 0x382a1bec0b316c1 0x15e46fe826315ce 0x1ea444585551ad6 0x2dec5fe87af0f2e))) (q (q (w 0x170470f87a71156 0x27c667492d8b9e 0x1f640b88844927f 0x216c5da8804928b) (w 0x106422e8df2929b 0xd324abcaa71142 0xb4c51d49599766 0x222c6d58e3d0cee)) (q (w 0x202c10849638a1e 0x28c028800e92d7 0x94c3ff8249025e 0x25c62da880b040e) (w 0x262e1048293045d 0x2ffc6528a9b0939 0xf9224ec47d0932 0x3a1f2c40f0792))))) (q (q (q (q (w 0x2f1c48080a11876 0x83423e85b30792 0xa14590498d881e 0x1fc40b3862a932b) (w 0x1674202856109da 0x1fc618985b70806 0x10140b384d50c55 0xc4c2db84030b3a)) (q (w 0x19a402f864c82cf 0x145c6d38e9889ab 0x4843b7499b8a1e 0x11e42594121851e) (w 0x24144458af28967 0x6fe0df8a1e9347 0x2d3400784151101 0x6fe0df84150792))) (q (q (w 0x23fa16cc3c905b1 0x2dac20448ff8a8a 0x10544c880e318da 0x102c52f834c81c7) (w 0x37ca18ac315082a 0x105416c83150802 0x2fc20a82e3001e 0x6fc1e480bf01c6)) (q (w 0x2fe20a88f905b2 0x1b82071c6550f51 0x117405f41bf8612 0x155426b88fc817f) (w 0x17043d4888b1496 0x8e42c686e085b3 0x1ecc3d386db1242 0x178c240862085c7)))) (q (q (q (w 0x10f46f943158b66 0x2f1c6228d348803 0x2c522fec0bf0bfa 0x103c69a838d18da) (w 0x11f43cc48f98792 0xb8e0a382e28f33 0x24841508d271d21 0x442171c7a705c6)) (q (w 0x121c20649919396 0xedc2d444098812 0x241446485fe890f 0x269608a8e748bff) (w 0xb3443c8b2907d5 0x1dee154877a87d7 0x27644d9c35b0a45 0x2fd24dac28b0bee))) (q (q (w 0xe74455888f167a 0x1d940ef81e50736 0xb343c3874110f6 0x211a43dc545093e) (w 0xd7c6bf49b78a8a 0x16246258e2e86bf 0x17860a385e09377 0x327248bc50f122d)) (q (w 0x44c65e43fd87fa 0x174c2878e889397 0x222c5248cb10bf6 0x37fc08d89b2939f) (w 0x1ecc32e81831baa 0xd320c1c7a91116 0x14c02a43cb8796 0x16562ca86e280ab))))))) (q (q (q (q (q (q (w 0x1942371c635183d 0x1f1c4c346518076 0x26ce2e7865d19ae 0x14f24e8cca50921) (w 0x18e422d853d88a6 0x8640cc857893b7 0x357a4f1c28903ca 0xa0c40149f58082)) (q (w 0x15e40cd82c2940f 0x38f472f4a1583ca 0x10546f94a1d8cee 0x289e1558e78943f) (w 0x28ee6d985171439 0x28fe03a80c30221 0x59a0c8c19112a5 0x15da0b3c47d082a))) (q (q (w 0x334432b4a5b8736 0x195e3d9865d016e 0x105c24282e50639 0x34cc71744858b5a) (w 0x22ac49085450cfe 0x19fe3d787970f4e 0x100c24883ab18f5 0xbfc70643ab8b3a)) (q (w 0x2d0c13d83bf0666 0x1a7429183e307b6 0x1ea444588c918be 0x100e2df87b10e1e) (w 0x19bc2c286fd135d 0x38ba34ecb3d0c26 0x12120d9cae70366 0x4e2242c02f0696)))) (q (q (q (w 0x154c5fe4a5d806a 0x229252fce230d62 0x11aa4aec95d007a 0x11ae0e483bb1192) (w 0x14bc483862312c1 0x35ac4b143ad875a 0x173c4c28e6519ce 0x1e5c3d4888b0a1e)) (q (w 0x2e4c303452f8f5e 0x118c318880510b6 0x16145e286048c47 0x66c25b49618b9a) (w 0xccc1b98bc28337 0x29862f883e2896f 0x9c425285e71a11 0x1c4c2cc855b0f5a))) (q (q (w 0x11f42d98b3f100a 0x18c414d89d0894b 0xd322ccc41508fa 0x117c227813906e2) (w 0x1354358444f887a 0x18e420d8c5088bf 0x13560ba87e90642 0x354a2f3c95d1c35)) (q (w 0x27c0ba47ad92ba 0x135626a89d18fc2 0x2814301836513e5 0x1604451436588b6) (w 0xd9458285050446 0xbc31c83390836 0x160622d81511092 0x1f840178bb91289))))) (q (q (q (q (w 0xc841198581005a 0x69a016c4d50fae 0xf1434080f30156 0x17143d980d700ce) (w 0xb43f0817102a2 0xc8411984d50fae 0x5465058ace805b 0x81c2da880b0491)) (q (w 0x26147118d7e878b 0x11c444588ab0d82 0x1ea43d38e1f08de 0x15142e785bf0346) (w 0x37b41558d4a8347 0x15146bf8e0f1c3e 0x222c4c287a71156 0xe0a26ac5cf0f52))) (q (q (w 0x220c1bb855108e2 0x22ac0d643839156 0x100a0d6c5451242 0x17c44ca86ad0f0a) (w 0xa2c1e64403850a 0x13340ef89f4879b 0x1f5a2c0c579099e 0x174453b460384da)) (q (w 0x11c24480909147 0x283c1268405009a 0x13bc20b88eb01c2 0x95410385af144a) (w 0xcac00986508913 0xaa409540138666 0x33c06986408ca3 0x360401c822093e7)))) (q (q (q (w 0x1a3434a89f313a6 0x5c44264097812e 0x197404b41719082 0x170c3d986db0d02) (w 0x1f24309409783f2 0x22841d988268443 0x116c63b8b1f005a 0xb466e88268d2b)) (q (w 0x1f2640b863b08b6 0x1e9c455832511ad 0x1f245de85cd0b8e 0x116c40b8695109a) (w 0x17fc3d443258c76 0x1a56690891a8bff 0x8a2165c2cb0fad 0x82413f47c98b4a))) (q (q (w 0x9fe27b87d68413 0x243227bc52d0b05 0x98c59e452d8236 0x127c5aa81be84c7) (w 0x24361bf89e8837f 0x246e2c489c11872 0x2ada4e0c35502c5 0x25b608d896d1632)) (q (w 0x1a6a4f4c02f1089 0x94c103824902ae 0x1e9c45588d29417 0x292c2e1843f0882) (w 0x283e3f687eb0036 0x2a82440c4191101 0xec44994a6584aa 0x43421c862a9267)))))) (q (q (q (q (q (w 0x27dc2b4834d1142 0x2340f883a90762 0x13402380771502 0xedc4af834c94cf) (w 0x123c4dc4a6b8dc6 0xea41db834d08aa 0x1fce3f980911142 0x61c0e5843912dd)) (q (w 0x31c08488951142 0x117400680890762 0x178c1a640898c52 0x72c1cb896f0873) (w 0x1e44508ced03ea 0x1fcc044808d00ee 0x2262da845d0c52 0xa6403b8be31321))) (q (q (w 0x26643ef41898312 0x1f7402c8a628397 0x79c3538a0102f2 0x18d42e087e70f66) (w 0x24cc1a647f38c4e 0x1fa43f9847908fe 0xad40e781d10c96 0x1f5c09f816b17da)) (q (w 0x118406387de83a3 0x11fc3f0834d0036 0x1dc15a847d08f2 0x22b408847f3922a) (w 0x22b42b58abc9267 0x15ae03b8299011a 0x1014697848b1121 0x102c2b58395071e)))) (q (q (q (w 0x1f7c1d4801b0fc2 0x1144230845d069a 0xa6403b87f31266 0x95448a82b30fd2) (w 0x16d40e8824d1cfa 0x19f428441d1840e 0x23c036890303e2 0x41c1d48083020a)) (q (w 0x11442308431069a 0x41603b8299001a 0x123c024804f0119 0x6c3f08c3b153e) (w 0x26e421b86330fd2 0x1f7c21a80ff19da 0x1dc08280c7021a 0x245415982b50532))) (q (q (w 0x242024c00d0b6a 0x18942478a6b03ea 0x1f8423e8d3f153e 0x1f7c533801b1302) (w 0x57c3f480890d36 0x192c02a8047009a 0x81c0e8804904a2 0x2f400740498b6a)) (q (w 0x1b54405815b0266 0x12412987ff049a 0x1f7a024c5b5040e 0xa543f48c2b0036) (w 0x125c24983970c66 0x11fc1d480850ace 0x42c21d834d0d36 0x1adc05180a5191e))))) (q (q (q (q (w 0x13e3f08a13001e 0x11407480890395 0x81c02780550096 0x1fa202ac7e10b6a) (w 0x22c00d89030cfa 0x22414c80770fbe 0x14c02289150566 0x1f8402780550096)) (q (w 0x6240558a328097 0x18cc65c8be50fba 0x11fc00d87e904aa 0x118422e834d0fbe) (w 0x334103843d08a2 0x299403487de809f 0x55c1e240558fc2 0x6c3ef86290e8a))) (q (q (w 0x12c12980550fd2 0x1f9410387e1009e 0x123c0eb84e28097 0x242c2f186730c56) (w 0x42444a869b0526 0x11f451f8a1f19da 0x1f8a027c0750186 0x1f7401389170982)) (q (w 0xc3c014808d0b2a 0x1f9c23e80850ace 0x8a013c9150dc6 0x18ac4b881d703ea) (w 0x9c34d8981020e 0x27dc6a786e30a7e 0x1fac027843d08a2 0x62403d8565122a)))) (q (q (q (w 0x1f7c00780c300ea 0x186c23e80df01c2 0x1242da87e50096 0x2284656850a804f) (w 0x6842a1896f09b2 0x18a43cb81890d6a 0x170c3f587df0f5e 0x1f843f3893f0036)) (q (w 0xbc2da87e90fc6 0x1443eb80270022 0xdba014c0e500a6 0x3284230807d075e) (w 0x188414c8bad1142 0x29642cd89150566 0x394028805309b2 0xa42ad84a30c6a))) (q (q (w 0xd1a014c0270b6a 0x107c018861f0c32 0x38ac27686f5085e 0x1d1406188ad025a) (w 0x139c40589150d36 0xa412982110ebe 0x4401785b5040e 0x21cc1184029804e)) (q (w 0x90415a89150d36 0x2f8c01582308063 0x44103875f0d36 0xd32024c0a112d6) (w 0xcdc188804b9246 0x178c0d086350a16 0x13e017862b0c4e 0x11e423f8c8f0699))))))))) (q (q (q (q (q (q (q (q (w 0xa6434d8563009e 0xc402482430f6e 0xa405080a312d6 0x9c00885b5040e) (w 0x9424681c28053 0x2f9434d86350f12 0x25ac00882070ebe 0x1794315403180ea)) (q (w 0x41c4fb84310ac2 0xd32024c075147e 0x18ac2f181a1062e 0x90c024869b0ac6) (w 0x1ec0c489150062 0x37c070800f0186 0x9c2da802908fa 0x1f840b387dc8053))) (q (q (w 0x11743ef801b0152 0xc601787e9087a 0x63451f80f9001d 0xc4085811100ee) (w 0x1a6c0d387eb0a1e 0x1f8c0b28161115a 0x1f72018c7e70022 0x2a417987e113be)) (q (w 0x143c3ef800b0036 0x10f4230845d0862 0x69c08381110fd6 0x4401787e90fc6) (w 0x231446a87dc8017 0x198c00d87eb0fc2 0x2ac45686290fbe 0x1fcc34d80770016)))) (q (q (q (w 0x39f415982b5122a 0x1f5c10387e70062 0x1f8c01787e90f42 0x2e01380110052) (w 0x7c469784a10699 0x293427288911a62 0x128c2ad802f08fa 0x2cac34d40318c6a)) (q (w 0x92c6c782bb0fe6 0x1f8400d87df08ba 0x2c31a83b70062 0xbc2da82070fd2) (w 0x9c01487a10022 0x9e2d786be8017 0xa8413381ad1d25 0x93c0e687a7027e))) (q (q (w 0x16ec2e187e5117e 0x3c0ba809501c2 0x1a24105829d0cd6 0x81c3f58427112e) (w 0x38f453c8dc68063 0xdfc2a986b1081a 0x2ff40ca826108da 0x73415082b914a6)) (q (w 0x38451287e5049e 0x173c1038035012a 0x222c46487b30dde 0x1263f685c30f52) (w 0x28043f384e50fb9 0x5ac00887e30a5e 0x170c3d986a70fae 0xf44329404f827e))))) (q (q (q (q (w 0x13c097800f017a 0x6c3f08031117e 0x3c0618c66809f 0xae413b804f01be) (w 0xb04140801b0fc2 0xc415085eb141e 0x22a027c00b0fda 0x37c0078075004a)) (q (w 0x13c0e681d3038e 0x17ac1508a0f0502 0xc400d87e10092 0x1f9a012c00b0fda) (w 0x1f8c0e781eb0a5e 0x44c6728a4a809f 0x28fc11887d7087a 0x1d4027869b025e))) (q (q (w 0x4fc00780c30de6 0x94127824901be 0x1f843d986a70092 0xc4103801b0b86) (w 0x1f9a012c00b0fda 0x1f943e281a3090e 0x282c02881cf038a 0x1fb40188249148e)) (q (w 0x81c115874508ba 0x1f8400586290d7e 0x12601287df0c36 0xa84437846f09d5) (w 0x22ac6d9835b0092 0x170c3d487a71116 0x8ac3f082811496 0x943ef86290c36)))) (q (q (q (w 0x2c3f68031040e 0xe0c4668d68804b 0x292c6d982fb06b6 0x203420c82810fba) (w 0x18a4445888307ce 0x1f7c3d487a708ba 0x1f943f0801b0b86 0x942cb85b90b76)) (q (w 0x9600587ed0062 0x1cc427a865f0fb9 0x2ac01787e50fae 0x1f8a018c2070456) (w 0xc413687d313f6 0x3a43f08a110776 0x224c089800f01c2 0x1f7c017867d0fca))) (q (q (w 0x334012800b0fd2 0x12634d82070e8a 0x1f841dd80690061 0x18a40c380e10fbe) (w 0x8ac4498049001e 0x1fa406682070cf2 0xd7c1014031804a 0xbc3f284fd0fce)) (q (w 0x24402285a88093 0x22f43f383b709f6 0x74c0e380490fae 0x1f9400587ed0542) (w 0xe645f74045805e 0x121c2d480670fce 0x22643f084f50fba 0x81c00780a101be)))))) (q (q (q (q (q (w 0x1f5c01787e5019a 0x13e2428d4e8093 0x1240118a13076a 0x92450581c5039e) (w 0xa743f5804501d2 0x1fb401882810d36 0x2c3f485af040e 0x15144594023804a)) (q (w 0x1f943f387e10856 0xed424487dd0fda 0x22c048802b0732 0x1340ad87d7033e) (w 0xbc005800f008e 0x19f405e80c30542 0x13bc3b0402b8d36 0x9340e6802b09fa))) (q (q (w 0x81c2d7864b004e 0x943f480230016 0x961a084728047 0x9e28d83570e35) (w 0x154c2a8881105b1 0x22ac2e7861314a6 0x191a015c5c30f4e 0x352c3568b2f0c22)) (q (w 0xac15582bf054a 0x173c6f48b1b004e 0x1ea444587b30d4e 0x170c3d389211106) (w 0x36ac22088d2804f 0x15bc5fe402b92e6 0x2fcc21e82bd12e6 0x1c62018c399092e)))) (q (q (q (w 0x1f5c05580f11952 0x377c50f87dc808b 0x232452988d308da 0x6c3f087a71156) (w 0x11e2e087a915fa 0x11b455d84e50fc9 0xddc56a87dd143e 0xaf415288a3143a)) (q (w 0x1e9c45580470556 0x6c3f087b10e1e 0x2bf42e7888b1636 0x2ada023c5c10f52) (w 0x23c46ee80f1095a 0xb041b88a5311a6 0x29f44b9834d057a 0x11c21e845108c2))) (q (q (w 0x1ea444588c915fa 0x6c2e087a71156 0x1c846008472808f 0x297c1b88a53008a) (w 0xd3414082bd0582 0x118453e8aff1a7a 0x23242e7843d08a2 0x6c2e087a91116)) (q (w 0x100c3ee40498fd2 0x283c2368553143e 0x294c5fe81950056 0x1ecc37785cf0bd6) (w 0x1e9c45587a91116 0x6c3f087ed0b82 0x13627887dc8057 0x14658981991b5a))))) (q (q (q (q (w 0xa9452585550882 0xac15582bd057e 0x1f8c00887e50092 0x1a9c12987d7008e) (w 0x2c3f685c10f66 0x1f9c01182550fd2 0x1f9c02887e28057 0x12f41a18442808f)) (q (w 0x2c6c71186b30e3e 0x15541ad8047004e 0xaf415f82a51496 0x1ecc35385cf0556) (w 0x1e9c45587a91116 0x44c38c40278b82 0x1f7414082c11b5a 0x11b4238860d05b2))) (q (q (w 0x186c3f0802710de 0xac3ef845d0c52 0x1ecc35382530fae 0x1fb42e087a71156) (w 0x8c12a87e90016 0x1f8c1408ada804f 0x1f940898011045e 0x1f843ee84d51b5a)) (q (w 0x81c314861b0496 0x1ea444587b30d4e 0x79c3f487ed0b82 0x15b431f82530fae) (w 0x17ac0118255004e 0x145451d402b8016 0x29c415582bd054a 0x1f8c00887e51afe)))) (q (q (q (w 0x1cac01587df0a5e 0x22ac3cb802703ce 0x1ea43d387af1116 0x1fb412987d70b82) (w 0x8c12a87e90016 0xd340d2895e8023 0xed420a8c1d18da 0x2ad450080590fba)) (q (w 0x2bec1508251027e 0x9e2dd81e71bf6 0x11dc23d89070699 0x2972015c29f0c76) (w 0x1f74007839b0ec6 0x177c50f80fb096a 0x1fac2108477124a 0x2a041284047884e))) (q (q (w 0x22b407f82770316 0x81c2b2810d017a 0x17543934049853a 0x4e470e861510ee) (w 0x19c50080f3007a 0xd341b88c1d0fba 0xaf4023804900f2 0x2bec0f38027008a)) (q (w 0x22ac3cb802b0fce 0x1bbc34086a71192 0x1ecc3d487a70f5e 0x16ec30d87df0b86) (w 0xa7449f8a3f0fc2 0x1fb400887eb084e 0x94c12a87d70fd2 0x2e103800b0046))))))) (q (q (q (q (q (q (w 0x241a008cce10fbd 0x27c45440238c76 0x32bc1984027902e 0x11e03180f6808b) (w 0x35a2024ca910c09 0x18d424e405186a6 0x11a43c34053882a 0x16627f87d680ab)) (q (w 0x12fa034c2cd08c9 0x18744a240758c66 0x2262d98a18810b 0x250204ac63504d5) (w 0x120c3f840a18832 0x2a60178c46814b 0x6ca05ec6351499 0x153417740c3836e))) (q (q (w 0x37e14589a2818f 0x1292072c5cf0989 0xc041c140e98c62 0x3e62c983aa81ef) (w 0x31f207dc6a90ce1 0x127c45b87870bda 0x1c3464987d702fe 0x2aac3d2873f0eee)) (q (w 0xeec68b873b10f2 0x1f5a07fc2cd0392 0x7b43eb410589fa 0x4260f787d6820f) (w 0x1f5a085c12d0fad 0x13cc3eb410d8a02 0x4b627087d68223 0x1f5a097c4f90fad)))) (q (q (q (w 0x13b43eb415789ce 0x5860f987d682bf 0x1f5a0b2c1e90fad 0x1ac3eb406f80de) (w 0x59e12987d680d7 0x1f5a0aec15d0fad 0x9643eb415b82b6 0x5a60b6816882d7)) (q (w 0x141209ec16d0279 0x5b4039417582da 0x5b60b6825e80e7 0x5fe14789a51b65) (w 0x17043d4828b0ce1 0x1e1c5308dd88313 0x21e446480b7059a 0x12b45308cea8317))) (q (q (w 0x1ea446480b70cae 0xa2c07185c2833f 0x112c2c78e5a81c7 0x35c07f41a18432) (w 0x69631e8a0c8347 0x246a0d3c63d11d5 0x8ec11f81ff037a 0xf04722878e8367)) (q (w 0xbec4908b9b040a 0x6ca0dbc88319f2 0x173c1548c391636 0x70e5a088548367) (w 0x2cc07980150439 0x2c7401c8d80838b 0x15617c8054838f 0x18b20e5ce5b052d))))) (q (q (q (q (w 0x8443041cd882e 0x33e4500817b0292 0x19c17d873d0d46 0x296a0e7c94919e2) (w 0x10c04741d18a8e 0x13244e940438126 0x23e2c580d71806 0x4059875d0d05)) (q (w 0x19c0234093850e 0x222c13d851907e6 0x173c3d8870f0f52 0x1ecc377846f1b3a) (w 0x1fac45587a91116 0x1e9c3ee8385127e 0x24c33b40478b86 0x24e2e7898717b6))) (q (q (w 0x1974049851513b1 0x173c1c288830f66 0x22ac33287a91116 0x2cca049c5c30f4e) (w 0x2cc10f856f0042 0x32bc323828b13b2 0x35458b89870d5a 0x199430880930356)) (q (w 0x1f742e7804716f6 0x1ecc32e893f0fd6 0x22ac44187a91116 0x212023c5c30f4e) (w 0x24e1f780bb013e 0x3ea05dc09f1049 0xf414b40fb8a1e 0x54c07981fd1b46)))) (q (q (q (w 0x1974340811b19e6 0x1ef403387a910f2 0x8720a9c7b30d4e 0x3ca0e9c0ad03fa) (w 0x5e201fc03b007e 0x1a843b981bf00b6 0x151c13489630e06 0x143c4fc8a31022e)) (q (w 0xa9c0f38147093e 0x2c3457241bf8546 0x3a4437085430b1a 0x75e0a388891242) (w 0x22ac5e58b371469 0x7ae0de8e1a83d3 0x1b6c44588ab0365 0x6ce3d987a90f4e))) (q (q (w 0x7b608d8b351b49 0x26ca0f7c3531a29 0xe7455741f18a8a 0x7d616587f683e7) (w 0x80e15489890351 0x7e010801f11c5 0xfda102c2871005 0x15da108c3f906f2)) (q (w 0x2a2210cc94f0ab2 0x1d62120c2ab0aa6 0x1ee2121c005015a 0x17b461981fd1b46) (w 0x2fe41ee851d087e 0x1b34490876b1232 0xb4c16b86c50d96 0x127c08d8911043e)))))) (q (q (q (q (q (w 0x38e2125c1c90776 0x93e06a8307138e 0x16cc240845704e1 0x94e2ff85c484a3) (w 0x1ecc36d814711c1 0x119212cc7a71242 0x104212fc819131e 0x33a2004c00900de)) (q (w 0x33aa037c3d30196 0x23a45498281058a 0x17a463540cb816e 0x6da130c5b308fa) (w 0x2e2428183310d56 0x220c490813b0e1e 0x1ea43d387b110f2 0x2a4209dc49f05f6))) (q (q (w 0x4de29c813705d2 0x1fec1f383e91751 0x20640c58bbe84cf 0x1892135c8151036) (w 0x31a2136c6e30872 0xa4e1d3855d09ee 0x150c06688911a5d 0xb8c12c823f05ea)) (q (w 0x1ecc36d847d028e 0xa5e17285a2852b 0xd3214fcbcf0699 0x272414f42b59446) (w 0x2f6a14fc40f1446 0x21b42c783c106fa 0x12542268ca48573 0x28445084190932)))) (q (q (q (w 0x56c07088be8143 0x163428f40e182ce 0x205400d881682b7 0xb5e1b383448577) (w 0x541de87630665 0x7c47b83e307be 0x23243d9865d0172 0x17043d8870f0f52)) (q (w 0x4a434787808173 0xb962128e4a85b3 0x18c412e89091141 0x18c4231825f0bba) (w 0x125a12ec5b31042 0x1bdc40284630716 0x1fac12fc47d0c62 0x18c4231860e85d3))) (q (q (w 0x16f4174841f0fd6 0x1e145e489b485d3 0x4a434686930d76 0x87c22081990b1a) (w 0x1b2406f85ef0436 0x24843d9865d016e 0xa2c45188ef0f4e 0x62c2e387a91116)) (q (w 0x15f20c5c5c70f52 0x19b41cd81df0a9e 0x664094868d0d76 0x2dc56980df043e) (w 0x232442c8a6d10ea 0x62c445828b1146 0x1974174828b11de 0x1ea43d787970f66))))) (q (q (q (q (w 0x17c4686418b8b8e 0x20c2174cbc903a2 0xbbe00d882704be 0x1a1438a83050999) (w 0x11040cc8a8f0b1a 0x33ac06f821b043e 0x23bc05b8ad30d92 0x1e9c49087b30cba)) (q (w 0xa2c451882d079a 0x20ac2e087a91116 0x20820c5c18b05de 0x20043f542ef8016) (w 0x1ac04542f38316 0x1a6c45681030102 0x1e4041834c8117 0x20e6a780430122))) (q (q (w 0x24403b80810319 0x22414b848f0086 0x16cc03580830696 0xc740d889a68087) (w 0xd2c1a485e3079e 0x102424b40818b66 0xec400780a3014e 0xd3418e807b191e)) (q (w 0x22b407087da8113 0x59c0fa87e28123 0x1ea453680910fb6 0x2c40e40918b8e) (w 0x3f410440918122 0x22c02180830bca 0x232045c8ad00d6 0x40465985690716)))) (q (q (q (w 0x6344c0820915ca 0x22c08381650d36 0x22e456847d00d6 0x20c13b83cf0875) (w 0x1a035c06b0086 0x3bc3438333059e 0x9bc2ba823b01ea 0x228c2e98e6503fe)) (q (w 0x112003cab31116 0x1160da86ad05f2 0xa8416181d900d5 0x22b4497843d0116) (w 0x171c3d986ef0156 0x41c0b2818c80d7 0x1f8c165898b0086 0x28741cd857c8087))) (q (q (w 0x228c3d787970e2a 0x1ea4464888b10ea 0x132c11e40838b8e 0x145c2c482790af2) (w 0x1ecc36d8083130a 0x1e9c49087a91116 0xa842e387af0f2e 0x112045c2a70546)) (q (w 0x74411340458736 0x3ac06980cf0b0e 0x20c04589850a2e 0x228c3d787971192) (w 0xa8c2e387a91116 0x2040444083854e 0x20c16b837113ee 0x228c2d9847d0fca)))))))) (q (q (q (q (q (q (w 0xa8c46488750466 0x10c2e387a91116 0x1ea4048806b14da 0x15c449840438b8e) (w 0x1e4458e65000e 0x248400380451439 0x21d43d8870f0f4e 0x384c3d488c91116)) (q (w 0xb0c0ef86db1566 0x1f942e387b30dde 0x1e3f380910086 0x59c3018275109d) (w 0x180c3f140439036 0x1ea40218e110fb6 0x272a021c2810b8e 0x22b44288231093e))) (q (q (w 0x207407081670c06 0x1ea443c804310b2 0xf62021c2810b8e 0xba469581391b56) (w 0x23243d9868112ee 0x1e9c49087a91116 0x1162e387af0f2e 0x1ae075814d047d)) (q (w 0x171c3d986db008a 0xa3414282bd0582 0x1c3f380430fca 0x1e17682f30316) (w 0x1f72021c32907bd 0x1ea2003c7df000e 0x3602022c5c704ba 0x1a34320805d1606)))) (q (q (q (w 0x87c2c681fd0252 0x23bc05b8dd90436 0x24843d9865d0d02 0x63c2e387a90f4e) (w 0x342a040c7e5017a 0x112041c271167e 0x1f74003808111ea 0x181a022c01b0fc2)) (q (w 0x18d457b85311a16 0x63413b89248103 0x8c040855f069a 0x8e42d880515ee) (w 0x114040c2810fd6 0x11600d87e1000e 0x114003811104d5 0x22e16c89b48113))) (q (q (w 0x3764364821f0bde 0x197414588ef016e 0x171c3d4888b0f66 0x15b405e818f011b) (w 0x222048c045000e 0x1ecc32e809112f2 0xd62044c0450b8e 0x1ea447780df033e)) (q (w 0x63c2e380b719d6 0x22447a8813017a 0x11414580070ada 0x23456280de8113) (w 0x1ecc3d4865d016e 0xa2c04488270b86 0x6c003856d008a 0x208438880e8808b))))) (q (q (q (q (w 0x44407440898b66 0x23602280070fd6 0xd34299807d035d 0x2a2c312810b0bc6) (w 0x16cc23e86350dc6 0x157c13e82b680fb 0xf3c22883150876 0x2462d9847d0c6a)) (q (w 0x1f6a051c29900f9 0x3a602280a78016 0xd342a0855d0b05 0x76469883b70222) (w 0x2a2c15080910586 0x3f62d9847d0c6a 0x3f408489a90145 0x8cc2f58045000e))) (q (q (w 0x3a42e187b30dde 0x157427440a3811a 0x33b407ec34d087a 0x18d469883b702c2) (w 0x8cc2d9847d0122 0x4062e187a91116 0x404545810900f9 0xa042d9847d0c6a)) (q (w 0x3a402280070146 0x1e00d87e1011a 0x20a022cd0b04e1 0x1f62d9847d0c6a) (w 0x357a003c0070fbd 0x150c5724083837a 0x9441d6834c811b 0x16cc2ee862f15ee)))) (q (q (q (w 0x3a623185988147 0x12b416d874b0251 0x87c49384410332 0xa2c36480df11de) (w 0x2dc3d9865d0f52 0x171c07483210fd6 0x4064bc87ea81d3 0x37a074c0e9000d)) (q (w 0x1f7a081c2051626 0xac2074c2ed01d2 0x426102821b0fde 0xf62074c0e90fbd) (w 0x143c5208c630ba2 0x42e151828b07fa 0x2c1c010899f19a5 0x24843d48879093e))) (q (q (w 0x34620a6c5bf0f4e 0x1de42bf416185a6 0x17ea0b2cdab148a 0x1c542c0418b8802) (w 0x36ac732818b051a 0x20644be8afd093e 0x2484445856d1036 0x1ea43d787970f4e)) (q (w 0xbbc097800b0b8e 0x62a0c6c41508fa 0x105423e87e30a1e 0x143c0a68b088317) (w 0x62c14287e50fc6 0x4bc2e387a91116 0x2534003818d0fd6 0x14c3f340e981d2)))))) (q (q (q (q (q (w 0x1f7c176800701d2 0xf8c1de8762800f 0x972074c5db1b9a 0x3a20a6c819079a) (w 0x229404b80cd059a 0x232436d82bd0172 0x1ecc32e89790f52 0x1f7405b88f50b8e)) (q (w 0x11f42d884c3029a 0x25e09685c70f52 0x2f54431846308c9 0x20744288979059a) (w 0x1ea432e8097105a 0x1c09685c70f66 0x2e60968006812f 0x210c01683cd0fd5))) (q (q (w 0x211c2e187a90172 0x6c04b82bb104e 0xd34004806e812f 0x2d8c1b58077020e) (w 0x3a5c68582b3122a 0x177442d88051852 0x1f8a004c47d0c62 0x2e400487eb126a)) (q (w 0x218a004c097000e 0xa2c21e8bd500d2 0x21441668dd907c6 0x171c3d488c90012) (w 0x263ee80b9016e 0x18c46148d0b08c9 0x210c1e682cd0fd6 0x211c2df87a90172)))) (q (q (q (w 0x1c00d8009104e 0x1c0ab800702be 0x1be16683d68013 0x1de23e86310089) (w 0x16c43188c290089 0x11600387eb08fa 0x1a3411284b70d75 0x259c387801d024e)) (q (w 0x1ec414683eb1192 0x11042e388a70f52 0x2e9c3e08dab15ea 0x263c409897d1032) (w 0x4cc48a401d903a 0x83c0708c91001e 0x74103816702ba 0x1c00480b902be))) (q (q (w 0x16345564009808a 0x29b44b38b07057a 0x1ecc36d87e3059a 0x1f743f385bf0f52) (w 0x11400480b902be 0x1c0ab82ed000e 0x3a9470d40078fbe 0x290406d8dff0b0e)) (q (w 0x1ecc32e850f153a 0xa2c2e187a91116 0x260fc88c107fa 0x189200ec14900bd) (w 0xa8406682f51996 0x1b6c6be8ba305c6 0x75a022c5b30f66 0x101c202859d05ea))))) (q (q (q (w 0x2c449b405f8b66 0x15e42868622812f 0x11f42d98aeb0a86 0x1ebc3cb81e70fd6) (w 0x42205cc0070b8a 0xa2c66d8bb11d16 0x1ecc32e86ef0c12 0x171405c87a71242)) (q (w 0x18c408040b9800e 0x197423e80b9008a 0x1f9c00385c50f66 0x19a2022c2ed0fca) (w 0x2e65008a85019e 0x2a1450080cf0659 0x37ec66a857881b7 0x1ebc377879703ce))) (q (q (w 0x150c15085c70f66 0x30a4402885b1a16 0x1fac00380450c62 0x6e450087dc808b) (w 0x21f421e82b1143e 0x1a9c32e8bb10d92 0x171c3d98cdb0dde 0x11f430481e70516)) (q (w 0x274a070c045000e 0x9a4334864d1582 0x2ec447780b10546 0x1bbc0f3828b12f6) (w 0x11439686a70db6 0x17043d9865d03f2 0x39fa022c00701c2 0x2c654280db154a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,140201960611880),(4,1393961290351168142224417287195699338000269316),(5,1499188),(8,139102650531924),(9,123624766480036293507194898),(11,544973491284549637),(13,8120885333),(14,10920936402533069692935),(15,1387146622072692741),(17,1148557009375387836),(18,1576312102153994317),(19,1139528365683712054),(20,140200014700596),(21,139104395911356),(22,1139536064412196919),(23,2040039),(24,940911809300270739797830410321),(25,10920981455022487576612),(27,1697904891965546503),(31,153936392781831),(33,102761830983075715038216201),(34,631421963517775599293182943285),(35,7379269653164534194229),(36,76473265985273360310304932),(37,999918978540880073),(38,16175112264),(39,136903627776200),(40,418884249006514254),(41,140203907539145),(42,59157542086740174518172456601220333572),(44,16174882856),(47,8377266582831528379438565226373161),(52,1032519373351505834279147479093),(53,767553957333016594735755001877),(55,126035128889805807785943093),(56,110510717608070),(57,900795251014271017),(58,140204444614875),(59,1148557009710932174),(61,13758529669),(62,140204713058519),(63,139103724814389),(64,1148550410560045117),(65,33549831559837081724575750),(66,1139537163924963430),(67,936861981587079302),(68,77077913299450121656123444),(69,63140865403075183619903355176106631172),(70,9408965499558934593647),(71,103374595022301687643037749),(72,9408924965513020825782),(73,1139477233024032821),(74,140203907580111),(75,1531274456545533971),(76,1387143323403567124),(77,155037179535383),(78,114859316620756203868667949),(79,139102516093015),(80,140754602860745),(81,1148557009375387849),(82,9408879927867479810249),(83,442420),(84,77380661420850671200747726),(88,3300891426404963232922760262278802165926797316),(92,402940847138429185883768584979377572618244),(93,9334953287748799856712),(94,1148550410560528556),(95,14430150857),(96,15504023624),(97,14094924830806597050415),(99,38388006967750691788636218),(100,2576175538829058658270327574175766),(101,6247616059698279057990594119508021),(108,1396163717401862163),(111,1878069771338424340),(113,563016480049242132),(114,14094753694022233456687),(115,14362787991),(123,15237582630763155349583),(124,633901168695797712713644966103),(125,1032507282617142326724179435561),(126,4237490079238677873039267200119023968900743293),(127,3800484190580992712726),(129,69292256571965528023586914565917868052),(130,16712081448),(132,487335527264514725142755467975847980662804),(133,34714767393885434837149437263323561357098654932996),(134,16711753768),(135,139104932790487),(136,16175112232),(144,4612194981816908029997),(145,13134568224772871004165),(149,13909417057456000319541),(150,15504023592),(151,15369576488),(152,14362312789),(154,125905692565556),(155,1130529414310109317),(156,102762089251001896586608646),(157,7646780419249644063213353758695478),(158,1026915284114505769),(167,124833692506832999490854967),(168,38387896287281850947977286),(169,933437317691589854942084800532),(170,1153061709051265225),(171,16175128616),(172,8377397775154481604560202139869225),(173,762659319474420817512376729604),(174,127005875298344),(175,15503794216),(176,13134590742771008184397),(177,4686026989708967002188),(178,517290349103961355002011551302903629463596),(180,1035927981531652137),(181,136901613223976),(182,136351857418281),(183,38388006967746293205286953),(184,1144053407936053374),(185,115463779539564123392483348),(186,1080990369708572713),(190,9335133490566223437876),(191,940923895053576465297988460552),(192,139096341798996),(193,933516806482952131245741875241),(194,220455974060076),(196,65289853135181856356343849),(200,11363464595622852960301),(202,14020966716627682312237),(205,1603336997245001773),(206,1000371018179327176932072497205),(208,38094200269642665573419764360568516571852498608164),(209,3800484190580992712759),(210,1121531563320451256),(211,136905372655800),(212,38388007003780038093422652),(213,1540300897656692758),(214,15237582624166085378086),(217,933445177628139969417761447958),(219,68623951143336044415546874062252351492),(221,1052357243690982082456530075695),(223,20771479601470699795836323605172903977),(224,1612345296145604655),(225,76170738909532131192266790),(226,11364455386441161293829),(227,886449696736189490349335699463),(228,8322211925),(229,465555461452709065829471678365577217376260),(230,1121528813132112079),(231,1042376646607885942260190543913),(232,13577312604388663615561),(233,169328347742227),(234,103374594950229797806350343),(241,17114800329),(244,1022603762376758858507896021054),(245,33551454891329966674599942),(246,255046176606008894308208680980),(247,4649007399672738357326),(248,765085332285332756179924254773),(249,2515298598248603967193475201966124),(257,7748821399743546596138310248661047),(258,1387177408666705940),(259,12282388532),(261,139102516609076),(262,140202162692246),(264,1540278906820091926),(265,1026935627428962436),(268,500916581984136038193183581753175336927273),(272,38387896287285699708321854),(273,103916265185332),(276,846777896962129972),(277,846777896961998900),(278,828760198978109492),(279,846774597487591476),(280,846777896022474804),(282,1697926885889466390),(288,1720444885033345071),(289,93089501958331363569590276),(290,8855473099851636269140),(291,1720444884832100399),(293,255046176679849913798575333396),(295,3800421137434477232135),(297,4464526443736700723220),(298,136901614297140),(299,136901614297128),(300,13909340484165022703657),(301,38388006967745193089605705),(303,1148557009308401879),(304,77077507475602247387824328),(305,1720444884026368059),(306,1396149423549374486),(307,7969952822025702654004),(308,222105577119788),(310,77380661402831873436647614),(311,126035017979635242799349786),(313,102762089251001896788328454),(314,1032497607963904402924228911156),(317,4686036011201268883526),(319,16711983144),(328,4575067281746565644332),(329,42540468493657344861494959228025413673),(330,933484170282439871681886871593),(333,140204712878296),(334,16980090932),(335,140753663353045),(342,6287861432944607357505312550699014),(344,4648863265240792809516),(346,9445818453110751420620),(348,56830744057007139340762399377944125481),(357,125905154768936),(360,178676478173188),(362,14093884496544566591535),(363,4169369527510876241969),(370,1860040528415645746),(371,119997324857331061931450372),(373,1139547611030266004),(374,14362288213),(376,1026937276696404133),(385,2250741493062791380996),(390,54504960145278104104783959583291932678),(396,140204444418263),(399,9445881502405955821775),(401,115154243088435036375621705),(402,76473450385156253764493398),(403,4686017986907825840183),(412,139104932765880),(418,224306412503116),(427,1711436586065436741),(430,126941195970631135958433804),(431,38388006967746293205024828),(432,77380587588826833606058184),(433,500916747894189641754026864783516080586756),(434,77380587534777040806412476),(436,51510160955242453305135406470371016710),(438,1860047126156468231),(446,1387137825644027909),(448,886453927976558133305177079814),(452,37783433377473435775156301),(454,9076770979996205965462),(456,9445872502353795154133),(466,1148536116573970630),(473,9408924967162623992009),(481,38388006967746293205286972),(483,14757823148216879308818),(485,117112150016204),(486,15385147569556373020725),(496,108203546837467422882717769),(498,8449599697538193727694),(504,111225861386503992262369317),(511,56630687752199),(521,1121517267924459716),(531,1810556),(537,1153058408301518900),(546,191323345494100),(548,6004321182253595136336352428212229),(551,102768029715087028675313670),(553,9445872508401713111253),(554,120411020501140),(556,121510666346702),(559,49182916603560622927600243270150668292),(563,1261048031395102725),(565,8458066892318872296220172021776456),(578,136903896260808),(589,140752254075095),(596,222105442885678),(597,30226466282644251840389124),(601,17114734811),(604,10330568534580795875348),(605,9445881516150320717996),(618,13909417057456738852951),(619,1711436584253612092),(622,6653432572926306143529197363601478),(623,1139536064412590180),(628,517271738188315170049328972197987919831132),(643,1031446375224221897),(649,111234310058345647269781549),(652,940933566386332928225162371080),(655,762659319474213650280250245124),(656,37480832969673354212917292),(658,1540282755446136851),(659,37480722248663321169739820),(660,3726625148993387438100),(661,4888627757517009094939016997478540),(662,114861087508179586625478697),(666,136905372696792),(667,1697912591500353589),(669,8892321549808993599661),(670,633901773527669423100053332169),(682,572025880273846332),(683,54500903688123730711714248537684688914),(684,38085258954455229361668140),(701,911213333594141958286417928200),(712,1108007568553976006),(723,14020097521898996146268),(725,114860866151763647184617532),(740,12028209428465325760518),(741,8782592860015680197878226360614916),(748,153941761490952),(752,4686022494356817502249),(755,51509653795967158870557896596041039911),(756,1148536666665402503),(759,4612240027708249514004),(764,8523368657785120546951),(766,1139543211306033340),(768,3763527650938406232117),(773,767607452300534540426730086422),(775,140754602918104),(781,14430150708),(782,1139537163924217958),(787,1153061708313116862),(788,14295408692),(800,213856219611140),(801,3210116313280722427957),(802,216055242866692),(803,218254266122244),(804,563000536660877332),(805,1121500773102043188),(806,222652312633348),(807,3318039),(808,13909417057456000262197),(810,15385147558008749203476),(812,1657386790648389669),(813,31131979875570177766735876),(814,3547445),(816,2656511300495478931460),(819,1477231810236194886),(820,17531453724441157293981700),(822,213858904293420),(823,216057927548972),(826,3173083187703512612868),(827,3320765255823988736044),(831,13909417050858997809199),(832,3547417),(837,3350811),(839,3252517),(842,4650222623863016916914412688895564434901418028),(844,3252519),(845,12685000756),(846,520010942184143744762766819401204899364908),(847,828760199582089268),(850,31133049971391630768676886),(851,3547433),(853,13209409044479287631951),(854,217707194990636),(855,1112515566226948150),(856,222105241501740),(857,224854020571180),(858,13577366650333441073193),(860,732948758531360015135107252228),(862,572025879401029680),(864,222657145061452),(865,126045163959114853190877234),(867,61147003104704680988952183158996320300),(868,68725651447861),(871,4169459600602734051369),(872,22065183851956492959006742),(875,31133049971391631775309844),(876,11437553313092724973609),(877,3547447),(878,224307217989731),(879,1878068121400131634),(881,140203907473598),(882,15827698275144519827476),(885,2629753),(887,3547457),(888,1720444885033148487),(890,1022420481855488052),(892,3318085),(895,3252551),(896,3285319),(897,3318087),(901,93698687734529903271772181),(902,3481929),(903,3514697),(904,1148557009711145189),(905,9408979020803646873652),(907,217709342736460),(910,3318097),(911,3318109),(912,3318111),(913,504452641725202508),(915,102763269865144461029916692),(917,13909417057456738656304),(918,11363757328498919055401),(919,38388006967746293205008432),(922,4685981931720245878804),(923,8412688192242478899252),(924,32644797613789417134792777),(928,38387564223370526038982704),(931,6287802010311564384735479185162244),(934,15385039458423552778281),(939,812186592452325402544458235908),(942,762589200042650530363560067078),(947,15385071001765033975876),(948,37783101282031965672456265),(950,13208377720165357707305),(951,37783101291044111051563044),(952,38388006967746293205008422),(954,3449191),(955,3481959),(957,4685981958111746252841),(959,572025878461734967),(965,940942028867065720432688177160),(966,115465624213971494951698470),(969,15237402456538739040278),(971,3481969),(972,1153061706836664527),(973,1860053722890649650),(974,544968543817842708),(975,544968543952085012),(977,970653193461077826065112825862),(981,140751918457033),(982,51509653795966252102374680833059602436),(986,14647106647829904506884),(990,10920927395334150496294),(991,1148550410896343247),(996,950362887817560116),(997,4685981958111276752969),(1004,116556286443604),(1018,4686017986905678192681),(1020,139104396025908),(1022,544969643463712806),(1026,140204713033943),(1027,1080925488924762133),(1028,454910296507981865),(1031,12215050373),(1032,38388006886672702141603886),(1069,140204712845502),(1079,1720444885033271358),(1080,1540282755446382614),(1082,114860497212371975625351241),(1083,1720444882952806462),(1084,3416421),(1085,314470926117851349312487366718),(1086,1387155418501308469),(1087,1387155418501275701),(1088,14295834757),(1089,3383639),(1090,26297162171447533185196040),(1091,4464575975085928947734),(1092,3383607),(1093,3416445),(1094,11437553339481138307113),(1095,14093884496544566927422),(1098,990911774722244748),(1099,139100570148916),(1101,15975159623998408925225),(1102,38388006967745190941876272),(1103,140202699505868),(1105,1711436583985127484),(1106,1396149973036736534),(1107,4612231013362706186300),(1108,1139528367697477686),(1109,3383679),(1110,10000318516),(1111,4612240023311276949550),(1112,38388006967749042118557776),(1114,4686017992406457892926),(1116,1441220604396478512),(1117,427891448395448396),(1118,38388006967746290587762729),(1121,1391681012522254396),(1123,1130504672546816052),(1124,3416405),(1125,314473646385412919117069566022),(1126,1540282205959020614),(1127,950360687451996212),(1128,990910679573217332),(1131,1720444884831944759),(1132,3137857),(1133,2875675),(1134,69823436044574058253271172),(1135,14647975832658959728644),(1137,1387138925356941332),(1138,38388006967750141495722032),(1139,3023207),(1142,4464494902046164852741),(1143,1697903792789823493),(1144,102762199935973787097989140),(1145,11363464594522804396052),(1148,9335160512713877790870),(1149,1032507282617245916113484423228),(1150,490943492714561614),(1151,4686017992406457573398),(1152,1139529467276443796),(1153,105015844151461),(1154,3416373),(1158,33854018585813373099032620),(1159,2924885),(1161,125743375140492324460707844),(1166,3449209),(1167,4464575984433589985302),(1168,3383655),(1169,122060287877321),(1171,15384967400829514850324),(1172,140204444418232),(1173,140754468667600),(1174,4686036011203685105772),(1180,972894631259349140),(1181,3121463),(1182,1396185707164614694),(1183,16979533911),(1185,7261870235288784176542525006733350),(1187,1661872247864344617),(1189,1121518367771648213),(1192,1477224663142137861),(1193,1387141674270367780),(1194,178676679950412),(1195,140202028376212),(1196,9445881503505534517449),(1197,1481734860644581396),(1198,1396149973036736519),(1200,107603732989098573951705156),(1201,8458074323888448941119745254866988),(1202,13134969046239419998249),(1204,3121495),(1206,49187399172077681730493227701281079337),(1210,1396185707164639270),(1211,1261048031529304071),(1212,1387177410411552821),(1213,1387177408398270484),(1214,8855464076159572877366),(1215,1720444884026351671),(1217,114861530230045053041614921),(1218,1711436586065731629),(1219,14020088513050473570349),(1220,945901049773382152848377610295),(1222,140204712845525),(1223,8412616117598292582454),(1225,59153161108548706944126578513578147876),(1226,224858516987950),(1227,1387155418165714980),(1228,16643711061),(1229,309519165997400627436425879556),(1230,140754468937943),(1231,13208377720165357772847),(1232,1603349094557589572),(1237,1130507972356915350),(1238,32644723813294625893433412),(1239,886463599641378489965073776712),(1240,544979540276461636),(1241,765085332285332760028214951989),(1243,8855400995527280353366),(1245,4686026997956444872742),(1246,13909417049758412234790),(1247,13208364209366475989071),(1248,38387933162751200804347982),(1249,314470926228392185669124931588),(1250,30528587061584316315541524),(1254,15385156547615750807578),(1255,4649875535183960970573097234963154189330718724),(1256,16980295801),(1257,1396146124611698710),(1258,972894631594459229),(1259,7748194939520539385906407246585900),(1260,1711436586065690677),(1261,76473745650163272048615625),(1262,126035128835757662777286697),(1264,37783101318059662709833774),(1265,111232539107862523746336813),(1266,1108007568553975958),(1267,14227513365),(1268,136903559790678),(1269,125352715100269),(1270,38388006967749042118574128),(1271,1720444885033271351),(1272,140752388227165),(1273,213858702778372),(1274,21460573363691889757585447),(1275,1810638),(1276,32644797613767974040444964),(1278,93694038664121072536961028),(1279,11363649242107861958661),(1280,1333105625097642022),(1281,15237506057473788264470),(1282,77380587498748243787415740),(1283,169328750534676),(1284,38388006967750141026107440),(1290,13578244852260778000429),(1291,3121509),(1293,1040450275608510671),(1294,2535600807638517566212861573054508),(1295,122060556394697),(1296,14295408774),(1299,1720444884227964975),(1300,16712081480),(1301,38387490413869084560539692),(1302,1002834799664626950784156082197),(1303,13577312605485356417069),(1304,34156213174254881468710950),(1306,15237582624166085443646),(1307,1261029337617039367),(1308,1153060607324954825),(1309,517250301749860366105068318181662843682862),(1310,17181638861),(1312,14020088513050473963580),(1313,6896328775944088573362408406745108),(1314,1657386792527716400),(1316,563017031751532604),(1317,572025880273715260),(1319,4464575988282216226838),(1320,84634179273845880473698312),(1321,572025880273731646),(1322,1035945576267300947),(1323,8855401035659521876039),(1332,1144031967324389497),(1335,14905230449475850674213),(1336,13577375657532561612848),(1338,1612345298226036774),(1342,1711437685778513980),(1343,59485184131476656944752196224475840556),(1345,4685981958111276490793),(1346,10330559527381406916630),(1347,9445818454210464374985),(1348,1720444885033402430),(1349,77380661402831873436532908),(1350,30226466255621554296102916),(1355,15385147566807594008612),(1356,3136320334185749331972),(1357,127008291610825),(1360,140204444393656),(1361,1333157302144147492),(1363,117111747322004),(1364,13208364209366676987945),(1368,15237573608719084118071),(1369,170428463505427),(1370,544961945942671368),(1371,544961945942654984),(1375,108203546837467422681391177),(1377,1035945576267456614),(1378,11363685274753373151252),(1379,13208332683067693391913),(1381,114859316629765052390809620),(1383,13208440776058035019846),(1384,111225344823614089892069413),(1385,169330495414325),(1387,4464607518425262399510),(1389,14020097521898996146236),(1391,13208377720165559361615),(1392,1711436584052031547),(1393,114860570999345522087223366),(1394,9408965508355497582782),(1395,1720444884831576111),(1398,191323345494095),(1399,1040453574143418569),(1401,114859316620748507757060116),(1404,13909417045359224873001),(1405,118209782145156),(1406,1878069770868924493),(1408,14021128846212858519629),(1409,1612345298024325127),(1411,4612231016111485501508),(1415,13134644792563942072388),(1416,1603336998922854436),(1417,33853944789819433645621292),(1418,1031444175731146949),(1419,210015244501051),(1422,1612345298225651719),(1425,1477224663142154281),(1430,1333088032240345093),(1431,1333121018260430853),(1432,544975691784421417),(1436,139104932782264),(1437,1878056575655616589),(1443,11474325221644538396692),(1444,1540298698364862486),(1447,1531274456948449348),(1449,4612235513113841639501),(1451,463918595073040425),(1455,74357129233564152391712914),(1467,115154353777909426801123369),(1474,4685981949314176983048),(1475,13208332681420103868489),(1476,13134644785966536564809),(1477,15385134050510751096882),(1479,216057591799814),(1482,1396172513025081391),(1483,6287802010311564371225781291073540),(1486,76774168810668620150923305),(1490,563016480049487932),(1496,11806479219254102499369),(1500,463918595274367017),(1504,114861087508182335404671029),(1507,139102651064453),(1508,13208377720165357969481),(1509,14093884491596093440062),(1513,9076770979996407218326),(1514,141304357945456),(1516,224855966539780),(1524,1031445275242807497),(1525,120960709206164),(1528,1153060608667197628),(1532,1603340847884836900),(1534,572025880273862718),(1536,1531276106215890964),(1537,1540278906820018231),(1541,563016477566214180),(1542,1387141674270367764),(1543,563012082606710825),(1545,9445818455310043111625),(1546,140753663410396),(1548,77380587539281740146843854),(1549,3539065),(1554,93091014622874453569339398),(1559,153941627289608),(1564,1720444884832075831),(1566,1080994217999245484),(1567,122060287942864),(1568,1396185707164614678),(1569,1396185707164639254),(1577,1031445275242733716),(1579,1441221703773904944),(1580,110016271317446433922424869),(1581,1396185709312139317),(1583,572025880273846364),(1584,1657386792661942313),(1585,1711436585126035509),(1588,1117019166727536681),(1592,140743864459345),(1594,7932955736241568268438),(1599,1153061706836607183),(1600,1387137825576951828),(1602,30829748465705265861550086),(1603,140752254009439),(1610,2576175538829833489089161882615852),(1612,886453927976544622506294968326),(1613,940933566386332928225162371142),(1618,14631444681),(1619,1860038328989499447),(1623,218257957208073),(1624,15385147558008279416877),(1626,13909236889828251287559),(1627,139102718173331),(1628,140204444295352),(1631,812187196989031197201966637124),(1633,224853684822022),(1634,136351858475049),(1638,140204444410040),(1644,140752254075087),(1647,1153061707105108183),(1648,139102651064468),(1651,1657394489444892719),(1653,544982288719904821),(1654,140203907596508),(1656,12101528030948740333609),(1658,504452641725202501),(1660,1540287703248609299),(1663,13208364209366475923529),(1666,1261055728110698504),(1669,16980353230),(1674,567505785891438668),(1675,12618036865013211799574),(1679,1396163716931960851),(1680,15385147574503101579341),(1687,1148536116573946006),(1688,140753663410381),(1689,1657386790648406055),(1690,139102651064516),(1698,115457101791187840623108118),(1700,12544168821175965876229),(1701,38386900045993434027507756),(1703,1786065),(1705,30829305680793252013326340),(1709,1387164214124453908),(1711,17531416839961858464342022),(1712,14093884489945752133694),(1716,418884249006489676),(1717,13909417055807471452239),(1718,12618144951404268740681),(1721,27203967239142594794635270),(1722,1396163717401862197),(1724,10920927384338698674184),(1727,14093884498193834369086),(1730,846789071355323762020052467734),(1731,10920936392637465042952),(1733,12101528030949210136644),(1735,140752388268240),(1737,1697904892972613687),(1744,224854221955118),(1746,107598198429891477224464425),(1750,1333105625097642020),(1753,1711437685778645052),(1754,4686036006804967055413),(1756,762647537650246963435265237012),(1757,13245334270803194994789),(1758,1878047778421571637),(1759,34156176249234388490338350),(1760,4686036006804967432262),(1762,11363649245956354228265),(1765,38388006967746290587762736),(1768,6287802010311564384738779330871317),(1772,15385039467770274086965),(1776,12618144960200965808201),(1777,1333121018059104264),(1779,13134536697925339521029),(1782,210015244632123),(1785,122060556402889),(1786,10920756244804012417032),(1788,1657386792527724585),(1789,1441214007326769193),(1790,1711436585126060123),(1791,1711436585125765173),(1792,1153061708313116735),(1799,14093884498193834369118),(1801,1441220607819104301),(1802,1657386792661942317),(1803,1787968085936906244),(1805,30829748429675369062522886),(1806,13577362146732807004208),(1808,4686036011203685048382),(1809,222109872152620),(1814,66524614721584),(1816,1333091880732368901),(1820,1261055727171174407),(1821,108202661326193491427246103),(1822,37782363340203724858834988),(1824,1657386791655301168),(1826,123625283092460846325055492),(1827,1531276106215891012),(1833,12214525975),(1834,558497487125069900),(1836,115465033918169381509677135),(1838,1819484489450373164),(1841,13134644792563807584292),(1842,208915598770235),(1848,1387137825308483604),(1854,9408695262138332397718),(1855,1783487578738401321),(1856,13429788191944442880044),(1857,1783494178157273166),(1858,6896266878942124277306173086023684),(1860,30225285519868054475153412),(1871,572025880273346599),(1873,114852565035847539832954901),(1875,1477232909882040388),(1885,224855832305670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11617680450fcd 0x8fc56b82a10119 0x51c2e387b30db6 0x36e522839e811b) (w 0x3c411e82011d09 0x2804030805b01de 0x1ecc35386db1b0e 0x51c2e387a91192)) (q (w 0x544cd816480b7 0x9640198d870a92 0x222c46486a703ce 0x384c3d787970f52) (w 0xa142e387b30dde 0x16fc3d986ef1bf6 0x28040df805a802b 0x1ecc35381e7002a))) (q (q (w 0x51c4a181470b7e 0xce0398086802b 0x23417a859d0749 0x17c066847d110e) (w 0x16e2e087a708fa 0x248c54d80a50699 0x114053405f882a 0x20c40338d8680e7)) (q (w 0x361c3f2408790ba 0x1ecc35381e700ce 0x23600380730b82 0x21c04680151055) (w 0x16cc1f7804503ce 0x1ecc35386db08fa 0x1cc2e087a71242 0x1f9200ac25f000e)))) (q (q (q (w 0x1cc00a841500b6 0x10c0bd4015800e 0x150c08980ab18c2 0xee457282290456) (w 0x1ecc353859d0b4a 0x1ebc3cb87a91192 0x2a8c26c404383ce 0x10c11486190226)) (q (w 0x1ecc35385b30b4a 0xc6c0668d2f03ce 0x1bd411888ad185e 0x44c033868108fa) (w 0x79c3d986a71b5a 0x2b9461788c68087 0x37ec2b182a1046e 0x44c02182810d36))) (q (q (w 0x1140338a011b5a 0x1a9c34086ef08fa 0x5403985c10f66 0x34ba021c00703ce) (w 0x30bc18d80cd0f92 0x3802046c231115a 0xa0434d8dfb0ac6 0x36b40218113011a)) (q (w 0x1140f387dd00ce 0x1a9c34086ef08fa 0x331400a85c10f66 0x16f400380730466) (w 0x5600a847d00be 0x1f9a021c41500b5 0x28e44ac4015802a 0x3182022c6310536))))) (q (q (q (q (w 0x19c1cd833106f6 0x5600a82ec80b7 0x27cc076868d0d71 0x543ef405f965a) (w 0x1ce2bd8218802b 0x29142fd81ef07ed 0x145c2c385d11bf2 0x2360f3828d130a)) (q (w 0x3412052ce410b55 0x292030c0611c62 0x79c3348525057a 0x23413487210546) (w 0xdc32640a581ae 0x9a40528d1f156a 0x1e5c06b808d0db6 0x222c3d388830f5e))) (q (q (w 0x1a9c0f380610f52 0x27f42e087b30d02 0x1b6c0f3808d00c2 0x222c3d986a70d02) (w 0x1e5c3d388830f52 0xde06b85c10f5e 0x2bec500813f1cf9 0x167c27881371062)) (q (w 0x26ac0b68028811b 0x2340e1813f0492 0x21742e287b30d4e 0x178c2a1855b069a) (w 0x208425d86270b3e 0x16cc42d847d0c4a 0x1b8c00386350b7a 0x6c3f082a1002a)))) (q (q (q (w 0x222c4f885f68053 0x171c15e808d8f52 0x17342f1834d075e 0x18d42d9847d0c4a) (w 0xa415080150dc6 0x10c043402985da 0x17043d986a710ba 0x4d4178853a8087)) (q (w 0x10f46098cc50452 0x15b42de8b130be6 0x1f92043c3af069e 0xa0414580871552) (w 0x1ea44458233011a 0x10c1d787a71242 0x167c2e685e3069a 0x189c31285430ab6))) (q (q (w 0x16cc42d847d1516 0x170400a86e30c6a 0xa8c15387e1000e 0xa600d80290542) (w 0x18d42d9847d1515 0x6c014818f0fc2 0xb0a014c0150542 0xa400a86eb0102)) (q (w 0x38b2021c01b0fc2 0x18d413640818516 0x8a2043c47d0b66 0x17942748cc51206) (w 0x254310843d0b3e 0x2441a683a70aba 0x2c1408d31010e 0x1ea4377888b0586)))))) (q (q (q (q (q (w 0x5431a85bd0f66 0x171c23e85b3000e 0x1f8401480430102 0xa1c57040298036) (w 0x369405188128087 0x20640d88191042 0x16340fd82d31325 0x46c43c8dc50e9a)) (q (w 0x23646f86ac810f 0x24641087111031 0xa4c4fb847d19d9 0x1c31a81d90b7a) (w 0x14c00a80bd0052 0x542d98091002a 0x201426d88548123 0x1f8400a80910ab6))) (q (q (w 0x20404440918036 0x2063d48879094e 0x21740298da51061 0x15b404382810046) (w 0x21e43d9865d03b6 0xc8463440238f52 0x14c4184087894e 0x2040118713010e)) (q (w 0xa400380150b7a 0x8e2e3847d0122 0x14e2ad88050fd5 0x6c3f080150046) (w 0x1f603e80148047 0x1f442e82bf0529 0x170400a86350052 0x5402980070046)))) (q (q (q (w 0x3f2003c01b0fc2 0xedc60a84b308c2 0x222c23e85b30c6a 0x76400a85c70f52) (w 0x1e1768029000e 0x1f7a011c11b0341 0x103c61f4007800e 0xf241308591070e)) (q (w 0xa62d98007081e 0xa601480bf000d 0x14e6b48cb10ced 0x84a03bc5b300ed) (w 0x4b41f68493101e 0x103c1068aef08ba 0x25ec0558029000e 0x103c50d80770fd6))) (q (q (w 0x197400380290792 0x1f63ed85c10f66 0x23ea03bc0770fd5 0x1f9c14587e3018a) (w 0x4b42e387a900ee 0x103c50d820d15f6 0x1c1e4802900fa 0x17a450d826680ef)) (q (w 0xa403b83c9081e 0x18d414f4029800e 0x30fa014c0070052 0x1ec43878b230732) (w 0xbd420780290b8a 0x1f7400385b30b22 0xa623e8007017e 0xaa444d895d0605))))) (q (q (q (q (w 0x2c4a03bc6db0db2 0x1f9203ec72d1b8a 0x845464081805e 0x2414493821f1ab6) (w 0x22631b899c810f 0xa7a048c417021d 0x2a1c24240a38c7a 0x28f41a640a58c7a)) (q (w 0x2960e6863d014a 0xf0c3f240a7882e 0x11b414587e30fce 0x11f458a87ed017b) (w 0x252c209847b08ee 0x2a2062c7eb005e 0x11f4248831f01f2 0x1f7a054c63300ea))) (q (q (w 0x337a062c0a7018a 0x24406240e18c66 0x105c24d40c5887a 0x22a074c43d0c72) (w 0xe6c4f0408b859e 0x3e62a289ed1412 0xe6c1bc89471c81 0x29207cc0f91176)) (q (w 0x20b2052c417087a 0x216440381ed1be6 0x3e207ec28b181e 0x79c45e82a50556) (w 0x13d414587e70fba 0x3e601783ef0fca 0x3e405e80fd0fc5 0x2a205ec417005e)))) (q (q (q (w 0x183a054c417005e 0x3f63f680f98c66 0x10f405280bd082e 0x3a43f58441087e) (w 0x105c07040a5818a 0xd7c15f872e817b 0x9fc062c28b0fc6 0x29c01787e50fce)) (q (w 0x38405487ec81c3 0x3a43f580a5014e 0x18ec14f40a5887a 0x29605287e8814f) (w 0x23ca054c5450441 0x11ec1f240e1851e 0xb3c4a840e988ee 0x41e17c84728203))) (q (q (w 0x2252087c54d1929 0x267c53f400d801a 0x4d64618c0c8267 0x4de167895b0201) (w 0x19745598ad3172d 0x1fa20a6c1f90db6 0x30c0bc4165882e 0x243c58741678286)) (q (w 0x24aa0b6c2cd07c6 0x1fa40b28639009e 0x2f244578c62809f 0x1b4c3b987c7172a) (w 0x4d432a865d0b0a 0x4d614581f912f6 0x169c2a283231161 0x37043f1417b8a1e))))))) (q (q (q (q (q (q (w 0x383c236859105ea 0x1fb453e87bb1156 0xbc13f828b0fca 0x62e3f387eb0b5a) (w 0xbc13086330f31 0x594027818b0792 0x20e20c5c7e9014a 0x63642f884f04b6)) (q (w 0x210442b80b702d9 0xbc13f818d018a 0x1fa402780a50fd6 0x1b2441d40c58316) (w 0x13c3f580a5018a 0x1e644fb404f8316 0x1fa418c804e818b 0x3a2027c7dd02ca))) (q (q (w 0x252a0b2c47b08b2 0x1fa4242816508ba 0x1fa4017804f02ea 0x24604887e8809f) (w 0x5963f586c90fbd 0x13e02780a50122 0x13c0b6c10d0fd1 0x63660787e28317)) (q (w 0x62c27a80910fd6 0x13e3f387e9009e 0x20cc420880910ad 0x1fa4051804e8123) (w 0x28c04481648147 0x13e05287e9009e 0x232a044ca3d0569 0x542051c30108e2)))) (q (q (q (w 0x2962e7830108e2 0x388c043811f1225 0x87c16b81fd1b96 0xa2c0f88ad30436) (w 0xd1436083bb016e 0x31840e78794810f 0x504368415183ce 0x5960ee80d7055e)) (q (w 0xf0426b89691a2d 0x37c38486668317 0x1d4428a8b8f026a 0x35c0c584751a2a) (w 0x4d617d83ff0516 0xc044418d1510e1 0xa2c4bc86430d8a 0x23f42fa418f8392))) (q (q (w 0x22a0cfc5cf14fa 0x249c6ec821f0332 0xa2c482888b01be 0x66622e83b28117) (w 0x68656d893b1881 0x1cec220843f1b09 0x7241dd80df0c92 0x21d445186c0835f)) (q (w 0x1f0c39987d1033a 0x2a220d8c28b0dda 0x30620dac2c311b2 0x2820dfc39119b2) (w 0x9fc1b041c38c66 0x73620d8639021a 0x106c31c8463037d 0x6fc29e8174837f))))) (q (q (q (q (w 0x106c31c802f08c6 0x1f7c3f487eb039a 0x73602787e10392 0x15dc26e835712a9) (w 0xbec2a285cf1b16 0x1eec3e5847108de 0x1fa20e7c7910e0e 0x239c0e841d78102)) (q (w 0xe7416e41d195be 0xcc419786fb0242 0xafc0788cc30216 0x2294233897b12a6) (w 0x1974445870d0f2e 0x1cec39f86db0d02 0x35c1ff83fb0e86 0x2132085c2fb0516))) (q (q (w 0x13c4228db501f2 0x11743f4841b005e 0x9fc3f141d9839a 0x4d428781d083b7) (w 0x42c0408db503b6 0x7643ee83d50102 0x27d2085c1cd0fd2 0xd7c3b882ab054a)) (q (w 0x2134090c1211b82 0x95c13f89291086 0xbc0278845102e 0x357a09ac28b0fd2) (w 0x134c1208ded1c2a 0x2484455836d0f2e 0xbec0cf81cf0f86 0x1f2c238846f0a8a)))) (q (q (q (w 0x1f2c23684930732 0xa2c09a80810fda 0x106c08583d508ba 0x117407c81cd0fd2) (w 0x20ca09ac7e90836 0x9fc49488290242 0x4d4145881304ae 0x106c0e6810b0102)) (q (w 0x2e7442f410b8fd2 0x13e02787e08243 0x11b4249839902a1 0x303c3f685450f96) (w 0x117407c83d508ba 0x13c0eb87dd0836 0x3e63f4810b039a 0x13d40c6410b82da))) (q (q (w 0x1fa407c81cd0216 0x3a8c54b40f98fce 0x4d606b818e8217 0x3447228adf0689) (w 0x6bc39d8773024a 0xa2c28783cd0ede 0x1b2421f84410776 0x54607c87de824b)) (q (w 0x6c42c68777157d 0xa2c4d980870436 0x1b2421f8441016e 0xeec2e780a30a8a) (w 0x2dc09281da810f 0x1fa40a88081010e 0x26b2051c04f039a 0xb3439c876918e2)))))) (q (q (q (q (q (w 0xbec1dd850f093e 0x10fc2208134824b 0x151c36741358d92 0x1b5c0688d730736) (w 0x1f7405b82fb0d4a 0xeec05b843f049e 0x13c04087df0d92 0x1fa405181cd01f2)) (q (w 0x353c63f89f682a3 0x21c3ef416d8c1e 0x73407c804f03ae 0x63627a8836810f) (w 0x634364843d01f9 0x28c60780f9010e 0x1fa40a8841d039a 0x117429a40878fce))) (q (q (w 0x1f7c3f480870836 0x1b9409a86008147 0x2dc4bc80d70d9a 0x41404340f98392) (w 0x3943ae40fd8fd2 0x546295834c826b 0x1f8a0c6c1bd09a1 0x28c05b852909de)) (q (w 0x21e07e80870fd2 0x20412584f50fc5 0x72405b828b0fba 0x3f402780870146) (w 0x1043ab404f8fd2 0x21e075821a8103 0x5da051c193145d 0x85c37c864d0102)))) (q (q (q (w 0x1a9c0218a490d62 0x1c3c3d4888b0f66 0x20602785c50f62 0x3f60ee8df505a9) (w 0x81402d828b1475 0x1ebc3cb865d016e 0x1c3c3d4888b0a32 0x19c2e780fd0f62)) (q (w 0x1ecc35387a71156 0x1f820bbc04f0b8a 0x21720c7c04f0052 0xe6c59141938c3a) (w 0x16dc35741af85ee 0xaf407788a48363 0x2ac162879f0666 0x1ecc36d8ce11a6a))) (q (q (w 0x13c2df87b10e1e 0x2bec3ed41cd8fd6 0xb1419582f517a6 0x6c43f58d35178e) (w 0x16fc3d8870f039a 0x386a0e6c40f009e 0x24f439a8a27162e 0x2ac3f6846d12ee)) (q (w 0x1fac22d8ce10926 0x1ecc34086db03f2 0x13c2df87a71156 0x17e451041cf881e) (w 0x1f943f58ce10fb6 0x103c0e68399039e 0xb0470e8876839b 0x33ac1ef83e3057a))))) (q (q (q (q (w 0x1f8a0e7c0b7009e 0x7463f282cd025a 0x23240e881cf0fd9 0x1e5c3d388ab0f52) (w 0x1f7c02785bf0f5e 0x2f4a0e6c7e1039a 0x3cc59880cd05ea 0x338469a80ab058a)) (q (w 0x1220e8c067081e 0x2442868281058a 0x289c2bc8dfb07be 0x38740de81b9077e) (w 0x113c09c8c850cea 0x2a14569803d0172 0x1a0437787df016e 0x22ac3d488c90cba))) (q (q (w 0x1e5c02d83210f4e 0x28043d8870f0f5e 0x36b408c81150226 0x16fc3d981e70d4e) (w 0x16dc0e84049809e 0x310c06780768123 0x2443f040778db6 0x1ecc34087e50092)) (q (w 0x1fac02785bf039a 0x292c21e849a8093 0x16f4145863f0fda 0x1f8420785eb009e) (w 0x1bc09688568173 0x1f7a067c85f1082 0xafc152872b143a 0xa2c095898301ca)))) (q (q (q (w 0x1ecc37785cf130e 0x1e5c3d388ab1116 0x1ea402480b90f5e 0x2e4067804f0b7e) (w 0x13c2df87a90092 0x1a04102808c8173 0x514156408d8cba 0x3ac4e9823b0b96)) (q (w 0x7e41be808d015a 0x202046c65d0db6 0x3cc05580ad13aa 0xf241ea806708ce) (w 0x27dc07487e28103 0x20406689e5071a 0x3f44c3808d0362 0x1ecc35386810b9e))) (q (q (w 0x19c3d388ab1116 0x2e420780fb0792 0x13c02485bf0f52 0x5dc3ef40818fda) (w 0x23b4058887e811b 0x2dc10286a70d02 0x13c2df87b30cba 0x33e1588bb08163)) (q (w 0x2a642f781fd0d85 0xe6c09c86751d06 0x280408c8d33007a 0x1bbc06781dd1b5a) (w 0x21d43d787970d4e 0x1ea403788c91116 0x197405b820501c2 0x2c402785bf0f66)))))))) (q (q (q (q (q (q (q (w 0x204046884114a2 0x1242df87b30d02 0x1f8405c8067009e 0xe740b18bca8093) (w 0x19fc15582470736 0x87a037c7a71156 0x30fa040cc8107e2 0x338442a845d01d2)) (q (w 0x28c1cc80810156 0x1ecc32e8e150a26 0x1ebc3cb87a910f2 0x103c2a2804f0b7e) (w 0x21f4744821e811b 0x28d42ea81068163 0x151445582a91872 0x13344fa84ce8173))) (q (q (w 0x1e7415e888e819f 0x2e4067858d0b0a 0x37b40b986b10e42 0x22ac49087b30cba) (w 0x1bc2a280b98f4e 0x1faa074c04f0b7e 0x3a405580b70022 0x2344f3808081d3)) (q (w 0x1ecc32e80e90146 0x13c2df87af0f2e 0x2e42df408d8a8a 0x1d5a05cc545009e) (w 0x3c432682ff159e 0x2e405b80b3015a 0x1c3c49086b10df2 0x1e9c4558ded0f62)))) (q (q (q (w 0x2e62a2804f0b7e 0x236024808d0fc1 0x1fb2040c0a30101 0x90405c408d811a) (w 0x1ea444585cf130e 0x13c2df87a71156 0x236024808d0fda 0x28e17f814909a5)) (q (w 0x3162040c5450101 0x79c6308a71073a 0x193c3c280dd03a6 0x1d7413186b10d66) (w 0x197434080f30102 0x1ebc3cb88ab0f66 0x151405187f500ce 0x16fc03787a71242))) (q (q (w 0x29bc6d64081809e 0x2b432681e71bda 0x1a9c03780810166 0x151405188ab0f66) (w 0x13c2df87a71242 0x12604680490fda 0x122006c00d0065 0x15c40674033831e)) (q (w 0x163408488b903be 0x1a6422486468093 0x29a404f886a80df 0x6e445c408187de) (w 0x2363568e7f1402 0x12ac38b87b5065d 0x13c00d85190147 0x13c19080468173))))) (q (q (q (q (w 0x3a6445810a808f 0x35a417b839b0661 0x1ca07ec01b0f16 0x28c2e9839d0a2a) (w 0x222c3d986a70172 0x6c3d787970f52 0x1ec438781af00ce 0x1d22039c04f0b7e)) (q (w 0x174422180fd195e 0x143c52082c918c6 0x1ea444588791782 0x6c2df87b10e1e) (w 0x1fb2051c28b009e 0x35a2023c033008e 0x2b7c5c480e915c6 0x222c43c849f0a1e))) (q (q (w 0x2e602782fb0036 0x1faa074c2d10ead 0xcc0238015013e 0x143c06f4015809e) (w 0x1ea43f2812d0fc6 0x3f600a804f0b7e 0x1f9409680a30fc5 0x5401980fd015a)) (q (w 0x344037808c8147 0x38425c8e3901e6 0x1a9c34086ef040a 0x13c2df87b30cba) (w 0x1ec006408d80ce 0x2f6436e400d80f2 0xf0426b83f70dbe 0x85c10a80730ba2)))) (q (q (q (w 0x1ecc3538dad1af2 0x1e9c44187a91116 0x2cc033804f0b7e 0x28c04681e7015a) (w 0x5401980470c12 0x16345e48d68808f 0x38c10d8515119a 0x1ecc32e87a901be)) (q (w 0x248417d801b1106 0xa2c02785bf0f4e 0x151c64d8d6880e7 0x280c5a4818b174a) (w 0x6c4418a4f123e 0x3a203dc04f05f6 0xa1c029408d81da 0xf042a385491936))) (q (q (w 0x280c5a4807b0b1e 0x220c3d4888b123e 0xbec00d87b10e1e 0x14e02785bf0f4e) (w 0x1cc05980b90119 0x248444187a900a6 0x16fc3d8870f0f4e 0xcc17d804f0036)) (q (w 0x563f38047002a 0xf245e38cb711b9 0x1e140c14033881e 0x7540ac8cc30086) (w 0x197434086db0972 0x220c3d4888b0f66 0x10e02785c30f4e 0x60c1ad8a2d0f05)))))) (q (q (q (q (q (w 0x220c3d4888b1bfe 0x11e02785c30f4e 0x148c068806f0f01 0x37c079815306b6) (w 0x1ea471c80e31ce2 0x1ecc32e86a70d02 0x10c033804f0b86 0x388c1ad8a2c80a7)) (q (w 0x4ac525817f1b66 0x1ea444587b30d4e 0x13c2e187a71106 0x2dc045406f8516) (w 0x19dc0e08bfc80e7 0x378413d8acb1456 0xbec490888301ee 0x1d6a03dc04f040a))) (q (q (w 0x22ec239839d0026 0x1ea44648ea71c8e 0x23e2009c7b10e1e 0x22e2dd8bc715f6) (w 0x28e00a81570fc9 0x1f8405cc0290fd9 0x208a070c04f01a3 0x1f8a074c8170052)) (q (w 0x171c3d487df00d2 0x212a034c63b009e 0x1faa076c86b0052 0xdf403b40938126) (w 0x136c231806880ef 0x17143d986810122 0x543f287e1009e 0x72a048c7eb0146)))) (q (q (q (w 0x24c04840f78b1e 0x3a7c55a4091809e 0x1e9c45585cf15ce 0x24207ec04f0b86) (w 0x1f6c02785c30ca2 0x31d465785d8820f 0x86c35681f703fa 0x1ecc32e86811596)) (q (w 0x13c2e187a91116 0x42405583e68213 0x57409582a1054a 0x3943f283c9081e) (w 0x1ecc37787a71156 0xa2c525843d0b86 0x173c0394109809e 0x1ce02785c30f52))) (q (q (w 0x15b403981090fbd 0x309401f832e8213 0x2c4c0fe84ad195e 0x2b2c10d821f0d5a) (w 0x1ec4387865d0d02 0x22ac3d986ef01ca 0x173c4ec835b0f4e 0x292c2e187a91116)) (q (w 0x1f82085c04f0516 0x24400a81070212 0x2c4c15f8d78820f 0x4ac525835b054a) (w 0x5fc07e828b13b2 0x542b6810700ce 0x1ecc35380910b9e 0x13c2e187a91116))))) (q (q (q (q (w 0x6ac6b6819e81fb 0x388c04e80eb0b1e 0x4ac152810b145a 0x1e9c44187b30cba) (w 0x27641458a4b06b6 0x170c3d4888b0b9e 0x15b407e801b009e 0x344048804f002a)) (q (w 0x3dc6e2409d809e 0x136c3f140f78236 0x2cc05687e501ee 0x19c145804300a6) (w 0x1a9c32e88830146 0x2742e187b30f4e 0x13c00a856d0122 0x14e0fc8dd08087))) (q (q (w 0x132c1d0802502e5 0x7c199832f05f2 0x2e5c38e8721195e 0x65c14184a90d5a) (w 0x238c60689751566 0x1ebc0fc81bb0552 0x1c3c490865d0db6 0x1ecc3d388ab0f62)) (q (w 0x2c0a012c04f0b7e 0x3740008b1d02b6 0x19743408caf01e6 0x16fc3d389210f66) (w 0x1f7a048c68f009e 0x15404ec7eb0bfa 0x90c28f82810702 0x244001800503fa)))) (q (q (q (w 0x1ab4327868f0d32 0x232432e80150d62 0x1e9c49087a910f2 0x13c02185bf0f66) (w 0x2e1c393809c800b 0x16142c385d50502 0xaac30b86130586 0x232437785530186)) (q (w 0x543d989210f52 0x10c2df87a71156 0x7ec3ce4055809e 0x12048c04f0506) (w 0x542b6802500aa 0x163f080430122 0x1a2012c0a70fd5 0xb1421e87eb1b72))) (q (q (w 0x943ef8dbd07ba 0x1ea4464865d002a 0x1e742c785bf0f66 0x1414487e1009e) (w 0x25741818086800b 0x7e40dd82a91882 0x1d5a012c0ad0166 0x15637c864d05fe)) (q (w 0x1fac00a80a70fbd 0x1600280b70fc2 0x1ecc32e82050215 0x1f7a034c04f0b7e) (w 0x1cc3f080ab17d6 0x1a41458a4b087a 0x542b6804f000a 0x9c410400581c2))))))) (q (q (q (q (q (q (w 0x1a60c087ea804f 0x222c3d9865d00f6 0x16fc3d3801b0f52 0x11c467a4073809e) (w 0x3c4527832f0662 0x15b46f0807301d6 0xbec3d8870f1106 0x1ce02785bf0f4e)) (q (w 0x190437c805d0ead 0x20a02ec68d0d22 0x33fc268891f007a 0x4a410e858d0b1e) (w 0x1d1a01ec04f05f6 0x238c6068467032e 0x33e434086db01ae 0x197410287a71106))) (q (q (w 0x1ee02785bf0f66 0x163467f808309a1 0x8410f821d051e 0x1c3c0008063065e) (w 0x1e9c49082fb0f62 0x16fc3d9865d040a 0x2b145794063809e 0x17401e8083851e)) (q (w 0x81403d813b00c6 0x1ea444587b30cba 0xbec3d8870f1242 0x1e9c4418cf90036) (w 0x15b4034804f0b7e 0xf6039804f0036 0x7041e08b870aad 0x23c6018a4f1406)))) (q (q (q (w 0x1ecc36d80d71aea 0xbec3d8870f1242 0x16fc3d3888319f2 0x6342ab405d809e) (w 0x280c2c583c106fe 0x1c3c4908a4f123e 0x220c67c82fb0f62 0x18e02785bf0f4e)) (q (w 0x3540468b8f0f45 0xf4059805d00c6 0x1e9c490856d00e6 0xbec2df87b10e1e) (w 0x54002804f0036 0x1fd402740058086 0x4546408dac807b 0x184c2ea847280bb))) (q (q (w 0x1c8450084cb02e6 0x1d7425482bd0582 0x197402e82ff05f2 0x2484455806702ce) (w 0x16fc3d986a70f4e 0x16345814069809e 0x1ce027875d0f3a 0x1d5c1d08aed012d)) (q (w 0x1c7c00e80170c8e 0xb0435686f90e3a 0x2cc41a880910952 0x1ea446480691646) (w 0x1cc0a987b10e1e 0x17401e88ab02ce 0x19c34080f30d4e 0x1ecc32e87a71242))))) (q (q (q (q (w 0x1cc145804f0b7e 0x1e9c455892102ce 0x174033868101e6 0x16fc3d986a70cba) (w 0x542b680d1009e 0x76002804f0086 0x196c35887bd00a9 0x1ec438787b30d4e)) (q (w 0x2dc033804f0b7e 0x3d201ec0ad0166 0x1544216847311b6 0xa942eb8ded04de) (w 0x15614181fb162e 0xf408a81e11b59 0x1a9c3d4816700aa 0x1e9c45589210f66))) (q (q (w 0x2b4033804f0b7e 0x10c00e804f01a2 0x3784391401d800a 0x1aac67883510ada) (w 0x220c3d8870f1646 0x16fc3d3892105f6 0x363c41f403d809e 0x38c0c0808117aa)) (q (w 0xe6400d8d15119a 0x33c41a882b908da 0x2c8c35587b30cba 0xbec44187b10e1e) (w 0xf42df87a71242 0x23202ac56d009e 0x18c02a80b3036e 0x2c8c3558351007a)))) (q (q (q (w 0x7417d8cf10036 0x220c490870f000a 0x10c2df87a70f62 0x1600a856d009e) (w 0x56144819118ad 0x7629380db0afd 0x1ecc36d87ad0ff9 0x25d201ec04f0b8e)) (q (w 0x20a2021c2a90bce 0x176096805582be 0xce41280331025 0x18e3f587e102be) (w 0xaf415f8ad1043d 0xe7c47885d50c2a 0x73c29b81610d82 0x19742a5805d00c6))) (q (q (w 0x1ea443c88c90f66 0x1ebc3cb87a71156 0x1a602787e50b8e 0x141a019caef0065) (w 0xcc413884308b6 0x1b1a039c7eb0fbe 0x3004239833f06ea 0x1f82039c46d00e6)) (q (w 0xce3f587df0066 0x111c72082c104a5 0x14dc0b08c010d82 0x5cc23680730066) (w 0x1d3c3ad804300d2 0x281c35986b10e52 0x23243d9865d0db6 0x1e9c45587a910f2)))))) (q (q (q (q (q (w 0x1f942e387af0f2e 0xaa401e4033809e 0x2dc03187e4807b 0xcc05980ad007a) (w 0x215c01488428067 0x13c01980d0807b 0x39044e082d48067 0x153451382ab0afa)) (q (w 0x344021c1df19ce 0x1ebc45587970066 0x13c00285c70f4e 0x1405f87dc8067) (w 0x55c0af882c80c7 0x24c01980050fca 0x143ee4033809e 0x1ce0af87e480d3))) (q (q (w 0x19743f28d5b00b9 0x279c02785c30f66 0x140198069017e 0x17603f81928067) (w 0xce3f5804f0066 0x306c0fc865d00ed 0xfbc0688033009e 0x26443b4077809e)) (q (w 0xd0423987270b1e 0x1a644b6801d067e 0x1ac4356871d0e42 0x232435381e70086) (w 0x1e5c3d388ab0f52 0x1ecc32e8a070f5e 0x24aa021c04f0b86 0x105454d8ca50c76)))) (q (q (q (w 0xfbc3ef80430fce 0x1a405f89e7017e 0x1dc01980050fca 0x10e1f7804f01a2) (w 0x39c403180b71049 0x170c3d9865d000a 0x2fc4f34063809e 0x1ecc32e80631ce2)) (q (w 0x10c019804f0b86 0x1fac027805d0fd6 0x209c0e488248067 0x17600381708087) (w 0x2dc01f81c714e9 0x50c155878c80c7 0x2e2c46b40698aa6 0xe8c1ae83450baa))) (q (q (w 0x24743d48551098e 0x25d40fc87a71156 0x26fa03bc7b30db6 0x30e434e86170b0a) (w 0x148403b407b8552 0x64222807b0a8a 0x1c7438f801f13fe 0x281c2548da10c9a)) (q (w 0x30340dd8ab312ba 0xaa400a802511c6 0x1b6c37787af03f2 0xfbc49087b30cba) (w 0x13c2e087a71156 0x32642a883088033 0x7142c6801f819e 0x1a04001800101ba))))) (q (q (q (q (w 0x1ac4381864f1242 0x1974503866f0d2e 0x13c2e087a70f66 0x2c0c51b84d08007) (w 0x7f43268025807e 0x1a34001851f0b1a 0x248434086b10cda 0x1ecc32e8a070f4e)) (q (w 0x3ca001c04f0b82 0x47c01286750cc2 0x1e7410f858d03fa 0x197434080030512) (w 0x17043d389210f66 0x1c0c00f4003809e 0x7e33786970d62 0x961f780190005))) (q (q (w 0x94008c0ab0021 0x3cc01c8a74804b 0x24843d98681007e 0x356c00f8b1d0f4e) (w 0x24843d9865d140e 0x13c2e087a707de 0x640128011093e 0x1d4a008c0050066)) (q (w 0xde44d784730dfe 0x185c2c285d5099a 0x24842a982ab0c26 0x13c2e087a71156) (w 0xef423988768033 0x842a8872107be 0x265c0a6807b0d62 0x232437782a9002a)))) (q (q (q (w 0x1e9c45589210f52 0x197456980b70032 0x9602785c10f66 0x18c00fcd5b003d) (w 0x2b4c0128003093e 0xfbc00c8011016e 0x1ecc32e8681000a 0xcc2e087a71242)) (q (w 0xc944db4011809e 0x316c00a883500f6 0x197436d86ef0466 0x1e9c45589210f66) (w 0x7a00ac04f0b82 0x24843d9865d140e 0x127c02785c10f4e 0xf2c2e48380803f))) (q (q (w 0x240449c86970dfa 0x210c00f80ab171e 0x22040078035025e 0x209c41a8419196e) (w 0x542e087a71242 0x3e0278181009e 0x13c00781810031 0xc031801e801f)) (q (w 0x6c05b80250032 0x1a044908011001e 0x13c2e087b30f4e 0x20a2001c0050066) (w 0x3e41288130116 0x34d2008c0bf0fbd 0x44412800f12ca 0x1b6c44687a910f2))))))))) (q (q (q (q (q (q (q (q (w 0x3e02785c10f66 0x29c42be83550039 0x1f8a00ac1e70a8a 0x18ec3d58d0b0196) (w 0x1e5c3ee80150fce 0x39c4358871d0f5e 0x3c05b865d15a6 0x1e9c49088ab00d2)) (q (w 0x5602785c10f66 0x379c03181d30c99 0x1ac400a811b093e 0x3c05b8ad31ce2) (w 0x1ea443c865d0d02 0x1e9c49088ab00d2 0x3e02785c10f66 0x1f8200ac0bb104d))) (q (q (w 0xbb4027800f0302 0x13c0198003001e 0x2fc4204003800a 0x2132007c0291066) (w 0x5404f8419008a 0x3e027800f00ba 0x3c02781c901a1 0xe3f580050006)) (q (w 0x3e41380291065 0x1f9a00ac0071081 0x1974041401980b2 0x763d4888b0f66) (w 0x6ac1fa80d50615 0x7e1a1846f0782 0x110c05b88ef0161 0x1454381871f003e)))) (q (q (q (w 0x2b6c6d9819d130e 0xa2c2e780e51496 0x220c3d9865d0dde 0x1ea444587a71156) (w 0x2f0200fc04f0b86 0x314c1f687e3058a 0x1ea4445887908ba 0x4bc3f140258832)) (q (w 0x9405580df0a1e 0x6c00a85c30f52 0x7e00f87dd009e 0x23ec22e8c530fc5) (w 0x9620c87a90156 0x281c00e80490435 0x1974377828b01be 0x1ea43d389210f66))) (q (q (w 0xcc01287dc8067 0x7c00d84d5002a 0x7e145804f0b86 0x354c4c385871969) (w 0x7e43d4888b0012 0x142004c2a7009e 0x278c32c82e50a8e 0x2b4004808f00a6)) (q (w 0xa9c4e981c5139e 0x35c07c897b0546 0x7e46058c5b1aea 0x1a0436d828b003e) (w 0x1e9c44187b30cba 0x170c3d487af0f2e 0x643ee4009809e 0x2600280030012))))) (q (q (q (q (w 0x1fb40cc87bf113d 0x1f9c553841908ba 0x1f7400887e08033 0x2dc00480050023) (w 0x12b407280b0803f 0x37c49388ab043e 0x1e9c00e86ef0cba 0x170c47787b30f52)) (q (w 0x24008804f0516 0x46001801f000a 0x1fb200fc0bf0fc1 0x3c00f8025800e) (w 0x13c00280090022 0x1400f87dc8013 0x38f40f3872a8023 0x87c072811b0206))) (q (q (w 0x1bbc32e88ab140e 0x1ecc3d487a7003a 0x2dc2e186490882 0x243ef828b009e) (w 0x4d2008c0110006 0x1bbc71c801f8516 0x22ac3d9865d0d02 0x1ea444589870f4e)) (q (w 0xce2e7804f0b86 0x1bbc71c801d003d 0x22ac3d9865d0d02 0x7602785c30f4e) (w 0x163c0d58e59033d 0x74023807d01d6 0x29f44ec80e506b6 0x197437785cf0516)))) (q (q (q (w 0x22ac441888b0f66 0x6c2e187a90f4e 0x3c4037401d809e 0xcc02785c309aa) (w 0xc0048011003a 0x7602780d10023 0x6c00a84190311 0x13c43f3401f809e)) (q (w 0x8a00fc01f0fc6 0xa2c29689dd06b6 0x21e43d9865d0d4e 0x1e9c44187a91116) (w 0x74027801b0b86 0x8e00280030012 0x2541a6807902a1 0x20a41db84b308ba))) (q (q (w 0x7c419882d0046 0x540048003000a 0x13c008801d0036 0x44c28684c0803f) (w 0x2ac145821f15e6 0x11745f48c530b42 0x1ecc32e87e305c2 0x2420c80fb1116)) (q (w 0x6c00a85c30f52 0xc0278011003a 0xe00287dd003e 0x28d2002c6350141) (w 0x270a004c8b507e6 0x152c132804106c6 0x6ac6c98ab3047e 0x35c154823518ae)))))) (q (q (q (q (q (w 0x1e9c44186db0dde 0x1a9c03087af0f2e 0x171c3d9868103ce 0x8d406681e88023) (w 0x171c2a282a90f4e 0x7e001861a803b 0x1fac00f809f0fc1 0xce001800a8047)) (q (w 0xd6001862919c1 0x1faa01cc0230fd1 0x178201cc039037e 0x353c61f403f8a8a) (w 0x8ec0a08e5c808b 0xaa47104047847e 0xc30d87e08093 0x7dc314822e809f))) (q (q (w 0x7fc17e81ea80a3 0x31043c98195047e 0x173c19382a91872 0x1ecc36d86ef01ae) (w 0x1e9c45587a91116 0x4443f340538b86 0xf1c02886de80b3 0xa144ca81850dba)) (q (w 0x388455982d50502 0xaa44c489ef130a 0xb2c1ea84a70b9e 0x344001888b0072) (w 0x1ecc36d86ef0f52 0x1462df87a71156 0x14c47f812d1055 0x4b43f2405d81ae)))) (q (q (q (w 0x4bc02e87dd029e 0x170c3d387b10e1e 0x1fa402c80510072 0xde008803680a3) (w 0x13601c804d0fce 0x13426d8bb90fc9 0xe402780370fce 0x37e2026c7e900a2)) (q (w 0x1343ed405193c2 0x16613f804d8066 0x176001845d11a1 0x112030c4f50099) (w 0x1dfc236862908aa 0x13420d80030072 0x13bc0264039809e 0x1d4319816c808b))) (q (q (w 0x13401780610242 0x16402780450072 0x2c3ed804d0836 0x51c4dd400b8006) (w 0x6b201cc545007e 0x1c2022c2a9028e 0xc116404d80da 0x186001822a80b3)) (q (w 0x88a031c0030c51 0xc09340698006 0x1be001820680db 0x192a038c0030539) (w 0xc34f40778006 0x1f6001870a80f3 0xa4203fc0030e6d 0xc3fc40818006))))) (q (q (q (q (w 0x21e00188968107 0x233a045c0030865 0xc0be408d8006 0x246001820a811f) (w 0x9d2049c00304a9 0xc0b540978006 0xe001805e8133 0x6542c781ff0d29)) (q (w 0xaa449e82410de2 0x1bbc2e7814715f2 0x1ea444587b30db6 0x17e2e087a71156) (w 0x2ff4142828d1219 0x290a04ec1a914a6 0x8fc2c781ff0006 0x20c3f540038472))) (q (q (w 0x175421186148107 0x29e27787e88147 0x1f7c26d805f0fc9 0x444041800b094e) (w 0x13bc3f480b9014e 0x51c120800280bf 0x65446486a70db6 0x1ecc37787a91116)) (q (w 0x22ac4f7837f0b9e 0xaa45fe85c30f4e 0x3ac69088f08007 0x20e49e823f0b1e) (w 0x44400184db1585 0x29a44e887eb0fbe 0x17c00584a7000e 0x2ee43ee4003814e)))) (q (q (q (w 0x29e3f0805f8fca 0xe3ed80030fcd 0x175450a8e4103e5 0x1b9c3c88c610af2) (w 0x1142a28a83007e 0x202022c1e70552 0x2ad455b8141032e 0x15dc74083da8103)) (q (w 0x19b41ce82c70efa 0x175417c814b0cee 0x223c51a81ad0b0e 0x1ecc37782a9142a) (w 0x1ebc3cb87a91192 0x1e9c455854512fe 0x26459c40ad8b82 0x105400e87e48163))) (q (q (w 0x52c056807a803b 0x1240d68a150fbe 0x1ecc37784a70552 0x1e5c3d388ab1242) (w 0x151400585c70f5e 0x3aec6a4407b8006 0x11cc3a8875b0c8a 0x175426683791176)) (q (w 0x2f2c06985850b0e 0x1b6c6a286131566 0x24843d488c90f66 0x15142e387a71156) (w 0x1f941f7807a815b 0x1ec13f87e880f7 0x1a2c04d8c4080f7 0xd140ff8285139a))))))) (q (q (q (q (q (q (w 0x4b403d409b8cee 0xc01c87e480f7 0x387409c40b380f6 0x5140898b1700fa) (w 0x28046d6805b0102 0xa043ef80c100ce 0x22ac38787971bf6 0x1bbc36d86a71192)) (q (w 0x1ea43d387b10f5e 0xaa400585c70f66 0x1ec059800303ce 0x20601787e880fb) (w 0x12a03ec0b300fa 0x30441584150f56 0x11b4001856d0c7e 0x19400b830c8097))) (q (q (w 0x804025845f0002 0x31c21084290f36 0xc438286dd1bf2 0x37ec7098285132a) (w 0x1a9c445870f0f2e 0x1cac2a6846d0dde 0x1ea43d387b10f5e 0x2ff431f8a530f66)) (q (w 0x15b425385bd0b82 0xaa42f583ef0c12 0x173c03d803f03ce 0x2ca00bc00300fa) (w 0x1f7a00bc0170102 0x12e00b82ed0016 0x1ee13f80658fd2 0x1f600580390fb1)))) (q (q (q (w 0x182a040c9e91091 0xa3423586d30cf6 0x11c46f980c9087a 0x35c3bf846d08de) (w 0xaa42538065083a 0x4c42e7803f0102 0x12c001807b00fa 0xbc41540b3802e)) (q (w 0x173c01f80b3105e 0x12c03d807d0262 0x2aca025c003002e 0x1f606b80af168e) (w 0x34844c288a30135 0x1ba42a688891116 0x173c6fd81b50dce 0x212059c1e70552))) (q (q (w 0xbc25387eb008a 0x5c025807b00ca 0x4da022c00b0006 0x19a4220839d016a) (w 0x1b444088285051a 0x79c3bf80b300fa 0x2e1406b81650552 0x2ee441c8a5500ce)) (q (w 0x19401787e1008a 0xc00584a700f6 0x20f2001c04b002e 0xc4cc8015802a) (w 0xc068400b8016 0x9fc005c00b0fd2 0xe00187ec802f 0x2f431984170189))))) (q (q (q (q (w 0x13d4053800b0006 0x1f6c005802f002e 0x1c0465f40038066 0x11cc72a87551676) (w 0x258446b8c3906fe 0x21e4154843d0146 0xc3f1400b859a 0xb4c2888766802f)) (q (w 0x12e01987da808b 0x4f2032c033004d 0x9c40f407980f2 0x214c26f885480f7) (w 0x38ec437407d8006 0x1dc12682a1027e 0x16bc049806f019a 0x20a037c8ab1242))) (q (q (w 0x23243d986db037a 0x27bc1bf82a90f52 0x170c3d388ab1872 0x1fc5af40778b9e) (w 0xaa03fc0030792 0x1aa015c7eb00e2 0x23c41de849f1562 0x1dc57e809b013a)) (q (w 0x1e9c4648a5306fe 0x222c377819517fa 0x1ecc36d85cf0f52 0x1ae15480170b82) (w 0xac035801f0fbd 0x1fa43f387e10096 0x232457e82728057 0x105c31e80888097)))) (q (q (q (w 0xac035c4fb090a 0x364a015c7e70fc2 0xaa44de81b30996 0x5c2e187db046a) (w 0x1faa038c02b1ca6 0xcc0158071127e 0x1e402c40718fd2 0x3fc3f240598006)) (q (w 0x41403840778fbe 0xc01688a880f3 0x21627d80708107 0x2143ed802f00bd) (w 0x17e03c80710056 0x10e3f580830085 0x1c1a041ca2900e1 0x127c07f8cf100de))) (q (q (w 0x5c166802b0392 0x1e401780830fca 0x16bc04981a50fbe 0xae3f3805f00e2) (w 0xb144b040398072 0x134236833d11ae 0xc0168826809b 0x206401c884e80bf)) (q (w 0x57c00e406f8006 0x2b43f2401d8056 0xac154801f0fbe 0x2d3c00989d680e3) (w 0x2c1f1804507b6 0x21e446482810336 0x22ac3d8870f0f52 0x2e166802b0f4e)))))) (q (q (q (q (q (w 0xec0778d53047d 0x1c3c08089b10666 0x1ecc36d8ab30f62 0x30e2009c2cd0b82) (w 0x4c2b985751342 0xb3400582c303be 0x130c00f87df0fba 0x2acc3f5801d00e2)) (q (w 0x1ecc36d86ef0552 0x1e9c45587a910f2 0x1f6c01580170b82 0x287c043804c8027) (w 0x2a6c6528415084e 0x2c3ef401d8626 0x1f9400e87dd006a 0x22ac6fd8ab30502))) (q (q (w 0x1e9c37786db10f2 0x5c2e087b30f52 0xac15480390fd6 0x1fa43ed8013198a) (w 0x11cc4f58dfc8017 0x22ac10189950eb6 0x15342a586ef1116 0x2ff43d987a90f4e)) (q (w 0xaa40248a530b82 0x4e001800b0056 0xa3400f89631029 0x35ac3d4854d050a) (w 0x25f42e0892d0aaa 0x173c015856d1032 0x2e00580130006 0x26142d38e65021d)))) (q (q (q (w 0x1ba4455888b1512 0xac28785cf0dce 0xcc00587e88027 0x205401c87d88017) (w 0x1f6c01c87e4803b 0x1fac31c80b10116 0x4ca01ac417005e 0x36ec43d80a906e6)) (q (w 0x173c2a2849f1b82 0xd7c142802b0a1e 0x384c3f282a90056 0xac15487df0026) (w 0x4e0058035005e 0xaac15281e51c79 0x21ec0bd87411792 0x204c4c7849f1b76))) (q (q (w 0x143c009881b102a 0xac086804f002e 0xc0058035005e 0x206401f884e8027) (w 0xb9a01cc0030056 0x258c36986a1165e 0x15342a582450d5a 0x2274472828d003e)) (q (w 0x143c35e856d0552 0xe43ed802b03ce 0xd42e7802f0026 0x2e3f080330016) (w 0x4e336868d00d9 0x8d415480090f4d 0xac2a2800b0b82 0x2600583ef00ca))))) (q (q (q (q (w 0x2c015854b1ac1 0x354c6df8122806b 0x15342c681ff1c36 0x8d4620823f0082) (w 0x2406b8d930356 0x36444187a910f2 0x22ac01a87b30db6 0x1f401585c10f4e)) (q (w 0xaa42de800b07de 0x194015800b0022 0xda2004c00b07de 0x12bc009858d0002) (w 0x21e444583571622 0x1ea42a68d4b0db6 0x294c142828d0f66 0x317c2aa85c117fa))) (q (q (w 0x1242e7800b0a1e 0x615480090056 0x4427805300a9 0x2401580490016) (w 0xc402840018006 0x222c3cb8dfb050a 0x1534236846f0dde 0x1ecc3d487af0e56)) (q (w 0x17040f38bfd14a6 0x18fc00582a90002 0x242f5802b0ada 0xcc3ed86090b7a) (w 0x214c017806e8003 0x20a2004c0030002 0x31042c68abf021a 0x1f3c36d877501ae)))) (q (q (q (w 0xce43f58d7f0faa 0xaa442780090132 0xac4298819005e 0x4600180010016) (w 0x207c016808f105d 0x2c1f7856d0132 0x244001802b0002 0x1c9401086448063)) (q (w 0xe7c06c8b0f0962 0x1f345a986db10f2 0xaa461c80a90faa 0x1514052850f0b9e) (w 0xc1c6dd83e1093e 0xd6005802b1b82 0x26401cc0010fd1 0x398c50b8ada8077))) (q (q (w 0xb1403081130502 0x1741f685a5011a 0x106c015845d00c6 0xc43f5803b0072) (w 0x39c02b40318022 0xcec0c3839302d2 0x30f4248834d066a 0x2fc45028ca505be)) (q (w 0x1a4510845306ca 0xbc20d82eb0c72 0xfbc015856d198a 0x244001845b0016) (w 0x1dec3f2403b8062 0x204201fc02f0056 0x1cbc5bb876d06ae 0x127c6dd874102de)))))))) (q (q (q (q (w 0xfc020c81b0a8a 0x4428785cf005e 0xac0f3803b0fd6 0x43f480310016) (w 0xfbc08680428023 0x153447240318016 0xac142881105ae 0x1dfc23784710552)) (q (w 0x7fc16b403b8016 0x11bc01d889d0342 0x29543bf838908e2 0x35c00b80351072) (w 0xbc015800b07de 0xe401887db0b9e 0xe246a540318022 0x152c4b187cd13de))) (q (q (w 0x10201ac28d0a9a 0x72428785cf03ce 0x2c0008011003a 0xbc01880090056) (w 0xd447240398072 0x1af401c82a9113a 0x7241dd85cf0a1e 0xc40f38009003a)) (q (w 0x4005802b0022 0x2606880018066 0x2e00080230049 0x18c405040118fd2) (w 0x8e00487e8803b 0x6600080630031 0x17ec2e88b011ad1 0x4c14689850cb2)))) (q (q (q (w 0x267c010850f1cca 0x143c5838bf915be 0x222c43c849f0032 0x1e5c3d389210f52) (w 0x1f7400d85c10f5e 0x1ec438787a7029e 0x543ed80010b82 0x8c00b80110036)) (q (w 0x4601987e90002 0x1ca009c0010fd9 0x37f468a40198022 0x15fc5228ca7073a) (w 0x8600082c1057a 0x161c2e882111ad1 0x229c52085fb0592 0x1f8c3f3850f0042))) (q (w 0x1e9c44187a91116 0x170c06b87af0f2e 0x55c3f587dd0006 0x1c1ea809f0fca) (w 0x2400c80130022 0x4601987e90fb6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,229),(2,140203907522761),(3,17114497145),(4,991318),(5,1015929),(6,544759511417509707145412771881),(7,900789202827526216),(8,2031656),(9,254),(10,136353669955668),(11,100),(13,8120885333),(14,140204712829129),(15,1761493),(19,963870384137904182),(20,17114521721),(22,1139536064412196919),(23,2040039),(25,183),(27,4612231016110545625129),(30,1026889992394014806),(35,122112945041656662987186198),(37,1032479775422526787217105911814),(44,828760197904236585),(45,13578280881055716679721),(46,14497259730),(47,1139528366891384887),(49,1745045),(53,16712081623),(58,140204444614875),(59,8486457092558572560406),(61,1117010367546884150),(63,74357129233564152593186998),(64,117655798071382),(72,16980287672),(74,140203907580111),(75,126037305659656299185086537),(76,16711622696),(79,139102516093015),(88,139104932782120),(104,8456708182),(116,819724409534857270),(118,1134976383652405334),(127,3800484190580992712726),(130,16712081448),(134,16711753768),(146,633863083215405744861215367241),(152,14362312789),(167,124833692506832999490854967),(170,1153061709051265225),(182,140754602901720),(186,1080990369708572713),(209,3800484190580992712759),(211,136905372655800),(225,140204444393673),(235,983142),(241,17114800329),(308,222105577119788),(601,17114734811),(604,10330568534580795875348),(684,38085258954455229361668140),(803,218254266122244),(806,222652312633348),(832,3547417),(854,217707194990636),(858,13577366650333441073193),(875,31133049971391631775309844),(903,3514697),(948,37783101282031965672456265),(971,3481969),(1080,1540282755446382614),(1088,14295834757),(1090,26297162171447533185196040),(1093,3416445),(1195,140202028376212),(1201,8458074323888448941119745254866988),(1222,140204712845525),(1250,30528587061584316315541524),(1261,76473745650163272048615625),(1276,32644797613767974040444964),(1304,34156213174254881468710950),(1322,1035945576267300947),(1323,8855401035659521876039),(1360,140204444393656),(1368,15237573608719084118071),(1370,544961945942671368),(1371,544961945942654984),(1379,13208332683067693391913),(1415,13134644792563942072388),(1451,463918595073040425),(1500,463918595274367017),(1603,140752254009439),(1628,140204444295352),(1634,136351858475049),(1638,140204444410040),(1679,1396163716931960851),(1703,1786065),(1777,1333121018059104264),(1803,1787968085936906244),(1842,208915598770235),(1857,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4400980991541 0x6465c88248033 0x8600880990026 0x333441a80d700ed) (w 0x8400c8815106e 0x4404c802f0026 0x2c43f540198006 0x8600c80110262)) (q (w 0x8e001810510a1 0x9600084fb10c9 0xae3ee810d0021 0x21940d381a31099) (w 0xc6000802f10be 0x216466681a3108d 0x2640178031020a 0x41440e40238046))) (q (q (w 0x333400940238046 0x1f82018c0110132 0xb345878765029e 0x10f464340358002) (w 0x1da406b88711a9e 0x2954040863300ea 0x1c2439d8031006a 0x16f40098017012e)) (q (w 0x842b683d50132 0x4401780190046 0x49440b40318056 0x208c40d8ccd0c66) (w 0xac01180311032 0x26401780190042 0xcc00080030022 0x33142d280588023)))) (q (q (q (w 0x1064031805d1102 0x441985bd0022 0x6401288688033 0x1401980011066) (w 0x20ea002c7dd0fce 0x1400a882509f6 0x341a640058002 0x117425983b7012a)) (q (w 0xc8425c80ab0022 0x442e287b30d02 0x1fa006c0090fb6 0x1f84207847d0b66) (w 0x2ee40eb40198642 0x3400c87db0022 0xcc00980050fbe 0x360178174800b))) (q (q (w 0x1f9a00cc0110006 0x743f54005800a 0x2e005800110d2 0x106400589db0fd5) (w 0x17a005c0030ada 0x204c417898d013e 0x2c41980191062 0x1401980010ada)) (q (w 0x7601b87da8017 0x2600880050012 0x24434806312ad 0x4a004c0010016) (w 0x2601980090386 0xdc010c0331025 0x2400c882f001e 0x4002856d0016))))) (q (q (q (q (w 0x214a004c7df0022 0x2e0008003007a 0x3e001802d00f5 0x44662809110d5) (w 0xb407640198002 0x40018029004e 0x219c4c688488047 0x1faa00cc0190046)) (q (w 0x3e00c83ef001e 0x399402d85590d69 0x504445870f0f2e 0x1ec43d78117028e) (w 0x3a455b8ab50f52 0x143c03381e70b7e 0x212200cc0110002 0x3c0058019003e))) (q (q (w 0x1fa400e80108017 0x24002800f0016 0x340198001002a 0x142b680090642) (w 0xf54002c0030022 0x21a400d80d08013 0x1fa2005c0050002 0x1e004800b000e)) (q (w 0x347c0bc8e17158d 0x1ab436986a10ee6 0x27e408b811d12c6 0x51c51885490a8e) (w 0x14008850f093e 0x399455887ba8013 0x79c1dd849f0012 0x2600280110a1e)))) (q (q (q (w 0x5d2005c06b000d 0x4c017800b03c6 0x2e0018011000e 0x10740aa400d8fc2) (w 0x18cc5dc8829001f 0x1c0178857109e 0x40088003001a 0x6627d8006802b)) (q (w 0x1f7200dc1a30009 0x3400a801b0032 0x4c400488648037 0x6c00a800b001a) (w 0x3200ec0050002 0x5400581310012 0x10740b64009800a 0x1d45ab800914ae))) (q (q (w 0x2c00d801d0c66 0x26008800d000e 0x1a846f18269008d 0x191c741804b0da6) (w 0x2d417b82fd0c9a 0x19c4e28885015e 0x2c1dd8131059a 0x4400680d7002a)) (q (w 0x3c415400b800a 0x2442f86330016 0x60008007005e 0x5c16680eb0dad) (w 0x1f740028011001a 0x3fc01040098032 0x400b80190012 0x4a002c005001a)))))) (q (w 0x140ba800703c6 0xc0088007005e 0xc019881a8007 0x3802f0002) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h58 h59 h64 h76 h79 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u12 Z783 12) 16) 32)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3897 u8 8) u15 15) u79 79)
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u112 := (R (R (R Z3972 u15 15) u48 48) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4033,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1251 57),Z2215,(R Z3206 u122 122)⟩,⟨(R u72 Z332 72),Z1500,Z2420,Z3439⟩,⟨(R u78 Z702 78),Z1782,(R u116 Z2693 116),Z3647⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),(R u116 Z2897 116),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1325,Z2276,Z3258⟩,⟨(R u65 Z434 65),Z1553,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3509⟩,⟨Z901,Z1818,(R Z2775 u53 53),Z3680⟩,⟨(R u85 Z1104 85),(R (R Z2035 u8 8) u48 48),(R u121 Z2942 121),Z3840⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1373,Z2346,Z3317⟩,⟨Z495,(R u32 (R u16 Z1620 16) 32),(R Z2592 u122 122),Z3560⟩,⟨Z941,(R u37 Z1875 37),(R Z2804 u117 117),Z3722⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3876⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4162,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1447,(R u112 (R u78 Z2370 78) 112),Z3351⟩,⟨Z558,Z1752,(R u116 Z2677 116),Z3602⟩,⟨Z980,(R u101 Z1933 101),Z2849,Z3773⟩,⟨(R u32 Z1193 32),(R Z2142 u58 58),(R u121 Z3138 121),(R (R Z3971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1268 121),Z2220,Z3211⟩,⟨(R u72 Z395 72),(R u32 Z1511 32),(R u112 Z2469 112),Z3447⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1787 u33 33),(R u116 Z2698 116),Z3653⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R u57 Z2925 57),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4106,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1336 u122 122),(R u37 Z2287 37),Z3262⟩,⟨Z455,(R u32 Z1560 32),Z2547,Z3517⟩,⟨(R Z906 u17 17),Z1831,Z2790,Z3696⟩,⟨(R u85 Z1110 85),(R u112 (R u72 Z2046 72) 112),(R u121 Z3026 121),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1389,(R Z2354 u14 14),Z3322⟩,⟨Z505,Z1724,Z2610,Z3566⟩,⟨Z946,(R u101 Z1891 101),Z2813,Z3745⟩,⟨(R u85 Z1158 85),(R u121 Z2093 121),(R u116 Z3096 116),Z3880⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4166,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u21 Z1456 21),(R u78 Z2374 78),Z3385⟩,⟨(R (R Z563 u76 76) u79 79),Z1757,(R u116 Z2681 116),Z3615⟩,⟨(R Z984 u81 81),(R u101 Z1938 101),(R Z2855 u117 117),Z3778⟩,⟨(R u72 Z1214 72),(R Z2167 u122 122),(R Z3155 u117 117),(R (R Z3978 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,Z1288,Z2251,(R (R Z3232 u59 59) u64 64)⟩,⟨(R (R u72 Z404 72) u80 80),(R Z1525 u14 14),(R u112 Z2482 112),Z3495⟩,⟨(R (R u78 Z723 78) u80 80),Z1797,Z2765,Z3660⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1340 u122 122),(R u101 Z2311 101),(R u112 Z3293 112)⟩,⟨Z469,(R Z1579 u15 15),(R (R Z2563 u52 52) u58 58),Z3524⟩,⟨Z924,(R (R Z1843 u44 44) u52 52),Z2794,Z3710⟩,⟨Z1129,(R u112 (R u72 Z2052 72) 112),(R u121 Z3036 121),Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1393,(R u112 (R u78 Z2359 78) 112),Z3327⟩,⟨(R u12 Z516 12),Z1728,(R (R Z2618 u52 52) u59 59),Z3572⟩,⟨(R Z959 u17 17),(R u37 Z1906 37),Z2823,Z3752⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),(R u57 Z3111 57),Z3884⟩⟩,⟨⟨(R u72 Z180 72),(R u85 Z1475 85),Z2399,Z3417⟩,⟨(R u16 (R u12 Z576 12) 16),(R Z1762 u97 97),(R u116 Z2685 116),Z3620⟩,⟨Z992,Z1958,Z2863,Z3784⟩,⟨(R u72 Z1224 72),Z2181,Z3178,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4057,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2260 112),Z3246⟩,⟨(R u1 Z414 1),(R u78 Z1543 78),(R u112 (R Z2486 u80 80) 112),Z3501⟩,⟨Z897,Z1810,Z2769,Z3666⟩,⟨(R u21 Z1083 21),Z2011,(R u121 Z2938 121),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4117,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2322 101),(R u112 Z3302 112)⟩,⟨Z479,(R (R Z1603 u79 79) u96 96),(R u116 Z2579 116),Z3540⟩,⟨Z929,(R u116 Z1858 116),Z2798,Z3716⟩,⟨(R u21 Z1140 21),Z2064,(R u121 Z3040 121),Z3872⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,Z1435,(R u112 Z2366 112),Z3335⟩,⟨Z528,(R Z1734 u33 33),Z2646,Z3578⟩,⟨Z969,(R u37 Z1911 37),(R Z2832 u53 53),Z3756⟩,⟨Z1182,Z2135,(R u57 Z3124 57),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R u85 Z1488 85),(R u112 Z2411 112),Z3432⟩,⟨(R u78 Z650 78),Z1771,(R u116 Z2689 116),Z3639⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1969 37),(R (R Z2881 u52 52) u64 64),Z3791⟩,⟨(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),(R Z3183 u58 58),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1254 57),Z2217,(R Z3207 u122 122)⟩,⟨(R u72 Z333 72),(R u32 Z1501 32),Z2425,Z3441⟩,⟨(R u78 Z714 78),Z1783,(R u116 Z2695 116),Z3649⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),Z2909,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1326,(R u37 Z2278 37),Z3259⟩,⟨(R u65 Z443 65),(R u32 Z1554 32),(R u121 Z2516 121),Z3510⟩,⟨Z902,Z1819,(R Z2776 u53 53),Z3689⟩,⟨(R u85 Z1107 85),(R (R Z2036 u8 8) u48 48),(R u121 Z2943 121),Z3841⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4125,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1375,(R (R Z2351 u14 14) u48 48),Z3318⟩,⟨(R u78 Z502 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2594,Z3561⟩,⟨Z943,(R u37 Z1879 37),Z2806,Z3724⟩,⟨Z1154,(R u57 Z2080 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3877⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4163,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1449 21),(R u112 (R u78 Z2371 78) 112),Z3352⟩,⟨(R (R Z559 u76 76) u79 79),Z1753,(R u116 Z2678 116),Z3610⟩,⟨Z981,(R u101 Z1934 101),Z2850,Z3774⟩,⟨Z1195,(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121),(R (R Z3973 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1271 121),Z2221,Z3225⟩,⟨(R (R u72 Z400 72) u80 80),(R u32 Z1513 32),(R u112 Z2473 112),Z3449⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1788 u33 33),(R u116 Z2699 116),Z3654⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),(R u57 Z2926 57),Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1337 u122 122),(R u37 Z2290 37),Z3263⟩,⟨Z459,(R u32 Z1562 32),Z2551,Z3519⟩,⟨(R Z908 u17 17),(R (R Z1839 u44 44) u52 52),Z2791,Z3703⟩,⟨(R u85 Z1111 85),(R u112 Z2048 112),(R u121 Z3027 121),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1390,(R (R Z2355 u14 14) u48 48),Z3323⟩,⟨(R Z509 u76 76),Z1725,Z2613,Z3568⟩,⟨Z954,(R u101 Z1895 101),Z2814,Z3746⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),(R Z3101 u122 122),Z3881⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4167,(R u72 Z173 72),(R u72 Z173 72)⟩,(R u21 Z1458 21),(R u78 Z2375 78),Z3401⟩,⟨(R u16 (R u12 Z566 12) 16),Z1758,(R u116 Z2682 116),Z3616⟩,⟨(R Z985 u81 81),(R u101 Z1939 101),(R Z2856 u117 117),Z3780⟩,⟨(R u72 Z1218 72),(R Z2168 u122 122),Z3158,(R (R Z3979 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4053,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1293,Z2252,(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R u72 Z405 72) u80 80),(R u78 Z1532 78),(R u112 (R Z2483 u80 80) 112),Z3496⟩,⟨Z883,Z1799,Z2766,Z3661⟩,⟨(R u21 Z1078 21),(R u101 Z1999 101),(R u121 Z2935 121),Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4113,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1341,(R u101 Z2316 101),(R u112 Z3296 112)⟩,⟨(R u12 Z473 12),Z1592,(R Z2564 u52 52),Z3525⟩,⟨Z926,(R (R Z1844 u44 44) u52 52),Z2795,Z3712⟩,⟨(R u21 Z1130 21),(R u112 Z2054 112),(R u121 Z3037 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1422,Z2361,Z3328⟩,⟨(R u12 Z520 12),Z1729,(R (R Z2619 u52 52) u59 59),Z3574⟩,⟨(R Z960 u17 17),(R u37 Z1907 37),Z2824,Z3753⟩,⟨(R u85 Z1169 85),(R u121 Z2109 121),(R u57 Z3112 57),Z3885⟩⟩,⟨⟨(R Z191 u76 76),(R u85 Z1481 85),(R (R Z2404 u15 15) u48 48),Z3420⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1763 u97 97),(R u116 Z2686 116),Z3632⟩,⟨Z1001,(R u37 Z1959 37),Z2869,Z3786⟩,⟨(R u72 Z1227 72),Z2188,(R (R Z3179 u58 58) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4058,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1311 u28 28) u58 58),(R u112 Z2261 112),Z3251⟩,⟨(R u1 Z417 1),Z1544,(R u112 (R Z2487 u80 80) 112),Z3505⟩,⟨Z898,Z1811,Z2770,Z3668⟩,⟨(R u21 Z1085 21),Z2017,(R u121 Z2939 121),Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1364 u28 28) u59 59),Z2325,(R u112 Z3304 112)⟩,⟨(R Z484 u14 14),(R u32 Z1608 32),(R u116 Z2580 116),Z3543⟩,⟨(R Z930 u81 81),(R u116 Z1860 116),Z2799,Z3718⟩,⟨(R u21 Z1141 21),(R u57 Z2067 57),(R u121 Z3041 121),Z3873⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4151,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1441 u76 76) u96 96),(R u112 Z2367 112),Z3337⟩,⟨Z532,(R Z1735 u33 33),(R u116 Z2674 116),Z3579⟩,⟨Z970,(R u37 Z1913 37),Z2837,Z3757⟩,⟨(R u32 Z1187 32),(R (R Z2138 u44 44) u58 58),(R Z3129 u53 53),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u78 Z291 78),(R u85 Z1490 85),(R u112 Z2413 112),Z3433⟩,⟨(R u78 Z651 78),Z1773,(R u116 Z2690 116),Z3641⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1970 37),(R Z2882 u52 52),Z3792⟩,⟨(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),(R (R Z3184 u58 58) u64 64),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1256 u17 17),Z2218,(R Z3209 u122 122)⟩,⟨(R u72 Z336 72),(R u32 Z1504 32),(R Z2434 u79 79),Z3443⟩,⟨(R u78 Z715 78),Z1784,(R u116 Z2696 116),Z3651⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1983,(R u57 Z2923 57),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1328,(R u37 Z2281 37),Z3260⟩,⟨(R u65 Z447 65),(R u32 Z1557 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3512⟩,⟨Z903,Z1822,(R Z2777 u53 53),Z3690⟩,⟨(R u85 Z1108 85),(R u112 Z2042 112),(R u121 Z2944 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1384,(R (R Z2352 u14 14) u48 48),Z3319⟩,⟨(R u78 Z503 78),Z1712,Z2606,Z3563⟩,⟨Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2811,Z3742⟩,⟨(R u85 Z1156 85),(R u57 Z2083 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3878⟩⟩,⟨⟨⟨Z157,Z4164,Z157,Z157⟩,(R u21 Z1452 21),Z2372,Z3353⟩,⟨(R (R Z560 u76 76) u79 79),Z1755,(R u116 Z2679 116),Z3613⟩,⟨Z982,(R u101 Z1936 101),Z2851,Z3775⟩,⟨(R u32 Z1197 32),(R Z2164 u122 122),(R u121 Z3144 121),(R (R Z3974 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1274 121),Z2222,Z3227⟩,⟨(R (R u72 Z401 72) u80 80),(R u32 Z1515 32),(R u112 Z2475 112),Z3488⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1791 u33 33),Z2753,Z3656⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),(R u57 Z2927 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4110,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1338 u122 122),(R u37 Z2291 37),Z3291⟩,⟨(R u12 Z462 12),Z1566,Z2560,Z3521⟩,⟨Z920,(R Z1841 u52 52),Z2792,Z3707⟩,⟨(R u85 Z1112 85),Z2049,(R u121 Z3028 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1391,(R u112 Z2356 112),Z3325⟩,⟨Z512,Z1726,(R (R Z2615 u52 52) u59 59),Z3569⟩,⟨Z956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2815,Z3747⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),Z3105,Z3882⟩⟩,⟨⟨(R u72 Z174 72),(R u21 Z1461 21),Z2382,Z3408⟩,⟨(R u12 Z567 12),(R Z1760 u97 97),(R u116 Z2683 116),Z3617⟩,⟨Z989,(R u101 Z1941 101),Z2859,Z3782⟩,⟨(R u72 Z1220 72),(R Z2169 u122 122),Z3166,(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1296,(R u112 Z2254 112),(R (R Z3234 u59 59) u64 64)⟩,⟨Z406,Z1533,(R u112 (R Z2484 u80 80) 112),Z3498⟩,⟨Z894,Z1800,Z2767,Z3663⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),(R u121 Z2936 121),Z3828⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1352,(R u101 Z2317 101),(R u112 Z3298 112)⟩,⟨(R u12 Z474 12),Z1597,(R (R Z2565 u52 52) u58 58),Z3534⟩,⟨Z927,(R u116 Z1847 116),Z2796,Z3713⟩,⟨(R u21 Z1131 21),(R u112 (R u72 Z2055 72) 112),(R u121 Z3038 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1424,(R u78 Z2362 78),Z3331⟩,⟨(R u12 Z521 12),Z1730,(R u116 Z2627 116),Z3575⟩,⟨(R Z962 u17 17),(R u37 Z1908 37),(R Z2829 u53 53),Z3754⟩,⟨(R u85 Z1170 85),Z2117,(R u57 Z3117 57),Z3886⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R u85 Z1482 85),(R (R Z2406 u15 15) u48 48),Z3427⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1765,(R u116 Z2687 116),Z3635⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1960 37),Z2875,Z3787⟩,⟨(R Z1230 u96 96),(R (R Z2191 u44 44) u59 59),(R (R Z3180 u58 58) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4061,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1312 u28 28) u58 58),(R u112 Z2266 112),Z3252⟩,⟨(R u1 Z420 1),(R u78 Z1545 78),Z2488,Z3506⟩,⟨Z899,(R Z1814 u97 97),Z2771,Z3670⟩,⟨Z1102,Z2023,(R u121 Z2940 121),Z3835⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4121,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1365 u28 28) u59 59),Z2329,(R u112 Z3307 112)⟩,⟨(R u78 Z491 78),(R u32 (R u16 Z1609 16) 32),(R u116 Z2583 116),Z3553⟩,⟨(R Z932 u81 81),Z1866,(R Z2802 u117 117),Z3719⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),Z3052,Z3874⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4152,(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R Z1445 u76 76) u96 96),(R u112 (R u78 Z2368 78) 112),Z3339⟩,⟨(R Z538 u15 15),(R Z1737 u33 33),(R u116 Z2675 116),Z3589⟩,⟨Z971,Z1931,Z2840,Z3763⟩,⟨Z1189,(R (R Z2140 u44 44) u58 58),(R u121 Z3132 121),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u78 Z293 78),(R u85 Z1493 85),(R u112 Z2414 112),Z3436⟩,⟨(R u78 Z654 78),Z1774,(R u116 Z2691 116),Z3644⟩,⟨(R u116 Z1030 116),(R u37 Z1971 37),(R (R Z2884 u52 52) u64 64),Z3810⟩,⟨(R u57 Z1245 57),(R Z2196 u59 59),Z3192,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4039,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u121 Z1265 121),Z2219,(R Z3210 u122 122)⟩,⟨(R (R Z352 u69 69) u79 79),Z1507,(R u112 Z2467 112),Z3446⟩,⟨(R (R u78 Z718 78) u80 80),Z1785,(R u116 Z2697 116),Z3652⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),(R u57 Z2924 57),Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1331,(R u37 Z2284 37),Z3261⟩,⟨(R u65 Z450 65),(R u32 Z1558 32),Z2541,Z3515⟩,⟨(R Z904 u17 17),Z1825,(R Z2778 u53 53),Z3694⟩,⟨(R u85 Z1109 85),(R u112 Z2045 112),(R (R u121 Z2945 121) u122 122),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1388,(R (R Z2353 u14 14) u48 48),Z3321⟩,⟨(R u78 Z504 78),Z1723,Z2607,Z3564⟩,⟨Z945,(R u101 Z1889 101),Z2812,Z3743⟩,⟨(R u85 Z1157 85),(R Z2086 u33 33),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3879⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4165,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1455 21),(R u78 Z2373 78),Z3359⟩,⟨(R (R Z561 u76 76) u79 79),Z1756,(R u116 Z2680 116),Z3614⟩,⟨(R Z983 u81 81),(R u101 Z1937 101),Z2852,Z3776⟩,⟨(R u32 Z1200 32),(R Z2166 u122 122),(R u121 Z3150 121),(R (R Z3977 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4047,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u121 Z1277 121),(R u112 Z2250 112),Z3231⟩,⟨(R (R u72 Z403 72) u80 80),Z1518,(R u112 Z2478 112),Z3491⟩,⟨(R u78 Z722 78),Z1796,Z2764,Z3658⟩,⟨Z1076,(R u101 Z1997 101),(R u57 Z2928 57),Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4111,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1339 u122 122),(R u101 Z2310 101),Z3292⟩,⟨(R u12 Z463 12),Z1571,(R (R Z2562 u52 52) u58 58),Z3522⟩,⟨Z923,(R (R Z1842 u44 44) u52 52),Z2793,Z3708⟩,⟨Z1128,(R u112 Z2051 112),(R u121 Z3029 121),Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1392,(R u112 Z2358 112),Z3326⟩,⟨(R u12 Z515 12),Z1727,(R (R Z2616 u52 52) u59 59),Z3570⟩,⟨(R Z957 u17 17),Z1905,Z2816,Z3749⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),(R u57 Z3106 57),Z3883⟩⟩,⟨⟨(R u72 Z179 72),Z1470,Z2394,Z3410⟩,⟨(R u16 (R u12 Z570 12) 16),(R Z1761 u97 97),(R u116 Z2684 116),Z3619⟩,⟨Z990,Z1957,Z2862,Z3783⟩,⟨Z1221,Z2170,Z3168,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1305,(R u112 Z2255 112),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z408 1),(R u78 Z1536 78),(R u112 (R Z2485 u80 80) 112),Z3500⟩,⟨Z896,Z1808,Z2768,Z3665⟩,⟨(R u21 Z1081 21),Z2009,(R u121 Z2937 121),Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4116,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1358,(R u101 Z2320 101),Z3301⟩,⟨(R u12 Z475 12),(R (R Z1600 u79 79) u96 96),(R (R Z2567 u52 52) u58 58),Z3539⟩,⟨Z928,(R u116 Z1852 116),Z2797,Z3715⟩,⟨(R u21 Z1133 21),(R u112 (R u72 Z2057 72) 112),(R u121 Z3039 121),Z3868⟩⟩,⟨⟨⟨Z139,Z4147,Z139,Z139⟩,Z1429,(R u78 Z2365 78),Z3333⟩,⟨(R u12 Z522 12),Z1732,(R u116 Z2630 116),Z3577⟩,⟨Z967,(R u37 Z1910 37),(R Z2830 u53 53),Z3755⟩,⟨(R u85 Z1171 85),Z2124,(R u57 Z3118 57),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R u85 Z1487 85),(R u112 Z2409 112),Z3428⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1770,(R u116 Z2688 116),Z3637⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1961 37),(R (R Z2880 u52 52) u64 64),Z3789⟩,⟨Z1235,(R (R Z2193 u44 44) u59 59),(R (R Z3181 u58 58) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1314 u28 28) u58 58),(R Z2273 u76 76),Z3257⟩,⟨Z429,(R u78 Z1546 78),(R u57 Z2490 57),Z3508⟩,⟨Z900,(R Z1815 u97 97),(R Z2774 u53 53),Z3674⟩,⟨(R u85 Z1103 85),(R (R Z2033 u8 8) u48 48),(R u121 Z2941 121),Z3837⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1366 u28 28) u59 59),Z2335,(R Z3312 u96 96)⟩,⟨(R u78 Z492 78),(R u32 (R u16 Z1614 16) 32),Z2586,Z3557⟩,⟨Z936,(R u37 Z1873 37),(R Z2803 u117 117),Z3721⟩,⟨(R u21 Z1143 21),(R u57 Z2074 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3875⟩⟩,⟨⟨⟨Z151,Z4153,Z151,Z151⟩,(R (R Z1446 u76 76) u96 96),(R u112 Z2369 112),Z3341⟩,⟨Z554,Z1749,(R u116 Z2676 116),Z3591⟩,⟨Z979,(R u101 Z1932 101),Z2841,Z3769⟩,⟨(R u32 Z1191 32),(R (R Z2141 u44 44) u58 58),(R u121 Z3137 121),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u15 15),Z1496,(R u112 Z2416 112),Z3437⟩,⟨(R (R Z670 u69 69) u79 79),Z1775,(R u116 Z2692 116),Z3645⟩,⟨Z1036,(R u37 Z1972 37),(R (R Z2885 u52 52) u64 64),Z3811⟩,⟨(R u57 Z1248 57),Z2205,(R Z3205 u122 122),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
