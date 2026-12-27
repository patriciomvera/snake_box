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
private def s2714885 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094124083) (lf 13208364209916567371846) (lf 3293511)) (node (lf 3422740499) (lf 56630687899719) (lf 13429788191944442740780) (lf 3408249)) (node (lf 125905692598437) (lf 100949364644900102929432590) (lf 25233924200) (lf 117661971955796)) (node (lf 7449468967) (lf 6241869907) (lf 3490067) (lf 7449468967))) (node (node (lf 10000343173) (lf 12685107381) (lf 57731273498665) (lf 3473749)) (node (lf 14295408773) (lf 963883583378350214) (lf 69826572574799) (lf 3359103)) (node (lf 127005875314855) (lf 1712335) (lf 1711436586065690716) (lf 138553901154406)) (node (lf 3288703017) (lf 16980353243) (lf 3227943) (lf 3288703017))) (node (node (lf 13355835527) (lf 140200551833775) (lf 66527500509225) (lf 3318163)) (node (lf 188437) (lf 8560262142083443769480) (lf 1144046262788145326) (lf 2064508)) (node (lf 101716168335497) (lf 1531274456545771588) (lf 140754603065534) (lf 101716168335497)) (node (lf 3691405331) (lf 14967038159) (lf 3211569) (lf 3691405331))) (node (node (lf 110512261111941) (lf 55531042021381) (lf 136904835670185) (lf 3244397)) (node (lf 990895282450497676) (lf 15906513101) (lf 811091) (lf 139650057355316)) (node (lf 4094009381) (lf 122060287959238) (lf 3227907) (lf 4094009381)) (node (lf 1396146124410372118) (lf 57731139264581) (lf 3359035) (lf 1396146124410372118)))) (node (node (node (lf 1106053) (lf 94905178124558541550665754) (lf 128108608413863) (lf 3195211)) (node (lf 84672462880915) (lf 56630151012359) (lf 139104396091565) (lf 3506553)) (node (lf 30239724216359) (lf 14966972615) (lf 16711884985) (lf 138552693194836)) (node (lf 11879702695) (lf 6376087579) (lf 3490073) (lf 11879702695))) (node (node (lf 1105927) (lf 16980091053) (lf 66527500755017) (lf 3408215)) (node (lf 3691175955) (lf 57729259987013) (lf 69826438291503) (lf 3473791)) (node (lf 127005875298439) (lf 1712333) (lf 1711436585126035516) (lf 139654620758136)) (node (lf 11216124826914795126824) (lf 16980353229) (lf 3408169) (lf 11216124826914795126824))) (node (node (lf 1122313) (lf 516157) (lf 128108608659625) (lf 3309923)) (node (lf 153933104447496) (lf 745551) (lf 13577312605488510992464) (lf 109962437656616)) (node (lf 8560118009301034123400) (lf 1531274456545656852) (lf 141304359002353) (lf 8560118009301034123400)) (node (lf 33538661834789) (lf 140202699579599) (lf 3326259) (lf 33538661834789))) (node (node (lf 1417357) (lf 117111747322053) (lf 1941613) (lf 3244399)) (node (lf 55528357437477) (lf 15906480269) (lf 2072825) (lf 125356540198966)) (node (lf 11879686309) (lf 122060220711062) (lf 3318163) (lf 11879686309)) (node (lf 101717107859607) (lf 57731139018789) (lf 3375425) (lf 101717107859607)))) (node (node (node (lf 1409359877) (lf 1548349) (lf 1071984270166769830) (lf 3342667)) (node (lf 46732801122323) (lf 118211393167559) (lf 139104127393965) (lf 3342715)) (node (lf 56627600613383) (lf 16040714383) (lf 8389615675) (lf 131955757547606)) (node (lf 11745419407) (lf 122060556427418) (lf 3293467) (lf 11745419407))) (node (node (lf 4764852231) (lf 8523341883) (lf 62129454227529) (lf 3195229)) (node (lf 5838921751) (lf 12101532526851584983048) (lf 140203907735783) (lf 1490998)) (node (lf 1384489) (lf 5839167571) (lf 69826438225983) (lf 1384489)) (node (lf 132503030833321) (lf 16980353229) (lf 3195179) (lf 132503030833321))) (node (node (lf 2751537157) (lf 1613893) (lf 136904835915977) (lf 3457381)) (node (lf 14698111123) (lf 14631420108) (lf 9445818464107210014928) (lf 138549740404776)) (node (lf 483375) (lf 52232641372183) (lf 141304224751857) (lf 483375)) (node (lf 1387141674136125460) (lf 122060556402896) (lf 3473717) (lf 1387141674136125460))) (node (node (lf 113261375774854) (lf 125907571875973) (lf 68727060930637) (lf 3408241)) (node (lf 29140078338053) (lf 6376005711) (lf 2072805) (lf 139650191573046)) (node (lf 11611185293) (lf 16711885015) (lf 3449251) (lf 11611185293)) (node (lf 104465886920854) (lf 13134550210374361710628) (lf 3547567) (lf 104465886920854)))) (node (node (node (lf 2483200005) (lf 4094074925) (lf 1908841) (lf 3342673)) (node (lf 46732801122309) (lf 118210990497927) (lf 1957999) (lf 3441021)) (node (lf 10847144907794660253702) (lf 1513254010252525640) (lf 2072701) (lf 131956697071716)) (node (lf 16040452239) (lf 1567303803656110156) (lf 3309861) (lf 16040452239))) (node (node (lf 10134560903) (lf 69823216705591) (lf 57731139051561) (lf 3342685)) (node (lf 118209782145171) (lf 8560262142083443769540) (lf 140203773452495) (lf 1867876)) (node (lf 10920940892388331929636) (lf 5839151123) (lf 1720444884026638398) (lf 10920940892388331929636)) (node (lf 3691421747) (lf 1576312102422495310) (lf 3326251) (lf 3691421747))) (node (node (lf 13490004103) (lf 46734143692805) (lf 128108474212521) (lf 3424615)) (node (lf 103364428988556) (lf 6241755205) (lf 9445818463007429755056) (lf 125356405981236)) (node (lf 1417261) (lf 1540282755446259734) (lf 1157564759124410608) (lf 1417261)) (node (lf 846777897163456660) (lf 140752254075088) (lf 3408183) (lf 846777897163456660))) (node (node (lf 114361021612168) (lf 1026937276964839556) (lf 68726792429613) (lf 3359091)) (node (lf 10773132750418941878276) (lf 5302181903) (lf 1876149) (lf 126457259802696)) (node (lf 4228259887) (lf 16711885001) (lf 3178761) (lf 4228259887)) (node (lf 136351858475188) (lf 57731273252903) (lf 3293509) (lf 136351858475188))))) (node (node (node (node (lf 155653) (lf 8254890043) (lf 13208364209916567371814) (lf 3342663)) (node (lf 82814444134824463330082835) (lf 47833655336967) (lf 132507057823949) (lf 3424633)) (node (lf 99517145063557) (lf 14027448519) (lf 3080313) (lf 125358553464916)) (node (lf 4228243471) (lf 8255152219) (lf 3277079) (lf 4228243471))) (node (node (lf 11074084997) (lf 16980091067) (lf 66528037642343) (lf 3490133)) (node (lf 14295670933) (lf 1035941177416278150) (lf 69826572574767) (lf 3383707)) (node (lf 127004935774343) (lf 14027432137) (lf 1711436586065690684) (lf 139653412798566)) (node (lf 62125695672361) (lf 1810651) (lf 3309863) (lf 62125695672361))) (node (node (lf 11208417415) (lf 105015844192430) (lf 132506789404901) (lf 3342687)) (node (lf 1543675913) (lf 8560262142083443753096) (lf 1974385) (lf 2080894)) (node (lf 8560118009301034123428) (lf 1531274456545771540) (lf 140754602934462) (lf 8560118009301034123428)) (node (lf 3959840787) (lf 17114587351) (lf 3162419) (lf 3959840787))) (node (node (lf 13490266249) (lf 11953868503918762827780) (lf 9150634525732254580904) (lf 3309933)) (node (lf 120958896734348) (lf 14832738501) (lf 811059) (lf 109963377180726)) (node (lf 7315234853) (lf 999917878962077846) (lf 3252619) (lf 7315234853)) (node (lf 1396149973036613654) (lf 59930162520133) (lf 3391803) (lf 1396149973036613654)))) (node (node (node (lf 1204357) (lf 12819341499) (lf 131407143297191) (lf 3244363)) (node (lf 1220629) (lf 56630687883271) (lf 132507057627309) (lf 3539321)) (node (lf 56628003282983) (lf 16040714439) (lf 1153058409375531192) (lf 139652204838996)) (node (lf 12819243183) (lf 14967087323) (lf 3522841) (lf 12819243183))) (node (node (lf 1543577607) (lf 1135011022429913260) (lf 66527500754985) (lf 3424599)) (node (lf 5838659603) (lf 40136939708425) (lf 13503584177088541540430) (lf 3539327)) (node (lf 819750800968704134) (lf 16174948553) (lf 1153060608667254972) (lf 139654889193596)) (node (lf 132503030849705) (lf 1810637) (lf 3457321) (lf 132503030849705))) (node (node (lf 2751537159) (lf 516145) (lf 136905372803303) (lf 3342691)) (node (lf 155037179535378) (lf 181425459019852) (lf 13577312605488510992432) (lf 116559507521576)) (node (lf 8560118009301034107016) (lf 990910679573102740) (lf 17249067261) (lf 8560118009301034107016)) (node (lf 29140480991253) (lf 1144036915530088654) (lf 3375413) (lf 29140480991253))) (node (node (lf 1679501) (lf 112713432342661) (lf 68727060930661) (lf 3285391)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 2040037) (lf 126456051843126)) (node (lf 12685025453) (lf 14564384981) (lf 3326211) (lf 12685025453)) (node (lf 104465954168998) (lf 59930162274341) (lf 3408193) (lf 104465954168998)))) (node (node (node (lf 2483101701) (lf 4094124085) (lf 127558852591782) (lf 3359055)) (node (lf 3556941829) (lf 127007486189767) (lf 1080994217999302828) (lf 3375485)) (node (lf 56628540203047) (lf 1712209) (lf 8523833435) (lf 138552827412566)) (node (lf 16040452263) (lf 1810525) (lf 3326235) (lf 16040452263))) (node (node (lf 2617434119) (lf 4228309039) (lf 62129454227497) (lf 3244381)) (node (lf 47832446984211) (lf 12101532530700077023240) (lf 132507192058063) (lf 1638472)) (node (lf 26940786663461) (lf 6107603027) (lf 1720444884832075870) (lf 26940786663461)) (node (lf 16174686381) (lf 1826911) (lf 3244331) (lf 16174686381))) (node (node (lf 4899020805) (lf 46734412161093) (lf 136904835915945) (lf 3539301)) (node (lf 14698373275) (lf 5436448837) (lf 9445818464107210014896) (lf 139649252048936)) (node (lf 163831125229612) (lf 1540282755446358086) (lf 17249050873) (lf 163831125229612)) (node (lf 1387137825643986964) (lf 140752388325592) (lf 3506485) (lf 1387137825643986964))) (node (node (lf 96766553849992) (lf 125908377247941) (lf 68727060930605) (lf 3441009)) (node (lf 55528894341157) (lf 7449747535) (lf 2072789) (lf 116561655005256)) (node (lf 15906349229) (lf 136903762043081) (lf 3514795) (lf 15906349229)) (node (lf 101717107974313) (lf 13134568226422339960868) (lf 3178821) (lf 101717107974313)))) (node (node (node (lf 4630683653) (lf 8389107765) (lf 62129454243941) (lf 3375445)) (node (lf 12147925139) (lf 127008023109831) (lf 69826572574823) (lf 3473789)) (node (lf 10847144912192706764806) (lf 1513271052884099148) (lf 68727732019293) (lf 138553766936676)) (node (lf 3288719401) (lf 1567320846287716428) (lf 3326245) (lf 3288719401))) (node (node (lf 11208302727) (lf 69823216672815) (lf 66528037642313) (lf 3211615)) (node (lf 118209782145159) (lf 7969930299079227113608) (lf 140203773452463) (lf 1884262)) (node (lf 10920940888539839889416) (lf 1744981) (lf 141304358887615) (lf 10920940888539839889416)) (node (lf 3959857203) (lf 1576329145188302926) (lf 3522861) (lf 3959857203))) (node (node (lf 110512261111943) (lf 55530236715013) (lf 136905372803273) (lf 3457383)) (node (lf 120956615032972) (lf 7315497029) (lf 1007715) (lf 126455917625396)) (node (lf 3288703013) (lf 122610110881991) (lf 3162371) (lf 3288703013)) (node (lf 1499191) (lf 6913040483) (lf 3424567) (lf 1499191))) (node (node (lf 1543675923) (lf 1630279) (lf 13429788193594314358860) (lf 3391859)) (node (lf 10773348923201055662084) (lf 7449862223) (lf 1745077) (lf 131954818023496)) (node (lf 7449485359) (lf 1117012018962530504) (lf 3211529) (lf 7449485359)) (node (lf 136351858475176) (lf 61029808365639) (lf 3342661) (lf 136351858475176))))) (node (node (node (node (lf 155655) (lf 4228341811) (lf 13208337187768711561254) (lf 3490121)) (node (lf 10134659219) (lf 56629748359175) (lf 132507057823917) (lf 3449251)) (node (lf 99517413499013) (lf 14966989007) (lf 25233924200) (lf 126458065109076)) (node (lf 7449600047) (lf 6376087635) (lf 3293463) (lf 7449600047))) (node (node (lf 13221568645) (lf 12685058221) (lf 62129454243913) (lf 3539285)) (node (lf 954862087049461892) (lf 1646665) (lf 62129856700463) (lf 3408255)) (node (lf 100617059360903) (lf 132505178579145) (lf 1711436586065559612) (lf 138554572243056)) (node (lf 7583703085) (lf 14832804045) (lf 3326247) (lf 7583703085))) (node (node (lf 13355901063) (lf 139650796044462) (lf 136904835916005) (lf 3514795)) (node (lf 188425) (lf 647245) (lf 62129856946257) (lf 98967321215016)) (node (lf 8560081976655523119240) (lf 1531270608053633044) (lf 1153061708313116862) (lf 8560081976655523119240)) (node (lf 11289668611578937106450) (lf 17114587343) (lf 3227955) (lf 11289668611578937106450))) (node (node (lf 900812293645844612) (lf 11953940561512800755716) (lf 9150666052579047833768) (lf 3342701)) (node (lf 1351717) (lf 13758931085) (lf 679987) (lf 116560447045686)) (node (lf 7315365933) (lf 122060287959190) (lf 3260675) (lf 7315365933)) (node (lf 105015777091751) (lf 55531981545509) (lf 3277119) (lf 105015777091751)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 130857454854342) (lf 3260747)) (node (lf 3556941843) (lf 12027664488512367419398) (lf 139104127590573) (lf 3187075)) (node (lf 30239321546759) (lf 13893165199) (lf 8523849851) (lf 125358687682646)) (node (lf 16040468655) (lf 14832853147) (lf 3162395) (lf 16040468655))) (node (node (lf 2617319431) (lf 1564735) (lf 57731273269289) (lf 3490135)) (node (lf 3691175943) (lf 44535120453641) (lf 13503521126143398363182) (lf 1376296)) (node (lf 1035923583082487942) (lf 1712329) (lf 2089087) (lf 1035923583082487942)) (node (lf 16174686383) (lf 2072797) (lf 3522857) (lf 16174686383))) (node (node (lf 4899020807) (lf 499761) (lf 132506789404873) (lf 3391845)) (node (lf 155037179789339) (lf 1695949) (lf 13577312605488242360368) (lf 117659019165736)) (node (lf 385069) (lf 1761367) (lf 17249067257) (lf 385069)) (node (lf 33538661720085) (lf 17248755921) (lf 3391797) (lf 33538661720085))) (node (node (lf 13758472325) (lf 125908377215173) (lf 62129722662989) (lf 3342703)) (node (lf 55528894308389) (lf 1695823) (lf 2040021) (lf 131953610063926)) (node (lf 15906250925) (lf 119311441764553) (lf 3350935) (lf 15906250925)) (node (lf 104465954168982) (lf 13134568226422340206660) (lf 3473729) (lf 104465954168982)))) (node (node (node (lf 4630585349) (lf 8389107771) (lf 1071984270166769830) (lf 3178833)) (node (lf 5704425477) (lf 113812943986823) (lf 1135039063399170220) (lf 3391869)) (node (lf 56628540137479) (lf 62127843434569) (lf 8523833403) (lf 139652339056726)) (node (lf 12819226767) (lf 68725718605909) (lf 3178789) (lf 12819226767))) (node (node (lf 4764917767) (lf 8523341879) (lf 66527500738633) (lf 3277149)) (node (lf 47832446984199) (lf 12101532530700077006856) (lf 140203907735759) (lf 1736788)) (node (lf 22542605918217) (lf 5704933395) (lf 1720444884832075838) (lf 22542605918217)) (node (lf 16174686377) (lf 69825364451415) (lf 3260715) (lf 16174686377))) (node (node (lf 4899282953) (lf 55530505183301) (lf 128108608430249) (lf 3359079)) (node (lf 119859250946194) (lf 6241787981) (lf 9445818464107209818288) (lf 100067638165556)) (node (lf 1532077) (lf 1540282755446358038) (lf 17249050865) (lf 1532077)) (node (lf 1387141674136010772) (lf 140752388325584) (lf 3522869) (lf 1387141674136010772))) (node (node (lf 114358739894408) (lf 954875284611965060) (lf 62129722466349) (lf 3457393)) (node (lf 55528357404677) (lf 6375989319) (lf 2072757) (lf 117661166649416)) (node (lf 15906218125) (lf 14564368585) (lf 3547567) (lf 15906218125)) (node (lf 136901614297269) (lf 1062977070777794724) (lf 3227973) (lf 136901614297269)))) (node (node (node (lf 4630814725) (lf 8389107757) (lf 66527500755045) (lf 3391829)) (node (lf 14295408787) (lf 127007486173319) (lf 62129856897103) (lf 3506557)) (node (lf 10847144912193109417990) (lf 14027448521) (lf 68727731888189) (lf 139653278580836)) (node (lf 62125695688745) (lf 12839492372788973043788) (lf 3162407) (lf 62125695688745))) (node (node (lf 13355786375) (lf 11732696719070832541742) (lf 66528037642281) (lf 3244383)) (node (lf 100065692762246) (lf 8560226109437932765320) (lf 140203773255855) (lf 1966192)) (node (lf 10920940892388331929608) (lf 51132995624981) (lf 140203773386943) (lf 10920940892388331929608)) (node (lf 3557187603) (lf 14967070935) (lf 3457327) (lf 3557187603))) (node (node (lf 11342520453) (lf 55531042086981) (lf 136905372803241) (lf 3178861)) (node (lf 120958896783508) (lf 7315628109) (lf 1007699) (lf 131953475846196)) (node (lf 4094042157) (lf 119311441649815) (lf 3187075) (lf 4094042157)) (node (lf 1396149973036711974) (lf 194620404039779) (lf 3506487) (lf 1396149973036711974))) (node (node (lf 3422724115) (lf 47834058006599) (lf 13429734148748914294828) (lf 3252619)) (node (lf 10773348927599370608644) (lf 6375989263) (lf 2039929) (lf 138551887888456)) (node (lf 4228243495) (lf 1794139) (lf 3326217) (lf 4228243495)) (node (lf 136351858458792) (lf 56631493189671) (lf 3211591) (lf 136351858458792))))) (node (node (node (node (lf 141838207991812) (lf 4228341787) (lf 13208364209916567142438) (lf 3162443)) (node (lf 10403111059) (lf 56630687948871) (lf 139104396091597) (lf 3473785)) (node (lf 1368103) (lf 16040730831) (lf 25233924200) (lf 131955623329876)) (node (lf 91277957943850287122137102) (lf 8255168603) (lf 3408153) (lf 91277957943850287122137102))) (node (node (lf 13221601413) (lf 16980091061) (lf 62129454243881) (lf 3359063)) (node (lf 1237015) (lf 44535120453701) (lf 69826438291535) (lf 3441023)) (node (lf 127005875364007) (lf 16174948557) (lf 14020088513050138345532) (lf 139654083887216)) (node (lf 7583703081) (lf 1810645) (lf 3375401) (lf 7583703081))) (node (node (lf 13356032135) (lf 4228358193) (lf 128108608659657) (lf 3228003)) (node (lf 172041) (lf 745549) (lf 62129856946225) (lf 100066832859176)) (node (lf 8560118005452542083208) (lf 12544200348022960848916) (lf 140203706269886) (lf 8560118005452542083208)) (node (lf 1482805) (lf 140202699612375) (lf 3309875) (lf 1482805))) (node (node (lf 1155205) (lf 11953940565911115702276) (lf 9150666052578913616040) (lf 3211631)) (node (lf 29140078370853) (lf 15906611405) (lf 1666398938913718322) (lf 117659958689846)) (node (lf 90673421238059478307602444) (lf 118761685827734) (lf 3293443) (lf 90673421238059478307602444)) (node (lf 105015777091735) (lf 59930430971973) (lf 3350935) (lf 105015777091735)))) (node (node (node (lf 9798992004) (lf 12819325083) (lf 130857454854310) (lf 3293515)) (node (lf 5704425491) (lf 12027736546106405347334) (lf 130307497500845) (lf 3219847)) (node (lf 56628540153895) (lf 16040845519) (lf 8389615707) (lf 126458199326806)) (node (lf 12819226791) (lf 14967070875) (lf 3195163) (lf 12819226791))) (node (node (lf 4764803079) (lf 4228341815) (lf 66528037642341) (lf 3178845)) (node (lf 5838659591) (lf 12101532530700077023300) (lf 13503584177088541343790) (lf 1474612)) (node (lf 1035927981531652230) (lf 1974481) (lf 69827243532351) (lf 1035927981531652230)) (node (lf 11879686313) (lf 14832804045) (lf 3162411) (lf 11879686313))) (node (node (lf 40134925950983) (lf 175926021685296) (lf 132506789404841) (lf 3424613)) (node (lf 12550627475) (lf 1794255) (lf 13577312604388730732592) (lf 126455112319016)) (node (lf 483373) (lf 52232641470535) (lf 17249067249) (lf 483373)) (node (lf 1387141674136125476) (lf 1153043565163249872) (lf 3424565) (lf 1387141674136125476))) (node (node (lf 13892706439) (lf 117111478853765) (lf 62129722662957) (lf 3375473)) (node (lf 55528088969221) (lf 5436465223) (lf 2039989) (lf 138550679928886)) (node (lf 12684992677) (lf 14564384969) (lf 3416479) (lf 12684992677)) (node (lf 101167352037526) (lf 13134568226422340206628) (lf 3522881) (lf 101167352037526)))) (node (node (node (lf 4630618117) (lf 68723570860085) (lf 130857387475110) (lf 3293521)) (node (lf 5704687637) (lf 127008023060679) (lf 1135037413527748780) (lf 3416479)) (node (lf 10846928735012546469894) (lf 62127843418185) (lf 13946306041455445753914) (lf 126459138850916)) (node (lf 16040583343) (lf 68725718556749) (lf 3227941) (lf 16040583343))) (node (node (lf 4765048839) (lf 8523341871) (lf 66527500738601) (lf 3293533)) (node (lf 10256777044238822162438) (lf 119310502125705) (lf 140203907735727) (lf 1753174)) (node (lf 26940786647049) (lf 6107619411) (lf 1720444884831944766) (lf 26940786647049)) (node (lf 1080961229026328744) (lf 69825364418639) (lf 3309867) (lf 1080961229026328744))) (node (node (lf 9740205152082650513412) (lf 55531042054213) (lf 132506789388457) (lf 3408231)) (node (lf 14832279693) (lf 7315529805) (lf 9445818464106941382832) (lf 109963242962996)) (node (lf 12483674284) (lf 1540278906820018198) (lf 17249018097) (lf 12483674284)) (node (lf 12416622741) (lf 140752388292816) (lf 3359031) (lf 12416622741))) (node (node (lf 114361021612172) (lf 1026932878649892996) (lf 68726792429645) (lf 3482023)) (node (lf 55528894275589) (lf 7449731143) (lf 1876181) (lf 125357748158536)) (node (lf 3288719399) (lf 16711885013) (lf 3383707) (lf 3288719399)) (node (lf 136901614297257) (lf 1892455) (lf 3260741) (lf 136901614297257)))) (node (node (node (lf 9463472261) (lf 68723570810925) (lf 57731273498697) (lf 3424597)) (node (lf 12147925125) (lf 127008023044231) (lf 62129856897071) (lf 3539325)) (node (lf 100616656707719) (lf 16174948559) (lf 68726792364093) (lf 131956831289446)) (node (lf 7583703087) (lf 14832853205) (lf 3211559) (lf 7583703087))) (node (node (lf 11208351879) (lf 140200551866551) (lf 62129453998121) (lf 3293535)) (node (lf 117657878806662) (lf 8560262138234951729288) (lf 1080995317645164718) (lf 2031736)) (node (lf 10920940892388331913224) (lf 51132995510293) (lf 140754603065566) (lf 10920940892388331913224)) (node (lf 3959873587) (lf 17114587355) (lf 3522863) (lf 3959873587))) (node (node (lf 13490004101) (lf 46734412128261) (lf 132506789159081) (lf 3195245)) (node (lf 120958896783500) (lf 14027432133) (lf 1007667) (lf 138550545711156)) (node (lf 7315267629) (lf 122609976533143) (lf 3195139) (lf 7315267629)) (node (lf 1396149973036711958) (lf 1876069) (lf 3522871) (lf 1396149973036711958))) (node (node (lf 1812127763) (lf 56630151028807) (lf 13429788193594314162220) (lf 3375481)) (node (lf 99517413531813) (lf 7449731087) (lf 25233924200) (lf 139651399532616)) (node (lf 3154436111) (lf 6376104027) (lf 3358995) (lf 3154436111)) (node (lf 4228358203) (lf 61029808136231) (lf 3227975) (lf 4228358203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb2396c28106a5 0x762397c6eb0846 0x41604f8105044a 0x40e04f810303b1) (w 0xd52398c50d0a6d 0x5c406c47338662 0x13741a0416f82de 0x137429b41718a42)) (q (w 0x1cde22a82bc8e6b 0x74239cc6970c99 0x1cf60dc873b812e 0x189a39fc3c906c1) (w 0x1a8c2eb47418d46 0x1d0e34b86948baf 0x38617282e301c1 0x9042a0819303e1))) (q (q (w 0x14ac111822902ae 0x8ec08481dc8e8b 0x16542d980fb02a6 0x156c2b0855d0ac6) (w 0x126c29a4747800e 0x38c10680d48e93 0x137c0ef474b81b6 0x15cc35385dd0a6e)) (q (w 0x1776315862d0ae2 0xb423a6c4e506a9 0x1d461e2874f877e 0x1a823a9c1b903bd) (w 0x1d5e34987558d46 0x1d661e0829106c5 0x1484338c7430ce1 0x794097475b8992)))) (q (q (q (w 0xf6c200412f831e 0x1a84351867e8ebb 0x186a3b0c5030ebf 0x17aa313c6270d46) (w 0x1a3c30445eb8d2e 0x1d9631383448ec7 0x15de2bb867909cd 0x172a33cc6850b9d)) (q (w 0x118428547678bae 0x1dae27083f08ed3 0x17323b6c6970c39 0xa5c1b345eb8bd6) (w 0x1dc6342861e8edf 0x1dce1a984dd0a65 0x17a23bac2350a6d 0x1a3c2c747778d46))) (q (q (w 0x142a3bcc63b0b1f 0x5fc0ee445b88b6 0x9a41a5417f8306 0x1dee0dc81d28307) (w 0x183a2b4c5690b09 0x54c16585b70c82 0x1df608f81ee8b0b 0xbe617c82ff0ee5)) (q (w 0x16e217fc0ff03b1 0x1a022dcc1530ada 0x140c3b9c5cd0d2e 0xfc23c0c77b0eff) (w 0xb7c160478389c6 0x5a40ab4785857e 0x1e2634b85cc8f0f 0x121e1d884870a55))))) (q (q (q (q (w 0x1e2e32886770c41 0x55a3c6c3f1068a 0x1ddc350478f847e 0x1dde32286228d43) (w 0x1a0a3c8c4690a55 0x1db434047938d0a 0xcc428183450f2b 0x195635186548f2f)) (q (w 0x54a3ccc4e50689 0xeb41ec45b78b6e 0x1e761c983d88f37 0xb04171829305a1) (w 0xe42149c4550586 0x19e434c40d181a2 0x1a6233cc1d105c7 0xebc0c1479f8d0a))) (q (q (w 0x7742eb86928f43 0x1e8e28682350a4a 0x16a23d2c23503b9 0x1ea62e687a78d2e) (w 0x199a3d5c4e503a1 0x12b43d6c2cb0ec6 0x1a9c342862a8f5f 0x1a142ed462b86a6)) (q (w 0x19f42b045db8d4e 0x1ec600385b30d4f 0xb2c00386a70c15 0x1ece0dc81ce8d4f) (w 0xfba3dac67d0c15 0x138c0ee47b789b6 0x7760dc81dc8f73 0x55a3ddc06b00e9)))) (q (q (q (w 0xfc2111c2230452 0x15b42b547bd81da 0x15b627083ec8ad7 0x15bc30e864d0682) (w 0x18b6322862c8c9b 0x10cc3dfc0ed0271 0x1f0e28685208f83 0x1cf23e2c23503b9)) (q (w 0x1f262e987c78436 0x1bb23e5c21b03a1 0xb423e6c6e908d6 0x135c26983030916) (w 0x135c0b684d08917 0x142c1ad853e8f9f 0x13443e7849686b7 0x1f4e23985228fa3))) (q (q (w 0x191430247d58436 0x1f5e26385228c0b 0xd022c5c5750b15 0x1dc434c47d984ae) (w 0x149426e83428fb7 0x15c42b986990c46 0x1a2b9c5cf0ba6 0xd0a2b0c5630ac2)) (q (w 0x1a6427285710c3e 0x158e2b9852503a2 0xd0a2b8c7a70c39 0x158a2e7c1d309ca) (w 0x10e4158461f8436 0x25c30f462380aa 0x1ba412b86e28c3f 0x1f7616d85208f4f)))))) (q (q (q (q (q (w 0x177a2d6c5750b59 0x8b429a45df8aea 0x1f8604b877a8fbf 0x54a2bac5750ba9) (w 0x15cc0e845d58f62 0x86c04b857389be 0x16cc0a9461f8c3e 0x1ec626d83ec8b67)) (q (w 0xb2a3f1c0550561 0x8840ab460b8c16 0x137429247e5844a 0x15bc30e86950682) (w 0x19d633b86748c3b 0x1f9e12b8431055d 0x161e2e686970b0d 0x74a3e0c1a70f81))) (q (q (w 0x7d40f647e9812e 0x1fb626f85368fd7 0x156c00347ef8f4a 0x1d042e5455b8aba) (w 0x16ae33b85aa8abb 0x74a3f8c5750fd1 0x6e40f047f38b0e 0xd5c27281e08feb)) (q (w 0x1fe610d85228fef 0x1fee07684390275 0x7443fec4df0a49 0x15be2b785cd0d2a) (w 0x1fea2c6c68d0b19 0x11ac29045cd80aa 0xb2c3b1863a8d2b 0x836106822a8ec7)))) (q (q (q (w 0x1dd2115c46b0d71 0xde415047ff8a1a 0x4ac0c785409003 0x1d9c0e84803808e) (w 0xc8c14983d8900b 0xa841bc83bf0ea2 0x200c0a0853f0612 0x148a149c0470816)) (q (w 0xf0c29f46798cf2 0x1502149c40b0526 0x796205829303ca 0xd6c29f83091001) (w 0x102402381e50a16 0xd2a0f2c6c30816 0x16b409c429384a2 0x7942a686c286b7))) (q (q (w 0x102627183ee83cb 0xb84269440b83a6 0x15409e42e189ae 0x1002401c43f09a7) (w 0x14ca403c35709c2 0x2405f48098936 0x1e7c327480b8016 0x203e1de8360901b)) (q (w 0x7ba408c0b906cd 0x762409c045008e 0x12a42c2481581ca 0x1a143394817894e) (w 0x196620186590996 0xf62339c4db0801 0x206e1d488198646 0xfb2327c6850c9d))))) (q (q (q (q (w 0x19dc32d46858f16 0xc7c1e083d68cb7 0x207e1d583d8903b 0x20861de83a307a5) (w 0x1942411c46b0a45 0x112c28546518cee 0x9ec20948258aae 0x49c0f54827820e)) (q (w 0x1a0e3cf86829053 0x143427f879f8a4a 0x20b63a0867e9057 0x20be14084ff06b2) (w 0xd523afc75f09fd 0x20c619884ff105a 0xd92419c75f0e61 0x8c0ec483586d6))) (q (q (w 0x22c40a40218042 0x13fc3ca83428047 0x110421586f88f2b 0x1e1e0c58786906f) (w 0x7ba2b5c56b000d 0xcb403c48398252 0x1e3e120878e9077 0x63e0f6818f03dd)) (q (w 0x132a41ec3db0805 0x84440a483f8936 0x17be2f885ee902b 0x1012420c78f03d9) (w 0x2116140884387b6 0x1ca423c50d0a49 0x14d2424c03b007e 0xde422d484b8a1a)))) (q (q (q (w 0xb2c3da85f488b7 0x11ac23887b584ca 0x1bf412b871a909b 0x1d661b78758909f) (w 0x211222dc55708b5 0xedc17c4845883e 0x159e2b3800685f3 0x1a2afc55f000d)) (q (w 0x15fc04140078aca 0x20e2c080828acb 0x54a2bfc5af02a5 0x16d40a945818b62) (w 0x59e2dd816682a7 0x61a2d7c5bd030d 0x17140e241878b7e 0x16d62e381c48b63))) (q (q (w 0x7122ddc5c30389 0x178410441c58b92 0x8262f182088b7b 0xb2a2dfc6070595) (w 0x183416545c38c12 0x171e30782ca8b8b 0xc02165c6110595 0x191c1ee43018c26)) (q (w 0x178632583dc8b93 0x139a1eec64907b9 0x1a4428b44e78cf6 0x159635185648a2f) (w 0xc022dec6a30b79 0x1a5c10443018d46 0x139e34b84e68413 0x16222d7c6770b5d))))))) (q (q (q (q (q (q (w 0x191404145898c8a 0x59e2f881668107 0x16720c3c5f1030d 0x1a342bf459d8d1a) (w 0x16ee34685ba8aff 0x18c22dfc68d0b7d 0x1a3c32f45e38d1e 0x157e347855e8be3)) (q (w 0x170a2c0c68f0b01 0x19f42cb45c38d1e 0x168633e85a08b2f 0x17fa2fac67d0be9) (w 0x19f42d845ff8cfa 0x172633e85c88b63 0x1a2fbc66b0bed 0x19ac0a940078cd6))) (q (q (w 0x171633585c482a7 0x17e22c8c6410b21 0x190430045f98c82 0x181e32086168c03) (w 0x18fa304c6410c6d 0x19042b3460d8c82 0x171e32085c68acf 0x164a2cdc5e70b35)) (q (w 0x179c2d245938bce 0x15f62f3857c8b4b 0x20ba0e2c5e70389 0x138c0e945e78852) (w 0x102e076840a8c1f 0x73a308c0ed07e5 0x1752309c0ed0f06 0x3ac30bc1bd0376)))) (q (q (q (w 0x184a318c1d503a2 0x73a309c7890e72 0x1a642ba864f0812 0x10cc23585230d3e) (w 0x484209440981da 0x1aac2ef81de8c6f 0x14043b981d08c7f 0x57c16d85848c83)) (q (w 0x1582322c3ef07e2 0xd541ac83390506 0x1b7421786d88c8f 0x1ba421786ec8c93) (w 0x1ae421a86b28c97 0x10bc21d86f68cbf 0x1074217871e8cd7 0xf1418f83ce8cef))) (q (q (w 0x12c4090840e8cf7 0x174432883ee8cfb 0x10cc20481cf09b6 0x102426f846b01da) (w 0xfbc26d85208813 0x1a9a346c7390e86 0x742347c3350666 0x1a463c4876d0f32)) (q (w 0x17522b1c5730ac5 0x15822b9c10b0222 0x1fc06546978152 0x1a8e087883c80ff) (w 0x160a355c1bf0ba9 0x77a003c0b7000e 0x7040ef45838182 0x1a1a3b9c0a90dbb))))) (q (q (q (q (w 0x1e6628385ab8b56 0x77a417c0d501b1 0xf8c2bb485189ca 0x2156087840490a7) (w 0x100242bc2910e7d 0x133a42cc3db0936 0x95c15a485b87d6 0x4340f0485d80aa)) (q (w 0x1a5e056869690bf 0x1c0c430c50d1045 0x9c13b48638e12 0x1444292486585ca) (w 0x21a62b3859890cf 0x5ec29a486b81fa 0x197423f486d82f2 0x1852437c15f0b7e))) (q (q (w 0xa5c1b046158b7e 0x21ce0af847e90e3 0x6c131856b0bf5 0x15262a4853e84c7) (w 0x21d610285b10b65 0x3a43bc4e30809 0x21ee05d88798172 0x21f623b825d0c99)) (q (w 0x148243fc21510cd 0x220623b82d30f62 0x20f2441c0350809 0x1a1a442c17b02ee) (w 0x14141f788878ca2 0xbec200488987b6 0x220e01988829117 0xfca446c3db07d9)))) (q (q (q (w 0xe72447c2d905ba 0x17142b08635011e 0x16e4332439d8c16 0x8c428a85368b8b) (w 0x224e16e83ec9123 0x113444ac2970819 0x220a44cc4b1112f 0x154159489b87b6)) (q (w 0x227e3d88522913b 0x1a22450c51f07e5 0x141c15a88a38c0a 0x1e663cc813e914b) (w 0x229e16982d70c99 0x14fa454c5150a69 0x196c34348ab896a 0x12643ef48ad8a0a))) (q (q (w 0xb4c16b81708fbf 0x22c633684ac915f 0x103a459c21d0ba9 0x16da45ac44d0962) (w 0x8f245bc19b0342 0x12c4206423d8bca 0xa6405d83668bcb 0x22ee3c785429173)) (q (w 0xac245ec3330681 0x20341f648bf84b6 0x1a8c17b8404901b 0x230608783db0842) (w 0xb02461c36d10e1 0x1d543f748c5852e 0x231e24c85388fdf 0x29c464c27b06d1)))))) (q (q (q (q (q (w 0x233614882d09197 0x77a0d6c1ad00ed 0xafa2f4c5e90bae 0x4aa15fc78504f2) (w 0x4ae209840d0326 0x1e1616080250571 0x150c29f8197097d 0xe601c82ba919f)) (q (w 0x234614c80bb06c5 0x1f42469c50d0a65 0xf9c1a048d5896a 0x236613f888a91af) (w 0x236e12a847707d9 0x198a46ec0370519 0x237e23e82650bf2 0x23861a181650036))) (q (q (w 0x1db423b825d02e1 0x4540f044778e86 0x16dc2d985670d2e 0xbcc177840091c7) (w 0x239e33384ae91cb 0x7e03c801f00ed 0xd82474c4690a51 0x113c33e48eb878e)) (q (w 0x98404a83488cfb 0x1e4e3c984fe91db 0x14b420681e5081d 0xc241af82a083cb) (w 0xc741eb4309808a 0x35e06b807486bf 0x13fa477c3310f29 0x1a0427f48f18852)))) (q (q (q (w 0x23d6235889e91e7 0x23d247bc2570561 0x203429448f58436 0x13fa406c21b08d6) (w 0x9fc20048f98876 0x126c29c48fb893a 0x1b2421486ce91fb 0x156c2f982648d93)) (q (w 0x1b3e04d800e8be7 0x23fe05580af0ad5 0x240630582cb0c8e 0x9f417cc2f90601) (w 0xc063aa87410942 0x201e3a08655100d 0xfba0c4c1890259 0x1b3a481c3db0836))) (q (q (w 0x1d8429a4905813e 0x44c35547618a1a 0x1aae0f181df0ee6 0x241e1b7832b07ad) (w 0xe161bf83850685 0x140a484c0b106ad 0x221c27f490b905a 0x243e2eb867e921b)) (q (w 0x742488c1df0a06 0x86c20449138372 0x1f5e3eb8534922b 0xf3a48bc67f0a05) (w 0xd2a48cc32b06de 0xfb2137c0a104de 0xf52443c501110e 0x24762aa891b865e))))) (q (q (q (q (w 0x14fa485c90b06ad 0x1a2c281491f8962 0x228e45182b09243 0x248e25a83c50a89) (w 0x105a492c4370a01 0x9b41fa49278972 0xd6e1ad86529253 0x742495c5750ca5)) (q (w 0x150a496c5770b96 0x8d429a492f841e 0xd8402283649263 0xe3e1c780d49267) (w 0x24d6021837306cd 0x6e449bc23503bd 0x135e0da84d69273 0x244249dc08b03a1))) (q (q (w 0x1104282491189be 0x24fe19183d0927b 0x1252136c26d0695 0xef41c8449582ea) (w 0x250e11a824e9283 0x10524a2c3bf0721 0x8743e94415852e 0x251e05889388fa7)) (q (w 0x14a24a4c1a70999 0x24d4209494b8436 0x4ae22882970256 0xd8249ac06701b1) (w 0x48c0a3494d8546 0x51e0908146929f 0x139a4a8c181095d 0x4840f741cb8396)))) (q (q (q (w 0xb3418f88d492a7 0x1d340f048d58a9e 0xeac03580da92ab 0x25660c684c092af) (w 0xb2a485c3311215 0x16124adc2dd06fe 0x45a4aec2390476 0x257e20084050302)) (q (w 0x23ea443c46b110d 0x2642b548fb884a 0x86c24049618122 0xe844a0496381da) (w 0xc7419182d09283 0x10a421d871e92cb 0x25a63c7854092cf 0x149230bc61703a1))) (q (q (w 0x112431b496b843e 0x2d442f80fa92db 0x16dc2d985670b2e 0x73c0b1852892df) (w 0x25c63a18789043e 0x1d040f0803706ad 0x2d4345867f0bbe 0x25d6177828e92e7)) (q (w 0x1df24bbc3931055 0x95c1f8477d8176 0x141448781e092f3 0x7ee09881fa92f7) (w 0xaba4bec4b10a81 0x176c29a497f85b6 0x11f429145db846a 0x103c18582a09303)))))))) (q (q (q (q (q (q (q (w 0x14024c2c6371307 0x12c40f24987887a 0x2626108879083cb 0x124e17481750925) (w 0x73a149c08b0525 0xc141ec498b8efe 0x263628984e6860b 0xf620f2c44b03c9)) (q (w 0x13dc432498f864e 0x2646126813890cb 0x19ea24ac2e90929 0x1074421467b8a9e) (w 0x226e20e889a9087 0x222242cc41b10b1 0xe5c23b4889883a 0x217621c885c88ef))) (q (q (w 0x258a443c42f110d 0xedc180496382c2 0x1a8e21086a28603 0x229a43ec39710f9) (w 0xb5444048a785aa 0x22be1cb88ae9103 0x1ef2180c3150601 0x20dc36447bd87b6)) (q (w 0x14ac24980e28d93 0x141434886808927 0x16cc23784ae906f 0x3dc0e949938cd2) (w 0x265e2a5853e932b 0x25524ccc54f1235 0xd5a4aac5d70e82 0xa044cdc3390156)))) (q (q (q (w 0x74c49583f0933b 0x1ee63dc84029257 0x10020bcc17b02f2 0x26861ed899f8502) (w 0xb424d1c0b10191 0xf3a1d4c3a10752 0x1e524d2c32b06ea 0x2ac1aa49a789c2)) (q (w 0x26ae21b86d29353 0x2ac4d6c2870d4d 0xeea4d7c73306a6 0xd5a31dc5c30c76) (w 0x11b41f649b18502 0x2cc0e081e09367 0xe5c3ee8340936b 0x22ca4dbc7430eda))) (q (q (w 0xd0c1a085250036 0x3f2459c7430eda 0x23c43549b982b6 0x3240ad8095012e) (w 0x21ae02a813d0276 0x2c449289550cfd 0x1c6421a86fa924b 0x1edc41149bb8cd6)) (q (w 0xc1618283d2937b 0xd0c1a482590d1d 0xda24dfc51f08e2 0xeac1ea49c18786) (w 0x60426649c3864e 0x1ce420549c582ee 0x1a2c34085750817 0x140a4e3c0970a0a))))) (q (q (q (q (w 0x874292479f8f3e 0x6e42f4824e9393 0x11c1b145e9846a 0xa5c40743638086) (w 0x144c1da85329397 0x273e4888534939b 0x16124e8c603051d 0x1cea4e9c3b5076e)) (q (w 0xc84168473b8376 0x193434049d58652 0x159c2d181188c9b 0x111e223889493af) (w 0x22560908449081d 0x1ef41f782db08fd 0x15e223fc0ed07b6 0x3ea2bcc0570ab6))) (q (q (w 0x168408b47bd90d2 0xedc29c48698b66 0x784271840293b3 0x1a2c33f85df0caa) (w 0x277605c836493b7 0x38a4efc0ed03a5 0xe620b9c17502e6 0x1ef24f0c5bf0c5e)) (q (w 0x1ef60e781d10032 0x128429982f10991 0x1a1c33a867f0eaa 0xedc13e835293c7) (w 0x279e0bd84ac93cb 0x1a9a4f4c78f0a8d 0x2c40ef49eb84a6 0x1db42e749ed8372)))) (q (q (q (w 0x173e34586810aea 0x4fa4f7c443081d 0x17fc14749f181da 0x16ac09e49f38c16) (w 0x43c0ee45ab8a0a 0x27de286874893eb 0x16124fcc0970191 0x43c49249fb88e6)) (q (w 0x27f6087813c924b 0x78a1adc35b07dd 0x9ec20849ff8a62 0x255605889549403) (w 0x139a4e8c56b13a1 0xcbc2684a038b92 0x281e1d383d4940b 0x1a2c33f85df0fdd))) (q (q (w 0x214642889088fdf 0x1d0434585df0162 0xdc44004a098cfe 0x282e1a881e29003) (w 0x5941f74a0d9086 0x17ac1274a0f82c2 0x6ec0de85728bd7 0x43c43b87a49423)) (q (w 0x19fc32a868b0bbe 0x284e2cb85b290ef 0xe542904a1581f2 0x28344924a178a1e) (w 0x195434585df021e 0x15409f49258cfe 0x1fbc2ef8a0a941b 0x43c11a868b10ee)))))) (q (q (q (q (q (w 0x21de24f85848fdf 0x168a505c50d0a45 0x1d2250cc95f0ace 0x1aa441184cb048e) (w 0x195432d87430cde 0x143424d846b0cae 0x19be04b8690848f 0x11b6237846d0b09)) (q (w 0x1ffc2ee874d0c7d 0x1f622eec2350162 0x202231fc5210fb6 0x3b40e7462b8c56) (w 0x27dc350824e8e9b 0x1f6e12b83448d43 0x286e049808d11c5 0x1a4250ec1bb039d))) (q (q (w 0x1a9a50fc09704ae 0xe5445e4a21876a 0xd4a512c2571447 0x289e1408337076a) (w 0x75230ac6150635 0x23c0644a29812e 0x9841f84a2b8156 0xa2c42140ef81de)) (q (w 0xb2a517c111145b 0x25c41b4a31876e 0x28ce11888a8906f 0xf4251ac0550569) (w 0x5f409e4a37865a 0x16cc08685609473 0x28f60d384ce9477 0x148251fc1a7049d)))) (q (q (q (w 0x148a520c50f06fe 0x16ca521c511042e 0x8442954a458946 0x29260f981ec948f) (w 0x2022525c15d0b09 0x95c4434a4d8a1a 0x6941274a4f87b6 0x9443cb4a51843a)) (q (w 0xbc01687f694a7 0xcb41bd4a558162 0x33252bc3d507a6 0x16042cf4207840e) (w 0x296e16a84ce94b3 0x11c429082d50991 0x1a1c33a86810e86 0x297e24d876094bb))) (q (q (w 0x16da52cca590231 0x1d22530c2370462 0x226c48546738ce6 0x299619889b694c7) (w 0x78a533c2f70595 0x136c2014a69820e 0x93c09981dc94d7 0x5f40c2840294db)) (q (w 0x1dae12b876a94df 0x25d414782f70999 0x2ac057855f0bfa 0x25d6198873306a6) (w 0x29c602580af0191 0x29ce01780370279 0x23fc1ab8a75851e 0x29de2e182cb0bfa))))) (q (q (q (q (w 0x29e617d82f10999 0xb644ba838514ee 0x25d61988343068a 0x29de39982f506ad) (w 0xd5a53dc54b0a85 0x29f647f856b0516 0xb2c132837f1179 0xac4854a7f8bf6)) (q (w 0x16b4088828b027a 0x93a540c5050d16 0x2a0e2da82050402 0x9741a0895b07d9) (w 0xd5c17a83870c16 0x1db419880c10e66 0x19fc3a086810e72 0x158454185770a0a))) (q (q (w 0x17bc1988a7d0ace 0x141433f87410d16 0xf6c540808f012a 0x974449834092b7) (w 0x210c17b84ae9127 0x21cc4448133107a 0x221644286650cda 0x16dc16583b51121)) (q (w 0x2224099883d094e 0x159c332888510e6 0x28bc0cd81a114fa 0x182c0608a768267) (w 0x15842db887f072a 0x2543a083310ace 0xe0c2bb4873811e 0x18e4541839b110b)))) (q (q (q (w 0x29de3a08a7d0ace 0x2a061cd85bf0c5d 0x1ccc1ab838505ea 0x1a2c2f78a770156) (w 0xd0c16c81c70e82 0x1db4198834504c2 0x195451783db0d02 0x222a53bc5050cfe)) (q (w 0x29f416589af050e 0x222e32a87410662 0x4d42c284791111 0x3a440b41358216) (w 0x70c09a883d0272 0xf6c32a850d0aee 0x1ccc1ab82f50c76 0xe5444580ab1456))) (q (q (w 0x1a2c2d6858b0662 0x195451783db0e82 0xb6453b85050cfe 0xcc41a282610686) (w 0x4d628286810eda 0xedc1a982f711a5 0x298e1458a62907b 0xe1417a886f1111)) (q (w 0x28ac3998357026e 0x1a2c2c581330156 0x19fc3aa86550e82 0xd14130834305b2) (w 0x1414340876d0662 0x146c0e1857690df 0x4dc17a88890c8a 0x2ac515873306ae))))))) (q (q (q (q (q (q (w 0x28bc43783951116 0x1ce4345858b07b6 0xb6433f86550e82 0xcc41a282610686) (w 0x66c28286810eda 0x4d609a86ba826f 0x4d40d381370d75 0xe1431c839a826b)) (q (w 0x1d041ab835311fe 0xd0c1a282d90cfe 0x4de340876d0662 0x4da0e1c32b0579) (w 0xd1412881c304f6 0x1414340876d0662 0xb241cd4645889a 0x18e409b8a7510df))) (q (q (w 0x12406488ff0c06 0x1a2c2d6858b0c8a 0xcc41a1834505b2 0xfdc28286810eda) (w 0x5f428e824e8c8b 0x167c541811d0aee 0x2bc1f2855f0ace 0x28ac064813d027e)) (q (w 0xd5a445c2610662 0x1240e1827b018a 0x1134322888b14ef 0x1a2c2d6858b0bde) (w 0x9441a1867f0e82 0xcc41a2826104ae 0xfdc28286810eda 0x19144ba86bc8c8b)))) (q (q (q (w 0x1d0434585ad038e 0x95c34386750cfe 0x1db4198834504c2 0x19161fb85050d02) (w 0x222e1cd82c9051d 0x2bc47f86030c72 0x9ec0e180490192 0x1a2c2c581370387)) (q (w 0x95c1a182d904a2 0x1db4198834504c2 0x11341fb85050d02 0x4ec1f5852292eb) (w 0x167c2db811d0a22 0x2bc126855f0ace 0x6841308a2b0192 0x11344ba8a770336))) (q (q (w 0x1d0c34585ad0b16 0xd14128867f0e82 0x1414340876d0662 0x222c09b497587ee) (w 0x2bc47f86030c72 0xb64345858b0192 0x1db41988343068a 0x25d435e488b8d02)) (q (w 0x4d609a8645034e 0xcc41a282570d65 0x4d428286810eda 0xb2c2be8056826b) (w 0x4d609a86ac8c8b 0x6840cd88730265 0x28bc449895b034e 0x1db40e3833107b6))))) (q (q (q (q (w 0x1d0434087430e72 0x141433f87550caa 0x4ce09a808f012a 0x23fc2b58a7306ad) (w 0xd5c17a8a7492b7 0x180c06083310e66 0x1a2c2d6833112b6 0x254282867f0e82)) (q (w 0x3043994975811e 0x188c13e82cb06fe 0x217412b87d9114e 0x16b4198895b12ea) (w 0x1d04340876d0d16 0x141434486050cfe 0x1b02311c08f012a 0x279c4544a2b89ea))) (q (q (w 0x14d2539c6690b66 0xb2c4f3889309b6 0x1a0439c876d0cda 0x170a53bc67f0eaa) (w 0x82433384e31126 0x32c4548515095a 0x1db453b85930b72 0x19fc3aa86810e72)) (q (w 0x68405788729127 0x143c3cf48738336 0x18ea542c39514ef 0x92c1268a851126) (w 0x1ccc1ab82f51127 0xcc4515887d10e6 0x19fc3a086810e86 0x684261808f0a0a)))) (q (q (q (w 0x20c2311c6230336 0xdfc1ce48738182 0x21743ec8283114e 0x1814340876d0662) (w 0xe7617a80950d12 0x25d40d384f50e49 0xcc40608357073a 0x21cc282867f0e82)) (q (w 0x188e09a81330c46 0x25d44ad8a250595 0x1db434585ad0662 0x23c04a867f0e82) (w 0x25d6282868110fa 0x69c0d0819b1125 0x3041ab82f512ea 0x1a04198862310fa))) (q (q (w 0x23c282867f0e82 0x4ce09a813310e6 0x180c1658a25051d 0x11e429141358ad6) (w 0x4ce09986ac8c47 0x27cc08789b50d4d 0xb6412b826114aa 0xd0c1a289a3070a)) (q (w 0x1db4345858b0bbe 0xcc448482f50d02 0x19fc3a080b10e66 0x3a444448738a0a) (w 0x8cc11a89930b66 0x24943518561045e 0x1a8e33f8655145e 0x21741ce88a70269)))))) (q (q (q (q (q (w 0x1814340876d13a2 0x23c04a82f50d12 0x78c125813c873b 0x1a8c1ce810d0096) (w 0x177c4398095011e 0x242417a868b0b5a 0x1d0405887330662 0x19121cec5050cfe)) (q (w 0xb6412b826114aa 0xd0c1a289a3070a 0x1ccc198890905ea 0x8cc35546458162) (w 0x4cc1ce86ac8d47 0x81610285b48267 0x4ec09f81770239 0x18bc17a85be873b))) (q (q (w 0xb641c2839b026e 0x1db41988343068a 0x12c06441378d02 0x4ea439c8ff0ad6) (w 0x2bc0258357006e 0x224e317839a90fb 0x15dc07e814f0b69 0x167c2cc8383073a)) (q (w 0x178402a827d1202 0x23fc2f9855f0ace 0xd4c05780ab0162 0x2602453c2d90e82) (w 0x16fc2c2865d0a22 0x6843608925872a 0x4fc126810b034e 0x17cc00a801d0276)))) (q (q (q (w 0x25d616c8281050e 0xe6c4c0c5110a45 0x11f414785810592 0x6842f185f10c02) (w 0x5dc2cf85a3034e 0x4ec1ce813f049a 0x229c12c8015003a 0xd1416c84f512ea)) (q (w 0x1a2c2d681c70686 0xd4c34087430eda 0x141433f87410662 0x20c405780ab0162) (w 0x4f40a6811c8bc7 0x5361ce89b901fa 0x20c409980c10bc5 0x229c14085f28bc7))) (q (q (w 0x1d041a980af0156 0xbc416548a785b2 0x2ac47f85f3113a 0x2494449497586a2) (w 0x1fc2de48938b7e 0x11f432e858d0afe 0x1b0427184db0a46 0x92c44982fb0802)) (q (w 0x13d412681a70342 0x1d0c0bb83510caa 0x16b400e813f0276 0x29c416c8975002a) (w 0x1a243028345070a 0x1a2c2c581330cfe 0x1a043b683310686 0x28aa2c6c5e30a0a))))) (q (q (q (q (w 0x68423e85811302 0x167c2f8824d034e 0x2c43a1858d073a 0x7409f813b02ee) (w 0xb644ba80150b5a 0x1a2c2c58a710686 0x1a2430285e3070a 0x1db419883450266)) (q (w 0x1ed22c6c5050d02 0x32417a805500a2 0xe1416c858d06ae 0x4cc1988343068a) (w 0x1a043b6868b0b16 0x178c282867f0e82 0x21f22dec0c10b1b 0x166c4ad856b1372))) (q (q (w 0x14541ff85348be3 0x26e445b824b0276 0x14bc12748938b32 0xff407e857702c2) (w 0x224c09e813f1506 0x1d542b389d10b32 0x165c539452f85ea 0x66c4dc824b034e)) (q (w 0xa2c43e8a7502b6 0xd5c17a87550a5e 0x31c3a085f10c06 0x190c2f783bb0337) (w 0x17c416582d5146a 0x1a2c2d68095011e 0xd5c17a81c70266 0xcc433f87410b7a)))) (q (q (q (w 0x163419f85e306fe 0x14be28286890c0a 0x1fbc0f1810d13a1 0x177c16a8a35046a) (w 0x14bc19f86890c0a 0xd5c17a837f0776 0x16f42f886430bc6 0x1d042c68095011e)) (q (w 0x141434585ad0cfe 0xb2c19881c70266 0x16f42f8835705ea 0x1d042c68095011e) (w 0x141434585ad0cfe 0xdfc19881c70266 0x16640a6452f8bc6 0xa0c2af85670b3e))) (q (q (w 0xb1c53f80550502 0x94c0cd414d8776 0xbd42f783b50596 0x23c3a085f106ae) (w 0x19fc34585ad012a 0x1db40a683310a0a 0x190c1ab82f50d02 0x1d0404a808f0be2)) (q (w 0x141434585ad0cfe 0x94c4e8414d8662 0x1fbc0f1810d0596 0x1a2c2ef83b5046a) (w 0x19fc3a0835705ea 0x213a086c3310a0a 0x58429384f509f2 0x16dc45b813f02c6))))))))) (q (q (q (q (q (q (q (q (w 0x21ac2bb8109037e 0xa0414185e10ace 0xe1c53f82a500aa 0x53408683bb058e) (w 0xd5c17a87430b16 0x16f42f886430bc6 0x1d042c68095011e 0x4cc34585ad0cfe)) (q (w 0x1db42978341038e 0x43619885050d02 0x4ce00a82ab0be5 0xbd400a82ab0f69) (w 0x1ab20a6c3570192 0xe140a6410d821a 0xd0c1a282d90e66 0x86423f419b8662))) (q (q (w 0x1f02155c0ed03aa 0x6ec15582190ae6 0x15dc35780ed03aa 0xb241c189d107b6) (w 0x147c0ea42ab8736 0x1abc4e380ed08ff 0x16b412b82ab0a4f 0xb6405787390aea)) (q (w 0x1a043b68343068a 0xd4c43986650c72 0x2ac33f87410662 0x1414345858b1062) (w 0x134c0be824e8557 0x6ec0e485b7116e 0x17bc1cd83830aee 0xf742c588730c72)))) (q (q (q (w 0xa041ce80e70ace 0x4cc2af859f0be6 0x1d041a980af0156 0xd0c45380b105b2) (w 0x16b4340876d068a 0x20c4282867f0d16 0xe5448041c98662 0xaac2f9827d0392)) (q (w 0xd4c41880af0156 0xd1416c867f0e82 0x1a043b683310686 0x75435741c98a0a) (w 0x14143458575049a 0x72400a801d027e 0x1a2c2d68331068a 0x72628286810eda))) (q (q (w 0x724155c0970d5d 0x4dc28241c9821a 0x1d044ba814c8a5f 0x15d4293458d94e2) (w 0x14bc19883430d16 0x1414340876d0392 0xe142c64527821a 0xcc41a1834505b2)) (q (w 0x1db4345858b0a4e 0x1a24302867f0d02 0x16d20e4c1c90a0a 0x299416545278ace) (w 0x14be1da83b70a1a 0x25c086c10d0d5d 0x9340ea41c98392 0xd1400e813f021a))))) (q (q (q (q (w 0xcc40e4809500a2 0x1db434585750b5a 0x752086c5050d02 0x299a0e4c21901e6) (w 0x298429b85390706 0x72447f858d8ace 0x2ac16c809704c2 0xbc02b45bd815e)) (q (w 0x15f447f83570192 0x178e08686ac8afb 0xae22f8c21d0c45 0x15da15cc44d0656) (w 0xe0c4e6828f07f6 0x1042311c7550592 0x8544c047c1918e 0x96413e86a68fdf))) (q (q (w 0x16362b5858c8d4f 0x460088019027d 0x1322435c59f0739 0x752439c2ef05ee) (w 0x4fa449c0e70432 0xbdc540413f82be 0x229e29b85390a26 0x1d1a45bc4a30a71)) (q (w 0x1d1e07681b901ce 0x14cc10282f70b8d 0x14da102c4df0fda 0x1792463c51503fe) (w 0x9f413244438886 0x18bc31a85bf0bee 0xf722f2c2d90736 0x6742d945f78b8e)))) (q (q (q (w 0xe5430546358346 0x85c50e4925872e 0x21be162886e92b7 0xd0c1a282d90be5) (w 0xe0c10185168be7 0xe0e1d686c08407 0x145e12982830d4d 0xdfc54082dd14b5)) (q (w 0x2cc04146a794f2 0x26061da8a3092eb 0x16624c9c4b113dd 0x155437649b98bf2) (w 0x27be25d8996938f 0x15da059c0b30db9 0x58c07e46dd837e 0x1b7628886dc81fb))) (q (q (w 0x16da50ec2f50c75 0x4c40864a2f8466 0x1a3440a8528821b 0x1f0c0e288528263) (w 0xae015813c838b 0x20560c0817d0ec1 0xb2a429c95d0c75 0xd04047825d14fa)) (q (w 0x257619888ed0686 0xbd417d88ad0eb9 0xcc41a0825d0c76 0x168c0a88116915b) (w 0x100c14585670a4e 0x149a08bc3db0eba 0x12bc0a88181145a 0x1f453e866d022e)))))) (q (q (q (q (q (w 0x139c32a88ed0686 0xcc4340867f0eda 0x4c208bc3db021a 0x25c3ca41318e86) (w 0x13fc098868082a3 0x6e44b9413188d6 0x26c23cac9610b47 0x12141fa46278c4e)) (q (w 0xfba476c4570202 0x25c36a4a2d87b6 0x1e5619887949463 0x1bba51ac3eb01f5) (w 0x244252dc6d51296 0x1d0c53285290492 0xcc43b6834105b6 0x299e26f81ce9223))) (q (q (w 0x178a488c0b11221 0x24243584a7383e6 0x1a8e35185b294eb 0x1a8c0d2846f099d) (w 0x15dc2b08319037e 0x29f41ed8a630c32 0x1cdc22f87210e4a 0x213c4b28063057a)) (q (w 0x1a2c2ef83df0fb2 0x94434386750caa 0x1d04484827b0162 0x23bc00d808f0cfe) (w 0x13fc340876d0682 0x16e42f046a38662 0x139c11983e307fa 0x213e03e80b3136a)))) (q (q (q (w 0x19fc3a082f51211 0x1332531c33109fe 0x274409a847d054e 0x22cc35586610302) (w 0x9340f180370ac2 0x2c41ab884f0492 0xe1c5208a851392 0x1ac409aca630c76)) (q (w 0x19fc3a0868b0bbe 0xd0400d86870cea 0x21fc47783310eda 0x1aae27f86810e86) (w 0x2444427c4f90dd1 0x1db41a086ab04ba 0x1aae19884ff0d02 0x1a8c531c4f90e35))) (q (q (w 0xbd431d837d070e 0x1bbc08686d11212 0x13fc33f87410d56 0x974531437d8662) (w 0x1db41a086ab06fa 0xdf619884ff0d02 0xfd420084490dd5 0x18ec37482f505f6)) (q (w 0x136c0e780e507d6 0x11a42928a8509be 0x1b1c36a8a5b0436 0x1d0c3458575021a) (w 0xd04128867f0caa 0xdf427f86810eda 0x6c09a46a38662 0xcc43b683430682))))) (q (q (q (q (w 0x177c351874310fe 0x19d433f87410d16 0x4d627f86810d0e 0x4d416d891114b5) (w 0x1a043b683410e86 0x4d6198837d09fe 0x1a8e10982190b6d 0xd0c09a80970dbd)) (q (w 0xdf427f86810eda 0x22b435d41358662 0x254c2fd82b304ca 0xd5c05388ff0186) (w 0x1d0431d82f505e2 0x6c34486050cfe 0x13fc340876d0682 0x4d453988ef0662))) (q (q (w 0x1264264871886fb 0x3fc45d89e90a9e 0x1c74294821103b2 0xdf412e82d305b6) (w 0x22c1d985e309f2 0x1a1c33a874311de 0x13fc340876d0682 0xdf609a8a730662)) (q (w 0xc4124824d030d 0x16cc1ab84ab006e 0x149c2d880af0cd2 0x4c408b83e30aee) (w 0x19fc3a0868b0116 0x1db41a0801b10fe 0x272429281c70662 0x23c27f86810e86)))) (q (q (q (w 0x13e40ed86b911de 0xb241c38a4114e6 0x1a043a1813506fa 0xaac477403189fe) (w 0xc627a86c10062 0xfc208bc28306ad 0xaac1a1413187b6 0xc428286810eda)) (q (w 0x2d408b40318662 0x1d041988a74822f 0x18ec17a85050cfe 0x1b04018839706fe) (w 0x11ac1f9413589ea 0x41c20386ba86fb 0x29c32a81ef12a6 0xbec282890b0cfe))) (q (q (w 0xe5c1bf863b05ea 0xe1e53985e30062 0x9043c787e505fd 0x28ac1c3813485ff) (w 0x81c4ba41358d5e 0xd1400e85610166 0x168c0dc879503a6 0x15d42ef86890662)) (q (w 0x164c340876d0d16 0xe1e0e382aa840f 0xf8e32280b10335 0xb6432189610689) (w 0xeee1bf863b0776 0x21bc31c82070c65 0xcc42d1837f0776 0x3ea103c6810eda))))))) (q (q (q (q (q (q (w 0xfac0b183bb8b2a 0x137c00e85230ab6 0x2ac41b864103aa 0xfc60868097015e) (w 0x1a0448585750e86 0xbd427f821b0d16 0xe5c09a837f0c76 0x46c0c344ab8062)) (q (w 0x92410c859d0afe 0x18bc0dd8401049a 0x75417a82fd05f6 0x2a041cd81d30c1e) (w 0x4dc16c801d0002 0x15d43b68655068a 0x141434586810cfe 0x43419884ab012e))) (q (q (w 0x46e09a803106fe 0x140401884ab040d 0x257a018c1350236 0x2c4418411b87b6) (w 0x4de2cf811a826b 0x15ac1f282030aed 0xd140e981d1132a 0x41436782fe830f)) (q (w 0x21040f681ef023e 0x20c405385e30d62 0x1ac2101c6af0062 0x80c357820794e6) (w 0x1c92101c031026a 0xfc217ec54b0a9e 0x1d0c34585750436 0x17ca1f8c5050d02)))) (q (q (q (w 0x74c0c384ab803a 0x73a0c3c3450686 0x80a2bbc21901e6 0x100c35d45b1812e) (w 0x7c424c81070242 0x183e271878f12d2 0x16dc0cf849f0995 0x21cc13089d10ace)) (q (w 0x12340ac86bd0d72 0x61c0dd860f0912 0x61e23483450caa 0x95c35d896d0d71) (w 0x152c3a281870502 0x15d405385e30d82 0x9ec34386750d16 0x1d041a983f1006a))) (q (q (w 0xd0c1c983450cfe 0x1414340876d0662 0x16c435888310156 0xc409a80310406) (w 0x61e49283408063 0x462018c0310d85 0x23fc297420382fa 0x1db43a083e287e3)) (q (w 0x1a0433f85df0b16 0x69435343e38d16 0x14bc12f84ad0682 0x170c2af85810cda) (w 0xdc08c859f0b4a 0x78c1ff8181037e 0xcc41ab89cf03be 0x97e12c89ea8233))))) (q (q (q (q (w 0xcc419f82610af9 0x2542b5448d821a 0x12340a6457d811e 0xed4345858b11de) (w 0xcc433f87410a5e 0x143427f868114ca 0x21fc0e2414d8062 0x23c04a833f0f6a)) (q (w 0xedc1da8743029a 0x2994198867f0a5e 0xc428684ff0d02 0xd1412b819a829b) (w 0x12362be87da838b 0x11540f587df0821 0x15f414586bb0242 0x1db4359814d068a))) (q (q (w 0x14bc286827b0eaa 0xcc433f874106ae 0xc435884ff0d02 0x534141848c829b) (w 0x1ac453984f90d72 0x178c340876d0a5e 0x13fc33f874106ae 0x1c820a6c3310062)) (q (w 0x1c6a246c95309ea 0x534515452f89ea 0x169627a86ee829b 0xd142d8c2d91501) (w 0x2541f8460f91de 0x53401884ff0d02 0x98427c86b88c5f 0xcc4317834507e2)))) (q (q (q (w 0xc427f86810eda 0x30430743f1829a 0x1db4198814d07e2 0xedc1da84ff0d02) (w 0x43408c414d8062 0x1d543a086810eda 0xed434386750cfe 0x177c11a80b3076e)) (q (w 0x2c401884ff0d16 0x128c29a4119829a 0xfc64a986ba829b 0xe54165809511fd) (w 0xd141a0850d14ca 0x13fc340876d0662 0x1ac2307c0311062 0x183c0538207091a))) (q (q (w 0x27941a988310502 0x13fc33f87410662 0x17844c6460f8062 0x95c28b88ff0a4e) (w 0xa0430780ab04b2 0x1d5444885e30d02 0x1d041988353006a 0x46441884ff0cfe)) (q (w 0x3041a245178062 0x13fc340876d0662 0x22ca2f0c1191062 0x812307c07b067e) (w 0x27cc1fd84e70102 0xbdc30788ef072a 0x20cc4698a65046e 0x1d5444886810a1a)))))) (q (q (q (q (q (w 0x1d041988353006a 0xc441884ff0cfe 0xf6c4c6895c840b 0x13e4246852f050e) (w 0x1d04340876d0662 0x81c05386b10cfe 0x1d041988353067e 0xc427f867f1062)) (q (w 0x178c03d801b0a4e 0xd4c01a87551122 0x13fc33f87410662 0x178410280311062) (w 0x59a03dc1190a2e 0x16ec43a865d08f6 0x273440483fb09ce 0x8dc124824b0a26))) (q (q (w 0xfc414388a71502 0xcc4130801d002e 0x222a00bc2d91122 0x15ec31189af00ae) (w 0x15ac2af85270c06 0xd4c01a87551122 0x15e33f87410662 0x1a2c3408017109d)) (q (w 0xcc41a985e30eaa 0x984053867f0e82 0x1ec47782d900ae 0x4644188517040a) (w 0x1784086803109fe 0x5c53985a4802f 0x178408c8517040a 0x4d408c88310156)))) (q (q (q (w 0xd1200bc6af0232 0x13fc340876d0556 0x15e00b81c70662 0x93a03dc163039d) (w 0x1f545308535098e 0x466286821b0a46 0x4d629a89e7049d 0x93a0b3c31f07a9)) (q (w 0x58c23e420590da 0x46429181d507d6 0x17bc00b833f0436 0x1d543a1868b0aea) (w 0x29942e386630cfe 0xedc28684ff0d02 0x81e02b8031076a 0x7540b1801d1469))) (q (q (w 0x132a155c21b0a46 0x81c0a843f18946 0x16c2103c331002e 0x15c01883b7076a) (w 0xe1c4774207840e 0x2492103c017040e 0xd0404880990ac2 0x165c15543fb868a)) (q (w 0x14343a1833f124a 0x1d5446982f707f6 0x1db43a08353006a 0x2642ea42ab8662) (w 0xd0c4b588c70122 0xd40c282ab1056 0x1d043aa835311a6 0x19fc2ba876d0e86))))) (q (q (q (q (w 0x13fc418868b0d02 0x434198850d1066 0x43610380170062 0x8dc47f88b11399) (w 0x96416c88a70bca 0x133a155c28104ae 0x92412581d502c6 0x229c15580ab0b1a)) (q (w 0xc412c82a713ca 0x1a2c2ba82d9067e 0xd434386750eaa 0x13fc33f874106a6) (w 0x5c10388310662 0x7412481d4854f 0xcc42de80ab0be6 0xb644538035067e))) (q (q (w 0x15d400b8031054e 0x1d54340876d0d16 0x13fc33f874106a6 0x43410388310662) (w 0x9240e8403180ae 0x14cc29c84df00af 0x5c0188150821b 0x58407d40178662)) (q (w 0x5460e981d10063 0x104a103c2d5055d 0x1afa153c4531306 0x19c441142ab802e) (w 0xfee19783d8855f 0x11ee19886270fb1 0x142a246c455129d 0x1a5222ec45d0aae)))) (q (q (q (w 0xdc4e845178f62 0xaaa293c1e31212 0x137c29a42ab89de 0x14be2ef875503be) (w 0x1cc2246c05b0919 0x18a453e457b846e 0x127c08984028b1b 0x16ee23889fa8b4b)) (q (w 0x16f61d183ab05a1 0xd02155c2ab0d5d 0x295406445e18d0a 0x133c17984ca8bc7) (w 0x183e0cb82228bcb 0x1782311c4b9132d 0x8dc10245e184ae 0xfc60cf83f0840b))) (q (q (w 0x27b2313c04d0191 0x18be11a873d0ece 0xb2a322c4990821 0x131c3fc467191fe) (w 0x1aae25c82a08d0b 0xd5e1ab8a1d0e65 0x462153c121054d 0x7434846c78b8e)) (q (w 0x1b56409800e8d9f 0x161236fc10703c1 0xd123a2c397072a 0x171423e43e587ca) (w 0x1d9e32b88448b8b 0x5223cac0b10d61 0x5260908637056e 0x17523d8c28b1359)))))))) (q (q (q (q (q (q (q (w 0x9ec32245d5822a 0x1f6650980fa8c8b 0x16c61a285b10685 0x7523efc22f145d) (w 0x1e243b686910956 0x20260fb89528957 0x2a02418c5df1271 0x934267484f862e)) (q (w 0x1d1e075874690e7 0x1c722c3c5870191 0x20b439948759356 0x1cf243fc0b10a06) (w 0x1c5a018c7e10062 0xe42445c7190846 0x108451640d381a6 0x229e27486be8723))) (q (q (w 0x14dc2998231102d 0x25a425d8222915b 0x159c35142298452 0x55c248852a9167) (w 0xe2406642238446 0x21de24e88768923 0x4f2463c0e7039d 0x17ac0e8404f809e)) (q (w 0x16da2f5c1b9046a 0xdbc4e548ef81ce 0x253e1e383689223 0x20fa4aec1f312a5) (w 0x10ac4fe483f8846 0x91e20d824692d3 0x52217fc1f305fd 0x44c0bc414988aa)))) (q (q (q (w 0x25ae20f89a082f3 0x268a099c02f0265 0x1ec4202497580aa 0x128424d89d08f63) (w 0x5960b284ca9307 0x74a09cc4270271 0x12415e498d81d6 0x2540588526857b)) (q (w 0x16e2293c0b30662 0x1ae24d0c1a5033e 0x1ab24d5c6ad086e 0x5a4d6c6bd087a) (w 0x26b400b49af9356 0x66c1db8526935b 0x162c2ef887f0162 0x1d04340876d0d16))) (q (q (w 0x10320cdc5030cfe 0x247c1d9835304f6 0x1d042aa86c30962 0x106419885030cfe) (w 0x1b6a293c8a7002e 0x1aea36cc6d9083a 0x1ae44538017083a 0x23fc4c045278a4e)) (q (w 0x9840e1890b06a6 0x1e5c1a1825105b2 0x10d420c8331012e 0x1db4345858b002e) (w 0x140c33f87410d02 0xfdc45385190387 0x1abc45380170cbe 0x1be236dc6b90a4e))))) (q (q (q (q (w 0x146421a841d0386 0x1b6435c88a7002e 0x229c00b85270db6 0x1be20e1c4f509e2) (w 0x1c5a293c435083a 0x149e29386f70852 0x1af233bc6771115 0x70c35c8017085e)) (q (w 0x1e3c0f541c3914e 0x13c40e146d98242 0x1b6e21186bc8387 0x222e37d84230df1) (w 0x185a453c4ed0de5 0x26060e481d501ee 0x102a4e4c0af06a9 0xb408e440b8f12))) (q (q (w 0x272e11b814c823b 0x133a1cec0eb0739 0x18da4e8c16302b6 0xa9e22982a7008a) (w 0x26120a9c1530479 0x13cc35a423d8242 0x1e0a4f5c1c3130b 0x96e07b899504b6)) (q (w 0x74213bc2df04ed 0x126420b42df8376 0x12645008a088f07 0x2c43aa89cf0a06) (w 0x265605885d714d2 0x245a4e7c32d0585 0x2740074917932a 0x27f627686b493f7)))) (q (q (q (w 0xdd41364a018d7e 0x9ce13982d084db 0xac2435c55f10d5 0x39c4b74a2b85a6) (w 0xb424b7c1b901da 0xcdc1aa4a2d81a2 0x11d45224a2f876a 0x18d418b84cf099a)) (q (w 0x4240ee44758c16 0x2d442f460b8476 0x28d619382d090bf 0xa4e309829303a9) (w 0x98a458c5b91161 0x25ea131c1d5037a 0x25ee0dc842b021e 0x104a4edc9db0a09))) (q (q (w 0x94430846df8dbe 0x222e4b3888a8c23 0x25d2402c80513d9 0x22c06447f38fe6) (w 0x188e1e2862292cf 0x184a4edc10f13b5 0x98e076874d04c6 0x184e24e82870eb9)) (q (w 0x12b629981850959 0x21142e1818111cd 0xd4436f484592d6 0x2342b546df84f6) (w 0x107435c456b8126 0x1bb421d86e291cf 0x291621d86b292d7 0xa043f14a558d7a)))))) (q (q (q (q (q (w 0x296e16986148fc7 0x29ba2fdc8ff0bf5 0x14c45f48ff89c6 0x2bc1458358917f) (w 0x26a619c89a88517 0x2866140899d1431 0x1d04403853106b1 0x2c4283867f1412)) (q (w 0x265611a89948a63 0x298e09081f303d5 0x28663a086551431 0x1e32534c1f30285) (w 0x10e412b892b09ca 0x1a0c280492b81da 0x29be1b583608d07 0xd0a539c0a70191))) (q (q (w 0x42451d47ab8f56 0x29d623487f89477 0x1d5434f86850a69 0x7442f585cb0aea) (w 0xd4a2f5c50d0372 0x1a1647282f109c2 0x10ce23584330995 0x12cc1ae88130541)) (q (w 0x29fe207841303de 0x24c51d869703c1 0x712540c1b9011a 0xcc42c487770c5a) (w 0x18b62a588ce838b 0xf4a543c9330545 0x6f425543a18742 0x11c0f844ab89ca)))) (q (q (q (w 0x2a2e14883609513 0x14d2546c2571119 0xdbc5454a8f94d6 0x1e140074a8b8782) (w 0xc7414888d113ba 0xd7a18ec3c106de 0x7721afc36f0782 0xef41d0490f921e)) (q (w 0x2a4e00480bc9523 0x1916469864506a5 0x29ea07ac0f507dd 0x11c4c943ef8786) (w 0x87c46340478886 0x1a64486889e918f 0x70c372490d8f26 0x199424049938dce))) (q (q (w 0x86c12744818b72 0x7dc229814694f7 0x11761b8845c828f 0x39426f8a7507e9) (w 0x29d610d81d503a2 0x262a402c1b91009 0x13843ed498b8436 0x1d7c29a4a959256)) (q (w 0xdfc1a94a978a1a 0xb641034a99866e 0x2a6e16e89e0840f 0x265a3b1c7630771) (w 0xe4c2944a9d8786 0x2a7e12883eb0696 0xd0a49fc3ab127d 0x10ac2824aa1866a))))) (q (q (q (q (w 0x20661d288189547 0x5c254ac0971529 0x10020b8c25308e2 0x1902129c40311ba) (w 0x242228ec4df0a3a 0xf0c41a455d8aba 0x237619483d8906b 0x126c28682af0995)) (q (w 0xf4a157c46b0836 0x14a2552c3bd073e 0x1f5c4a1433f867e 0x27223ebc50d046a) (w 0xe642b38337076a 0x18240498097011a 0x2a9e01680c89393 0xd823c8c79107d9))) (q (q (w 0xe542924aa986e2 0x5c61cb81709557 0x159a3afc75f11f9 0x1302556c08f012a) (w 0x2abe209840d0326 0x1543fd85711529 0x2ac602a89f88ae3 0x299a554c3c31551)) (q (w 0x3ce3ea821f01e6 0x1f6c1f981cd113d 0x95c3b687390e86 0xfce24d899e839b) (w 0x105c206812108cd 0x299e1e0893288cf 0x247a559c3bd1265 0x152c1d04ab58a9e)))) (q (q (q (w 0x29e425088d28743 0x137426d85e0956f 0x157a290c5210bc3 0x157439e455f811a) (w 0x1ff43a6455d8662 0xd023fec7890e86 0x1dae3b687390ed6 0x2866029804d1431)) (q (w 0xd6e08783db06b5 0x4e23f9c1b90fe5 0x69c53d4139834e 0x2aee26f88229573) (w 0x19442ba869b039e 0x194e23589030ca6 0xc3e206830f06c1 0x3621d2c3a5131d))) (q (q (w 0x3524c7c085010e 0x85c51d438d871a 0x27ce17a89f2957b 0x283255fc1b91315) (w 0x8340714ac18882 0xb4c133420d81b6 0x844270879084cf 0x1db439c866f068a)) (q (w 0x213e18a884e8f23 0xf3a561c3bd06c9 0x1c72562c31f0aae 0x1d0c0ea8a7507d2) (w 0x1a2c34082510aea 0x5c28187970832 0x1ca610d80970e52 0x1a042ba874314e9))))))) (q (q (q (q (q (q (w 0x56c0ea4ac78d16 0x209c1ac4ac982ba 0x209e058874112aa 0x2a32038c19900e1) (w 0x18fa0ccc6990c9e 0x1a6432783ed09c2 0x18fa565c50d0d2a 0x91c42c45e18bc2)) (q (w 0xa4414b88ce8c7f 0xdbc2a683c306c2 0xd864bb83d48523 0x11bc41f815b1205) (w 0x11ac20d888c88df 0x23ae54388ea911b 0x1c24bbc6830f85 0x1342b040718622))) (q (q (w 0x11c150431180a6 0x14343cf40478886 0x2a1e181873e8887 0x19ca0b4c1690db1) (w 0x19ce24d86550eaa 0x18b236cc01b0f69 0x1b4175462d8786 0xf242a4406d84d6)) (q (w 0x12b429b426b896a 0x152605c81ee895b 0x1562507ca0f1429 0xe9c1e84a158a5a) (w 0x9cc24182ea959b 0x1ce43a1889e84e7 0x65e0cb84c085d7 0x9e01382e504e9)))) (q (q (q (w 0x95c235856d0fb5 0x171a172c7390eda 0x14941db8a6105ba 0x273446985350a46) (w 0x172c2ba87550d3e 0x24c2af44838a1a 0x157e17786848983 0x15d43e984df118d)) (q (w 0x15b634087430d16 0x1a1636984410dfd 0x15422088a31279 0x273600b86b69147) (w 0x1b3241cc0bb1071 0x7f2365c6cb0386 0x3c27c881309d6 0xfd40b580e083fb))) (q (q (w 0x3542478101028a 0x2940f8878f047e 0x1140fe844909ee 0xb4409484f9007a) (w 0xa7449340e1801e 0x1934283416b8252 0xdfc3d741fd84ae 0x14d40bd84c705f6)) (q (w 0x1a2c2f7824f0a6e 0x1fe416e867f0eaa 0x1d0c10d88470a1a 0xc94161429d8d02) (w 0xb743d642c384d2 0x14344158523026a 0x17bc286852506fe 0x1d5434087430d16))))) (q (q (q (q (w 0x20cc17d85010cfe 0x139408b4135952e 0x210c4a8875c864b 0x28241fc81e286ff) (w 0xfe634585df0162 0x80e0ef820303c1 0x156c55683350fb5 0x13402985950b32)) (q (w 0x93c0af8522891f 0xb5c4bf464d843a 0x1a043a182070f86 0x81e27f86890c0a) (w 0x24721d0c3bf0741 0xec411146cd875a 0xec621a88f68447 0x1f8a187c29b061d))) (q (q (w 0x10941f9442d885a 0x1dae12b876a87e7 0x28621adc42106b5 0x1e2413147ad80aa) (w 0x11d621f847484c7 0x60a3c8c0970f21 0x10a43904183813a 0x239c35d47e38dfa)) (q (w 0x23de211872091cf 0x162c06481331215 0x1db41a182d90d16 0x1e5c19885030d02) (w 0x1b6e36d86ba8267 0x1ccc00182f50f69 0x19fc3a0890b0266 0x294c56341338a06)))) (q (q (q (w 0x5c20c8097123b 0x106448e49278a06 0x83248ec503002e 0x1c920b9c49502e6) (w 0x70c360449591ee 0x12ac057813291ef 0x7443cb82d907d2 0x25c30f8a8503aa)) (q (w 0x15d415280170436 0x23dc28186810d16 0x2c44ae864a8267 0x18ea1f4c677014e) (w 0xe5c1ca8a57142a 0x1cdc12883410726 0xecc17a8063065a 0xfa4485873304f6))) (q (q (w 0xcec1a686770c92 0x1a043b68331002e 0x70c281867f0e82 0x4cc4d688f709fa) (w 0x4ce09986af09f2 0x1caa19dc3bf1569 0x29c0f843e98e52 0x19263b0890b045a)) (q (w 0x225413d849911ee 0xd0436c83428e6f 0x1f43da87968683 0x238445e46d98006) (w 0xb1c1ca8a85142e 0x1a043a1876d0662 0xfe40cd48e18a06 0x61a0cdc017046a)))))) (q (q (q (q (q (w 0xe8c4cc41878ac2 0x187630e868087f3 0x249c4a8c4f90d5d 0xaf2493c1c30d82) (w 0x10643cb80c904a2 0x140c345858b002e 0x239a15ec90b04f6 0x22f24bfc017124e)) (q (w 0xe5450b88e107ce 0x1a043a1876d002e 0x11e453043e78a06 0x1a043a1829d0ff2) (w 0x235c3e148bd8a1a 0x1db41a087430eda 0x1fe410a85b48683 0x2a0a2dac50d1416))) (q (q (w 0x11f40af81631452 0x139c36c85b50a3e 0x16fc2e385c90cba 0x15d42f7819b124a) (w 0x29941a087430d16 0x1d543a0883d0a1a 0x140c34083e70cfe 0xaf20afc0170662)) (q (w 0x17bc541807d0102 0x26ba03ec5030d16 0x18dc358419b924e 0x254338890b04f6) (w 0x20f427383e10f2e 0xcc423b87550e82 0x5c20c867f132a 0xaf628186810a1a)))) (q (q (q (w 0x298403e89e70ec1 0x170c2e38667117a 0x1d0441e82a507ce 0x11dc198867f0eaa) (w 0x1a043a1850d0be2 0x10644ca82bd0a06 0x140c33f83f7002e 0xcac26182a507ce)) (q (w 0x1b040cd897f0266 0x57c38d407d8386 0x130c15281c300fa 0x25fc1fb89270266) (w 0x1e3c43f86e880fb 0x1f3c48f85410766 0x106438e84b10a9e 0x249c099832b002e))) (q (q (w 0x1cca0afc97f00fa 0x15041d9878f0f2a 0x4cc258854f123e 0x25fc281867f0e82) (w 0x24220cdc07d0d86 0xcc4378887f143a 0x130c1f3867f0e82 0x1cac23b82a50266)) (q (w 0x1a040af81c300fa 0x3fc534415f8a06 0x6c409087290dc2 0x13f443a872b02be) (w 0x4cc00b84190386 0x66c03e897f124e 0x12c42a787ce80fb 0xcac4bf819b00fa))))) (q (q (q (q (w 0x1f600b84190266 0xcec3e7831f1469 0x4ce2a784190962 0x5140a5812f0a85) (w 0x241688025077e 0x136418f832704ea 0x6c424288ed0202 0x106409986c90a4e)) (q (w 0x11c32f40258a9e 0x1f41a683c512fe 0xcbc26b4101802e 0x153c55a86c90832) (w 0x4be00b807d0202 0x4bc25a83f905a1 0xc9c1ea412f8202 0xeac080812f0a9e))) (q (q (w 0x5c03e8a55025e 0x4be2fb84e68203 0x1922099ca55002d 0x25b444a827b0932) (w 0x97c4b087968297 0xed40a586e30596 0xcc43228a65107a 0x6f426f80170832)) (q (w 0x19fc3aa87410d02 0x48c01488f70a06 0x57e0e183e88297 0x171a0cdc73712d9) (w 0x279432282bd876a 0x139c3a0875507ba 0x140c340867f14ca 0x66c37186ef0a1a)))) (q (q (w 0x13f40e1815f0296 0xfdc00b84190662 0xaf20a5c12307be 0x1d541ee8645107a) (w 0x19fc53284e70e82 0xcc428685030d02 0x23dc1fb80170832 0x52c0dc812307be)) (w 0x404361807d0202 0x91c4f90d5e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3173083187703512612868),(8,10920940892388331790341),(11,66527433515093),(15,114361021612165),(16,846777897163235461),(17,846777897162416149),(18,77077913285949221667545193),(19,116561655931021),(21,89464347790445215167471623),(24,762659319474357768217977749508),(28,65289669010057028514799751),(35,77077913371533560258347208),(39,89464347903039054343880711),(43,1387143323403567124),(54,8707854109071898124421),(56,16040190086),(61,11363685274753373192237),(62,110509039476821),(63,155037179535383),(65,129660319644891343849947155),(89,1396163717401862163),(104,122060556427411),(105,122060556427451),(107,995409876858552456),(112,5172586446448372684998147017162884),(119,107598235323386772274356229),(121,114859316620751259287593005),(122,107598382910851810972770309),(126,10773389486384832880644),(128,140195853426773),(129,846777897163497605),(130,101167217877125),(134,115463779539564123392483348),(139,12617964804669790674951),(140,1000371018179327176932072497205),(141,7261830578286269609536348251029510),(142,10847144912193109417993),(145,69823915452713155995295829),(149,9187518998432269648040),(151,8458066892923630353929916713107506),(152,13134550211474074664996),(153,1080973869852581973),(154,314474553374966073163514363964),(155,7951590961135454932625741882654726),(156,10920981455021548027940),(159,89464532510089730620424200),(163,9187518980837935972488),(164,69823472874997517238272169),(166,14093884496544566591535),(168,762659319474213650280250245124),(169,4648863265240792809516),(178,111225344864159680141066285),(179,1153054010657964239),(180,77077544224957612330131621),(181,1148544912465518727),(183,95118830026900),(184,114860497212371975625351241),(185,9298240007367076249748),(188,108210298305266000844955695),(191,1396146124410445839),(193,8117540287063462060179),(195,6896328775944088573367904085524484),(196,1035925232349929606),(199,101167352111254),(203,1144046262788145343),(204,115154169283444343027966025),(214,1085481871150792844),(225,16979255381),(226,15827698275144519827476),(228,1387164214124453908),(229,126035018141776923609833493),(230,8458074322377402419127344983253045),(238,1396149973036736550),(242,140204444623079),(253,136351858475049),(254,36573991008492346556457033),(257,767611684168060962188527058950),(258,14094753694022032130095),(259,38388007003775638369280070),(260,126035017979635242799349786),(262,9298149904035225960588),(273,1153060606586601646),(276,9445881522747994513591),(277,125352715100269),(286,70126220897290829648175238),(291,13245334270803194994789),(297,7261909808262209505806627541467208),(301,881506399096678753204311326725),(303,27203967239142594794635270),(305,69288118900976797830923147639467089926),(307,11953940565911451246596),(309,1148557009375387855),(310,1031445275242733716),(311,990910679573143685),(313,4888627757517009094939016997478540),(315,1026935627428962436),(325,1540287703718486023),(328,1148554810285023433),(329,567642167764628043597491691458048284762148),(334,13909417057456000319541),(339,75264155630653003640676503),(341,57180443811892),(343,38388006967746293205008432),(348,8892371093802672767172),(351,574473094970082794893887996036),(353,72846340893926240267346056),(357,224306412503116),(367,1387141674538803220),(368,9445818464106941358256),(369,3121461),(370,1032479775865302696978226421780),(373,126035128867289459990233148),(380,68629144009654251201440942259461283910),(382,141304357945456),(383,9408699765738161119380),(384,15237582624165011775561),(386,140752254075087),(388,122608969900183),(391,1044962121640239311),(392,218257957208073),(398,1044953324943122615),(402,12617964799720780357639),(413,140203907670235),(415,114852565035843692616187925),(427,846789071355323762020052467734),(429,32644797613767974040444964),(431,140751918457033),(432,633892403171520873210995081276),(433,999917878961823879),(446,107599010140684363212816420),(447,60819442221795472521859221434713882694),(449,1810556),(450,1531276106215890964),(451,5704687637),(454,121508518387858),(455,122608030015634),(456,13134568225872583925796),(462,49187399129987718660791845226631184389),(464,140204712878296),(466,1153054010255253709),(468,16980353230),(472,99136381775375726545518600),(477,14315123785353289572356),(497,13909236891477518647316),(498,102762421355449467036540948),(503,140204712845502),(504,13577375657532561621039),(505,108203546837467422681391177),(508,140203907596507),(509,140753663394008),(516,4612194980714644938793),(517,126034501659974902867107860),(522,8781695141207319584934),(534,12101528030948740333609),(537,111225787599531549271654441),(545,572025880273715260),(547,1071983720276877513),(557,136905372541112),(558,1121528812796313769),(563,614090803816416130057866100919),(566,34156176249234388490338350),(567,911231467998003576728762228781),(570,8032745365302539670057424236527657),(571,1878069770868924493),(573,31133566511758590756855830),(575,93091900287288364071419924),(576,37480722248663321169739820),(577,93394205601235258371964972),(579,1153060609002676412),(581,633898146676441616215547707565),(582,8523301086745326813319),(583,12545105580344356708361),(584,155037515333659),(585,77380587588826833874288788),(586,9298240003512342618217),(597,8458012418422933911043585872134150),(598,945896811412547764048678862926),(608,216057591799814),(617,10920940906132697063462),(651,7708197100478707265419444872773700),(654,37783470306992030017298452),(656,940872212773717115899065573449),(659,1035953272043544681),(663,130881457555906122228359190),(664,38387859353261305942818871),(676,968375087236694163),(685,213856219611140),(686,3210116313280722427957),(687,108211478896886720404004943),(688,218254266122244),(689,4612100396326377136148),(690,124824616366432827151122451),(691,222652312633348),(692,3318039),(693,224853684822022),(694,13909408043656387338281),(695,15385147558008749203476),(696,3726625148993387438118),(697,31131979875570177766735876),(698,3547445),(699,1387164214124494893),(700,2656511300495478931460),(701,1720444885033271343),(702,224855832305670),(703,213858904293420),(704,216057927548972),(705,1396149973036711957),(706,3320765255823988736044),(707,169876023050248),(708,3514649),(709,3547417),(710,125743375140492324460707844),(711,3219739),(712,3318043),(713,3350811),(715,3252517),(717,3350821),(718,3186983),(720,3252519),(721,13909236889828251312135),(722,108203030288100962167349295),(725,4464580466589988864008),(726,3547433),(727,128452426897000134244352014),(728,102763269865144461029916692),(729,217707194990636),(731,222105241501740),(732,224854020571180),(733,37783101318059662709833774),(734,1810638),(735,213861052039244),(737,216060075294796),(738,33853944789819433645621292),(739,222657145061452),(742,10920927395334150496294),(743,13909259409475521249300),(746,255033179546521786635035754500),(747,3383607),(749,1400689311288770615),(750,572025878461734967),(751,3547447),(752,309517654655852345189689081929),(753,846844688952788766475017158663),(754,13577312604388730724400),(755,4464575988282216226838),(756,4685743240939995267094),(757,314474553079592963810383011860),(759,3547457),(760,1711436586065633325),(761,6896266878942124277306173086023684),(762,3252549),(764,3318085),(765,178676478173188),(767,3252551),(768,3318087),(770,3514697),(771,3318097),(772,3318109),(773,11437553313092724973609),(774,3318111),(775,139104261497021),(776,107601666449312979251273769),(777,108203030288100962368938063),(778,504452641725202508),(779,762589200042650530362150666244),(782,13909408032113662918716),(783,68725651447861),(785,140204712976591),(787,1261048029314711559),(789,314473646385412919117069566022),(790,9408979020254428192974),(791,4685864854623078506549),(792,762589200042650530363560067078),(794,1783487578738401321),(795,1044962120432017577),(797,567505785891438668),(799,4686036006804967432262),(800,4464580473187864035348),(803,119998505593084561550655492),(805,8855464076159304409142),(806,14020966716627682312237),(807,3449189),(808,3481957),(809,37783101291044111051563044),(810,3383655),(812,279807698323500495343442067494),(813,3481959),(815,125357748330601),(821,1026930674324349033),(823,1878047778421571637),(825,124826276857169123924820030),(826,3481969),(827,1080990369707925609),(828,37783433354932895502188564),(829,1148550410896343247),(830,1148550411634270377),(833,25569468520),(834,9371846801737359761513),(838,126035128867289459990429732),(839,3136320334185749331972),(840,15384967400829514850324),(842,14020088513050473963612),(843,218256749289476),(848,38388006967746290587762736),(849,222105442885678),(851,111225750706040102915383344),(853,77077839584549018143350918),(867,63478344906699133715529002164150698037),(869,1139528367697362984),(870,16980517086),(871,126033652911562739270451205),(874,896317493198602372),(877,131956831363177),(878,15237573608719084118071),(879,767592950577297070781524009010),(918,12618036868861838114889),(919,8855473083358559150134),(920,1720444885033271358),(921,1540282755446382614),(922,1720444882952806462),(924,3416421),(925,1387155418501308469),(926,1387155418501275701),(927,1148536666665377990),(928,3383639),(929,3416445),(930,37782363340203724858834988),(931,6287861431433450082987026082316294),(932,14093884496544566927422),(933,990911774722244748),(934,11363649245956354228265),(935,140202699505868),(936,17114587340),(937,1396149973036736534),(938,3383679),(939,3137917),(940,118211393167510),(941,309521886228302930912586989648),(942,13208364209916567396422),(943,38387859393794253418905662),(944,572025880273862718),(945,427891448395448396),(946,1544781406935744532),(947,15348154995619142377510),(948,9445854480807251869865),(949,126034354072506568654004260),(950,3416405),(951,1040450275608436886),(952,3449173),(953,170428463505427),(954,1720444884831944759),(955,3514709),(956,2875675),(957,1387138925356941332),(958,968375087236718727),(959,2531449),(960,544965795038658580),(961,127006881923183),(962,8560262142083443769477),(963,105015844151461),(964,3416373),(965,2924885),(966,257522057164249056065618214932),(967,140200551833772),(968,8458398706495535807934371929292853),(969,28253823080),(970,12214525975),(971,544983389372448788),(972,4464580466589988847624),(973,140754468667600),(974,140751985573981),(975,563017031751532604),(976,972894631259349140),(977,38388006873147058443141158),(978,1396185707164614694),(979,8412616117598292582454),(980,2531625),(981,102770058275970783923052564),(982,1022569908321504767206524108809),(983,33854018585810625662386222),(984,59485062437019035182344139724971720708),(985,1387141674270367780),(986,30226466255621554296102916),(987,13134635782615975370788),(988,886458763938104537795170590758),(989,114362967769224),(990,6247229764068414440926157362839558),(991,89464348029142593159110694),(992,945856316234855744563084771390),(993,1711437685778645084),(994,1396185707164639270),(995,1387177410411552821),(996,1927609365696012341),(997,1387177408264028180),(998,8855464076159572877366),(999,9445818464106941382829),(1000,633901471333153050184327495884),(1001,1711436586065731629),(1002,14020088513050473570349),(1003,945901049773382152848377610295),(1004,30225285519868054475153412),(1005,12544240880419607224340),(1006,14020088513049064480837),(1007,222105577119788),(1008,1387155418165714980),(1009,9298194951023394496617),(1010,12685058222),(1011,99136086627470547662479430),(1012,1387155418031472676),(1013,1121500773102297238),(1014,1720444882952634419),(1015,208915598770235),(1016,1950105371452784676),(1017,26296830048980065459666964),(1018,1396146124611698710),(1019,103374594950228148538884118),(1020,1711436586065690677),(1021,89464237222577360865640456),(1022,126035128835757662777286697),(1023,1720444885033271351),(1024,1121515618052923526),(1025,10920981438529343397926),(1026,3210012724991399206932),(1027,124825649627337670324174870),(1028,1121523313090568342),(1029,14362534021),(1030,309519165813126866775161995317),(1031,120411020517574),(1032,972895730301067411),(1033,109413756493959),(1034,572025880273346599),(1035,38387490413869084560539692),(1036,1153040266158514377),(1037,1153060607324954825),(1038,1153054010255270095),(1039,140751985574093),(1040,140752186966231),(1041,14020088513050473963580),(1042,1121528813870317752),(1043,15238055566997541543991),(1044,1040435979876753583),(1045,4686036011203080978492),(1046,3088727),(1047,8043627195131824849036),(1048,1950128461331210262),(1049,4686036011203080994878),(1050,140202162692246),(1051,4464580486932766097461),(1052,1040449723772100743),(1053,110512730914952),(1054,115465033918169381509677135),(1055,111225861422538290866479152),(1056,1148519072331563158),(1057,13208413748962578186278),(1058,59485508672314747789346716269643661385),(1059,1711437685778513980),(1060,96768231571591),(1061,1720444885033402430),(1062,309519165997544756919897989124),(1063,4575301488171192819785),(1064,103374594950228149008785430),(1065,28715308981103267223625772),(1066,108202698242201285109932073),(1067,1148536666665377993),(1068,13208440776058035019846),(1069,911158024905821670478988050469),(1070,12101519022650443767849),(1071,11437373169107428777991),(1072,14020097521898996146236),(1073,940910600596194861120471334972),(1074,117111411744909),(1075,1711436584052031547),(1076,17531416839961858464342022),(1077,49183545467196757096742478844696510468),(1078,1720444884831576111),(1079,191323345494095),(1080,1040453574210543817),(1081,13577312604388730732605),(1083,34156250045217882449068076),(1084,968374535333134468),(1085,118209782145156),(1086,846840451219166216171825692679),(1088,114861087508177387602452557),(1089,13208337187768711176199),(1090,15237452008780970213426),(1091,4612231016111485501508),(1092,544994935452770340),(1093,1080990367828877417),(1094,13134644792563942072388),(1095,13134550210374026240036),(1096,210015244501051),(1097,1387137825308483604),(1099,1085498367583903945),(1100,1148550411634532553),(1101,13208413748962577801223),(1102,12101532530700077023273),(1103,940942028867007175288410374204),(1104,881451090740431394915691765796),(1105,544975691784421417),(1106,4464580484184322637832),(1107,136902620119112),(1108,1720444884026376251),(1109,1153061708514443471),(1110,945824577910272770929064509484),(1111,14021056788617746849869),(1112,33854018585804027250196524),(1113,2250741493062791380996),(1114,1148550411634417830),(1115,14093884491595489198127),(1116,972895730502393991),(1117,1153061707239055532),(1119,12101532542244949114885),(1120,13208332683068297371689),(1121,1040453574143418569),(1122,70126220906306276918108296),(1123,11363757328498919055401),(1124,122060220317767),(1125,122060219670551),(1126,981902929958609095),(1127,9445881515601102094542),(1128,8191327264457543311495),(1129,1720444885033402462),(1130,9408974517204690960591),(1132,108202698242201286787850313),(1133,107599010100150317097787465),(1134,140752254075085),(1135,277331515718200808123054522372),(1136,309521583959909493764610760776),(1137,6287802010311564371225781291073540),(1138,13208337187768711651407),(1139,126459139006569),(1140,1711498158918041660),(1141,631418941461512557183219908808),(1143,14905230449475850674213),(1144,206716307038281),(1145,27918278760),(1146,940942028867029693286547226677),(1147,8322211925),(1148,206716307120201),(1149,13208377720165357969481),(1150,14093884491596093440062),(1151,13208337187766362595375),(1152,846779399948766841137961443332),(1153,13134590746619634556964),(1154,12147925126),(1155,1153054010657923273),(1156,1540278906820018231),(1157,544983389372465174),(1158,37783396461468940560269372),(1159,1697891148070559782),(1160,127008291610825),(1161,1387141674270367764),(1162,563012082606710825),(1163,70126220505434224914317367),(1164,9445818455310043111625),(1165,140753663410396),(1166,69215615403939337012158484),(1167,1153061708514517214),(1168,3539065),(1169,1153061708514320574),(1170,1783494178157273166),(1172,8707908163812835532964),(1173,30528992889953937791459348),(1174,36875853429412795251048468),(1175,1153061707239088283),(1176,1720444884832075831),(1177,122060287959175),(1178,103364428988549),(1179,1396185707164614678),(1180,1396185707164639254),(1181,1387190602873348146),(1182,206716306792489),(1183,122060287877321),(1184,139102919516314),(1185,1441221703773904944),(1186,140202498285722),(1187,1396185709312139317),(1188,13577312605488242360361),(1189,1711436585126035509),(1190,69521425955105635424600198),(1191,1148538315932745878),(1192,1876020),(1193,1040432681274646678),(1194,1860038328989442086),(1195,13758578836),(1196,1144046262788145329),(1197,1387177408666705956),(1198,1040432131384615062),(1199,7261830578286269596025549368918022),(1200,1842018980395655174),(1201,110016271317446433922424869),(1202,14631444681),(1203,153941627289608),(1204,89464975227449398050234376),(1205,8855337975369738035254),(1207,51509349549918677013035279974718914564),(1208,15385147558008279416877),(1209,13909236889828251287559),(1210,10330568534580795875348),(1211,4686036011203349512284),(1212,107598235323386772274618404),(1213,4464575966839457521686),(1214,1153061708514517182),(1216,93091014622874453569339398),(1217,314470926228392185669124931588),(1218,2072660),(1219,206716307120169),(1220,1153060607592603709),(1221,563016477431971876),(1222,11363433067675876753413),(1223,103364227653772),(1224,10920940899535157510180),(1225,1139528367697477686),(1227,140204713033950),(1228,140203907596508),(1229,188022327394323),(1230,1540287703248609299),(1231,108202919607636519910301769),(1232,224857711657009),(1233,1261055728110698504),(1234,9445818455310043095241),(1235,4464580494630958309396),(1236,188022797295635),(1237,125355600846953),(1240,12618036865013211799574),(1241,107598567378292548068548676),(1242,1396163716931960851),(1243,15385147574503101579341),(1244,2662693),(1245,1080989268317249641),(1246,7708197100478707265419444872511524),(1247,56494725401866776300593047678365106182),(1248,140202162569366),(1249,140753663410381),(1250,13577312602188096593959),(1251,1157564204669861942),(1252,1002834799664626950784156082197),(1253,1720444884832100399),(1254,117655865196629),(1255,1044953874296242312),(1256,13577312602188096577573),(1257,38386900045993434027507756),(1258,1786065),(1259,30829305680793252013326340),(1260,14093884489945752133694),(1261,36574064795469738422902806),(1262,999917878961954963),(1263,11363649242107862130708),(1264,418884249006489676),(1265,113945944521174806136946767),(1266,12618144951404268740681),(1268,1148548761762848940),(1269,2072663),(1270,1396163717401862197),(1271,1148557008704356527),(1272,89464348029142593159110664),(1273,30831113686912801507434502),(1274,11437445230550093045801),(1275,14093884498193834369086),(1276,1261054628464869384),(1277,117107988676740),(1278,2039892),(1279,93696436993080272397582358),(1280,983124),(1281,126045163959114853190877234),(1282,1153054011731837160),(1283,140752388268240),(1284,1697904892972613687),(1285,1711437685778645052),(1286,10920940906132697063460),(1287,484579372508127600532970643475291483447300),(1288,31131795439656287464644612),(1289,161082346160172),(1291,1711436585126027349),(1293,6287802010311564384738779330871317),(1295,15385039467770274086965),(1296,314465485176787228646323568644),(1297,1531292598890307652),(1298,12544348975607361216585),(1299,12618144960200965808201),(1301,99135754496000829826842632),(1302,999920077381402771),(1303,1540300897656692758),(1304,819754093932625941),(1305,210015244632123),(1307,122060556402889),(1308,89464347858003058472853512),(1309,17531453724441157293981700),(1310,13577312604388730732585),(1311,1441214007326769193),(1312,1711436585126060123),(1313,1711436585125765173),(1314,109959283875945),(1315,1153060608667254845),(1316,855784546662424726),(1317,27203708975711765798461486),(1318,14093884498193834369118),(1319,37783396483986388941447241),(1320,1441220607819104301),(1322,131954818097257),(1324,30829748429675369062522886),(1325,504452641725202501),(1326,113945870734198511432958029),(1327,4686036011203685048382),(1328,222109872152620),(1329,1040435979809628329),(1330,15385147574503235821645),(1331,118761685901447),(1333,13208422760010325221414),(1334,792375319181330021054232731685),(1335,122060220833990),(1336,1261055727171174407),(1337,153941761490952),(1338,940927525705320017646215143444),(1339,563016480049553468),(1340,13577312602189103489072),(1341,1441220604396478512),(1342,123625283092460846325055492),(1343,596757225156464094129975386278),(1344,983018085083682111700768989205),(1347,1148536666665394383),(1348,896320791733518471),(1349,14430101705),(1350,107598382910852910686052425),(1351,945894393560854487196821340198),(1352,1153060607526371543),(1353,100065692762245),(1354,12544240880419003080745),(1355,4686036011203483729982),(1356,1540282205959020614),(1357,490943492714561614),(1358,140204713033943),(1359,7707850503865366739109016880250917),(1360,1531274456545263635),(1361,206716307038249),(1362,1153041915627364565),(1363,1261029337617039367),(1364,140204444410054),(1365,14020088513048997437500),(1366,222656809050118),(1367,9372026980913873797318),(1368,10330559527381406916630),(1369,120411020517511),(1371,945897415875471082712038236208),(1372,11806479219254102499369),(1373,14020088508101865996339),(1374,2535452245765937192140834678652932),(1375,563016477566214180),(1376,10921017467326362361892),(1377,120411020517526),(1378,9187564038278109397199),(1379,113949818819361076144414740),(1380,1387137825576951828),(1381,21104030014093089654154149080471248964),(1382,122060287942864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52e37e84410da1 0x1b120afc4f90dad 0x66e0af844109f2 0x66c0e1891d0295) (w 0xed416542bd802e 0x25841a0c66d095a 0x1d5441e819b057a 0x1a0433f8a650e82)) (q (w 0x130c198850d0a06 0x52c01483f70266 0x5c0e1807d0246 0x1f400b81230d0a) (w 0x1f400b865f0202 0x5c03e865e8053 0x4bc040825e8247 0xd0c15483951216))) (q (q (w 0x29943b683310f2e 0x1ac2040c017086a 0x5c20c834d047a 0x1104356802900fa) (w 0x1d041988117002e 0x1f435985030cfe 0x15f448e815e822f 0x143441e8a650596)) (q (w 0x130c19886ff11c2 0x48c1ef81010266 0x1d543a0807d022e 0x48e28186810cfe) (w 0x20f428680810d01 0x140c33f87550e82 0x15f41a040818662 0x1d0441e83f70102)))) (q (q (q (w 0x2994198867f0eaa 0x130c28186810a1a 0x48c03e81170266 0x25404781868103) (w 0x24241f1827d0552 0x204369823d0de2 0x1db43a081230882 0xd3428186810cfe)) (q (w 0x1f400b84190662 0x1b0408b80290202 0x10a435d40298386 0x1f43598029002e) (w 0x1f60e187028053 0x192040c55707f5 0x1a52032c00b001a 0x7fc0ef408f8a1a))) (q (q (w 0xf0c49940958402 0xd5417a88528203 0x175c3a0890913da 0x27cc1aa41178162) (w 0x6b2091c0b11212 0x20844ea412f865e 0x52e1d6813387b2 0x234a0afc4810991)) (q (w 0x101a0c3c2f305e2 0xac20c2c17d030a 0xf5a0cdc2b304ce 0x1d944d841ad950e) (w 0x10e44f842018662 0x103c24c8930847b 0x189427187f084cf 0x25c0768a951256))))) (q (q (q (q (w 0xaf61d3826e8553 0x29b2179c93f1199 0x97a1a0c5df0bde 0xd241a18333066a) (w 0x1f6c16e868e84bf 0x125a19ac2570692 0xaca0bac17505d2 0x19a42e183111456)) (q (w 0x2692174c4af0cce 0x220445243558a9e 0x1d0442843dd84aa 0x2ab42db43e18bae) (w 0x6660cc852087c7 0x26c21f3c4411139 0x1da1f4c8f1105a 0x232c20243fb80d6))) (q (q (w 0x10e627284e103c2 0x1e62256c2330afd 0x1f9a00ac015003a 0x12be34486051192) (w 0x148a25ac0ad0c4d 0x135e18b847110e6 0xbca26cc2cf119d 0x27fc4aa42f386de)) (q (w 0x2c434585df0cfe 0x59e1e2816689cf 0x100227cc90f0a01 0xb643ee454185ea) (w 0x2acc53382d08afb 0x11d62b084748b6b 0x8222e1c36b1549 0x172628a81bf0472)))) (q (q (q (w 0x1f2192c32510bd 0x1dfc39e407d89e6 0x15d41a087b28bef 0x234402f800e8683) (w 0xcb41b788110576 0x30c09d405f852e 0x16b42ba87470ef6 0x8e405480ad0bbe)) (q (w 0x141427c897b0d16 0x5e42d7413b821e 0x8ec0bf84a90226 0x5fe16d88de82f3) (w 0xe4c28f86110695 0x7840be85d48473 0x22ea11dc1b90ea6 0x1a0c50542bb8786))) (q (q (w 0xb9e173849685b7 0x125e22682970f09 0xf6227cc9f90e15 0x173a1c5c3d70716) (w 0xa438545af812e 0x2b0c46645cf8e2a 0x17561b780b91022 0x1e82308c3bd1231)) (q (w 0xa4382462586ea 0x58c0ea46278e1e 0x192610f8a0b0c8b 0x75203ec07d0e19) (w 0x1cea171c7f905c6 0x2343de465d8426 0x1434171466783a2 0x1bcc37f821b012e)))))) (q (q (q (q (q (w 0x19a626f87f885c7 0x51a338c30b1001 0xc2c15b895902d2 0x114c31b840f0292) (w 0x65a0a3c12103ee 0x51c18587690a76 0x114c0f58637081e 0x142a0a3c12103ee)) (q (w 0xa9c0cb835d0a76 0x18dc20789530616 0x4840fb845303d6 0x10c42f04147828e) (w 0x1e9c1a2414988d6 0x51c35841699462 0xfb42708168828f 0x8e20b4c6e90f4e))) (q (q (w 0x1ce4346840b0116 0xa6c39f419781da 0xade194881e8473 0x1ddc328869d113d) (w 0x8742dc430b8c42 0x139426e867886bb 0xc2c3ed440b8436 0xc2e235843104ae)) (q (w 0x1ab2285c66903a1 0x51c27586b9122a 0x178627786ae828f 0xdc40a54147828e) (w 0x19a627486c08c6f 0xaa437a4147828e 0x1b2c38687010cf3 0x3b43c482928d07)))) (q (q (q (w 0xa4c1c987fc8527 0x51e0a386bc8527 0x11ac39c87431379 0x1a361c680d88d0b) (w 0x2004166831f0fa1 0x20941b880be859b 0xc7e0a380090016 0xb3233cc6790e19)) (q (w 0xb42166c5570ce2 0xc3c18488211386 0x155c40583710826 0xc7c0f481470896) (w 0xde424b80be8613 0xc24004800b0656 0x7dc3564309828e 0x2c18480bc863f))) (q (q (w 0x116c53f43098012 0x1b4c0fb8121104a 0x1bfa24bc44b03ca 0x1b0a338c71d0552) (w 0x1a760a3869583ca 0xb32338c6710da5 0x16f41e742cd808a 0x114150832b0aae)) (q (w 0x1b141c583ca8d8b 0x155c29682a10656 0x1142598879008a 0xc242848413081e) (w 0x7a40a3844b0d3a 0x1abc4f5868283d3 0x1ab42b886b28543 0x41c22d86b50d72))))) (q (q (q (q (w 0xdc415384130613 0x13a4412845b059a 0x1ac427786af03d2 0x51c22584ed09d6) (w 0xa9e15486b283d3 0x2094404830914fd 0x1abc22d84ed03d2 0x13ac0a3844b09de)) (q (w 0x13ac0f28670859b 0xc260a384ef0d5e 0x28121c5c4eb0d71 0x11a423c84830932) (w 0xaa407682e303aa 0x19e4184852d0716 0x25c360821b0d5a 0x13b427586b50542))) (q (q (w 0x112c2ab84ef0d5e 0xa8616681f7028e 0x15d434f879d108d 0x1ad2154c21b0656) (w 0xc2635782e3812e 0xc240ea80ed0d59 0x13b4357821b0552 0x155c1bc84e90d82)) (q (w 0xaa627586b9028e 0x1ddc1a183930101 0xcc410d81d50ba6 0x1c2c38a80ed012e) (w 0x79415484970e3a 0xa8427483790d82 0x13bc35784ed09d6 0x51e16681f7028e)))) (q (q (q (w 0x1ad435c82a70d59 0x13ac0a383710ede 0x13bc35784ed03d2 0x51e35882cd03ee) (w 0x10420f4c7e501c5 0x1f220fbc4b30536 0x48a150c097038a 0x175c3a085890bc6)) (q (w 0x172c2e98397072a 0x2c404b873d0c3e 0x70c360821b0662 0xa9e0d384328247) (w 0x1f2a154c8af0b09 0x102c18542cd8372 0xc2604b846b0436 0x11ac39c87430a2d))) (q (q (w 0x41c3aa82668617 0x143442387a30d26 0x2d400c856684cf 0x73c0e885770fbe) (w 0x15d40ee81e1136a 0xda205ac1b90bbe 0x2a4a1e5c939014e 0xcf40e6440b8016)) (q (w 0x10c4235830b05ca 0x11ac12b82ea839b 0x10ce10f8abc867b 0x11ac1758a9f0d09) (w 0x1edc3fc44978e86 0x13be4b287848967 0xf0c41089d507ad 0x16f41e945098a9a))))))) (q (q (q (q (q (q (w 0x153411c83c30a2f 0x15c62358aca8473 0x1d8a0a5c5530295 0x84401145778a26) (w 0x1ce419e82e506fa 0x1a52011c43104ae 0x15c21bec147046a 0x1e922b8c2570862)) (q (w 0x27ac35b458994b2 0x277c06081e08bc7 0x16a42d387890bae 0x169e02a81b90ff6) (w 0x24e22c3c58713bd 0x1ad22edc50d0bb6 0xa940a383f70246 0x209a338c6b70bc2))) (q (q (w 0x1cf42e585d70dbe 0x19c233cc1b90aba 0x1174557467189da 0x104c1878aa90282) (w 0x13bc27682bf0256 0x19c414b84eb1222 0x4ae228814703b6 0x50604980510b0d)) (q (w 0x161a095c3790255 0xe4c1e942bf80aa 0x99e0dc821b04ce 0x86c3ba8a1f0d49) (w 0xecc35c86b50d66 0x112c2ab850d04ce 0xdc409585e1028e 0x25c2f586bc84cf)))) (q (q (q (w 0x20c2187c2350436 0x17ac431869f0182 0x86c11a830f0e0e 0x13a4360814704ce) (w 0x8e436142678bc2 0x13ac276837104ce 0x12442b242398d6e 0x3ac4b786470672)) (q (w 0x16dc54085910fe6 0x78408487410b66 0x4260dc80b10bae 0x39c46387a91419) (w 0x1c0a0d1c43f0346 0x51c05884ed0542 0x27f2133c2390bc2 0x99c222821b0cf2))) (q (q (w 0x99e11c85e1028e 0xe5c1ca821f022d 0x1f6c0a486790c36 0x51c35a80970662) (w 0x13b413385e10472 0x45c22986ac822f 0xf4c182874e822f 0x23451d414991ba)) (q (w 0x68c0a082bf042e 0x99c08b84090b4e 0x51c11c80b10372 0x4ac35941178bc2) (w 0x45e27486c1022e 0x1ee10f807b0a45 0x4260dc88c70211 0x1ebc3fc82dd108d))))) (q (q (q (q (w 0xed41db817b0e86 0x251c2ee85db0bb2 0x1434058821b0bd2 0x45c0a385e107ee) (w 0x79411c86690d86 0x13b415087068283 0x51c11c80b10282 0x5062f08669022e)) (q (w 0xdf44028097114d 0x19a40a086fb0436 0x17840958239022e 0x1d5c4304117828e) (w 0xbac19f81d08257 0x21da0a0c7890e86 0x51e26584cf05aa 0x29820d1c25114e9))) (q (q (w 0x240c265860102b6 0x193c33a825313ee 0x1a6434d88e50eaa 0xf6c047875b0d26) (w 0x106c235849b048e 0x106c40641e58a1a 0x2aec0a0423987b6 0x4e20a0c46b0e86)) (q (w 0x8bc2564139821e 0x215c1e188ce848f 0x6360c6801e84cf 0x122c26a848508c5) (w 0x60a14dc3030536 0x1ca0c1c3af06da 0x24c06442a180e2 0x4541f142bf80a6)))) (q (q (q (w 0x113420a41138226 0x13841f287e8822b 0x1db4345857509c6 0x19fa175c0970d02) (w 0xc1611a868b0a5e 0x2b12187c4fb0d5d 0x86c2b143398782 0xdb63f586ae867f)) (q (w 0xde616783c711d5 0x2882051c0a303d1 0x7a610383591336 0xd66251886d0999) (w 0x85c0dd88610ccd 0x20a1bec50d0faa 0xd3c0de808d019a 0x191c2b08591076a))) (q (q (w 0xd641be85b30b6e 0x14343ea81e9055a 0x1a2c2ba8689009a 0x1d543a086810e86) (w 0x19fc18086870cea 0x14c2041c43b0a0a 0x20fa066c2810852 0xc5c15a41e982c6)) (q (w 0x89435742ad8afa 0x3fe07f86ae844b 0x1aba082c1050d5d 0x76435741f583ea) (w 0x40e08186ae83b3 0x1aba052c1c70149 0x26c357409f813e 0xd3e27a86ae8137)))))) (q (q (q (q (q (w 0x1aba0ebc1d70d5d 0x88435741f383e6 0x7e60e381f88443 0x1aba113c2270d5d) (w 0x8435743af8fca 0xf8e52486ae8043 0x1aba1f2c95d0d5d 0x298c35742ff85fe)) (q (w 0x8360e3820c8813 0x5ca20ac9050d5d 0x71c0b44173838e 0x8e01186ae82d3) (w 0x140a051c0a30d5d 0xbec3b141c7958e 0x10fe28685350e62 0x19d433f8755156d))) (q (q (w 0x3ac3c044458d0e 0x1b3c0ea444b8132 0x1a2c2ba86810132 0x11461c28762889b) (w 0x1362229c0e703a9 0x263222ec0d5071e 0x21b452544638126 0x278c2658a4103fe)) (q (w 0x19d4340874305b6 0x1d544698a970d0e 0x14342808a5d0cfe 0x152c1b78266890b) (w 0x161412e830a84cf 0x11ac3a18a170e8a 0x21c021800e8617 0x7cc1f181eb0206)))) (q (q (q (w 0xdbc462448b85fe 0x259448884d88923 0x12b61e183d7120e 0x3f21aec21506b9) (w 0x3f623584731426 0xfe2137c26f13f5 0x1d0c28543f9877e 0x60c2ea44d58f12)) (q (w 0x3c1b782bc8307 0x60e0c1836f1172 0xe614c803906cd 0x9a401c826f0c49) (w 0xd9a01cc36f0646 0x16d405e8ac3119a 0xef416840bd86de 0x60c05e4269945a))) (q (q (w 0xe601c8a8b04d2 0x215205ec56f0d01 0xe9c01c4183851a 0x9a61e3853e8073) (w 0x6b2137c393146d 0x1a3407141ad8786 0x1e243b687aa8533 0x4fe073813e8647)) (q (w 0x95c39c88a10ed5 0xf1e16e847c86cf 0x13b610d85250ff2 0x662095c12b13ed) (w 0xeea0ccc42508d6 0x3944bc4247848e 0x144423587d88777 0x1d0c3cf89710a52))))) (q (q (q (q (w 0x290c07683c6884b 0x1a2c2ba814f12b6 0x2a220a7c6810e86 0x23a41fa43c7808a) (w 0x153c49144f58e86 0x120c34f87d489f7 0xf3a241c50d0aea 0x58c265451192ca)) (q (w 0x69610c81a5039e 0xb7a292c03710d1 0x1d1453b452f8426 0xdbc51b45318b0a) (w 0x25c0d1866e8a7f 0x17da0d1c7430436 0x8dc45b45638436 0x282c23985308acb))) (q (q (w 0x19c04f80e288e7 0x56e0ad87b28adf 0x161e1e1836f10e1 0x16ba264c3150991) (w 0x1a2c2ba809708fe 0x1a042ba81a288ff 0x164628181a38d16 0xdc44078ab30545)) (q (w 0xd644e28a6a8547 0x19fc3aa86550936 0x94a1acc6870cea 0x14d42c084db0bfa) (w 0x5dc53545a79152 0xb3c151417790da 0xcc3a942a3822e 0x278c18541dd83ba)))) (q (q (q (w 0x14343e987ef07e2 0x19d4340874308d6 0x183c29542cf8d0e 0xeb42a58a9d07de) (w 0xad417783b08b5f 0xec628f834885df 0xf0c2a583a10a21 0x1104027451186de)) (q (w 0xd7c40d82d0809f 0x29622dac36f1522 0x8dc4e945d583ba 0x27dc5268a5d1466) (w 0x1f4c33f87550936 0x175e28686810e86 0x61c25383b705f1 0x298217cc7550e82))) (q (q (w 0x86c0a045d98be2 0x10040cf85248283 0x2aaa2edc4cb0806 0x107c54645dd8a1e) (w 0x17ae11a829c8bd3 0x2b605480ad0ab5 0x1fd44fc802d0405 0xc42ca859d015a)) (q (w 0x1c2c0e187148063 0x103c3558412815b 0x162c2ba80308387 0x6e4281868b0bbe) (w 0x80e30e85028063 0x5a2cec3230d01 0x108c00b45fd887a 0x9ec08387f68c1f)))))))) (q (q (q (q (q (q (q (w 0x1036058840d081e 0x22a2259c0ed0965 0x23040c141ff83fe 0xbec458418387b6) (w 0x137c3f689310c37 0xb5e16b85768c3b 0x3b43df811d0f31 0x19fc3aa843e823b)) (q (w 0x110c2818395072e 0x191e36186c10052 0xfea15ec3750579 0x1d442a343fb8652) (w 0x6cc1908329097e 0xec034884900ea 0x1eec1684329807e 0xa6225fc4fb065e))) (q (q (w 0x5541128069131e 0x1acc024883a82ab 0x69c2d68803027a 0x153c28086bd0d16) (w 0xfec16840498a8a 0x10ac02483bf078a 0x6440c9836d0d7e 0x41c09681890482)) (q (w 0x1ad2024c6bb0d5a 0xb4401483ab0146 0xf0c1df83c50d6e 0x6263c780690482) (w 0x20ba0c9c41501c5 0x89403a841500ca 0xc344e0406580d2 0xa435b875900ca)))) (q (q (q (w 0xe9c16886b50642 0x1a40c983a30756 0x1e3c11f86bf044a 0x1240f781f103ea) (w 0x6641fa86b88093 0x9d42f086bd08ca 0x1e1c0b681b30d66 0x1bc06b807700b2)) (q (w 0xb4435a80d90642 0xe8c1d583a7071a 0x3435d83930706 0x16603482250012) (w 0xf3401e804100e9 0x5c35b8933129e 0x1af42a684270d7e 0xe3c06a899909b2))) (q (q (w 0x16405180df0d6a 0x8fc120822500d2 0x3435d86ad0f1e 0x12fc0db8078807b) (w 0xd8c4a78543079a 0xca400b86b70786 0x1afc187842b0d6a 0xf1c01d803f024a)) (q (w 0x12401e81f106da 0x3a01dc6ad0d76 0xbfc08f81050136 0x7cc1f181ef1082) (w 0x178435f403b8076 0xc3c35a8029007b 0xc3c35a403f8d6e 0x632024c0290083))))) (q (q (q (q (w 0xde42a383cd00e2 0x1d2c1d7822108ba 0x15bc29f899901b6 0x166033809f0786) (w 0x1961e184bd13d1 0x122c03881b7003d 0x1941d780d90a8e 0xe8c2de89d509f6)) (q (w 0x19c0aa878f00b2 0x2e405d800f013e 0x7e01d803f0786 0x1a1c33a8783054d) (w 0x1af44f585030d82 0x45c35f86b90d6e 0x10c356801f12a2 0x105a01dc0bf008a))) (q (q (w 0x12c405f8043008a 0x145a01dc01f0076 0xdec0b5853d0a76 0x3fc36a848d08ce) (w 0x1e3c187809f082a 0x7cc204867d05fe 0x7c4a881170076 0xebc0b781d88077)) (q (w 0xfe0f382410f1e 0x16f425c83c50a8d 0x255c168404381ba 0x12ec2a383bf078a) (w 0x21c01f8043075e 0xee00f803b010a 0x15bc2de84b90a8d 0xebc25d8546807f)))) (q (q (q (w 0x27c0aa878f007e 0xf0c05c80bb001e 0x1aca01dc01f0076 0xa40fe86b70b0e) (w 0x1afc1c983a70d6a 0x33c007403f822e 0x38c03481570ade 0x1b04235803f01ba)) (q (w 0x49c20a83af069e 0x1afc4d586b90252 0xfe35e8951022e 0x9e435b805f0d65) (w 0x1ad4005802903fa 0xeac1d3838d08d6 0x36407186c10726 0x1afc4d586b9069e))) (q (q (w 0x1a40eb8951022e 0x9043c78189075e 0xfc0f781f1047e 0x45c35f83e50d7a) (w 0xb42005c01f0076 0x270c0d989c10536 0x45c1e182bb1132 0xfe2a7833b0962)) (q (w 0x2c01f80490d6d 0xec1f281170d7e 0xd3c360400b803e 0x20cc1d98368803f) (w 0x7b4356842b045a 0x2ec3be88130d76 0x1aca01dc6c31072 0xb3c26986bd112e)))))) (q (q (q (q (q (w 0x4b44a886b91356 0x16b401486b70d5a 0xfe08385030d16 0x40c007809b0111) (w 0xfe00f81ef007e 0x2e4007809f1269 0x1adc122820f007e 0x191c12682110052)) (q (w 0x8b43b084990a32 0xfe00586c3003e 0x3c033802100e5 0x63c0ca818b0172) (w 0x8b43238211007e 0xa435b803b0a32 0x1af2010c00b003e 0x644473812f059e))) (q (q (w 0x110a01fc6b91052 0x26ac1c980e51322 0x40c2b781d90d5a 0x2544033803f075e) (w 0x2e4083800f013e 0xec01081ed03d6 0x140c35b868b0b5a 0x2c361801f0052)) (q (w 0x2752010c03d0082 0xb1c1dc403b8546 0x1f0c2628a96807b 0xf541b083930492) (w 0x25444d5403f8626 0x840fa86bf03e6 0x289429f86b28087 0x1db4419843f0766)))) (q (q (q (w 0xa435b867f0eaa 0x116280868108ee 0x4a414b8811001d 0x126435d806d022a) (w 0xef429988ad05a2 0x1acc1b7853f0766 0x11a4176818710ba 0x8c416d85dd0a62)) (q (w 0x1d5402282370492 0xcbc34486050cfe 0x1d0c2f880290d6e 0x140434084770a1a) (w 0x31c1f58798808b 0x20cc21f84511446 0xb44124824d05da 0xe8c1d588470f86))) (q (q (w 0x1db423b80450726 0x19fc3aa86810e86 0x1ae2022c0290a02 0x1ab4022804992a2) (w 0x2c361804303e6 0x1af401081f50d7e 0xb3c02440418082 0x1404020830f0d6a)) (q (w 0x1afc00586c30086 0xb42005c02103ea 0x15541de83c1090e 0x2c00f40218d9a) (w 0x1062aa84868017 0x20a021c4f31325 0xb544f0404580a6 0xdbc2a784ac80b3))))) (q (q (q (q (w 0x19619a85e880bf 0x1e42033c45f0d59 0x106c309406d84ae 0x1c62a7816680df) (w 0x21c2039c3751031 0x45c46740758792 0x1e62a782ba80ef 0x5da041c4310679)) (q (w 0x86c26a408582f6 0x22620e837e810f 0xbba04dc50d0409 0xa1c17c409f886a) (w 0x2e621a83dc8147 0x72a05fc1970525 0xf6c23d85e90a36 0x1ce409882010556))) (q (q (w 0x107c19889b10c52 0x1ab2067c25711ee 0x6c435640d5835e 0x36623086ac81af) (w 0x1ab206dc4570d59 0x116435640dd8892 0x3fe22786ac81c7 0x1ab2081c4550d59)) (q (w 0x6ac3564115836a 0x18e03186ac824b 0x1ab202ec05d0d59 0x7cc356405b80b6) (w 0x48609086ac824f 0x1ab2030c0610d59 0x50c356411f823e 0x4b60a286ac8253)))) (q (q (q (w 0x4be10f813f1415 0xa4a098c1210825 0x4fe28086810436 0x95c2f483b1143d) (w 0x50e39c876d012e 0x11fc1f583b1106d 0x516340876d012e 0x2f610d80bd0a05)) (q (w 0x73c13184e510f9 0x6fc0c0861c82ab 0x19b20b3c1df03c6 0x2114044833714fa) (w 0x1d044ce82810caa 0x24c42f881668113 0x74a0b3c50d046a 0x5ae04980c90026))) (q (q (w 0x27e20b6c32b0921 0x192016c89b005a 0x21f4435406584fe 0x5de253875c82df) (w 0x35e06b812502ad 0x1322092c3710671 0xff43fa417b893a 0x61e27080b11212)) (q (w 0x4049863106f9 0x1540224189842e 0x1d0c10382ad06a2 0x143434486050d02) (w 0x1a2c2f783b50d8e 0x29543aa86810e86 0xc044f586c10986 0x116281867f0d66))))))) (q (q (q (q (q (q (w 0x1f5448081890b09 0x11c43fc41898a1a 0x1d0434585750312 0x1a043a1850d0602) (w 0x140c33f87550af6 0x131400e88a48313 0x86c3fc809303aa 0x1f542d983110ac2)) (q (w 0x62451780af1122 0x114469857b1352 0x295436086b30a1a 0x1a2c2ba84c313d6) (w 0x1d543a086810e86 0x1bca022c5030cfe 0x11ac05f418989e6 0x2844019886a817f))) (q (q (w 0x277c12d80c9037a 0x1ce42ba858b01da 0x16b42e680550d02 0x6f40e9418b8d16) (w 0xd4064418d811a 0x10dc09f402f805e 0x60c025813c806b 0xc2c30085a90cae)) (q (w 0x1964074849d0fbe 0x43c1ed846b06b6 0x8bc11981a7084e 0x18402d800e81d3) (w 0x1860c08a5880b7 0x177c3a1875502cd 0x4fe34586810cfe 0x4d20b3c49b0905)))) (q (q (q (w 0x1dea0c1c2350fae 0xb7a00dc01d0036 0x374209418f842e 0x12a442541918242) (w 0x28443d84193846e 0xe5428d892d037a 0x1ddc1c8834308f2 0x17442e986550ca2)) (q (w 0x75412e82610b96 0xf6c21080ed0f1a 0x14120cac8f70662 0x43c3dc41978b3a) (w 0x19fc32a868b0bbe 0x1ba43d387908333 0x2402e82a08357 0x344052849280bb))) (q (q (w 0x11a45238a1e814b 0x1ce427881690dd2 0x1b8c28286810eda 0xf0c080894c81a3) (w 0xacc2af80888203 0x1eb430288db117e 0x1a2439c87410caa 0x10a414086810cfe)) (q (w 0x50c479416987b6 0x6be37286eb0dd2 0xb420d8c0a71381 0xdac40e85c3074a) (w 0xcdc23189008367 0x25920dac72d09ca 0xdd41eb83d3073e 0x7ba039c0730ea2))))) (q (q (q (q (w 0x2ee093811f0176 0x1b9a0dbc4e302a1 0xb2a0e5c6e5002e 0x213c15a41cf9342) (w 0xd241a280130666 0x15d404c801b0f02 0x1814340876d0d16 0x198204cc5010d12)) (q (w 0x22120ebc0fb0b2e 0x13c40d541df8702 0x6ae377854b075a 0x2a741d6830707a9) (w 0x79e1e1854b0c5a 0xeb40a441ed8d82 0x7b41bd86c10a96 0x23ec276414989fa))) (q (q (w 0x16542cd85bf0cca 0xe5c0b184e301f6 0x21c28e81d103aa 0x1a2c2ba80970c3e) (w 0x1774226867f0caa 0x141c34087430436 0x7b628386810286 0xc540cf84a50999)) (q (w 0x3ec2ca85bf0afe 0x197404381d502c6 0x1c7c0418171012e 0x1d0c10d85dd0eda) (w 0x52410d844d03da 0x1a1c33a868b0aea 0x52644585070d02 0x23ec0bd851f134d)))) (q (q (q (w 0x1bd40f386fc82f7 0xa2420041ed8052 0x213427184ab10ee 0x7440ea839702c6) (w 0x197430f8837010e 0x1a2c2ba844d012e 0x1bec0a0867f0caa 0x1a043a1821b0bba)) (q (w 0x7b437c888b0a02 0x2c37741498292 0x7ce0a4801e83db 0x141c34080830091) (w 0x1c5a0fac6bd1116 0x1bac09389510046 0x8c52780488047 0x8e44585070d02))) (q (q (w 0x1c640ec83db0775 0x2ec0938951082a 0x1ce4011871f0dda 0x84444585070d02) (w 0x97c50b81468047 0x162c25a817b137e 0x1a043a1876d0d16 0x1a1c33a867f0caa)) (q (w 0x44c0f140498a0e 0x177c02481138182 0x92412685070d16 0x8c35d821d042a) (w 0x5240fa86bd1116 0xa435b402383e6 0x1ad435980230093 0x141c0d586808047)))))) (q (q (q (q (q (w 0x13444189f8828f 0x6f407d85950ab6 0x287c0e881d509c6 0x15d42c5844d012e) (w 0x1a0433f86550d16 0x1aec03c81590a0e 0x5242fb81468293 0x13c43f141478046)) (q (w 0x51c35941498a4e 0x51e01486b70292 0x9ac24483a90a55 0x83c4a041498a9e) (w 0x52425b82d102ae 0xfbc54e826b0082 0x8c0a382110d82 0x71a020c0290d6e))) (q (q (w 0x19bc0d7825101b6 0x10410d8023012e 0x13b206dc5070d02 0x75428e814783ae) (w 0x113404b8a1f0c3e 0x1d0c34585750436 0x5640a4c5070d02 0x10401184c300f2)) (q (w 0x55c3e380da82af 0x104283868b0aea 0x1e42fb86ea81b7 0x8c06d80250852) (w 0x5fa06dc0410436 0x1a042268087028a 0x942838097106e 0x17dc371807902b2)))) (q (q (q (w 0x86c01184c301b6 0x191404340258082 0x1a042ba80970292 0x1bd428184290d16) (w 0x10410d80250c4e 0x9601480230986 0x251425b892f0485 0xf0c2a783a304d2)) (q (w 0x1e600586b08083 0x22ac1684025804a 0x1042a789c301b7 0x153c2a181db0786) (w 0x1adc01280230786 0x21a2011c6b50052 0x12642a340258302 0xcac2a783d68083))) (q (q (w 0x5261d68510828b 0xfac13289b901f5 0x754348839702c6 0x86c30f8087089a) (w 0x25c34585750d02 0x52415286c102af 0x1f1c36041498a0e 0x9c40e3849482f7)) (q (w 0x277418e800f0c5a 0x10641b783c311a2 0x158c24a417f8cee 0x25c0bf82670e5e) (w 0xf0c0a481450046 0x21a0a2c02306de 0x1ad20a4c18f0b8a 0x55c2814145828a))))) (q (q (q (q (w 0x5160a2804882af 0x63c0e888ff02a5 0x5160a286b482ff 0x221c00e85a5141d) (w 0x1954340873907b6 0x26ca0d7c4ff0cfe 0x99c01141c784ba 0xb041d182f283af)) (q (w 0xdbc1968063146e 0x179415484ce83e7 0x38c0f941f5942e 0x14a2100c3c303fb) (w 0x21dc2ed420584de 0x285c3f78205043a 0x1ba43e6847707b6 0x19543a184c30dd6))) (q (q (w 0x1a0434386750cfe 0x7b4100800b0a0e 0x8120f6c36f0786 0xdbc1e186b908d6) (w 0x11ac0d788888403 0x80410a86bb0d72 0x7f428386810e86 0x8c1e181ed0d82)) (q (w 0x5160a284c303ae 0x8c0a2805f0d79 0x17c36d4145939a 0x13d2011c023028a) (w 0x140c101868104a2 0x1ad4011804880bf 0xd24199884e8047 0x72a0a2c4af0fb6)))) (q (q (q (w 0x7743de41af92d6 0x1a040d181aa8397 0x26427886fc83af 0x15d40eb80310f8e) (w 0x29141ef85070d16 0x75e35e80dd07ee 0x6ae37481410355 0xc405382570289)) (q (w 0x177c12480990ea6 0x15d43e386810eda 0x25c2fb85070d16 0xf0c1fb81ab0d66) (w 0x75c4dd85070d02 0x1c941d687908063 0x1c643e3825705fa 0x15d401886fb0dda))) (q (q (w 0x26ec283868b0d02 0x72a018c02303ae 0x9c1068159048e 0x2441c9817307ea) (w 0x394226893b00be 0x1b0455f821b059a 0x8c1ef80dd09e2 0x1a2c2ba85df0372)) (q (w 0x9e01881af0a06 0x1c342f181410d81 0x140c21d8681004e 0xa401886f50e22) (w 0xc60d186c0804f 0x1644392405f91f2 0x1bf202fc0dd00be 0x8c278805f02ae))))))))) (q (q (q (q (q (q (q (q (w 0xb4402e80a480bf 0x8a4111806901aa 0x27bc1d4823f0f1e 0x152c1f78a9d0c46) (w 0xc2435c405d8786 0x8c02f805d0d82 0x1b4392405d804e 0xd2410d839305fa)) (q (w 0x17438c8257143e 0x26ec28386810eda 0x176359805f012e 0x3841bd83a10061) (w 0x70c25c800d0012 0x13f406e8413081e 0x1c4447c80230242 0x1e42004c0290dea))) (q (q (w 0x1b042a586230752 0x24386814104ae 0x1c4447c843b0d02 0xa4013805d0dea) (w 0x161c02440098046 0x247a004c0230012 0x24024854f0786 0x95c0e640098046)) (q (w 0x7e004801e801b 0x16fa013c00912a1 0x3e42ca848f013e 0x1db417286050032) (w 0x1a04344821d06ce 0x14841cb8507121a 0x1ba43c98699142e 0x1bb43d386e30f9a)))) (q (q (q (w 0x4143c740199376 0x152405d81eb001e 0x161c00c81270242 0x7c0118009004e) (w 0x92427185828033 0x95c04182e5110e 0x1a0434585df0d72 0x1af42c389bb09fe)) (q (w 0x644a885870d66 0x1240048023003e 0x83c10580de8033 0x35c173897d02ea) (w 0xc9c17087cf09a2 0xd3c4a888d505a2 0x12c407f833b0a9e 0x1ad400480230032))) (q (q (w 0x13742d18a588013 0x3cc41180b51486 0x1d0c345857508d6 0x91c10d85030d02) (w 0x13a00cc1b91316 0x8b42a1401f8222 0x8e34585df13ea 0x16ba013c0911541)) (q (w 0x265c24c84cb08d2 0x10ac0d386c10786 0x2455186870cea 0x2ae41c3817e8063) (w 0x17bc296821b0ada 0x19fc32a868b0aea 0x24551842b0062 0x8c2a5817a8063))))) (q (q (q (q (w 0x1a2c2ba83c30062 0x1aec35e80091546 0x2a421940238092 0x132a018cab11006) (w 0x19d40d38a3f1312 0x141c34586870bde 0xfbc1d48499045a 0x8c2a58623153a)) (q (w 0x8e3608009087a 0x14fc0be88030d65 0x187c39d839302a6 0x17bc2d685751572) (w 0x86c283868b0ada 0x10f41e1852d034e 0x1fd2027c0230012 0x1f7c51d85670056))) (q (q (w 0x2ae42268091045e 0x17bc0d3821b059a 0x8c46385ad0bbe 0x140434585750372) (w 0x8e004843d009e 0x2ac401886970c69 0x8e01186bc8057 0xc600485fd0d6d)) (q (w 0xa4388404f8046 0x8e011804f00bb 0x78c4ed822d0081 0x43c283868b0bbe) (w 0x13e2f283188083 0x31c0f081c10be5 0x200c028804b018a 0x1a2c2d685df12d2)))) (q (q (q (w 0x10f428386810eda 0x3f40fa404b821e 0x4e44b4849f0026 0x1db42d681a70332) (w 0x1a1c33a86810e86 0x141c34585ef14a2 0x17bc51f8215087a 0x4e21e84ff0d16)) (q (w 0x4c26980e90095 0x13fc34585ad034e 0x43c21c810f087a 0x29c1e180408027) (w 0xb42020c3c306ca 0xdbc49f891100ea 0x17e01180788097 0x1c8437e805512d1))) (q (q (w 0x1544b486ba80d3 0x140434585ad034e 0x1d6004805f087a 0x1a403a80130df1) (w 0xf0c1a68023034e 0x195434585ad0bbe 0x10f402f85010cfe 0x1aea009c1e70012)) (q (w 0x17c009836f0082 0x6c2009c009087a 0x76420a8967053e 0x2b0407280550b16) (w 0x1060d3868b0b5a 0x28fc25d822d0a8d 0x8c0208211075e 0x140434585ef0786)))))) (q (q (q (q (q (w 0x1acc0048013087a 0x2402f81db03f6 0x4c1e1804b09fa 0xbdc4a440098d7a) (w 0x4e02a83150566 0x2402e80090061 0x444d140098d6a 0x153c4be401180a2)) (q (w 0xc610b88668047 0x246c1fc83ab01b5 0x12400483c30a9e 0x12e07681548083) (w 0x2b32020c0410d69 0x404537830306d6 0x102028c04106d6 0x102028c0510072))) (q (q (w 0x102c13b405d89ee 0xe9c02e834b07a2 0x1041b588351186 0x1b04166808b00a2) (w 0x1a2c2ba804109e6 0x26ea02ec6b10a02 0x230c02e805f89ee 0x1b0202ec04100a2)) (q (w 0x1d6020806989e6 0x86c35c80a1092d 0x141c34080750d7a 0xdac41a887b09ee) (w 0x230c02f804100ba 0x104187804100a2 0x1442a781b280a3 0x22ca028c3c30082)))) (q (q (q (w 0x182c11a834103ba 0x1d342e2405d8bbe 0x45c35d405f918e 0x72400e87b480eb) (w 0x1e63c4869103aa 0x52a041c5510c6d 0x155c0d9409186e2 0x155c30882a28133)) (q (w 0x27c15b82d0813f 0x27e1b881250aae 0xf0c1e78a8700ed 0xdc409940778a9a) (w 0x51a050c3930aa6 0xdc403b40a584b2 0x4ac12582ae80ef 0x13ac05ac21b0d72))) (q (q (w 0x27c08b86bb0d7a 0x2ec03b86c28177 0xe4c05086c1013e 0x27e2aa81b280ef) (w 0x114a03bc0770d7d 0x9fc1dc40a1843e 0x1dcc32e88e28177 0x3160dc85df0aea)) (q (w 0x4f206ac3710d7d 0x2232042c10b010a 0x36e12b83490f16 0x3542a9803b0f35) (w 0x18fc35c403b8d7e 0x29341d98a6f04f6 0x1b0c42386930eaa 0x45c275821b0d76))))) (q (q (q (q (w 0x6b206fc6bd0d82 0x37c08b81010a9a 0x1afc03b80d50076 0x1c5c2b8870481bf) (w 0x25c06d40e18e46 0x38405a870b0e3a 0x1dc360811709d6 0x2d606f86bf0076)) (q (w 0x1dc05a861f0e0d 0x142406f803b0d82 0xee35980d50d7e 0x1ad2048c0910d7d) (w 0x273a05ac6c10c3e 0xd1c06ac25100c6 0x794275870281b7 0x37e15281170e0a))) (q (q (w 0x25c0e884e501b5 0x1a643b8869f0aea 0x13a4360821b108e 0x13a436080df01b2) (w 0x1c7406a823881b7 0x1b0406d872309d6 0x1dc1a6803909d2 0x1afc06c8373022e)) (q (w 0xec14886bd0076 0x245435c403b8d7e 0xec27580910d82 0x26401dc6bd0d7e) (w 0x20c05a40918d7e 0x1dc35f803b0122 0xa1c1db862a8077 0x1e4078858c80ef)))) (q (q (q (w 0x73c0de86a114c2 0x59c32e81d103aa 0x171c19880970436 0x37420740798596) (w 0x18ec39940838242 0x15742e582870e82 0x24647b821b0f8e 0x14344238a9b0a45)) (q (w 0x7540b180a48133 0x1d0c0438691143e 0xd52052c21b0f12 0x48445a40b5874e) (w 0xe5c1ca835681ab 0xcc4043833f0c52 0x17742e340d991ee 0x1884354811902e2))) (q (q (w 0x36e10d85ed0d36 0x23dc06fc0690d69 0x3a601d86b701c3 0x24201dc03b0d6d) (w 0x1bc16540918162 0x195c07b80ab14fa 0x50432980d90c52 0xcc410d846b0836)) (q (w 0x1be30f8395072e 0x36c271865b07e5 0x86c241807903a2 0x187c1ca8397012e) (w 0xcc428680770936 0x25c037838a80ef 0x1afc500807500ee 0x242037c03b01d2))))))) (q (q (q (q (q (q (w 0x1de30f8395072e 0x202037c06f0d79 0x1afc0378377074e 0x86c31740798d6a) (w 0x1e401d86b111ee 0x71403b81228103 0x25c3e380b10ba6 0x204358807791ee)) (q (w 0x1d9a040c0790076 0x7bc35c81070286 0x1ae2048c8f7014e 0x45c35d8091019e) (w 0xc7c275845b0d66 0x1bc01d80790102 0x26c318406f8d7e 0x24613982d08103))) (q (q (w 0xe2a053c1810809 0x25c10d8075032a 0x1bc01d807911ee 0x5740b2403b8d7e) (w 0xa1402682b280df 0x67451c814c80eb 0x4c10d847280f3 0x19d42ba8097031e)) (q (w 0x1a043a182ad0d0e 0x143403c86890c0a 0x16b433f875500aa 0xec220893d0d16) (w 0xec02886b68027 0x934353873480f3 0x20dc1a283490492 0x1ae2067c0970076)))) (q (q (q (w 0x36e12b80d989e2 0x10ec06d80cf0d85 0x19fc3aa86810eda 0xec47c86870cea) (w 0x36e03486c10d6a 0x177c49c80a900b9 0x20ac1c9813280bb 0x13f410d85590d86)) (q (w 0xdac28c803b0876 0x3740d140a98d6e 0x1c8c385800d0e3a 0x111429886b481bb) (w 0x135c04d824b0462 0x14343ea821b053a 0x1d0c34585ef0876 0x1a1c33a867f0eaa))) (q (q (w 0x23e434080db0152 0x36c05480dd0076 0x2a601d88f90d02 0x2fc06ec4f70d71) (w 0x1a04054836b017f 0xec21d80db11f2 0x4e00986b481d3 0x162c225802b0e79)) (q (w 0x15d404b818f0b5a 0xae01d88f90d16 0x280a079c1531571 0x2494347851d037a) (w 0xcc18a825f000e 0x2b0440180eb138a 0x17bc21d80f3033a 0x5c434386750b5a))))) (q (q (q (q (w 0x1a04006876d0e86 0x15d404b818f0142 0xac01d88f90d16 0x3a4009870b09f2) (w 0x36c47c868b0b16 0x1adc05480550076 0xc5c2bb88fc801b 0xd6411b89cb062a)) (q (w 0x4e33f87550876 0xec56481e903a9 0x13cc27b871a8057 0x19d4340873908de) (w 0x28601d88f90d0e 0x2a639d87d903a9 0x24c433985130175 0x2ee24d8755046a))) (q (q (w 0x36e20085250805 0x136c32082490e91 0x183405d80db09c6 0x10ec519810d0b6e) (w 0x1d5432a868b0aea 0x4c24d80bb8cfe 0x37a074c03b11f2 0x3a607480eb812e)) (q (w 0x1bc05082e30055 0x1a2c2ba843b01d2 0xec47c86870cea 0x2ec47c40a18936) (w 0x66a05dc49b0076 0x31c2b3828510b2 0x2ec04b8093011a 0x195421d85b70bf2)))) (q (q (q (w 0x1d5451986890c0a 0x126c01d88f90cfe 0x286050800c8177 0x1b0a015c06f0055) (w 0x64c05d406f8142 0x1a043a1850d0faa 0xec47c867f0eaa 0x1be006806f0d86)) (q (w 0x2861428111080d 0x258a015c49b0055 0x69c4a4883f062e 0x15a433280b7031a) (w 0x18c40ff85b70b72 0x15d42c580c90056 0x1a1c33a87550d16 0x126c050813b00aa))) (q (q (w 0x4c21d867f0caa 0x2b02015c03b11f2 0x159c0d38a3311de 0x4c0158093011a) (w 0x2843aa868b0b5a 0x23e433f86550936 0x34361803b0876 0x36a006c07900de)) (q (w 0x5fc53d819f098e 0xe742b0401389c6 0x13cc395402b8b42 0x112037c34d0b9e) (w 0xaca022c03b054a 0x2e44f0827d062a 0x18ca03cc43b002e 0x143c1cc80790622)))))) (q (q (q (q (q (w 0x11ac41182551296 0x1a043a1873911ea 0x5c47c86890c0a 0x1e610d803b0876) (w 0x11600680450d85 0x22050c5fb0335 0x2e601d804500d2 0x13dc35c846b010d)) (q (w 0x11400488f90d02 0x1ae205dc0b90076 0x2ec04684f700f2 0xec00680450012) (w 0x30c05040098172 0x2600486bc801b 0x15ac0188665029d 0x177c4ba83250212))) (q (q (w 0x1d0c34585750b16 0x140c33f87410d02 0x272433140318076 0x1d0c521814f05ba) (w 0x140c33f87410d02 0xac33040458076 0x62c16e847d0156 0x2f444980870192)) (q (w 0x16b42c5868114e2 0x1104281868b0aea 0xae01880550076 0x282c53082dd1391) (w 0x16b414e882b025e 0x1d0434087430d16 0x86c01d85030cfe 0x28604b80a480f3)))) (q (q (q (w 0x205c2c281850ec1 0x28c51382070c92 0xa0432a87410852 0x4a2052c03b031e) (w 0x1e9408380ab822a 0x3942ef80ff0372 0x141c34585750ef6 0x1aec0fc82e30076)) (q (w 0xec00484fd00d2 0x13c43d3834880d3 0x1b9404b80d10726 0x1b9c37789c7013e) (w 0x2426182a500d2 0xec28386810eda 0x1adc02886c280d3 0x1a405dc03b0173))) (q (q (w 0x1b0404f800880d3 0x1ad403686b88187 0x155401d85070d02 0xea4068c4f100db) (w 0x2407f812103ee 0x1a435d80c30d82 0x14438740698d6e 0x10d406c40c38e46)) (q (w 0x1a603486c10076 0x3a639580510e25 0x172034c0e100d1 0xeb4036405d88c6) (w 0x13cc278803b0882 0x1a636080690012 0x16aa036c4e502dd 0x1d54286886d102a))))) (q (q (q (q (w 0x3ce01d85030cfe 0xec28185eb00d1 0xc4453940fd8d62 0x7442d981bd03e2) (w 0x1a2c2ba858b0c92 0xec28186810e86 0xc4432f82b08203 0x1ae413d85f10b66)) (q (w 0xd2c27b82510262 0x8c4080808b011a 0x3fc090829d045a 0x143415286bb06d6) (w 0x1a2430286810e86 0x17bc33f87550136 0x110c1c985030d16 0x282080c03b0436))) (q (q (w 0xec28186810a1a 0x28408086b48143 0xbc15841018986 0xfac18884351302) (w 0x7542d985c5037a 0x15d42c5864903a2 0x17bc04d86890c0a 0xb7433f87550d16)) (q (w 0x1a043a1850d0ff2 0xec10d84430a06 0x3f408086b6820b 0x8f207ec0690012) (w 0xb7411885c50496 0x86c3fc829d0886 0x110402a812f01e6 0x143400484c301fa)))) (q (q (q (w 0x1d0c34585ad00d2 0x3ce01d85030d02 0x139451789e50131 0x2724530807b0182) (w 0x15d414e8231020a 0xb7433f87410d16 0x14343fc821b0886 0xec28186810e86)) (q (w 0x3f626180a100f7 0x3f4220801700f5 0xec00484c301e6 0xec05c807b80d2) (w 0x3f603d86c281e7 0x1d0434585df0819 0x12c401d85030cfe 0x1ac4090840e8203))) (q (q (w 0x3fc07e84b10202 0x3f607980090d76 0x1b6076806d0e99 0x1ae41d38071008d) (w 0x1aec03686c30082 0xc40158093011a 0x3f422080550436 0x19fc2d685750e82)) (q (w 0x3cc1a685030d16 0x130c152806900f6 0x286a015c03b0012 0xf408640318372) (w 0xac413f83ff0636 0x1834188801b056a 0x1a8c2d988e30c0e 0x1f143b981610426)))))))) (q (q (q (q (q (q (w 0x5e411a877b1226 0x177c34384290372 0x1a2430286550aea 0x23c4345867f0eaa) (w 0x6dc441401b8076 0x32405b80011136 0x15d42c584290622 0x23c433f86550d16)) (q (w 0x37a01ec5970076 0x6f40a8811b00ca 0x168401e8003000a 0x16dc2d985690b2e) (w 0x1ce43b685750852 0x1a2c33f86550d02 0x1601d802b11e2 0x144c46c85b101bd))) (q (q (w 0x14e429a84db09ba 0x1db421484a9046e 0x19fc3aa86550d02 0xf601d802b11e2) (w 0xec10981bb0c81 0x6c01e8004808f 0x10a402380090986 0x1b02002c03b0056)) (q (w 0x344360401b813e 0x6c35a83430726 0x23c4340876d0012 0xac214864109ca) (w 0x1410c86b70076 0x159c142819a800b 0xe24065401b8bf2 0x6ec44885150412)))) (q (q (q (w 0x6a42e0858f0b02 0x5dc18d403d849e 0x1d4158819b04aa 0x17e43038567050a) (w 0x2404f86b480cb 0x1404b86b70d82 0x15d40c78104800b 0x1a601d88f10d16)) (q (w 0x31c01e806514c1 0x1a2430286550852 0x28433f87550326 0x24c34585ef0436) (w 0x23c43408069011a 0x21941a5403d8076 0xa9410686b506d6 0xf40ac86b70116))) (q (q (w 0x110c1c980a10a32 0xec00280690436 0x2ec00484c30056 0xf602186ee800b) (w 0x1a2c2ba80a501bd 0x10a400b86810e86 0x10e01d88f10cfe 0xac415983b714b5)) (q (w 0x10c06080c70bce 0x1d0421484c3144e 0x19fc14086890c0a 0x66a021c03b11e2) (w 0x16642ad85f9009a 0xcc012404d8b2a 0x13944cf840507d2 0x10a407d81d309c6))))) (q (q (q (q (w 0x8ea019c03b0502 0x1dec48982bf02c2 0x26742c585df0162 0x15d40c7867f0e82) (w 0x19601d88f10d16 0x138c4cf80250809 0x740ea81d3043e 0x10a400080530562)) (q (w 0x195414086890c0a 0x1a2c2ba818f0cfe 0x142a012c03b11e2 0xcc029c21f0c8a) (w 0x1940b48025009a 0x1d0c3458575031e 0x1a2430286550d02 0x267421480170502))) (q (q (w 0xec478867f0e82 0x10a400b84c301be 0xba2012c0430076 0x201c0c2833711b2) (w 0x27b40c389090bce 0x1a2c2ef84290162 0xa0434486050caa 0x23c433f8741133a)) (q (w 0x29c17440338076 0x201c270833705f6 0x195421485e707d2 0x267414086890c0a) (w 0xec478867f0e82 0x342608136809b 0x24c019804d015e 0x19542618043004a)))) (q (q (q (w 0x23c434486050cfe 0xec21480170502 0x160158009000a 0x2832012c13b0075) (w 0xee2019c0e71592 0xffc08685350a26 0x924126860d09a6 0xa1413f86310d46)) (q (w 0x15404285750066 0x16b433f86550eaa 0xec21488f10d16 0x190427188828087) (w 0x9a032c03b0c62 0x15840cd831b10de 0x181c304801f002a 0x1a8c12685b30bf2))) (q (q (w 0xf9c45182d3008e 0x1814340876d0086 0x214032818b0d12 0x16b401980250eaa) (w 0x195402a858b0192 0x23c434585750cfe 0x19410d803b0852 0x19fc3aa8655010a)) (q (w 0xcc02a858b0192 0x23c434585ad0aea 0x130c05c803b0852 0x1401d802b0012) (w 0x16dc2e6801a802b 0x1a2c2d684290ae6 0xec47886890c0a 0x234049809700aa)))))) (q (q (q (q (w 0xee43bc80ca8037 0x28cc10484a70712 0x6ec44882310a2a 0x684506401f8426) (w 0x21400f801b01ce 0x1a2c2d686810852 0x23c433f87550caa 0x2e404680550076)) (q (w 0x1401580150076 0x130c5138614802b 0xf9c2af842d05a6 0x1d0421486890c0a) (w 0x23c433f86550502 0x281c384401b8076 0x2f44c2806f05fa 0xc4c00b863b1532))) (q (q (w 0x10b416981b50766 0xf9c2af868b0aea 0x1d0421486890c0a 0x23c433f86550502) (w 0x7e261803b0036 0x7c04980890019 0x157c169801b009a 0xa04216801707ce)) (q (w 0x19543028005002a 0x23c433f86890e82 0x130c01d802b0852 0x56c4a140058012) (w 0x111c37440098432 0x3637186eb0dce 0x56240804f099d 0x1ac200bc4f30e15)))) (q (q (q (w 0x17543e2401b8242 0x2594248401f846a 0x1c3437b81031222 0x1bda012c00d0106) (w 0x34012808300c6 0xa5c00d8410801b 0x1b0435b81890206 0x92c42d81d48037)) (q (w 0x114428985370492 0xbac0e385c70632 0x1284006801b019e 0x1db434585750932) (w 0x19fc3aa86810e72 0x1aec28386870cea 0x230c0c4401b8076 0x9427b870c804b))) (w 0x57a013c6c10d6a 0xe141dc82c505e2 0x13c3b3004e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,598069),(3,3173083187703512612868),(4,11807303385682022932525),(5,1499188),(6,589329277929509953970140266536),(8,732945131901632757521470267397),(9,147288729148819332835269408298139034772007201383208713729301872660),(10,4103794476636102503810629727485455461784076332),(11,139654956302420),(12,1393961290351168142224417287195699338000269316),(13,303087672467586097018282764709232426124596695267606548),(15,6287861444731744788226186190094376),(16,139104395911356),(17,140203907670206),(18,76473081486304678184124488),(19,18481933257174907252386838877281860959681312895443522709454868),(20,8120885333),(22,7261795921103104352259071338143751),(23,153936392781831),(24,767553956336860886808664571925),(26,65289853135181856356343849),(28,14430150857),(29,983093),(30,117659959001142),(31,7707949541787817900423826721538129),(32,17114497145),(34,2576175538526937924362959294111765),(36,14362288213),(37,38094200269642665634301656399613049128538710908969),(40,17114521721),(41,14020912673427523215380),(43,1387143323403567124),(44,418884249006514254),(45,110510717607976),(46,130877583739620406048735273),(47,419248647505930095806747381927993737068585),(48,33551454891329966674599942),(49,13490004008),(51,132506789158952),(56,140203907580111),(57,140754602860745),(59,567501387509194805),(60,2576175536109418326523728376274952),(62,139103523487844),(63,155037179535383),(64,520004632022322001282791240564709928370182),(67,1878069771338424340),(71,14020097521898996146268),(72,596756318056275524284547973260),(74,1396149423549374486),(76,114852638899383930905542716),(77,14094753694022233456687),(81,15237582630763155349583),(84,51177306289147568795209894304405422084),(85,8892375579807765004328),(86,1144053407936053374),(89,1396163717401862163),(90,1148550411030536393),(92,8456708182),(94,563016480049242132),(95,1032507282617142326724380762153),(97,1035897191648772182),(98,8782538399721227392708918624223236),(102,4686017986907825840183),(105,122060556427451),(106,9408924972109151002664),(107,132503634845736),(108,2072676),(109,59485184133954048623229250940814327848),(110,1744996),(112,1015895),(113,128108474212392),(116,1134976383652405334),(117,8321933333),(119,107598235323386772274356229),(122,107598382910851810972770309),(127,132506789404712),(129,128108608430120),(134,115463779539564123392483348),(137,767553957333016594735755001877),(140,1000371018179327176932072497205),(142,402943174017665320800323116202928730652713),(143,100616522227752),(150,8560081975006121230376),(154,314474553374966073163514363964),(159,933445177628139969417761447958),(164,69292256571965528023586914565917868052),(166,14093884496544566591535),(168,762659319474213650280250245124),(181,11364455386441161293829),(182,8892375605649576894600),(193,63478344906699133715565038659361538103),(195,103374595022301687643037749),(196,139101643374664),(198,169328347742227),(200,1040457421293019176),(201,1720444885033345071),(203,36573843380487763110830100),(210,911216960371609822567739047981),(227,107598567378292548068614221),(228,1387164214124453908),(239,1860040528415645746),(249,1044957173770690600),(252,136351858475061),(275,16980090932),(277,125352715100269),(297,7261909808262209505806627541467208),(310,1031445275242733716),(325,1540287703718486023),(334,13909417057456000319541),(348,8892371093802672767172),(350,14295834757),(353,72846340893926240267346056),(357,224306412503116),(358,1387177408398270484),(363,38387933162751200804347982),(365,4686036011203349512252),(369,14227513365),(373,1697912591500353589),(386,1697926885889466390),(389,69288544861295081010345010651770241068),(391,1744948),(401,15384998935372755279892),(415,563000536660877332),(423,2072628),(430,224858516987950),(431,140751918457033),(450,1531276106215890964),(468,16980353230),(485,93699942342885268139728949),(496,15237402456538739040278),(504,13577375657532561621039),(508,17114734811),(530,4649875535183960970573097234963154189330718724),(543,115457101809191245627097150),(545,572025880273715260),(546,113945944534685604750417968),(550,1697903792789823493),(552,102762199935973787097989140),(566,34156176249234388490338350),(570,500916747894189641754026864783516080586756),(571,1878069770868924493),(578,38388007003780588386484328),(584,8560329699926614810760),(587,8458299659200478544801664596746300),(601,940942028867007175288410251305),(627,13909417049758412234790),(631,8560271153680745021573),(663,169328750534676),(672,108202919607636519910367311),(690,1720444884227964975),(691,222652312633348),(692,3318039),(698,3547445),(700,2656511300495478931460),(702,1711436586065436741),(703,213858904293420),(704,216057927548972),(706,3320765255823988736044),(708,51510160955242453305135406470371016710),(709,3547417),(713,3350811),(720,3252519),(723,4259929638372505559577604093013725535137021996),(726,3547433),(728,102763269865144461029916692),(729,217707194990636),(730,140754468659401),(731,222105241501740),(732,224854020571180),(733,37783101318059662709833774),(738,33853944789819433645621292),(739,222657145061452),(740,15385156547615750807578),(747,113945944534685604750614615),(748,122115527878599446245449791),(750,1711436583985127484),(751,3547447),(752,2039860),(753,2072790),(759,3547457),(762,3252549),(767,3252551),(768,3318087),(771,3318097),(772,3318109),(774,3318111),(775,544997684231725141),(779,762589200042650530362150666244),(781,33854018585813373099032620),(786,117111747322004),(800,4464580473187864035348),(805,8855464076159304409142),(806,14020966716627682312237),(810,3383655),(814,169330495414325),(821,1026930674324349033),(825,124826276857169123924820030),(826,3481969),(829,1148550410896343247),(840,15384967400829514850324),(878,15237573608719084118071),(922,1720444882952806462),(924,3416421),(928,3383639),(929,3416445),(930,37782363340203724858834988),(935,140202699505868),(938,3383679),(943,38387859393794253418905662),(944,572025880273862718),(950,3416405),(953,170428463505427),(960,544965795038658580),(970,12214525975),(973,140754468667600),(978,1396185707164614694),(992,945856316234855744563084771390),(994,1396185707164639270),(998,8855464076159572877366),(1002,14020088513050473570349),(1003,945901049773382152848377610295),(1008,1387155418165714980),(1018,1396146124611698710),(1020,1711436586065690677),(1022,126035128835757662777286697),(1023,1720444885033271351),(1032,972895730301067411),(1037,1153060607324954825),(1049,4686036011203080994878),(1054,115465033918169381509677135),(1057,13208413748962578186278),(1059,1711437685778513980),(1072,14020097521898996146236),(1089,13208337187768711176199),(1095,13134550210374026240036),(1097,1387137825308483604),(1112,33854018585804027250196524),(1146,940942028867029693286547226677),(1147,8322211925),(1160,127008291610825),(1161,1387141674270367764),(1163,70126220505434224914317367),(1168,3539065),(1172,8707908163812835532964),(1176,1720444884832075831),(1179,1396185707164614678),(1180,1396185707164639254),(1185,1441221703773904944),(1187,1396185709312139317),(1192,1876020),(1199,7261830578286269596025549368918022),(1202,14631444681),(1209,13909236889828251287559),(1211,4686036011203349512284),(1217,314470926228392185669124931588),(1218,2072660),(1219,206716307120169),(1243,15385147574503101579341),(1252,1002834799664626950784156082197),(1256,13577312602188096577573),(1257,38386900045993434027507756),(1259,30829305680793252013326340),(1260,14093884489945752133694),(1265,113945944521174806136946767),(1270,1396163717401862197),(1284,1697904892972613687),(1285,1711437685778645052),(1303,1540300897656692758),(1310,13577312604388730732585),(1311,1441214007326769193),(1312,1711436585126060123),(1324,30829748429675369062522886),(1327,4686036011203685048382),(1336,1261055727171174407),(1340,13577312602189103489072),(1351,945894393560854487196821340198),(1355,4686036011203483729982),(1363,1261029337617039367),(1375,563016477566214180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714885 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b0435a80250d6d 0x29e41268196804b 0x71c1c285c70736 0xecc013802505d6) (w 0x190c00f801b021a 0x16e42db86190c72 0x1a2c2ba85df0a5e 0x1d5434087390eda)) (q (w 0x141c34386750cfe 0x2e4075803b0d76 0xb5c0a6401b8076 0x159411b84cd14f2) (w 0x7e0cf83f10946 0x1d5433a801b0172 0x14283867f0d0e 0xe4359401b8076))) (q (q (w 0x18c2484025800a 0x40c013c91112ca 0x2aa015c6fb0e22 0x41c060878101ca) (w 0x76c3e2893903f2 0x141c34585df09fa 0x204402d40338076 0x3fc358836f02da)) (q (w 0x1adc01586b3052e 0x1aec01580ff0066 0x1c9a015c01b000a 0x1bfa019c71100a2) (w 0x3a42aa80510b6a 0x1cc02040438076 0x155402186f50e2a 0xec01580e90066)))) (q (q (q (w 0x1b9200dc01b000a 0x1f02015c7030322 0x1f141e581070766 0x1d5434585df046a) (w 0xecc0f940338cfe 0x25c0068499021a 0x15d421780390056 0xcc33f87550d16)) (q (w 0x106401d8503052e 0x206c27782788087 0xdbc48882b90aaa 0xa5c20c86bd09e2) (w 0x1acc02186c10072 0x10e002801b0d76 0x10c06180270dfd 0x6c20c803b00a2))) (q (q (w 0x6e07086b7000a 0xec3c081611225 0x10e00286b2804f 0x9c04b8033002d) (w 0x144281868b0aea 0x1aec14b81030076 0x18ca00bc0430036 0x9941c2839b0bea)) (q (w 0x1a4424c853305b2 0x3426f80f10646 0x7240e881d50056 0x1a043b685750d76) (w 0x8641a6867f0eaa 0xb8c01d85030d16 0x1aec02182970072 0x2e400b80050036))))) (q (q (q (q (w 0x178c360803b069a 0x15d402e400d8d82 0x3401d89210372 0x5e01d834d0172) (w 0x1cd200dc3a907b1 0xee42d884e500ae 0x47400a82c5058e 0x16cc303860d0b42)) (q (w 0x10f40d3801f0b6e 0x1d54340876d0b5a 0x14bc34386750cfe 0xec281868b0aea) (w 0x25942aa879a802b 0x5435e836f1222 0xb8c01c834d0d6a 0x1435d80430072))) (q (q (w 0xec05c8017001a 0x25c3794015869a 0x15d40028893004a 0x5e01d85030d16) (w 0x5c449803905c5 0xec281868b0aea 0x178c3608015001a 0x104056400d8d82)) (q (w 0xbc0168842802b 0x2a3a00bc03b012e 0x10ac254810b046e 0x14e426d8540803f) (w 0x9611a89310b4e 0x36c4af84a70519 0x2dc0b584e3004f 0x19542c580030002)))) (q (q (q (w 0x167c2db86010ad2 0x1a2c2ba852f0b02 0xe01d85010cfe 0xbc4418aa70809) (w 0x138c0de85670057 0x15fc2ca800302a2 0x19fc32a858b0b6e 0x140434585750a5e)) (q (w 0x15e406440038076 0x6f4078802b000e 0x86432081d509c6 0x1a2c2ba858b0006) (w 0xec280867f0caa 0x16dc30080268007 0x18f2003c5810b3e 0xbd412983b90bfe))) (q (q (w 0x14e426d85130802 0x195425482370a6a 0xec280867f0eaa 0xccc1dc8734804f) (w 0x74253860d068a 0x1f8406280250b6e 0x1db42f782350012 0x19fc3aa86550d02)) (q (w 0x15d432e8097004e 0x2601d85010d16 0x15d429781c9000d 0x140433f86550d16) (w 0xc00b83db0076 0xa404b8009004e 0x19fc2c58655130a 0x3401d85010d16)))))) (q (q (q (q (q (w 0x13c437b4003800a 0xcac1af801a800f 0x1c1b786bd0aaa 0xc211841d000a) (w 0x1f2003c00d0076 0xc20e800709e2 0x1ad2001c00d0076 0x260c480078072)) (q (w 0x3bc00b818d0acd 0x16dc06c80ed07b6 0x2404b865d1126 0x1a0439c85750b16) (w 0x19fc32a8755003e 0xec21585010d16 0x2402489848013 0x1401d800d0006))) (q (q (w 0x1bfc01c870a8007 0x13cc00a400980a2 0x2e2004c03b0012 0xc004803b11ee) (w 0x1bfa001c6c1000a 0x1c2a004c6f500a2 0x35435e400d8082 0x5e0718928802b)) (q (w 0x1d0c345857500a5 0x2bc147401b8d02 0xed419b8a2f06a6 0x1134054401d8592) (w 0x182400e8399012e 0x4643ea84710c02 0x26c22188611416 0x15d42f7821b0a1a)))) (q (q (q (w 0x19fc3aa87410d16 0xec28186810e86 0x94421788f4803f 0xe9c136834b0d72) (w 0xec34087430e72 0x5c35c402586ea 0x754234846b01ca 0x15d4012808b010e)) (q (w 0x86c281868b0d02 0x1acc01d8029001a 0x108c2eb4017803e 0x9b435c401f8076) (w 0x1a040458497074e 0x4c0e8402586ea 0x86c043852f0036 0x195434585750bde))) (q (q (w 0xec21186810cfe 0x4c01286b28027 0x108c307801f001a 0x86c01d8503002e) (w 0x1f5426e89728027 0x1a043a1801913ae 0x5e119803b0372 0x27440ef849d00b1)) (q (w 0x108c0c38031034a 0x5ac212808d002e 0xb3411782330fea 0x251c4f680b100ee) (w 0x86c00981b9157e 0x1a2c2ba858b0bbe 0x1a1c33a867f0e82 0x4e01d85030d02))))) (q (q (q (q (w 0x1ae414e89c90bb1 0xb74286867f0e82 0x140c34087431416 0x9b401d821b0886) (w 0xec10d84430726 0xec01486b50116 0x741cc40178d66 0x6c2dc86030c72)) (q (w 0x15d401480170a5e 0x19fc3aa809b0e82 0x282c16e868b0bde 0x110c28186810e86) (w 0x1b0a00bc03b0436 0x5635886bb002a 0x1af44f6822d0045 0x1acc00a86bb0d86))) (q (q (w 0xec281868b0bbe 0x140018013002e 0x2640608a2e802b 0x1d0c33f80a30e82) (w 0xa410d85030d02 0xa2c30b40178076 0x1d043458575076a 0x161401d85030cfe)) (q (w 0x6c0ea85c501ee 0x1d540c985750a5e 0xb7433f80a30d16 0x140c34087431416) (w 0x5c01d821b0886 0x19ec3a740178026 0xdd41d386c3016a 0x1acc00cc6bd0c4a)))) (q (q (q (w 0xec014800d0116 0x35c1d980d2803b 0xa54096835305a2 0xb0c160811f04f6) (w 0x19c195805b001e 0xdd415e86bd013a 0x39435980190d62 0x7440ea839309ca)) (q (w 0x3400e82cd017a 0x1a2c2ba821b0052 0xec281867f0e82 0xc0098015002e) (w 0x1c35b400f800a 0x3c00280078d66 0x26c0544013812e 0x1a443aa81d507d6))) (q (q (w 0x6c2f78575010e 0x113434586810cfe 0x1c01d821b0a06 0xc0098005001e) (w 0x4e01c86b6800f 0x2400980410d85 0xec002800f000e 0x1400986b2800f)) (q (w 0x10f40d384448013 0x26c07681490e8a 0x15d43aa852f03aa 0x1a0433f801b0bde) (w 0x140c19f83970d16 0x1ad410d803b012e 0x260048003000e 0x29c4007c21b0101))))))) (q (q (q (q (q (q (w 0x1a2c2ba858b0bde 0x1d0c3ea867f0eaa 0x143401d85030d02 0x29c400d800e8027) (w 0x1a2c2ba858b0bde 0xec281867f0eaa 0x28bc41e8098801f 0x11402f80c109ca)) (q (w 0x1fe404d82dd001e 0x17bc286821b108e 0x1d043a1868b0aea 0x140c340867f0eaa) (w 0x1e2007c03b0052 0x10f4281801f018e 0x2400780130076 0x2e4004c003000e))) (q (q (w 0xdd401a400f8076 0x37401d8029001a 0x4e01d8029001a 0x12cc3fe82dd0095) (w 0x15d42d684370436 0x1a043a187390d16 0xa4281867f0e82 0xc003800f0076)) (q (w 0x1ac0484015800a 0xfe41d3807105a2 0x1bec00a86f7065e 0xc00280130dfe) (w 0x3c014800d000e 0x2fa009c03b0012 0x1a04003843d06ea 0x3c014800d0a06)))) (q (q (q (w 0x4c001803b0012 0x19ca001c0050d66 0x260a002c75f06a2 0x128404a803708ea) (w 0x28bc504877303c6 0x2c411a83051286 0x19fc3a085df0bde 0x16b400886870cea)) (q (w 0x141c345858b034e 0xc1874007887a 0x2e001800a8013 0x297a006c00312a1) (w 0xa0c030400f846a 0xf8432681e3037e 0x33411a8931126e 0x177c2f780b10a1a))) (q (q (w 0x1d5434087430d16 0x28f2008c5030cfe 0xc07c40138b76 0x5e00185e0802b) (w 0x89a00cc003069d 0x87430d40038006 0x4d44198a97042a 0x3044db84508037)) (q (w 0x763d281e309ca 0x17242c9807f126d 0x161416581bf042a 0x8e00486b4803f) (w 0x1ac2012c00d0d71 0x2c01e40278016 0x3403e871a8053 0x177c0c0801c8057))))) (q (q (q (q (w 0x8d4340876d0d16 0x1d5449887ff05f6 0x7628685030cfe 0xe36080030041) (w 0xccc1ed86dd0225 0x11dc00f801b08a2 0x1db441982fb003a 0x17bc3268a970cfe)) (q (w 0x177c28686810e86 0x8d401285010d16 0x854458401b8046 0x193421f82c90bba) (w 0x1d0c23b8755003a 0x1a2c340867f0bde 0x8d401285030ec2 0x6c20e80230a1a))) (q (q (w 0x1adc01380250006 0xe00b86bf0d7a 0x139c09f83ff1411 0x140c3588305046a) (w 0x3840018795004a 0x5c35f800b0006 0x6600c86c08007 0x8543a2808f0d71)) (q (w 0x1d0c3aa864d0fae 0x19fc25184a10bde 0x140c3b0868b0d02 0x8d428680390d6a) (w 0x290200dc00d0006 0xd7432183b90456 0x17bc3a187550306 0x1a0433f84a30942)))) (q (q (q (w 0x20cc2808a970d16 0x8d4007801b0cd6 0x6e00680190006 0x874004830b0dc9) (w 0x278c34084a3042a 0x1f34280848505b6 0xc26186e90c96 0x6400d800d0a1a)) (q (w 0x1adc00b800b0d7e 0x15fc2ca80148033 0x8d4002867e802b 0x10bc00c8501060a) (w 0xd3401580030936 0x641a680290032 0xc25089d8800b 0x11b407a401b8032))) (q (q (w 0x138c0df8a5913ae 0x24dc0f180370946 0x2c45048a2f060a 0x1d043408739000a) (w 0x6c34585df0166 0x10bc280867f0eaa 0x641a6802b0006 0xc00c8007046a)) (q (w 0x1600c834d0052 0x5427180010b11 0x1d0c2be888f07da 0x128c4e985df0e72) (w 0x85410e868b0d02 0xb6c2808a971066 0x64235842f12ee 0x14001800f0a1a)))))) (q (q (w 0x40c37b4001846a 0x438b89170022 0x14001800f0032 0x4a000c00d046a) (w 0x19d451f8215007e 0xecc1da85ef0e86 0x1a0434384450946 0x69c54b88330d16)) (q (w 0x8d4000843d130e 0xc26185590032 0x14b427e80050a32 0x5c35f800b0d62) (w 0x2402040018d86 0xb86bf0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h58 h59 h64 h76 h79 h122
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1452 21),(R Z2615 u59 59),Z3649⟩,⟨(R u1 Z420 1),Z1773,(R Z2778 u53 53),Z3859⟩,⟨Z922,Z1983,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4114⟩,⟨(R u21 Z1142 21),(R u37 Z2281 37),Z3408,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u78 Z1532 78),Z2651,Z3712⟩,⟨(R u78 Z503 78),(R Z1813 u97 97),Z2814,Z3880⟩,⟨Z971,(R u112 (R u72 Z2046 72) 112),(R (R Z3179 u58 58) u64 64),Z4152⟩,⟨(R u32 Z1193 32),(R u112 Z2358 112),Z3501,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z127 65),Z1597,Z2667,Z3756⟩,⟨(R u16 (R u12 Z566 12) 16),Z1869,(R Z2856 u117 117),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1023,(R (R Z2138 u44 44) u58 58),(R (R Z3259 u123 123) u125 125),Z1023⟩,⟨(R u57 Z1251 57),(R u112 Z2413 112),Z3546,(R u57 Z1251 57)⟩⟩,⟨⟨Z183,Z1732,Z2693,Z3813⟩,⟨(R u78 Z722 78),(R u101 Z1934 101),(R u57 Z2926 57),Z4049⟩,⟨(R u21 Z1081 21),(R (R Z2217 u105 105) u123 123),Z3321,(R u21 Z1081 21)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2544,Z3589,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1470,Z2630,Z3663⟩,⟨(R (R Z455 u89 89) u105 105),Z1784,Z2794,Z3863⟩,⟨Z941,(R u101 Z1995 101),(R u122 Z3094 122),Z4122⟩,⟨(R u85 Z1156 85),(R u37 Z2291 37),Z3437,(R u85 Z1156 85)⟩⟩,⟨⟨Z88,(R u78 Z1546 78),Z2655,Z3718⟩,⟨(R u12 Z515 12),Z1821,Z2824,Z3884⟩,⟨Z982,(R u112 (R u72 Z2052 72) 112),(R (R Z3184 u58 58) u64 64),Z4166⟩,⟨(R Z1205 u8 8),(R u112 Z2369 112),Z3509,(R Z1205 u8 8)⟩⟩,⟨⟨Z141,(R u32 (R u16 Z1609 16) 32),Z2677,Z3773⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 Z1879 37),(R Z2880 u64 64),Z4022⟩,⟨Z1040,(R (R Z2143 u44 44) u58 58),Z3292,Z1040⟩,⟨Z1293,Z2425,Z3561,Z1293⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z1749,Z2753,Z3821⟩,⟨Z896,(R u101 Z1941 101),(R u122 (R u121 Z2973 121) 122),Z4057⟩,⟨(R u85 Z1103 85),(R (R Z2222 u105 105) u123 123),Z3326,(R u85 Z1103 85)⟩,⟨Z1375,Z2557,Z3614,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1500,(R Z2643 u113 113),Z3670⟩,⟨Z469,Z1796,Z2799,Z3872⟩,⟨Z946,(R u101 Z2000 101),(R u57 Z3112 57),Z4129⟩,⟨(R u85 Z1167 85),(R (R Z2325 u105 105) u125 125),Z3447,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z101 1),(R u32 Z1557 32),Z2659,Z3743⟩,⟨(R u12 Z522 12),(R Z1842 u44 44),Z2837,(R (R Z3965 u15 15) u79 79)⟩,⟨Z989,(R u57 Z2067 57),Z3231,Z989⟩,⟨Z1221,(R u78 Z2375 78),Z3519,Z1221⟩⟩,⟨⟨(R u12 Z155 12),Z1712,Z2681,Z3780⟩,⟨(R u78 Z651 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2906,Z4032⟩,⟨(R u21 Z1050 21),Z2188,Z3301,(R u21 Z1050 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u112 (R Z2483 u80 80) 112),Z3568,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1754,Z2767,Z3827⟩,⟨Z900,(R u37 Z1960 37),(R u122 (R u121 Z2977 121) 122),Z4064⟩,⟨(R u85 Z1108 85),(R u112 Z2255 112),Z3333,(R u85 Z1108 85)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z2565 u58 58),Z3620,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1511 32),Z2647,Z3696⟩,⟨Z479,Z1800,Z2806,Z3876⟩,⟨(R Z959 u17 17),(R (R Z2033 u8 8) u48 48),Z3158,Z4144⟩,⟨(R u85 Z1171 85),(R (R Z2351 u14 14) u48 48),Z3495,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1566,Z2663,Z3749⟩,⟨Z554,Z1865,Z2849,(R (R Z3973 u15 15) u79 79)⟩,⟨(R Z1011 u28 28),(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64),(R Z1011 u28 28)⟩,⟨(R u57 Z1239 57),(R (R Z2404 u15 15) u48 48),Z3525,(R u57 Z1239 57)⟩⟩,⟨⟨(R u72 Z174 72),Z1727,Z2689,Z3787⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1910 37),Z2911,Z4042⟩,⟨Z1076,(R (R Z2195 u44 44) u59 59),(R Z3312 u96 96),Z1076⟩,⟨(R Z1335 u89 89),(R u112 (R Z2487 u80 80) 112),Z3574,(R Z1335 u89 89)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z1763 u97 97),Z2771,Z3833⟩,⟨(R Z904 u17 17),(R u37 Z1971 37),(R u122 (R u121 Z2981 121) 122),Z4107⟩,⟨(R u21 Z1131 21),(R u112 Z2266 112),Z3351,(R u21 Z1131 21)⟩,⟨(R (R Z1443 u76 76) u96 96),Z2604,Z3639,(R (R Z1443 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1456 21),(R Z2616 u59 59),Z3651⟩,⟨Z429,Z1774,Z2791,Z3860⟩,⟨Z923,(R u101 Z1985 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4116⟩,⟨(R u21 Z1143 21),(R u37 Z2284 37),Z3427,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u78 Z1536 78),Z2652,Z3713⟩,⟨(R u78 Z504 78),(R Z1814 u97 97),Z2815,Z3881⟩,⟨Z972,(R u112 Z2048 112),(R (R Z3180 u58 58) u64 64),Z4153⟩,⟨Z1195,(R u112 (R u78 Z2359 78) 112),Z3505,Z1195⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1600 u79 79) u96 96),Z2674,Z3757⟩,⟨(R u12 Z567 12),Z1870,Z2859,(R (R Z3980 u15 15) u79 79)⟩,⟨Z1037,(R (R Z2140 u44 44) u58 58),(R (R Z3260 u123 123) u125 125),Z1037⟩,⟨(R u57 Z1254 57),(R u112 Z2414 112),Z3553,(R u57 Z1254 57)⟩⟩,⟨⟨(R u72 Z186 72),(R Z1734 u33 33),Z2697,Z3816⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1936 101),(R u57 Z2927 57),Z4053⟩,⟨(R u21 Z1083 21),(R Z2218 u105 105),Z3322,(R u21 Z1083 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2547,Z3591,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1475 85),Z2639,Z3665⟩,⟨Z459,Z1785,Z2795,Z3864⟩,⟨Z943,(R u101 Z1996 101),(R Z3103 u123 123),Z4123⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3439,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1548 u96 96),Z2656,Z3719⟩,⟨(R u12 Z516 12),Z1822,(R Z2827 u53 53),Z3886⟩,⟨(R Z983 u81 81),(R u112 Z2054 112),(R Z3208 u125 125),Z4167⟩,⟨Z1215,(R u112 (R u78 Z2370 78) 112),Z3512,Z1215⟩⟩,⟨⟨(R u12 Z149 12),(R u32 (R u16 Z1614 16) 32),Z2678,Z3774⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2881 u64 64),Z4023⟩,⟨Z1041,(R Z2165 u105 105),(R u112 Z3293 112),Z1041⟩,⟨Z1296,(R Z2434 u79 79),Z3563,Z1296⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1751,Z2764,Z3823⟩,⟨Z897,Z1957,(R u122 (R u121 Z2974 121) 122),Z4058⟩,⟨(R u85 Z1104 85),(R u112 Z2250 112),Z3327,(R u85 Z1104 85)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2560,Z3615,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1501 32),(R (R Z2644 u113 113) u123 123),Z3680⟩,⟨(R u12 Z473 12),Z1797,(R Z2802 u117 117),Z3873⟩,⟨Z954,Z2011,(R u57 Z3117 57),Z4131⟩,⟨(R u85 Z1168 85),Z2329,Z3449,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1558 32),Z2660,Z3745⟩,⟨Z528,(R Z1843 u44 44),Z2838,(R (R Z3969 u15 15) u79 79)⟩,⟨Z990,(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64),Z990⟩,⟨(R u72 Z1224 72),Z2382,Z3521,(R u72 Z1224 72)⟩⟩,⟨⟨(R u12 Z156 12),Z1723,Z2682,Z3783⟩,⟨(R u78 Z654 78),(R u37 Z1906 37),Z2907,Z4033⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2191 u44 44) u59 59),(R u112 Z3302 112),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u112 (R Z2484 u80 80) 112),Z3569,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z1755,Z2768,Z3828⟩,⟨Z901,(R u37 Z1961 37),(R u122 (R u121 Z2978 121) 122),Z4103⟩,⟨(R u85 Z1111 85),Z2257,Z3337,(R u85 Z1111 85)⟩,⟨Z1422,(R Z2567 u58 58),Z3632,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1513 32),Z2648,Z3707⟩,⟨(R u78 Z491 78),Z1808,Z2811,Z3877⟩,⟨(R Z960 u17 17),(R (R Z2035 u8 8) u48 48),Z3166,Z4146⟩,⟨(R u32 Z1187 32),(R (R Z2353 u14 14) u48 48),Z3496,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z117 65),Z1571,Z2664,Z3752⟩,⟨Z558,Z1866,Z2850,(R (R Z3974 u15 15) u79 79)⟩,⟨(R Z1013 u28 28),Z2117,Z3246,(R Z1013 u28 28)⟩,⟨(R u57 Z1242 57),(R (R Z2406 u15 15) u48 48),Z3534,(R u57 Z1242 57)⟩⟩,⟨⟨Z177,Z1728,Z2690,Z3789⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1911 37),(R u57 Z2923 57),Z4043⟩,⟨(R u21 Z1077 21),Z2201,Z3317,(R u21 Z1077 21)⟩,⟨Z1341,(R u57 Z2490 57),Z3575,Z1341⟩⟩,⟨⟨(R u1 Z408 1),Z1765,(R Z2774 u53 53),Z3835⟩,⟨(R Z906 u17 17),(R u37 Z1972 37),(R u122 (R u121 Z2982 121) 122),Z4110⟩,⟨(R u21 Z1133 21),(R Z2273 u76 76),Z3352,(R u21 Z1133 21)⟩,⟨(R (R Z1445 u76 76) u96 96),Z2606,Z3641,(R (R Z1445 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1458 21),(R Z2618 u59 59),Z3658⟩,⟨(R u65 Z434 65),Z1775,Z2792,Z3861⟩,⟨Z926,(R u101 Z1986 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4117⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),Z3428,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u78 Z1543 78),Z2653,Z3715⟩,⟨(R Z509 u76 76),Z1818,Z2816,Z3882⟩,⟨Z979,Z2049,(R (R Z3181 u58 58) u64 64),Z4163⟩,⟨(R u32 Z1197 32),(R u112 Z2366 112),Z3506,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1603 u79 79) u96 96),Z2675,Z3763⟩,⟨(R u16 (R u12 Z570 12) 16),(R u37 Z1873 37),Z2862,Z4017⟩,⟨Z1038,(R (R Z2141 u44 44) u58 58),(R Z3261 u125 125),Z1038⟩,⟨(R Z1256 u17 17),(R u112 Z2416 112),Z3557,(R Z1256 u17 17)⟩⟩,⟨⟨(R Z191 u76 76),(R Z1735 u33 33),Z2698,Z3817⟩,⟨Z883,(R u101 Z1938 101),(R u57 Z2928 57),Z4054⟩,⟨(R u21 Z1085 21),(R (R Z2219 u105 105) u123 123),Z3323,(R u21 Z1085 21)⟩,⟨Z1372,Z2551,Z3610,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),(R (R Z2641 u113 113) u123 123),Z3666⟩,⟨(R u12 Z462 12),(R Z1787 u33 33),Z2797,Z3866⟩,⟨Z944,(R u101 Z1997 101),(R u57 Z3106 57),Z4125⟩,⟨(R u85 Z1159 85),(R u101 Z2311 101),Z3441,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1553,Z2657,Z3722⟩,⟨(R u12 Z520 12),Z1825,(R Z2829 u53 53),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z985 u81 81),(R u112 (R u72 Z2055 72) 112),Z3211,(R Z985 u81 81)⟩,⟨(R u72 Z1218 72),(R u112 (R u78 Z2371 78) 112),Z3515,(R u72 Z1218 72)⟩⟩,⟨⟨(R u12 Z150 12),(R u32 (R u16 Z1620 16) 32),Z2679,Z3776⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1889 101),(R Z2884 u64 64),Z4024⟩,⟨(R u21 Z1044 21),Z2170,(R u112 Z3296 112),(R u21 Z1044 21)⟩,⟨Z1305,(R u112 Z2478 112),Z3564,Z1305⟩⟩,⟨⟨(R u78 Z291 78),Z1752,Z2765,Z3825⟩,⟨Z898,Z1958,(R u122 (R u121 Z2975 121) 122),Z4061⟩,⟨(R u85 Z1106 85),Z2251,Z3328,(R u85 Z1106 85)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z2562 u58 58),Z3617,(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1504 32),(R Z2645 u123 123),Z3689⟩,⟨(R u12 Z474 12),Z1798,(R Z2803 u117 117),Z3874⟩,⟨Z956,Z2017,(R u57 Z3118 57),Z4132⟩,⟨(R u85 Z1169 85),Z2335,Z3488,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1560 32),Z2661,Z3746⟩,⟨Z532,(R Z1844 u44 44),Z2840,(R (R Z3970 u15 15) u79 79)⟩,⟨Z992,(R u57 Z2074 57),(R (R Z3233 u59 59) u64 64),Z992⟩,⟨(R u72 Z1227 72),Z2394,Z3522,(R u72 Z1227 72)⟩⟩,⟨⟨(R u12 Z161 12),Z1724,Z2683,Z3784⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1907 37),Z2909,Z4034⟩,⟨(R u85 Z1062 85),(R (R Z2193 u44 44) u59 59),(R u112 Z3304 112),(R u85 Z1062 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u112 (R Z2485 u80 80) 112),Z3570,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z1760 u97 97),Z2769,Z3829⟩,⟨Z902,(R u37 Z1969 37),(R u122 (R u121 Z2979 121) 122),Z4104⟩,⟨(R u85 Z1112 85),(R u112 Z2260 112),Z3339,(R u85 Z1112 85)⟩,⟨Z1424,(R Z2590 u113 113),Z3635,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1515 32),Z2649,Z3708⟩,⟨(R u78 Z492 78),Z1810,Z2812,Z3878⟩,⟨(R Z962 u17 17),(R u112 Z2042 112),Z3168,Z4147⟩,⟨Z1189,(R Z2354 u14 14),Z3498,Z1189⟩⟩,⟨⟨(R u65 Z118 65),(R Z1579 u15 15),Z2665,Z3753⟩,⟨(R (R Z559 u76 76) u79 79),Z1867,Z2852,(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z1014 u28 28),Z2124,Z3257,(R Z1014 u28 28)⟩,⟨(R u57 Z1245 57),(R u112 Z2409 112),Z3540,(R u57 Z1245 57)⟩⟩,⟨⟨(R u72 Z179 72),Z1729,Z2691,Z3810⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1913 37),(R u57 Z2924 57),Z4046⟩,⟨(R u21 Z1078 21),Z2205,Z3318,(R u21 Z1078 21)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3578,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),Z1770,(R Z2776 u53 53),Z3854⟩,⟨(R Z908 u17 17),(R u37 Z1973 37),Z3052,Z4112⟩,⟨(R u21 Z1140 21),Z2276,Z3359,(R u21 Z1140 21)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2610,Z3644,(R (R Z1446 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1461 21),(R Z2619 u59 59),Z3661⟩,⟨(R u65 Z443 65),Z1782,Z2793,Z3862⟩,⟨Z936,(R u101 Z1987 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4120⟩,⟨Z1154,(R u37 Z2290 37),Z3433,Z1154⟩⟩,⟨⟨(R u65 Z68 65),(R u78 Z1545 78),Z2654,Z3716⟩,⟨Z512,Z1819,Z2823,Z3883⟩,⟨Z980,(R u112 Z2051 112),(R Z3183 u58 58),Z4164⟩,⟨(R u32 Z1200 32),(R u112 (R u78 Z2368 78) 112),Z3508,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1608 32),Z2676,Z3769⟩,⟨(R u16 (R u12 Z576 12) 16),(R u37 Z1875 37),Z2863,Z4018⟩,⟨Z1039,(R Z2142 u58 58),(R (R Z3263 u123 123) u125 125),Z1039⟩,⟨Z1288,Z2420,Z3560,Z1288⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z1737 u33 33),Z2699,Z3820⟩,⟨Z894,(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4055⟩,⟨Z1102,(R (R Z2220 u105 105) u123 123),Z3325,Z1102⟩,⟨Z1373,Z2553,Z3613,Z1373⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1487 85),(R (R Z2642 u113 113) u123 123),Z3668⟩,⟨(R u12 Z463 12),(R Z1788 u33 33),Z2798,Z3868⟩,⟨Z945,(R u101 Z1998 101),(R u57 Z3111 57),Z4126⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3443,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1554 32),Z2658,Z3742⟩,⟨(R u12 Z521 12),(R Z1839 u44 44),(R Z2830 u53 53),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z988 u81 81),(R u112 (R u72 Z2057 72) 112),Z3227,(R Z988 u81 81)⟩,⟨(R u72 Z1220 72),(R u78 Z2373 78),Z3517,(R u72 Z1220 72)⟩⟩,⟨⟨Z151,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2680,Z3778⟩,⟨(R u78 Z650 78),(R u101 Z1895 101),(R Z2885 u64 64),Z4027⟩,⟨(R u21 Z1046 21),Z2181,(R u112 Z3298 112),(R u21 Z1046 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u112 Z2482 112),Z3566,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u72 Z333 72),Z1753,Z2766,Z3826⟩,⟨Z899,(R u37 Z1959 37),(R u122 (R u121 Z2976 121) 122),Z4063⟩,⟨(R u85 Z1107 85),(R u112 Z2254 112),Z3331,(R u85 Z1107 85)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z2563 u58 58),Z3619,(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1507,(R (R Z2646 u113 113) u123 123),Z3694⟩,⟨(R u12 Z475 12),Z1799,(R Z2804 u117 117),Z3875⟩,⟨(R Z957 u17 17),Z2023,(R Z3129 u53 53),Z4141⟩,⟨(R u85 Z1170 85),Z2346,Z3491,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1562 32),Z2662,Z3747⟩,⟨(R Z538 u15 15),Z1853,Z2841,(R (R Z3971 u15 15) u79 79)⟩,⟨Z1001,(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64),Z1001⟩,⟨(R Z1230 u96 96),Z2399,Z3524,(R Z1230 u96 96)⟩⟩,⟨⟨(R Z164 u8 8),Z1726,Z2686,Z3786⟩,⟨(R u78 Z715 78),(R u37 Z1908 37),Z2910,Z4038⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2194 u44 44) u59 59),(R u112 Z3307 112),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u122 Z1330 122),(R u112 (R Z2486 u80 80) 112),Z3572,(R u122 Z1330 122)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z1761 u97 97),Z2770,Z3830⟩,⟨Z903,(R u37 Z1970 37),(R u122 (R u121 Z2980 121) 122),Z4106⟩,⟨(R u21 Z1130 21),(R u112 Z2261 112),Z3341,(R u21 Z1130 21)⟩,⟨Z1429,Z2594,Z3637,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1518,Z2650,Z3710⟩,⟨(R u78 Z502 78),Z1811,Z2813,Z3879⟩,⟨Z970,(R u112 Z2045 112),Z3178,Z4150⟩,⟨(R u32 Z1191 32),(R u112 Z2356 112),Z3500,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z126 65),Z1592,Z2666,Z3755⟩,⟨(R (R Z560 u76 76) u79 79),Z1868,(R Z2855 u117 117),(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z1015 u28 28),Z2135,(R (R Z3258 u123 123) u125 125),(R Z1015 u28 28)⟩,⟨(R u57 Z1248 57),(R u112 Z2411 112),Z3543,(R u57 Z1248 57)⟩⟩,⟨⟨(R u72 Z180 72),Z1730,Z2692,Z3811⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1932 101),(R u57 Z2925 57),Z4048⟩,⟨(R u21 Z1080 21),Z2214,Z3319,(R u21 Z1080 21)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2541,Z3579,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),Z1771,(R Z2777 u53 53),Z3858⟩,⟨Z920,(R u37 Z1974 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4113⟩,⟨(R u21 Z1141 21),(R u37 Z2278 37),Z3401,(R u21 Z1141 21)⟩,⟨(R u21 Z1449 21),Z2613,Z3645,(R u21 Z1449 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
