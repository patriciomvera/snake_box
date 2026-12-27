import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2750126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 138553498501216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040714439) (lf 62129856897103)) (node (node (lf 42333143965709) (lf 86871082516496) (lf 42333143965709) (lf 42333143965709)) (lf 12819226791) (lf 1549291054145634376) (lf 8389599349)) (node (node (lf 12282159251) (lf 1597603) (lf 12282159251) (lf 12282159251)) (lf 104465887019174) (lf 140202699579599) (lf 140203773386943)) (node (node (lf 88521357615255) (lf 15772074038) (lf 88521357615255) (lf 88521357615255)) (lf 125357547602052) (lf 62129454243913) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (node (lf 10920688686960707141640) (lf 16108052592) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 101553310987325458780586000) (lf 131407143362735)) (node (node (lf 927837190414786694) (lf 138548129792016) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695639569) (lf 53332555816989) (lf 7986798679)) (node (node (lf 87970997764232) (lf 1925283) (lf 87970997764232) (lf 87970997764232)) (lf 139100906021045) (lf 1153045214564942032) (lf 1157564759124410608)) (node (node (lf 10805829789) (lf 15436636262) (lf 10805829789) (lf 10805829789)) (lf 40136939708425) (lf 108807751488355205487591464) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3408241) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 981902380672499858) (lf 141303419363565)) (node (node (lf 14161191059) (lf 10469859356) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 139103053766813) (lf 8255135803)) (node (node (lf 120407060603027) (lf 123156577386536) (lf 120407060603027) (lf 120407060603027)) (lf 860289795624386718) (lf 107598678076773038304280612) (lf 3383707)) (node (node (lf 1368227) (lf 15435874376) (lf 1368227) (lf 1368227)) (lf 1794243) (lf 909419) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 122609976533143) (lf 974931)) (node (node (lf 12147925139) (lf 125354929586206) (lf 12147925139) (lf 12147925139)) (lf 1387172460461588500) (lf 69825364418591) (lf 139105067180221)) (node (node (lf 103914386186389) (lf 125356405981236) (lf 103914386186389) (lf 103914386186389)) (lf 1614019) (lf 108203214782563847118569510) (lf 3391773)) (node (node (lf 125906229469349) (lf 17046683732) (lf 125906229469349) (lf 125906229469349)) (lf 14832738445) (lf 110016382146554406048989228) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 15772450916) (lf 100616656707719) (lf 100616656707719)) (lf 8781650092566125265038) (lf 69826438291535)) (node (node (lf 95118293082253) (lf 98965710602256) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 8255168603) (lf 8389566565)) (node (node (lf 14429708439) (lf 1335380) (lf 14429708439) (lf 14429708439)) (lf 855784546461073558) (lf 9371954918371161129118) (lf 1153061708313116862)) (node (node (lf 7010483411371519295630) (lf 139650191573046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 56630687948871) (lf 57731273269289) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331929608) (lf 16913358972) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 123709085556881) (lf 9372022478413690945710)) (node (node (lf 6493974569610265067656) (lf 10940022812) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 68725987057749) (lf 1693419988264583272)) (node (node (lf 10738647176) (lf 16644333688) (lf 10738647176) (lf 10738647176)) (lf 139100905971869) (lf 1153045214564843680) (lf 3195139)) (node (node (lf 123705863954577) (lf 16107044931) (lf 123705863954577) (lf 123705863954577)) (lf 4899512329) (lf 128108608659625) (lf 3506487))) (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (lf 1433763) (lf 6241820741) (lf 141303419347153)) (node (node (lf 14161240211) (lf 139648446742556) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 139103053652125) (lf 17114816731)) (node (node (lf 981871590655615122) (lf 15771959336) (lf 981871590655615122) (lf 981871590655615122)) (lf 1144019320927797406) (lf 1062977070778040516) (lf 3244301)) (node (node (lf 29140078370853) (lf 16643981384) (lf 29140078370853) (lf 29140078370853)) (lf 6241787981) (lf 1958123) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 122060220711062) (lf 1007667)) (node (node (lf 12147925125) (lf 136350046027806) (lf 12147925125) (lf 12147925125)) (lf 99517749035156) (lf 123710025195735) (lf 1153060609606910140)) (node (node (lf 121506572181645) (lf 136351522422836) (lf 121506572181645) (lf 121506572181645)) (lf 1613893) (lf 131407143297191) (lf 3359007)) (node (node (lf 6641602578041397330052) (lf 14362173526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5436465223) (lf 132507057823949) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 139653278580836) (lf 127005875298439) (lf 127005875298439)) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 918828892453707908) (lf 9664266256) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719401) (lf 14832853147) (lf 7852564533)) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 141302345490653) (lf 141304359002337)) (node (node (lf 1318945) (lf 1597524) (lf 1318945) (lf 1318945)) (lf 127008023109831) (lf 66527500738633) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 792726454291169416) (lf 138554572243056) (lf 792726454291169416) (lf 792726454291169416)) (lf 1080978823360118928) (lf 62129722499121)) (node (node (lf 7674638256168252850312) (lf 10469531676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 68725987057693) (lf 2040040)) (node (node (lf 32437673631771) (lf 17046986878) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022429847708) (lf 106993846205060452603936802) (lf 3293443)) (node (node (lf 15100813457) (lf 16912449603) (lf 15100813457) (lf 15100813457)) (lf 12175328519692063703106) (lf 136905372803301) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 102762974726246480931749908) (lf 9445818464106941382832)) (node (node (lf 46731190509587) (lf 98966650126366) (lf 46731190509587) (lf 46731190509587)) (lf 12550824083) (lf 69825498701915) (lf 2072701)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 21475229728) (lf 1062977070777794724) (lf 3326229)) (node (node (lf 55528894308389) (lf 15033172052) (lf 55528894308389) (lf 55528894308389)) (lf 7315628109) (lf 68727060930661) (lf 3408201))) (node (node (node (lf 11342520455) (lf 3359103) (lf 11342520455) (lf 11342520455)) (lf 1433647) (lf 8120885333) (lf 111830139851395718072385586)) (node (node (lf 30238650327059) (lf 11275624488) (lf 30238650327059) (lf 30238650327059)) (lf 1396146124410372118) (lf 140202833862871) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 13087719478) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 46734143692805) (lf 1071984270166769830) (lf 3260709)) (node (node (lf 30239724216359) (lf 138552827412566) (lf 30239724216359) (lf 30239724216359)) (lf 7449731143) (lf 132507057627309) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 136354877866086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 113809185431687) (lf 125353990062096) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672361) (lf 16846119067) (lf 8121147447)) (node (node (lf 118209782210711) (lf 15436374118) (lf 118209782210711) (lf 118209782210711)) (lf 12550824091) (lf 141302345490593) (lf 141304224751857)) (node (node (lf 6509830175) (lf 15033983072) (lf 6509830175) (lf 6509830175)) (lf 963883583311200390) (lf 66528037642281) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957384) (lf 139654889193596) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6107586579) (lf 13577312605488510795824)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328720) (lf 68725718491165) (lf 8389615707)) (node (node (lf 10404369013426366930962) (lf 13087604776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105015642808479) (lf 57731139264549) (lf 3416479)) (node (node (lf 319523) (lf 688200) (lf 319523) (lf 319523)) (lf 1925325) (lf 1080992019110461608) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (lf 3020201997) (lf 5839052823) (lf 958563)) (node (node (lf 46732801187861) (lf 10603790366) (lf 46732801187861) (lf 46732801187861)) (lf 1387172460461703204) (lf 53332689936415) (lf 1711436586065690716)) (node (node (lf 10478164982626875768844) (lf 12080185396) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 565315) (lf 108203214782563847118798918) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 1925204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14832738501) (lf 68727060930605) (lf 3195211))) (node (node (node (lf 11342585993) (lf 3473791) (lf 11342585993) (lf 11342585993)) (lf 7449468943) (lf 6510256201) (lf 1859795)) (node (node (lf 47832447049751) (lf 12215148598) (lf 47832447049751) (lf 47832447049751)) (lf 1396180759362191382) (lf 140202833862815) (lf 1720444884832075870)) (node (node (lf 52228882882575) (lf 123157516910646) (lf 52228882882575) (lf 52228882882575)) (lf 97926090784102505085681668) (lf 66527500755045) (lf 3309863)) (node (node (lf 56627600613383) (lf 15033262176) (lf 56627600613383) (lf 56627600613383)) (lf 14966989007) (lf 8855504637150434525356) (lf 3211609))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 139653010145376) (lf 100617059377319) (lf 100617059377319)) (lf 13893165199) (lf 62129856897071)) (node (node (lf 24740957888517) (lf 9663963152) (lf 24740957888517) (lf 24740957888517)) (lf 11745419407) (lf 1549304248285167688) (lf 8121131109)) (node (node (lf 14429642899) (lf 589859) (lf 14429642899) (lf 14429642899)) (lf 104465887019158) (lf 122609976598687) (lf 1153061709118554334)) (node (node (lf 122606352326811) (lf 131953610063926) (lf 122606352326811) (lf 122606352326811)) (lf 1630279) (lf 62129454243881) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 16643981419) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 132506252353743) (lf 140203773255855)) (node (node (lf 927837191354310790) (lf 139647641436176) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703057) (lf 68725718605909) (lf 7986798647)) (node (node (lf 87970997764232) (lf 16107044899) (lf 87970997764232) (lf 87970997764232)) (lf 139100906021021) (lf 1013431976714698912) (lf 1157564759124345056)) (node (node (lf 123705863954589) (lf 1925187) (lf 123705863954589) (lf 123705863954589)) (lf 5436416071) (lf 108807751488355205353373736) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 5704933445) (lf 132507192107217)) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 139103322218701) (lf 17114833147)) (node (node (lf 120409073885339) (lf 125355600674856) (lf 120409073885339) (lf 120409073885339)) (lf 1144019321196298414) (lf 107598678058756990325784612) (lf 3178761)) (node (node (lf 1466531) (lf 876616) (lf 1466531) (lf 1466531)) (lf 1053962173398220994) (lf 876643) (lf 3227973))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 122060220809414) (lf 974899)) (node (node (lf 99516339626131) (lf 126454441230366) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 69825364353055) (lf 141304224653501)) (node (node (lf 121508719730843) (lf 126455917625396) (lf 121508719730843) (lf 121508719730843)) (lf 1630403) (lf 108203214782563297027211302) (lf 3440925)) (node (node (lf 125905424130181) (lf 123159664394326) (lf 125905424130181) (lf 125905424130181)) (lf 15906480269) (lf 110016824881924623630434348) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 131956697071716) (lf 127005875314855) (lf 127005875314855)) (lf 1712209) (lf 69826438291503)) (node (node (lf 112710479126669) (lf 100065222246416) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 6376087579) (lf 8389566549)) (node (node (lf 12282159239) (lf 14362001443) (lf 12282159239) (lf 12282159239)) (lf 1531963) (lf 1843297) (lf 1148555359906676926)) (node (node (lf 8191075032088930599054) (lf 589891) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 56630687883271) (lf 66528037642341) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 17046683755) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 132505178579089) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 92369446043676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 53332555767837) (lf 17181909224)) (node (node (lf 10738630792) (lf 16912449571) (lf 10738630792) (lf 10738630792)) (lf 139100905906333) (lf 1153045214430625952) (lf 3227907)) (node (node (lf 10805813393) (lf 16107724912) (lf 10805813393) (lf 10805813393)) (lf 7047094345) (lf 136905372803303) (lf 3522871))) (node (node (node (lf 2617434119) (lf 3359091) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 6241820693) (lf 9445818464107210014928)) (node (node (lf 7748434236364146507923) (lf 10603487262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 1008927827197264028) (lf 17114816699)) (node (node (lf 981886983952629915) (lf 131952670539816) (lf 981886983952629915) (lf 981886983952629915)) (lf 21475229728) (lf 1062977070778040484) (lf 3244303)) (node (node (lf 24741763391493) (lf 16912449608) (lf 24741763391493) (lf 24741763391493)) (lf 7315529805) (lf 1925347) (lf 3293511))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15906218149) (lf 999917328870719638) (lf 811091)) (node (node (lf 99516339626117) (lf 138549069316126) (lf 99516339626117) (lf 99516339626117)) (lf 846776247694688404) (lf 140202833862875) (lf 1153060609606779068)) (node (node (lf 6936696433977169445004) (lf 138550545711156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 46734412161093) (lf 1071984270166999238) (lf 3178789)) (node (node (lf 8412526040113757855906) (lf 15772336214) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6376005711) (lf 132507057823917) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 15435915366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 17043571204103) (lf 9664364560) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688745) (lf 14967070931) (lf 7852433461)) (node (node (lf 118209782145171) (lf 15301640227) (lf 118209782145171) (lf 118209782145171)) (lf 16845873339) (lf 123710025212065) (lf 141304358969585)) (node (node (lf 18144022470673) (lf 14362001475) (lf 18144022470673) (lf 18144022470673)) (lf 118211393151111) (lf 66527500738601) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957412) (lf 139654083887216) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1728595) (lf 13577312605488510992464)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 68725718556749) (lf 17181909224)) (node (node (lf 50029859676187) (lf 98967321215016) (lf 50029859676187) (lf 50029859676187)) (lf 105015911309471) (lf 15504023779) (lf 3326211)) (node (node (lf 1008894837821505680) (lf 16913031292) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1695949) (lf 132506789388457) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 46732801122323) (lf 100066161770526) (lf 46732801122323) (lf 46732801122323)) (lf 6863008549520194945170) (lf 69825498701911) (lf 14020088513050675347548)) (node (node (lf 51129237069845) (lf 100067638165556) (lf 51129237069845) (lf 51129237069845)) (lf 21475229728) (lf 1892455) (lf 3227927)) (node (node (lf 55528088969221) (lf 15301640276) (lf 55528088969221) (lf 55528088969221)) (lf 14027432133) (lf 62129722662989) (lf 3424585))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (lf 3288719399) (lf 6510272585) (lf 2056419)) (node (node (lf 47832446984211) (lf 12080021539) (lf 47832446984211) (lf 47832446984211)) (lf 1396180759362289702) (lf 123710025162911) (lf 14093884496544902529118)) (node (node (lf 1302559) (lf 12214403126) (lf 1302559) (lf 1302559)) (lf 55530236715013) (lf 1071983720075411622) (lf 3309861)) (node (node (lf 56628003282983) (lf 139652339056726) (lf 56628003282983) (lf 56628003282983)) (lf 7449862223) (lf 139104127590605) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (lf 53331750363153) (lf 132507191861423)) (node (node (lf 113810124972175) (lf 126453501706256) (lf 113810124972175) (lf 113810124972175)) (lf 7583703085) (lf 9224371956933029675162) (lf 8523800679)) (node (node (lf 118209782145159) (lf 876579) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 141302345474257) (lf 141304224751841)) (node (node (lf 2214830097) (lf 15301640259) (lf 2214830097) (lf 2214830097)) (lf 1035941177349128326) (lf 62129453998121) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 14698602707) (lf 13577312605488242360368)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 105181121531399715726917660) (lf 8389615675)) (node (node (lf 87421711769747) (lf 11274879016) (lf 87421711769747) (lf 87421711769747)) (lf 140200551833775) (lf 55531981545509) (lf 3449251)) (node (node (lf 417827) (lf 14362001480) (lf 417827) (lf 417827)) (lf 1695939) (lf 1117020816129425576) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 52232641372183) (lf 958515)) (node (node (lf 46732801122309) (lf 10603888670) (lf 46732801122309) (lf 46732801122309)) (lf 1387172460461703188) (lf 69825498701855) (lf 14020088513050675347548)) (node (node (lf 103914654638235) (lf 12080283700) (lf 103914654638235) (lf 103914654638235)) (lf 581699) (lf 108203214782563847118798886) (lf 3244315)) (node (node (lf 88255274378863047984037892) (lf 16107044948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15906480325) (lf 62129722466349) (lf 3244363))) (node (node (node (lf 756683911430455428) (lf 3506559) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702695) (lf 8120967253) (lf 1859763)) (node (node (lf 47832446984199) (lf 548899) (lf 47832446984199) (lf 47832446984199)) (lf 11437512780695877238806) (lf 140202699612375) (lf 1720444884563640414)) (node (node (lf 10551960966121102983190) (lf 125356540198966) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 125907840311429) (lf 57731273498697) (lf 3375401)) (node (node (lf 56628540203047) (lf 15772418144) (lf 56628540203047) (lf 56628540203047)) (lf 16040730831) (lf 9298240007368015970476) (lf 3227993))))) (node (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 126459138850916) (lf 96218610196615) (lf 96218610196615)) (lf 16040845519) (lf 69826572574799)) (node (node (lf 9887797121270329483268) (lf 10939924496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 1794139) (lf 8121131093)) (node (node (lf 10671546503) (lf 1335368) (lf 10671546503) (lf 10671546503)) (lf 100617260679318) (lf 140202699579551) (lf 1153061709118554302)) (node (node (lf 122608365609119) (lf 136351656640566) (lf 122608365609119) (lf 122608365609119)) (lf 56630151028807) (lf 66527500755017) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (node (lf 89464347790445215167578120) (lf 16644923512) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 123709085573265) (lf 8855513644349823500462)) (node (node (lf 82209907429036952849072136) (lf 86871887822876) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 91882494582086001678942224) (lf 51133398294557) (lf 7986667575)) (node (node (lf 10738647188) (lf 16107462768) (lf 10738647188) (lf 10738647188)) (lf 103915996946589) (lf 1153045214564941984) (lf 3162371)) (node (node (lf 10805829777) (lf 1597547) (lf 10805829777) (lf 10805829777)) (lf 4899528713) (lf 132506789404901) (lf 3424567))) (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 5704933397) (lf 141303419347177)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 123709890863261) (lf 16980599003)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 1144019321196298398) (lf 107598678076773038304034852) (lf 3211529)) (node (node (lf 1859747) (lf 1925192) (lf 1859747) (lf 1859747)) (lf 1679437) (lf 1007723) (lf 3293509))) (node (node (node (lf 40134925950983) (lf 3391869) (lf 40134925950983) (lf 40134925950983)) (lf 15906250925) (lf 122060220809366) (lf 1007715)) (node (node (lf 10537312389) (lf 10604077086) (lf 10537312389) (lf 10537312389)) (lf 103366241173668) (lf 105784551419033653416149022) (lf 139104127525053)) (node (node (lf 103914654638221) (lf 12080472116) (lf 103914654638221) (lf 103914654638221)) (lf 1728707) (lf 128108608643239) (lf 3490077)) (node (node (lf 125906229502117) (lf 125358687682646) (lf 125906229502117) (lf 125906229502117)) (lf 8707854109071898083468) (lf 110016824868412175078228012) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 136354743648356) (lf 100617059360903) (lf 100617059360903)) (lf 62127843434569) (lf 110620845065368920025317422)) (node (node (lf 112710479093893) (lf 9664225296) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715618958) (lf 104576584825608357357961242) (lf 8389566517)) (node (node (lf 14429642887) (lf 14362632278) (lf 14429642887) (lf 14429642887)) (lf 1414197357163462682) (lf 6510321697) (lf 141304359002361)) (node (node (lf 8191210140627843104918) (lf 1597512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 98530627489893313900199942) (lf 62129454227529) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3260777) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 17047576702) (lf 128104447402121) (lf 128104447402121)) (lf 132506252353681) (lf 62129856946225)) (node (node (lf 7674638247921714299016) (lf 98966515908636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 68725987057741) (lf 17181909224)) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (lf 851282596235411612) (lf 1859683) (lf 3252619)) (node (node (lf 15100813469) (lf 16643981379) (lf 15100813469) (lf 15100813469)) (lf 5436416009) (lf 132506789404841) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3391859) (lf 4764917767) (lf 4764917767)) (lf 1532067) (lf 5704818709) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 1135028616763637916) (lf 16846119099)) (node (node (lf 981886983818403986) (lf 136350717116456) (lf 981886983818403986) (lf 981886983818403986)) (lf 2621488) (lf 1044961022799544484) (lf 3457297)) (node (node (lf 55528357437477) (lf 17046683720) (lf 55528357437477) (lf 55528357437477)) (lf 6241755205) (lf 2056427) (lf 3342663))) (node (node (node (lf 9731907719) (lf 3506557) (lf 9731907719) (lf 9731907719)) (lf 15906349229) (lf 6510272597) (lf 811059)) (node (node (lf 810733704834072708) (lf 139648580960286) (lf 810733704834072708) (lf 810733704834072708)) (lf 103366241058964) (lf 123710025195679) (lf 1139548160517701820)) (node (node (lf 8117288054694580748428) (lf 139650057355316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55530505183301) (lf 1071984270166999206) (lf 3195173)) (node (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7449747535) (lf 139104396091597) (lf 3473749)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 15772467302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 25840603766799) (lf 117657408552976) (lf 25840603766799) (lf 25840603766799)) (lf 7583703087) (lf 14967070875) (lf 8523817079)) (node (node (lf 100615985488007) (lf 15302156388) (lf 100615985488007) (lf 100615985488007)) (lf 12819325083) (lf 141302345490641) (lf 141304358969569)) (node (node (lf 2214846493) (lf 14362894422) (lf 2214846493) (lf 2214846493)) (lf 127007486173319) (lf 57731139051561) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6107603027) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 10469572636) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 51132995575837) (lf 2056315)) (node (node (lf 32437539397651) (lf 100066832859176) (lf 32437539397651) (lf 32437539397651)) (lf 140200551866551) (lf 8634112179769926238370) (lf 3350935)) (node (node (lf 1335331) (lf 17046683715) (lf 1335331) (lf 1335331)) (lf 1679555) (lf 136904835899561) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 6376054855) (lf 974965)) (node (node (lf 29139004465157) (lf 10603749406) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 53332690001951) (lf 1711436586065756268)) (node (node (lf 51129505521685) (lf 12080144436) (lf 51129505521685) (lf 51129505521685)) (lf 21475229728) (lf 61029942616103) (lf 3277079)) (node (node (lf 55528894341157) (lf 15435874388) (lf 55528894341157) (lf 55528894341157)) (lf 14832771277) (lf 62129722662957) (lf 3539273))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 8120967255) (lf 2056403)) (node (node (lf 30238650327047) (lf 12080930868) (lf 30238650327047) (lf 30238650327047)) (lf 1396180759362289686) (lf 140202833862863) (lf 1720444884832141422)) (node (node (lf 52229017165851) (lf 12214501430) (lf 52229017165851) (lf 52229017165851)) (lf 55531042086981) (lf 1908841) (lf 3211559)) (node (node (lf 30239321546759) (lf 125359358771296) (lf 30239321546759) (lf 30239321546759)) (lf 7449731087) (lf 139104127590573) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 139653412798566) (lf 26940786663461) (lf 26940786663461)) (lf 62127843385361) (lf 140203773452495)) (node (node (lf 113811198713999) (lf 131951059927056) (lf 113811198713999) (lf 113811198713999)) (lf 3288670225) (lf 1810525) (lf 8523800663)) (node (node (lf 10805764245) (lf 1925155) (lf 10805764245) (lf 10805764245)) (lf 9224227824150620029082) (lf 141302345474209) (lf 141304224686305)) (node (node (lf 6509830173) (lf 15302418532) (lf 6509830173) (lf 6509830173)) (lf 44535120453701) (lf 66527500509225) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 14430134419) (lf 13577312604388730732592)) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 139103322218715) (lf 8523833435)) (node (node (lf 120407194837147) (lf 11274977320) (lf 120407194837147) (lf 120407194837147)) (lf 140200551833759) (lf 59930162274341) (lf 3514795)) (node (node (lf 811043) (lf 15033172040) (lf 811043) (lf 811043)) (lf 1794255) (lf 1117024664621465768) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (lf 11068532859376786243596) (lf 103367511432038389123694614) (lf 1007735)) (node (node (lf 10182981046450943836164) (lf 117658348077086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11363716796102272647188) (lf 69825364451359) (lf 1711436585663037532)) (node (node (lf 121506840682651) (lf 117659824472116) (lf 121506840682651) (lf 121506840682651)) (lf 680003) (lf 108202919607636519910162470) (lf 3277083)) (node (node (lf 99517413531813) (lf 16643981396) (lf 99517413531813) (lf 99517413531813)) (lf 13758931085) (lf 68726792429645) (lf 3260747))) (node (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 8120868937) (lf 1728691)) (node (node (lf 10256777031044682629126) (lf 1597475) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105015642841255) (lf 122610245099679) (lf 141304358887647)) (node (node (lf 10551960966121102983182) (lf 126456051843126) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 125358017388738) (lf 57731273498665) (lf 3408169)) (node (node (lf 56628540137479) (lf 131956428636256) (lf 56628540137479) (lf 56628540137479)) (lf 14027448463) (lf 1957999) (lf 3277145))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 15301697636) (lf 127005338443943) (lf 127005338443943)) (lf 16040714383) (lf 69826572574767)) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 6376104027) (lf 8121131061)) (node (node (lf 12282224791) (lf 688163) (lf 12282224791) (lf 12282224791)) (lf 104465886920854) (lf 140202699514015) (lf 1153061709118423230)) (node (node (lf 122606218076311) (lf 138550679928886) (lf 122606218076311) (lf 122606218076311)) (lf 56630687899719) (lf 66527500754985) (lf 3195179))) (node (node (node (lf 78582687194285503361908741) (lf 3457383) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10920940888539839889416) (lf 16912449643) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 132506252353741) (lf 9372026984762365821102)) (node (node (lf 82209907429036952849055752) (lf 10469269532) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524493969) (lf 68725718605853) (lf 2039929)) (node (node (lf 10067542152) (lf 16643981347) (lf 10067542152) (lf 10067542152)) (lf 139100905971885) (lf 9445746397716005126304) (lf 3187075)) (node (node (lf 15100813471) (lf 1925315) (lf 15100813471) (lf 15100813471)) (lf 5436416069) (lf 136904835916005) (lf 3473719))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (lf 1532077) (lf 51132995624981) (lf 132507057856721)) (node (node (lf 12013756563) (lf 138548935098396) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 139103322218653) (lf 16980598971)) (node (node (lf 837756402579759250) (lf 11275165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019321196232862) (lf 130307766132901) (lf 3178765)) (node (node (lf 1351717) (lf 16107044936) (lf 1351717) (lf 1351717)) (lf 5436448837) (lf 1941739) (lf 3162439))) (node (node (node (lf 40134925950981) (lf 3416479) (lf 40134925950981) (lf 40134925950981)) (lf 12684992677) (lf 118211594469526) (lf 1007699)) (node (node (lf 12147990677) (lf 131951999451166) (lf 12147990677) (lf 12147990677)) (lf 103366241173652) (lf 105785658223678075989245982) (lf 1153060609606910172)) (node (node (lf 121506840682637) (lf 131953475846196) (lf 121506840682637) (lf 121506840682637)) (lf 1859779) (lf 128108608413863) (lf 3522845)) (node (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (lf 1695823) (lf 139104396091621) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 62128917192783) (lf 110621361578709332567638062)) (node (node (lf 918828892453732493) (lf 13087408144) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 14967087323) (lf 7852564565)) (node (node (lf 14429905047) (lf 15033172003) (lf 14429905047) (lf 14429905047)) (lf 12819341499) (lf 12986944728738600452128) (lf 141304359002353)) (node (node (lf 8191210140627843072142) (lf 688195) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 98531217821735768159698950) (lf 62129454227497) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 136355548954736) (lf 128104447385737) (lf 128104447385737)) (lf 1080987069898670284) (lf 62129856913457)) (node (node (lf 7674638256168252850316) (lf 100066027552796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 53332555702301) (lf 2097401)) (node (node (lf 17044376608787) (lf 17046683683) (lf 17044376608787) (lf 17044376608787)) (lf 1135011022429913260) (lf 6913040483) (lf 3260675)) (node (node (lf 123705863938193) (lf 16644595832) (lf 123705863938193) (lf 123705863938193)) (lf 99135754491495030974873608) (lf 136904835915945) (lf 3522875))) (node (node (node (lf 4765048839) (lf 3539315) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 51132995510293) (lf 9445818464107209818288)) (node (node (lf 29139004465171) (lf 92369580261406) (lf 29139004465171) (lf 29139004465171)) (lf 12282388627) (lf 1826911) (lf 9372081034554964132026)) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (lf 2621472) (lf 1062975421309026468) (lf 3178773)) (node (node (lf 29139809902597) (lf 14362001492) (lf 29139809902597) (lf 29139809902597)) (lf 7315497029) (lf 1941613) (lf 3375433))) (node (node (node (lf 92918464454791) (lf 3539325) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 5839167561) (lf 679987)) (node (node (lf 1237015) (lf 11274616867) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 123710025162959) (lf 1153060608667254972)) (node (node (lf 8117414157133615939732) (lf 12214362166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 55531042054213) (lf 1044962122311188646) (lf 3227941)) (node (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (lf 6375989319) (lf 139104396091565) (lf 3490133)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322021408760414342) (lf 131956831289446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 53331750395921) (lf 140203907735759)) (node (node (lf 9961593105863934074886) (lf 123154966773776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703017) (lf 14698569883) (lf 8121147495)) (node (node (lf 118208171532423) (lf 15435874339) (lf 118208171532423) (lf 118208171532423)) (lf 16845889723) (lf 123710025113761) (lf 141304358904033)) (node (node (lf 2214846481) (lf 15033172035) (lf 2214846481) (lf 2214846481)) (lf 127008023044231) (lf 66528037642313) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 139654620758136) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5704933395) (lf 111225344864161882050265136)) (node (node (lf 1543675923) (lf 10469670940) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328744) (lf 68725718556701) (lf 8523849851)) (node (node (lf 32437673615379) (lf 11274838056) (lf 32437673615379) (lf 32437673615379)) (lf 140200551866527) (lf 1876069) (lf 3391749)) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (lf 1794253) (lf 136905372803241) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 6376054807) (lf 1007733)) (node (node (lf 46731190509573) (lf 13087522846) (lf 46731190509573) (lf 46731190509573)) (lf 1387137825643986964) (lf 69825498701903) (lf 1711436586065756252)) (node (node (lf 10478164982626875818004) (lf 13087703092) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1597507) (lf 61029808365639) (lf 3326231)) (node (node (lf 55528894275589) (lf 876628) (lf 55528894275589) (lf 55528894275589)) (lf 15906513101) (lf 68727060930637) (lf 3162443))) (node (node (node (lf 11342520453) (lf 3441023) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 8120885321) (lf 2056371)) (node (node (lf 47830836371463) (lf 12214255651) (lf 47830836371463) (lf 47830836371463)) (lf 11437512780695877238806) (lf 123710025097375) (lf 1720444884832141406)) (node (node (lf 52229017165847) (lf 117659958689846) (lf 52229017165847) (lf 52229017165847)) (lf 55531042021381) (lf 62129454243941) (lf 3227943)) (node (node (lf 56628540153895) (lf 126458870415456) (lf 56628540153895) (lf 56628540153895)) (lf 14027448519) (lf 139104127393965) (lf 3178841)))) (node (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 16107044971) (lf 57727649128487) (lf 57727649128487)) (lf 62128917192721) (lf 140203773452463)) (node (node (lf 783713206245908614) (lf 136349106503696) (lf 783713206245908614) (lf 783713206245908614)) (lf 7583703081) (lf 68725987057755) (lf 8523800631)) (node (node (lf 10805764233) (lf 1335403) (lf 10805764233) (lf 10805764233)) (lf 103916399665309) (lf 141302345375905) (lf 141303956250849)) (node (node (lf 6509830161) (lf 15435874371) (lf 6509830161) (lf 6509830161)) (lf 4899528773) (lf 108807751488355205487820872) (lf 3522869))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 483373) (lf 14698569875) (lf 132507192107241)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 123709890977949) (lf 8523833403)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 140200551768223) (lf 107598678076773038304280644) (lf 3547567)) (node (node (lf 1351843) (lf 15301640264) (lf 1351843) (lf 1351843)) (lf 1925327) (lf 893035) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 118211661586583) (lf 974947)) (node (node (lf 10537312403) (lf 123155906297886) (lf 10537312403) (lf 10537312403)) (lf 11363716796102272647188) (lf 69825364418639) (lf 141304224768189)) (node (node (lf 86322065875085) (lf 123157382692916) (lf 86322065875085) (lf 86322065875085)) (lf 811075) (lf 108203214755541699262988326) (lf 3326235)) (node (node (lf 99517145063557) (lf 16912449620) (lf 99517145063557) (lf 99517145063557)) (lf 15906611405) (lf 68726792429613) (lf 3293515))) (node (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 8120967241) (lf 137454121795762)) (node (node (lf 10671546515) (lf 1335363) (lf 10671546515) (lf 10671546515)) (lf 100617327796375) (lf 140202699612319) (lf 141304358756543)) (node (node (lf 10551960966121102950414) (lf 12214689846) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 112163408068740) (lf 66528037642343) (lf 3424553)) (node (node (lf 88858040197222780681601030) (lf 136354475212896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14966972615) (lf 69826572574823) (lf 3342681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26e251dc195069d 0x274251ec47f08f6 0x278a23ac9cf08ea 0x11d623a847b08e2) (w 0xbb251fc2c70605 0x1bda520c0eb03be 0x291634f8a438d6e 0x291e133826902d5)) (q (w 0x198633086670ded 0x210440bc867102d 0x292e28084629493 0x1e823f8c8730fe1) (w 0x219c4324a4d90e6 0x29462ff86f4949f 0xf0c04880990159 0x295633a870294a7))) (q (q (w 0x5b40b88311029d 0x1bdc33482f494af 0x1cf443b87a914b3 0x1cee3f987f50e76) (w 0x1b9a3f9c2bd05e9 0x4242324a5b8d86 0x297e439887094bb 0x1b5c37b8a6190c6)) (q (w 0x298e35b869d09c2 0x299607f8105002d 0x1b4c533ca4f1081 0x1c3452d4a698c66) (w 0x277c2f389d294b7 0x69c0944a6b93b6 0x29be297855894db 0x214a3b0c8670ec1)))) (q (q (q (w 0x1d8a538c87110e6 0x1ed23b1c79910b2 0x21843ec4a7390ce 0x29de36186ea94eb) (w 0x212e3a0884b0ce1 0xc0a3ccc8590f31 0x219c3f44a79867a 0x29f63a0879494f7)) (q (w 0x1e5a406c80f1019 0x2a061a58a7f94e6 0x20342874a8385ae 0x21643f54a8590f6) (w 0x2a1e27984648fd7 0x1eca544c6c30dd1 0x1a142284a8b90e6 0x2a3e52687b2951b))) (q (q (w 0x196c3db879905c1 0xbca541ca830696 0xaf416e4a918f42 0xb8432d82d69527) (w 0xb86439883e85af 0x1d9254ac5e70ddd 0x201c3ef473d8e7a 0x1d9612083b10f1a)) (q (w 0x1e3a54bc2cb05cd 0x21523c7c2410e6a 0x150a54cc79710ce 0xca43754a9b8cda) (w 0x29762828a5c953b 0x256a3a9c8510ea5 0x1d5a54fc8b701ce 0x97c12747578e6a))))) (q (q (q (q (w 0x2a8e43387969543 0x26be49489af002d 0x1324552c5ed0ddd 0x2aa619482e6954f) (w 0x21c2555c335049d 0x2ab61a98a8b9516 0x2abe16f866f08a1 0x1baa3f7c80f0fdd)) (q (w 0x68446f4ab18a32 0x216442b4ab3835a 0x1aa455bc7b7156b 0x11a255dc3531573) (w 0x21cc4104abd89e6 0x1bda560c815157f 0x19f41824ac38d7a 0x2b06560855e958b))) (q (q (w 0x1482563c6c50935 0x2b2e2138ac98986 0x14aa3c6c78d0481 0x13e42944acd893a) (w 0xb844384acf834e 0x2a72568c6f505c3 0x50424d4a9d898e 0x2a2c5284141887e)) (q (w 0x1ce43d1443f8d36 0x2a4c15e879705ea 0x5a549c6990d0e 0x40c466c8cd11ae) (w 0x237246bc109021a 0x235c486899514ca 0x2b4e258815894cb 0x7040e1830511f1)))) (q (q (q (w 0x2aa61638aa895ab 0x21a256bca8f069d 0x216443447998f32 0x2b6e3cc86d695b3) (w 0xa7c5414add85ae 0x12c436b4adf83a2 0x2b8e23c89d295c3 0x1ed41a74ae5937e)) (q (w 0x277a574c73915cf 0x1e5a575c9cb08f2 0x2bb616c8ae995d2 0x2bbe4ac847912b5) (w 0x2bc637b8a610da9 0x2bce51d8a8f05e1 0x1b5a57aca4d10c5 0x1ecc431834f0a1a))) (q (q (w 0x1a7c17987a110e6 0x2bd41794af78d6e 0x2bd635b869f0dae 0x2be64b9847912e9) (w 0x1d0457dc7b30699 0x1ecc1a74afd8f42 0x2c062b386b095ff 0x2c0e34f8ad705e5)) (q (w 0x24ec582c4791279 0x2c265398864960f 0x219c3be4b0b869e 0x3940954b0d8f2e) (w 0x1dfc42c87b6961f 0x11cc23689b89623 0x2bde3468af69627 0xb62366c6cd0cfd)))))) (q (q (q (q (q (w 0x1a342588b1595b6 0xec453a8836962f 0x1f4a58dc60d1633 0x1b0c38147d390b2) (w 0x21dc42c87a4963b 0x2c7e37b82f30f4b 0x1e24590c8510e55 0x9ac2fd4b238006)) (q (w 0x93a592c5490a9a 0x21643bf4b27864e 0x2c9e1908b268eff 0xec40018b210fb5) (w 0x2ca615e82d89643 0xba2595c6650a81 0x1d045484b2d858e 0x4f4260849a8e83))) (q (q (w 0x2cbe34f82f29523 0xbca598c66d05e5 0x2cd634f8b33857a 0xc8e191832b049d) (w 0x63c0c583150685 0x1cce39a87328687 0xec43a3885f0fad 0x1d1e335853e8e6b)) (q (w 0xb9c1998267049d 0x2cde1638a3f05d2 0x2a5a3fac80f0fe9 0x744111480f81c6) (w 0xb341274a978b1e 0x2cee362867e9673 0x1adc34f84db163d 0x7442ca8542967b)))) (q (q (q (w 0x2d0658586d6967f 0x192a5a1cae905b5 0x93a5a2c65104ca 0x2c2436a4b478d96) (w 0x2d2e2ec86d49693 0x21a25a6c62d0da9 0x1cac0014b4f8fd6 0x17444e3472b8e5a)) (q (w 0x10ec366472d937e 0x25641b789608d9b 0x2d4e1e786d296a3 0x1e0a5aac2c705c9) (w 0x1cfc3d547838e7e 0x1e7a5abc2f30f57 0x2c8c120479f8e7e 0x1e263c482409647))) (q (q (w 0x2d6649d820b12e5 0x282a5adc6650a7d 0x1f6c1d84b5d8b2a 0xc9418f824e8fb7) (w 0x2d8658486dc96bf 0x2a5a422c8471089 0x205c3be4a97853e 0x18f439f884896c7)) (q (w 0xdc173473f8f7a 0x2d9e13382e696cb 0xb4a36fc6df0cfd 0x107c4484b69818e) (w 0x21c0b84b6b8832 0x2dbe2fa854a96db 0xbcc5b8c6690ded 0x1c9c392800296e7))))) (q (q (q (q (w 0x1c9e3da83548e4b 0x2d1a3c0c8470f01 0x1a9417c4b478b9a 0x2dde361870496eb) (w 0xbc23f4ca730fd1 0x2d02178c2f90cc6 0xbe635b8b030cb6 0x1c2a539c68d0da9)) (q (w 0x2b5c5994b79867a 0xe661b1839896f7 0x1b5a5bec089015d 0x21945bfc2db0cd2) (w 0x1d6239cc7390f2e 0x174436e475990be 0x1e745bf47978d12 0x2aa432c68d10da))) (q (q (w 0x1a7c58f4b8180e6 0x2e0e439877a963f 0x69409447a18f42 0x2e1e0c88124970b) (w 0x19fa5c4c5d10da5 0x20125c5c31b0632 0x139c53ac3b114ea 0x2e060438b8089cf)) (q (w 0x2825c6c311065d 0x4ec0c54b8f8506 0x2e4e15183509723 0xcc25cac29d06a9) (w 0xb8431a4b9784ce 0x134c5214b998de6 0x2a3c1784b9b8d3a 0xf6c2a54b9d86a6)))) (q (q (q (w 0xfdc2914b9f8a9a 0x2e8e43988149743 0x26f25d2c191069d 0x138437b4ba788de) (w 0x2eae08383029753 0x28a5d6c66d0a81 0x2b4431a4baf8506 0x19dc12f82e495a3)) (q (w 0x1bca12fc2650dd2 0x4cc3b24bb18bfe 0x2e8c4384bb38262 0x2ed6170863a9747) (w 0x216443b46f38de6 0x2ee638f86ac976f 0x91c1a34bbb8b56 0x14cc2b74bbd8486))) (q (q (w 0x20625e0c5a7177f 0x2f1636a8bc395b2 0xc3c1984bc78a8a 0x2f2e27784629793) (w 0x2d961638b6516a9 0x2f3621d84e908c5 0x91c16481ed05c9 0x17c0308304979f)) (q (w 0x2f4e200862697a3 0x1d925eac26902e1 0x15b25ebc6090c16 0x21644214bd98a66) (w 0x8525edc8250c6a 0x19f456283030502 0x2f7e41f863a97bb 0x4a25edcbdb0ab5))))))) (q (q (q (q (q (q (w 0xb41744be180aa 0x2aba5f1c0e90256 0x1562557c0d9096e 0x2d3c36d4be58cca) (w 0x216440c4b4f88a2 0x21c653e88709033 0x1bca53ecbb71049 0x211c41346f38d6e)) (q (w 0x2ede2798528904f 0x14a25f3c10f15a9 0x14925f4c42309de 0x20825f5c4e9097e) (w 0x25459148219706 0x5fc098812f0126 0x1b52049c19302f6 0x11bc4ae40958ba2))) (q (q (w 0xdbc2e88bc6825f 0x28e427088ea9707 0x2f0c36d4bc793e2 0x2aba5f7c54517db) (w 0xc123f6c7ed0f36 0x206a557c4670ace 0xac092481b908e 0x169c3584bf18252)) (q (w 0xb9c1878b9697e7 0x39c1764b9785d2 0x215e56c885697eb 0x2b66015802d05d9) (w 0x2fde2ce85871381 0x2fe6340868513bd 0x27525fdc5e70dd1 0x2a825fec9db0bfe)))) (q (q (q (w 0x15c2b74aa184fa 0x1b4c533863c97ff 0x300633d82e494cf 0xa33dc67b05d1) (w 0x1fc5d947338e66 0x300e0c9815702b2 0x11a2602c6b714cd 0x8441824c0789e2)) (q (w 0x28cc15088a29813 0x260c07c88e69817 0x303e34e8ba8981b 0x2aaa608c30f068d) (w 0x12dc36b4aab8676 0x305612583309827 0xc0260bc1e705d1 0x1b0c19d8705050a))) (q (q (w 0x28fc14083049833 0x2a2c37d4c1b858e 0x156a60ec5ff06a2 0x306c6084c1f8a5e) (w 0x2d9c1744c21947e 0x308e278846496cf 0x21ee43d87f508b9 0x3072612c29f1839)) (q (w 0xa7444e4c1d89c2 0xc4c33f4c27853e 0x12dc3458a629853 0x298e25b8a629857) (w 0xd443dec7bf0f79 0x30be20e863c985b 0x2ca618caab147d 0x14bc2af4c33885a))))) (q (q (q (q (w 0x2cdc6104c35870e 0x2cde16382e71836 0x1b5a61ac6a11869 0x30645934c378d6e) (w 0x1741804c19858e 0x2e0e3458b829873 0x17fc2b08a7d0df5 0x209261dc69d070e)) (q (w 0xbbc5f3482590b2 0x30f6267852490b3 0x15aa61fc3690079 0x2d841a84c418a66) (w 0x2ea2621c5d116c3 0x311634e86b7155a 0x1bd25c1c6b71705 0x1adc5d44c478d6e))) (q (q (w 0x1c1c30c8b469753 0x16644e34c498e12 0x41c53c4c4b8b3a 0x153a627c2c7189b) (w 0x314e3738c518ce6 0x2d1c12783370e0d 0x272c1b78a0e98ab 0xcc13481ec98af)) (q (w 0x2ebe02c8bae84d3 0x9a25c7c059171d 0x70410b4269837e 0xb4e0e182d2842f) (w 0x18a22e6c5cd0d9d 0x172431246298b92 0xe6e1b1839a8c4b 0xdf21b3c3670a69)))) (q (q (q (w 0xd94220437d86c2 0xdfe1b0837e8883 0x84a1c0c3610701 0x70410c42138382) (w 0x8560e082148433 0x17e229ac5c90c4d 0x171c2fd45f98b8e 0x7b60df81ec8bf7)) (q (w 0x7aa0f4c1bf03d1 0xc645b441eb837e 0x1b3e0df8aa08c4f 0x1792550c5c917a5) (w 0x16fc2f145e58b7e 0x17862df85e08bc7 0x8020ffc1b903fd 0xd6c1c642018372))) (q (q (w 0xe3e1ad838e871b 0x183a0ecc1b703b1 0xd641bc460f8b82 0x18362e0860c86f3) (w 0x76a298c5c30a61 0x6ac5c041db836e 0x2e062bd8c3496d3 0x1bda5e9c69b14a1)) (q (w 0x1a7c37b4c358d2a 0x2cfe3488b3e98b3 0x2ea25bac0f916e9 0x1a2c3f64ba98d3a) (w 0x97e193825e8fdb 0x2f3a39dc69f0e75 0x16345c14bcf849a 0x2fbe3448bee9707)))))) (q (q (q (q (q (w 0x3072621c6891885 0x1a6c6124c1d8d42 0x30ee2c08c3a984b 0x294a5ebc5c117ad) (w 0x1cc40014a538022 0x1ca639480028e63 0x9a001c72f0005 0x1e1412040278e6e)) (q (w 0x1cde3c382408e5f 0x972120c78b0481 0x1eb4186425d8f22 0xc363d7830c8f0b) (w 0xec23c3c7d70761 0x1f741d8478b8fb2 0x1eb63ef83b08f23 0x12321d8c7e10761))) (q (q (w 0x204c298448d9002 0x1ebe42686708a63 0x1da2338c84f0ce1 0x219c013476990e6) (w 0x1e164338784804f 0x1eba246c8670919 0x211c3a647af90ce 0x976423825c8e9b)) (q (w 0xc323b3c7bf0ecd 0x217c3e3430d8f7e 0x1f1e42f88348f7f 0x1e1a397c85f0e5d) (w 0x21843b6478790be 0x1ca643087288edb 0x1e2a39bc8610e6d 0x21443b7478b90c2)))) (q (q (q (w 0x1dde42887768edf 0x1f223e1c8510f85 0x21443fd47c990a2 0x1dc641d87708faf) (w 0xa3ecc83b1059 0x20ec12040039076 0x1e4641d87908483 0x1f2a3e2c8070f89)) (q (w 0x201c39847cb900e 0x1eb640387ac8e63 0x1d423afc7b10ebd 0x269c00b47518f62) (w 0xeee1dd80168f63 0x5a1b2c365002d 0x23f400b436186c2 0x1f7e4d280168fbb))) (q (q (w 0x5a1abc357002d 0xed400b436386c6 0xf061e08016876b 0x5a3f0c939002d) (w 0x263400b47fb933a 0x201e4c880169003 0x5a409c9b3002d 0x26ac00b482d936e)) (q (w 0x20ee4ca8016906b 0x5a423c971002d 0x266400b484d9342 0x21464ab8016909f) (w 0x5a42fc88f002d 0x541e140179166 0x218648083c2802b 0xf0a005c00b0785))))) (q (q (q (q (w 0x248443040118022 0x1ec649087b08787 0x189a1b3c1c506cd 0x6d43ee46278386) (w 0x1f7e48f87de8fbb 0x14c21abc8ff06ad 0x23c43f04531837a 0x1fee48a87fa8fc3)) (q (w 0x201a400c9051001 0x24b440948079212 0x20b6498882c9027 0x20ea41ac9251069) (w 0x23e4423483b921a 0x213648c884c908f 0x2142427c911109d 0x221442f485191ea))) (q (q (w 0x5e454801690bf 0xb62430c00514a5 0x26fa433c1d11536 0x2c8a439c59d0b26) (w 0xb6c0e782c1057e 0xb40f6488585ae 0x219a447c2e916ce 0x219e3488aa3102e)) (q (w 0x2c0088015135d 0x1ce43da48a9944a 0x36434984b706aa 0x42c08089ae9167) (w 0x20645d682d891f3 0x1b5443788690f3e 0x1a340e8858f0ba2 0x240607c82f491fb)))) (q (q (q (w 0x192a04ac6890129 0x1baa490c5e9084e 0xae249cc5f904da 0x293c04a495784fa) (w 0xb6a4c6c87512e3 0x264615e86a91532 0xd3a4cacaab0605 0x30ba4ccc6a9156e)) (q (w 0x26e24cec2a30ba2 0x274a4d0c47108ee 0x1d924d2c6850d06 0x150c2df8257079e) (w 0xa241a049a78a82 0x26ae3618b1d0e0e 0x26ce508836f1399 0x28ea4dbc2a31575))) (q (q (w 0x77c1744a539572 0x27342c88a109533 0x23842c888d89537 0x162c2cb89be9573) (w 0x25ec2c88972975b 0x274c2c889b8985f 0x2b14104836498b7 0x24e649c86e698bb)) (q (w 0x317e3408683141d 0x13d4630c4230a41 0x283c2c889ca98c7 0x42c080885098cb) (w 0x1e6c40d854098cf 0x163c47e82d90cca 0x19a42e881d10d22 0x1afc62c48fd91fa)))))))) (q (q (q (q (q (q (q (w 0x31ae20580b298d3 0x31b613e82870151 0xde2637c03705c9 0x1e1c0e98c718f82) (w 0x106420785410a7e 0x199435c84a9095a 0x211404a86dd0c7a 0x1ed43dc8817149e)) (q (w 0x1744344858f06aa 0x9a40b844ad853e 0x10d4590426985da 0x7e45914b21886e) (w 0x1b0c38341f383e6 0x13462688ac283f3 0x2b0e20784150761 0x307a591c67508cd))) (q (q (w 0x133c3814c7383ee 0xa7c1aa4c758bfa 0x16fc2e0863498ef 0x6e40db822298f3) (w 0x13f421d8a9098f7 0x4440654a918d8a 0x38c09d82cb087a 0x1eb441985e498fb)) (q (w 0x31fe16282f48bcb 0x32062cc858f1419 0x1baa641c3df0bf1 0x17fc60f4c858d8e) (w 0x32260fb855e990f 0xbca645c3df0dd5 0x444164c8d8cd2 0x1562647ca2d0016)))) (q (q (q (w 0x244a648c52f0bfe 0x324e0db81bd0a82 0x14fa52cca5f14b1 0x266c4d88c958ba2) (w 0x289a64bc35906be 0x32662df85c50daa 0x274c64dc6b70129 0x140c2344c9d93be)) (q (w 0x328635d86d6993f 0x178a651c2750de9 0x32962df87871062 0x2c722f1c2570bc5) (w 0x170c2a04ca78e1e 0x32ae38781f89953 0x7042e48285164d 0x32b6336855e8b93))) (q (q (w 0x307a657c04d0abd 0x32ba658c27504e6 0x14144754caf8096 0x32d61e383789967) (w 0x1942659ccb31471 0x14bc29f46518c22 0x32e6336853e996f 0x32a265dc50511a5)) (q (w 0x177c36a4ca98b7e 0x2d6e5ad86d4997b 0xd8265dccbb1311 0x2cac65e4cbf8076) (w 0x841134cc18bbe 0x5400887fa9987 0x6fc65f4cc58016 0x331e08c8308997f))))) (q (q (q (q (w 0x1192664c4cf08d1 0xe0c6644ccb8cfa 0x16fc2e1853e9993 0x333e35f86f4999b) (w 0x216a668c6171639 0x20cc2f04cd3904e 0x20f43064cd58f5a 0x335e3e487da907b)) (q (w 0x336630a820f0ad9 0x5400580111075 0x2c441144cdb93d6 0xd3a66fc35319bb) (w 0x197437c4ce18f7a 0xd4c54586f98df6 0x338e36386ec8df7 0x2962672ca7d0df1))) (q (q (w 0x1a8c6394a59949a 0x2086410822899cf 0x7dc2a18b63044d 0x2f0c29f4ce98a5e) (w 0x17741e386d319d7 0xfc42af4ced8d12 0x1a8c297857d18e6 0xe0c2344c7383ee)) (q (w 0x30da678c0ef19df 0x1b1c3744b0b9616 0x2d545b281ec99e7 0x2c9c2f786e896cb) (w 0x177c5f74cf5849e 0x1c4c3574bef839a 0x30845de8b6499ef 0x1eac4144c21947e)))) (q (q (q (w 0x2d062588b4099f3 0x1dea5a4cb49069d 0x2c441a547418e82 0x28b400a8c8e99f7) (w 0x33f634f86f4991f 0x33fe4f0850511b5 0x23625b9ca5f16e5 0x1aaa680c9cd0a0a)) (q (w 0x1aaa681c7130b56 0x17f437c4d058e26 0x26d428288d49a0f 0x7dc410855e9a13) (w 0x20862be852f0d46 0x2a22685c11914f1 0x166c5ae4d0d8e1a 0x343e0f78cde96bb))) (q (q (w 0x15ba688c70d03f1 0x261a689c46b0cf2 0xe5c2334d158952 0x34663518c889a2f) (w 0x288400a80111069 0x1ecc52682f49a37 0x296634f8a589a3b 0xd525b0c5d916c1)) (q (w 0xa141094d1f9612 0xd9a690c56f0ad6 0x1ecc1a943678b96 0x2e72692ca591a47) (w 0x7dc66f4d2783ee 0x117c56a8bdc9a53 0x31bc173445f85de 0x31be144862495ab)))))) (q (q (q (q (q (w 0x3432695c1f9163a 0x3bc1784d2d9916 0x1adc21f83529a5f 0x34c621e8364887f) (w 0x1aba699c08b02e1 0x136c37d4d358e46 0xdb42ee853e9a6f 0x13c1c64d398d12)) (q (w 0x1a8c0fd82f29a77 0x34fe0fe82f69a7b 0x35060588029015d 0x15b26a1c4fb08c5) (w 0xe6a6a2c56b1602 0x11841cc4d478802 0x53a230c05f07fe 0x1adc5344d498186))) (q (q (w 0xa1c0504a698bfe 0x2e62143c18d0316 0x2e6634d85ff0d6e 0xd226a5c71b0d5d) (w 0x1aba1a2c3450496 0x5a404843498e2a 0x2c4131803107c2 0x1adc56840918156)) (q (w 0x144c55840ab8ba2 0x98e38e86e682d3 0x4aa1f0c5e70dcd 0x133c62c4513911e) (w 0x20643a384509563 0x1d1e36e88690fd6 0x2d3a3f5c5d116b5 0x1b6a568c6650cd6)))) (q (q (q (w 0x1fbc43584510cce 0x2d3e29f881d1036 0x20746a6c7ef08a1 0x2b4436d853f0cce) (w 0x15c1cd46db8d12 0x119423384ef103b 0x2a1e0848a869a9f 0x1ea6a8c0730861)) (q (w 0x10b421380110016 0x2ffe02a8bfe9aa7 0x194a6aac5e90aa1 0x1a443f54d578bd2) (w 0x174467586dc8fd7 0x43c2324ceb8d22 0x356e039812a9ab3 0x1c643574d5d81ca))) (q (q (w 0x43c56284669abf 0x358e20f863c9ac3 0xe6a39ac7350109 0x119c2328d6587fe) (w 0x4140944d67887a 0x15626b4c06d034a 0x1be21c2c601070a 0x35b626d8d6b8bfe)) (q (w 0x49a3a4c76f0e91 0x4a26b7c06301de 0x25126b8c06d021a 0x1b726b9c93b0b0a) (w 0x14c0954d759786 0x2d9c0f64d77824a 0x2840c74d7985d2 0x35ee35f86f68143))))) (q (q (q (q (w 0x35f62f581e50a95 0x35fe06f80e50fc1 0x152a6c0c3391755 0x16c43564d838a66) (w 0x4826c3c7131b0b 0x362e0728d8980e6 0x36362d385330a91 0x30e61638c39147d)) (q (w 0x35126c7c7191b09 0x25146c8c5a70a66 0x2ec634d8bb09b27 0x325629786891929) (w 0x2ec4170c2e10c65 0x29f437a4d958bfe 0x36660758c169b2f 0x366e29785770a81))) (q (q (w 0x36760dc81bb05e5 0x263a6cfc5330cfd 0x14926d0c98b08f2 0x2c2c4da4da38e36) (w 0x36926d3c7151b4b 0xc540ca8da70e0e 0x12640a884b7028e 0x369634588d5092a)) (q (w 0x148c039871f0861 0x3940d6812b0a4a 0x352c4d88da51162 0x263c24a83b7077a) (w 0x11e44c54da58922 0x4246d28da7932e 0x11940618357131e 0x2c3a6d2c495092e)))) (q (q (q (w 0x1cec22e4da980ee 0x11cc4c5473b89c2 0x36b66d289931b57 0x26c425b8d4d10c9) (w 0xd746d589970e36 0x255434988b106b2 0x3a407286af131e 0x36be6d28993019a)) (q (w 0x2d361a68b4d0de9 0x212c3da887510c6 0xd7c1ae82bd0f5e 0x35440954db18d6e) (w 0x298c4584d518a46 0x35440d381ad11aa 0x1c6c4da89b10d16 0x265a531c7150e3e))) (q (q (w 0x1abc5318d5188da 0x12541db83bd1b5e 0x36944c789930922 0x22c461588d494c7) (w 0x5040a289b51362 0x1abc1ab87150e36 0x263c4c9849914c6 0x12446d28dad132e)) (q (w 0x138443d4145892a 0xd741ad80f91752 0x69c292487b8d4a 0x265a6d2c71b14c7) (w 0x11f44c74da39b46 0x263c23e898a9b5b 0x36ce21685269b5f 0x22c46dac4b71615))))))) (q (q (q (q (q (q (w 0x26b26dbc191035a 0x5160a28db99b5e 0x26d26ddc6110e05 0x13bc5d04dbd89e2) (w 0x36fe0468a569743 0x37060d681a70291 0x3e41ae835b0e75 0x185c27a87088e77)) (q (w 0x5400583569b87 0xb6a6e3c4231b8b 0x4ec4584dc981b2 0xd7c1ad8c889b97) (w 0x371e2138dc69913 0xb9c0f382cb06ad 0x372c46a4dcd85da 0x373e2f986ec9b97))) (q (q (w 0x1a4c22887e9069d 0x1fa61ac835d01b2 0x1b0c425869f1369 0x37461af835d0d6a) (w 0x3940b880290245 0x13dc1eb800a9ba7 0x1c6c6d28dd58a56 0xebc2c6899a9baf)) (q (w 0x1f3c4d48c531316 0x109c1e98063005a 0x102c00581231ba2 0x14ac27b81870dce) (w 0xaf43498da51bae 0x131c194816112aa 0xc440a7814d0346 0x1c6c1ac89a306b6)))) (q (q (q (w 0x68c6ea8524830f 0x1bbc37586c7029e 0x61c38d89a3098e 0x1fa456a895498a7) (w 0x14a4212888d0336 0x2c0d3849d09ee 0x52418d86eb0986 0x61c62988b1029a)) (q (w 0x263c6d089970e36 0x26b40a2896f1346 0x4aa0c3c3571b5e 0x3ac194815d15b2) (w 0x3734520826882bb 0xca4075815d0342 0x189c18c814f029a 0x5761ab8145030e))) (q (q (w 0x207a0c3c4250a51 0xffc23342698f3e 0x268c00a831988ca 0x263a1abc0c30192) (w 0x1bac38d87e99b4e 0x60e0c181249483 0x130c1ef8d0d0a12 0x32405e84651482)) (q (w 0xd5e1ab83b30186 0x1c6c520cd51131d 0x130c5204ad58dd6 0x6746e54ad995aa) (w 0x13dc0c34c538332 0x6540cd88d5111a 0x1d8c0ab4d518322 0xaf434980d905b6))))) (q (q (q (q (w 0x263c6a882e712aa 0x265c38d84c71162 0x31c096849d1b56 0x2b6400a8ad5017a) (w 0xd5e4d183571326 0x364425879505b5 0xd7c1ae82bd0d26 0x1d8c17389548ec7)) (q (w 0x1cec46a4763931e 0x1d8c458813b0e77 0x31e05e80c70d3e 0x1bdc3478ba30a7d) (w 0x263c2e785f31336 0x15d400a84c30dde 0x119435584cf09de 0x268c38d80c71326))) (q (q (w 0x30c064835f06b2 0x338443e40c78d3e 0x133c458c6f70ec7 0x36ac34f899308ca) (w 0x324063899718a6 0x1ad436189b50186 0x69c52040c786ae 0xd5e06180bd024a)) (q (w 0x117426784d51b45 0xaf448087a90fea 0xca40ad816312aa 0xd5c46a814b01f2) (w 0xc441ae835b0d4a 0x2f40ad812486af 0x60c0a547f58186 0x30c0648465017a)))) (q (q (q (w 0xc441ab89930fea 0x5144b7815d018e 0xb6205ecdaf135a 0xaf40e88b3f04d2) (w 0x162464440c792aa 0x34741a741458d46 0x5760fb8b328297 0x1c1a0c1c9a31b8d)) (q (w 0x1ac218dc31b062a 0x1ef41a643578aea 0x26b41a487e88feb 0x29f42ac49559b5e) (w 0xd6c2ff8bd31483 0x1fd440f4ad586be 0x1a2449b8c97053e 0x2fcc358899b0b5e))) (q (q (w 0x1c7c4d48ad5133e 0x26d434f86b70d5e 0x26c43f4835712aa 0x25bc6d789ad017a) (w 0x266c3448c96817b 0x2b544cf8bf312ab 0x266a56cc9b10d6e 0x262a629cbf3012a)) (q (w 0x29045d84ce188de 0x1adc1af835b0bfe 0x354638f86ae9483 0x148a6d1c5a70d55) (w 0x1b4c0c8840b093a 0x210443583530c7a 0x207c40b881b0f7a 0x266c34485d1192e)))))) (q (q (q (q (q (w 0x10ec0a74da59362 0x118c02f84649b57 0x265c6e081289b8f 0x10ec02b898b08f2) (w 0x4340068dc708d2 0x1c7c2954dcb931e 0x4a44d480711aa6 0x5240088a41098a)) (q (w 0x370427984ef136a 0x43400689a309e2 0x29066d38495099e 0x26c46e5898f0aea) (w 0x13c452289b49aa7 0x11e440a899714be 0x16ac4d4898b192e 0x1a2c2ba8d53133e))) (q (q (w 0x26c46e584cf131e 0x369e23c89969aa7 0x354c2d38a41133d 0x26c42ba898f1b96) (w 0xb62520c0bd12de 0x2f3c0634d538f3e 0xd7c1ac814f0622 0x2f4002800d12de)) (q (w 0x1a3c4c585af126e 0x31e4c785a71336 0x262c06384f31b4d 0x43423440c7931e) (w 0x31e05e8397018e 0x31c24b84951b8d 0xe4c23440c7817a 0x446d3c117179f)))) (q (q (q (w 0x3426384c30292 0x5246e085248293 0x371c21d800d1346 0x52623c89970e36) (w 0x6641a94dc19316 0x357c4d4829f1b97 0x357c6b589a89b9b 0x133c6e68d091ba3)) (q (w 0x26d2684cd4b132e 0x37363578dd10e1a 0x1ef443c8d091b81 0x24dc6448829104e) (w 0x21e46e64c898aea 0x32446de89969a13 0x133c684882708f2 0x16d44cd857506b6))) (q (q (w 0x5242db89a91316 0x31c4cf8c891316 0x2f44b78a41131e 0x5266728558818f) (w 0x152a063c0c70d61 0xdfc2a64a418bce 0x342602e84669913 0x45c6e3831b1b55)) (q (w 0x265c60384f10e2a 0x267c4da83971b42 0x25bc06386a30d3e 0x149205ec0bd001a) (w 0x292431940c7835a 0x1a346d8431b8a7e 0x36ae0d185249493 0x2b526d8c46f131d))))) (q (q (q (q (w 0x26c44d486b70b02 0x1c5438d871f136a 0x37062db86aa9b7b 0x1c1a6d8cdb11325) (w 0x2cba637c70318de 0x262a6e6c8290f56 0x2c7a05ec0bd1b62 0x1a3416d4db183ee)) (q (w 0x19d46e34dd1857a 0x2f4c32b86a89bab 0x2f46dc4dd78d32 0x376615e82da817b) (w 0x60a6edc4270a45 0x214c35441838022 0xb2c21e80ca9bbb 0x14826efc10301c2))) (q (q (w 0x446e24de189e2 0x33ce2f38cf29b8b 0x60e21189a30305 0x193a4d1c9a31b89) (w 0x4345e74dc584fa 0x17ea6f1c4ef179f 0x13a45634de584de 0x13a427789a2958f)) (q (w 0x13ac364849a9bcf 0x13dc27689a29bd3 0x1a1c34c899089ef 0x205c2ba8ad89323) (w 0xa8c1a887b50d62 0x26d44d4888d0d3e 0x1c6c38f81910362 0x2b6629085230e2a)))) (q (q (q (w 0x21a42ba8819192d 0x267c5f98c370d62 0x26c438f8dbd1352 0x1abc1a489b50d3e) (w 0x26c43458ad9093a 0x262c56c84c3131e 0x325e237899295b3 0x262a6f5c5110d5d)) (q (w 0x293c629899f1b7a 0x26c435b8a4510ea 0x1c7c4d4869f099e 0xd244da8ad90d5e) (w 0x292256cc6af0e36 0x68c2914a498d3e 0x2b644b74c53898a 0x18ea56ccdaf135a))) (q (q (w 0x26b26f6c2a3083a 0x23526f7cdaf0d5e 0x379c4c9887b09ee 0x21ee13685fa89ef) (w 0x1adc4d4835715a9 0xa7c6d248d59362 0x15d42d385af126e 0x235456ac99f0d62)) (q (w 0x26a434f86b709ee 0x1c6c38f89b51362 0x25bc56c8def0e2a 0x371a27bcdaf135a) (w 0x146c3574ad98876 0x36f456a89a88a37 0x1a7c6db85250e3e 0x37a424d89b50d6a))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c36880bd12de 0x325a56acdaf135a 0x263c28d8ad50876 0x13dc6d789ad1316) (w 0x7bc2b9899e95ab 0x1e0c55f8229028a 0x1a41d787d50f9e 0x262c446859b0542)) (q (w 0x10941fd83f71352 0xd6c56a89a30306 0x13dc205896f06b2 0x267c5e0895495ab) (w 0x2afc114814503de 0x1f443e78783102e 0xa8403483af0faa 0x26a44c5888d0b36))) (q (q (w 0x268c0c1842507ee 0x1b44205835906b6 0x19e428d849a8fa3 0x1f4405e8ad50ce6) (w 0x25bc6d789ad09ee 0x19e42318c96817b 0x5140f7899f0ae6 0x1f3c3c18abf0452)) (q (w 0xa8403483af0faa 0xfdc4d4898b111a 0x268c0c1842507f6 0xd641ad84bd131e) (w 0x1c6c35585750816 0x15cc33989388937 0x5140f7899f1782 0x1f3c3c18abf0452)))) (q (q (q (w 0xa8403483af0faa 0xfdc4d4898b111a 0x268c0c1842507f6 0x1c6c205835906b6) (w 0x191c0d88430828b 0x5141de86c50dce 0x1aac2ba849b0a4a 0x26c438d84f712de)) (q (w 0x2f66d789ad017a 0x13ac276873b1369 0xfe44c989a30d4a 0x13dc4b780bd1bce) (w 0x51638f8dc0817b 0x1ac20c1cdaf135a 0x23544cf82a18b5e 0x1c5438d89b50d3e))) (q (q (w 0x26b44b781831bde 0x2f605e89371b5e 0x36920c1c9551361 0x267c6c6899b0b1a) (w 0x1a7c35b82a31b7a 0x1c6c28a89b51362 0x26a44468def0e2a 0x109c1eb84291316)) (q (w 0x25bc27b80bd07a6 0x2f63f48daf135a 0x126e0e8869105b1 0x1ac2276c29f0c75) (w 0x1a246ba44f78b6a 0xca454a451b8ba2 0x1f3e3458b0a8e77 0xd3a2ddc21b0b75))))) (q (q (q (q (w 0xe6c23147d1833a 0x1fa60cc834e8fab 0x26b2446c43b08c9 0x262c35888d59b5a) (w 0x25be0d6812492ab 0x64437f8c251369 0x15c0308129060e 0x119426783ff0736)) (q (w 0x43c4cf893708ce 0x1a6c0a443ff817a 0x1bfc26789b50bfe 0x19f45e8830308d2) (w 0x264c08783ff17ba 0x26a44cf898f19c2 0x16c42da8bf30d5e 0x2f41af88ff06b6))) (q (q (w 0x262c46a89550aea 0xd6e38686ae8293 0x4a21ffc7190d59 0x1546108469030a) (w 0x16e410a871317a2 0xbf614082fd021e 0x60c40d886b0129 0x15d44da89a90d6e)) (q (w 0x1abc35883490e3e 0x352c4d881491336 0x8aa0a4cda1132e 0x5246dc4183853a) (w 0x235610583048293 0x25560178039024d 0x266e02a80571ac1 0x1ac24cfc3b70a11)))) (q (q (q (w 0x16ac1ff49a38b6e 0x26d627a8cd09353 0x277a56ac33d0611 0x272c4f88bc188de) (w 0x2c00a8806984b 0x201a64bc9d90022 0x34c2668c0e101d2 0x33862348465072e)) (q (w 0x34c606f80e5100d 0x3686262808b02d9 0xec26d2c5b10d61 0x7a26d6c3d1090e) (w 0x9dc0ff4daf8076 0xe126dbc5590abe 0x66444043858b02 0x195417a4db9833e))) (q (q (w 0xc8c6714dbd8cb6 0x36c3994ce3849e 0x10ec5634de781a6 0xc540a64ac7897a) (w 0x16142cb8a169bdf 0x37ce5558b769be3 0x1b9c136830f049d 0x2c68d4df58dd6)) (q (w 0x1ccc6d64d1b9442 0x1b5c16d86d50042 0x10ec6a14df785b2 0x37e66f7818a9a87) (w 0x2d9a570c6b715c1 0x43c2344dfb81d2 0x37fe12d86dc9bfb 0x380614584070c49)))))) (q (q (q (q (q (w 0x293c5518dff05b1 0x90c125832e9bff 0x6dc0dd82d89c07 0x232c59e88f69c0b) (w 0x6ec0dc8109021e 0x24740da8b369c0f 0x1a345748e049c13 0x2cf447b8e0911e6)) (q (w 0x1bc40dd81b90332 0x23cc58b88a695d3 0x6ec0928e090342 0x1a2c4834b17836e) (w 0x242c23284330f5e 0x1e8c58f84cf09a6 0x2c5c47b869f165e 0x1bc40de81bb0372))) (q (q (w 0x1ebe57488cb0d6e 0x23ba574c4731205 0xa8c14f888300f2 0x1dc6b387dc962f) (w 0x88259ec5af00e2 0x2cf659e88ef19f6 0x6440db81b90d62 0x49c58b8063024a)) (q (w 0x2ba44854e09819a 0x1c644918e091c17 0x1ebe06687af1256 0x1ac45748b3d1215) (w 0x6dc0dc81250322 0x248c58b8063019a 0x49c3d7892f0e26 0x2fcc48b47af819a)))) (q (q (q (w 0x21f404a8bd31226 0x2c5c0c88c2d10de 0x24bc35b8127024a 0x1c6c38a89231256) (w 0x3343d7890f0e3e 0x6e457e8b2e8f5f 0x2bf638a892f0376 0x31140cb80731105)) (q (w 0x40448588cb0fba 0x2bf447b810f020e 0x2bf60298715125e 0x232c0838b1f11ed) (w 0x23bc3c08220967b 0x1a9417b80770f4e 0x3fc47b890b0fba 0x6ec0dc81070212))) (q (q (w 0x14c03180ef036e 0x1dc66f88ee8443 0x2ba448581030fba 0x243c0cc86b10aea) (w 0x14c03181b915fa 0x23da57ec2211196 0x3494704c90b021e 0x243c26d819915d2)) (q (w 0x24ac386871b125e 0x3bc11088cb15fa 0x6643b18c0e8443 0x2cf4703890b0d6e) (w 0x1adc703890b09a6 0x1c4c495890f125e 0x2c5c49187190e3e 0x8860dd81b90442))))) (q (q (q (q (w 0x4aa57ec68d1c09 0x242c574890f034e 0xbc2574c2210212 0x6440dc8b1795ae) (w 0x240c61d8916967b 0x31ea607c1b90b5e 0x23bc14f83531622 0x248c2ba84db181e)) (q (w 0x1c64358892f121e 0x143a607c70d0e36 0x229c25886dd0c62 0x135415188830356) (w 0x1c54389890f1246 0x21bc5d48355125e 0x1e7c52f880d0f6a 0x1a343ca879d1546))) (q (q (w 0x242c607892b15fa 0x64459e88f7021e 0x2ba446582210256 0x2c0c47b44d581de) (w 0x664607890b021e 0x1c3438d892f121e 0x2ba446581bb0372 0x43c58b88f68c63)) (q (w 0x2dd257ec0ef0372 0x2b5e0c881b915ae 0x77c48984ad11dd 0x40459687dd03ce) (w 0x23ec56b88f70216 0x2ea23eec1911236 0x248c389892f0ec6 0x232c57e890b0fba)))) (q (q (q (w 0x24ac26a88f315d2 0x382226ac1910c62 0x220c1518af3188a 0x6c4491892f114e) (w 0x243c38f8715035a 0x6ec0dc819109aa 0x24ac57488cb01de 0x1ebc110812b0c62)) (q (w 0x11e44834221819a 0x352c26ac90f1206 0x1ebe2ff89168c63 0x6e435083870abd) (w 0x317422f47dd837a 0x119467080e117a2 0x1bfc5b38dfb08d2 0x6d40878a3f1862))) (q (q (w 0x382c35782c7123a 0x6d41a4890e836b 0x17fc6cb855a836b 0x229e0de81b91107) (w 0x174463d8b631925 0x23bc489829f0d12 0x232e2ba85af0b4e 0x232c48b869b1105)) (q (w 0x1abc2ba871f1246 0x1adc0de81b90d62 0x18c449581b5125e 0x229e34d88a69107) (w 0x205c2a1836f120d 0x28fa47dc1bd036e 0x1abc0878d6105fa 0x1f742af890b0706))))))) (q (q (q (q (q (q (w 0x240c34488fb1046 0x248c2db85b11226 0x6f40dc8575114e 0x1a6c318892b0d6e) (w 0x1ac40da892f122e 0x1ac42d58d3485fb 0x18c40da888305fa 0x17445f68c92836b)) (q (w 0x43c23342fd9226 0x1f7623e89028c63 0x13c46fe4883920e 0x242e1b78542914f) (w 0x156a48dc1bd036e 0x2f6248ec6a919a6 0x6c40584ad7841e 0x220c4934ae9885a))) (q (q (w 0x249a0dac1b51107 0x1f7648387dd1a96 0xdfa493ca4d1bb9 0x7945b74af383ce) (w 0x2c5e672855a95fb 0x241a26ac7dd09a9 0x2fcc2ba82fd0952 0x1c4c48789230d62)) (q (w 0x195426a892b0e2a 0x245c34f892f0cba 0xbf60da88f70d46 0x1f762d588cb1245) (w 0x1a8c48b82fd0d56 0x135449581b511ee 0x232e3d286f485fb 0x6ec0dc86b7165e)))) (q (q (q (w 0x135449581b511ee 0x2cf62db8d04922f 0x11aa5b1c3db06fd 0x36725ecc70b0cea) (w 0x17442a0881f0f56 0x6dc2da89130d12 0x24ac0da88f7037a 0x1ac41ab82fd09aa)) (q (w 0x1dec5268d9c837b 0x6f4477829f18f6 0xd5c17e81b511ee 0x6f467b8922837b) (w 0x240c34488fa837b 0x1c8c2ba85b11226 0x135449586af0d62 0x24bc59787a30a16))) (q (q (w 0x6ec0da88f7037a 0x1ebc49141b58372 0x1abc358871f0fba 0x24bc48b81b5121e) (w 0xbf426a892b037a 0x2c6430741b59106 0x15b420083988373 0xbf62cc86a8837b)) (q (w 0x244a26ac6111a89 0xb72307c9031236 0x1a4c0db81bb0442 0x3812110c1b511e6) (w 0xfe429547af8d26 0x13562d584d48fbb 0x1aac2ba85b10c1d 0x23cc349879b1036))))) (q (q (q (q (w 0x6dc0dd82d9036a 0x6de0da88f30d26 0x6ee35b886f0dad 0x243c497879f0952) (w 0x1c7c38982211256 0x23cc34981b70e32 0x240a0dbc907036a 0x248c14f8c7b0b36)) (q (w 0x6de3cd8781036e 0x1a4c2ba85b50c1d 0x1ac40da88f3120e 0x1e6c40d81b711de) (w 0x8862678cca836f 0x6d447987af120d 0x13c429241b5836e 0x183e01d837e836f))) (q (q (w 0x1ebe2f684270ca5 0x23be0d8842d0a51 0xed2479c57f0d51 0x6d444148f79336) (w 0x220e53e8bb0836b 0x3792298c35f0a61 0x1c5c63148fb87c6 0x241e0d78da09207)) (q (w 0x3242487c5bf1b59 0x1a9448049138aee 0x245e2c6899c9203 0x34b248dc00d1acd) (w 0x1a3457049238d86 0x17962df85e49257 0x33b2497c19d1681 0x1964568499d8792)))) (q (q (q (w 0x2b860cc8d3695a3 0x26625a0c57f1bad 0x1a645294bed8d2a 0x30ee34a8aba981f) (w 0x33a25adc68916b5 0x94c6604c5d8afa 0x2d8614d8b6098c7 0x244a63dc57d19cd)) (q (w 0x1c3449149138d36 0x318e3448c629247 0x150a58bc69b162d 0x324629781d10d22) (w 0x35ca39dc4c70e75 0xaf46a94c9397ee 0x32c43a082229983 0x1d060fb86a30afa))) (q (q (w 0x8c65780b70e61 0x293416e854305ee 0x1df43bd8aa3102e 0xbbc05e82bd0d22) (w 0x15f40e886a30a5e 0x19c2658c1b503ee 0x1cc41bc86b9086e 0xe841e7862d0bc6)) (q (w 0x150c2a089a7003e 0x88c0218cc1103e 0x1f144188cb1044e 0x2f4348878d0e5e) (w 0x15f42af8c7305de 0x1d0429786a303ee 0x31ec2e081d1057a 0x10e4338401f836a)))))) (q (q (q (q (q (w 0x2c8433844398d82 0x32943e186bb06f2 0xde60da83cf0fb6 0x19c4392843518e1) (w 0x7c1bc86c10872 0xe841e7862d04ae 0x330440f85430a82 0x31cc17780bd0d22)) (q (w 0x10c1118c7b0b82 0x7dc2be855f044e 0x7e0da852f0d46 0x36ca021c7111639) (w 0xf6430742278e2e 0xb74134854286f3 0x2cc42ad43a18d22 0x178e1c385588873))) (q (q (w 0x282466246c18a5e 0x1f0e361867e8e83 0x1f162f783270ddd 0x20b24d3c4f111dd) (w 0x3b2590c10d0206 0x14fa598c00d000a 0x3a46ad4c718ba6 0x40c070812498e7)) (q (w 0x1a5434c89889963 0x282c2c889c6998b 0x187c3854ccb975a 0x2cae595809499a7) (w 0x2bda672cd751b35 0x1f742924af7857a 0x339e3868b1c8fbb 0x11aa674c4c70dd9)))) (q (q (q (w 0x13142934ced89e2 0x9dc31d4d25884e 0x34741a64d2d84e6 0x1a7c69bc2bd1a3b) (w 0xbcc02580fc9aa7 0x1842344d6785ea 0x15c2344d7380ba 0x29c4354405380a6)) (q (w 0x13cc0888ce094e3 0x1be26bac013000e 0x17543b24bb5976a 0x6d42a18541079e) (w 0x36763fa886e879f 0x368621484250015 0x2eca049c1b50125 0x6d46014bb3836a))) (q (q (w 0x2f5e0da8bd69807 0x7ca442c1b51109 0x6d439241f3836a 0xe0da80028e4b) (w 0x1cca394c1b50e51 0x6d43954733836a 0x1cc60da87308e57 0x1e3a3c6c1b50f19)) (q (w 0x6d43c4478f836a 0x1cbe0da872e8f13 0x90239bc1b50e6d 0x6d43b24241836a) (w 0x36b60da8df68ecb 0x2dc20dac1b51bcd 0x11e44e44b718cc6 0x28126ebc9dd1b67))))) (q (q (q (q (w 0x143a6eec5af0b6a 0x35b450d4de5895e 0x1c646e04de79462 0x37c07289ae9b83) (w 0x2dc40cc8b429bef 0x381626d86f70cae 0x381e39887790401 0x1cca704ca3d1bad)) (q (w 0x33c0bd817d008a 0x5f2705c0d502a6 0x4e4706c17b008a 0x11ec49e4e0f836a) (w 0x36446d28de69c23 0x379e26d86f90bfa 0x34d2709c7310f19 0x283c0e8894f1346))) (q (q (w 0x379e28586f11bce 0x1ac46af85b51415 0x106c6f24e15960e 0x1ffc04b81390906) (w 0x1ccc3a5875b0fb6 0x1f643fe441b8e56 0x1f6a3adc4830b46 0x106420a84830fae)) (q (w 0x37766ee86b08fff 0x364e6ee8d931285 0x2e605b80b902f5 0x37409c87590e9d) (w 0x7540e48e148eb3 0x1e1c39784151bbb 0x1bdc35f84d10b82 0x6640bf83f504f2)))) (q (q (q (w 0x364a6f2c4db0df2 0x2ecc2af81d50392 0xeac20883a3008e 0x17042fe84830836) (w 0x11e1fa82790d4e 0x1d2c3ed8417012d 0x11c22e80490e56 0x54c2878de50fee)) (q (w 0x5fc13c83f50eb2 0x19942e0866102f6 0x2e455f87f10042 0x13443b48de70332) (w 0x290c37b86bf0df2 0x168c6db404789b6 0x1e2430681d50392 0x8a2024c8390b82))) (q (q (w 0x1dac04bc1db0b3e 0x168429f417b9056 0x9dc0bd841b83a2 0x12411e860b04ea) (w 0x1f6c1e5841700d6 0x17041f68cb51586 0x12641587c10e86 0x1f6c0bdc3f502f9)) (q (w 0x12428784af02a6 0x1cac39887330ef2 0x2404239845901ee 0x134437c85c116e2) (w 0x1bdc35f86650cae 0x66405c874f01ba 0xec2024c02109b6 0x12bc0a98e0b02f6)))))))) (q (q (q (q (q (q (q (w 0x14fc6c9417b8b82 0x8f413a8ca519be 0x20dc657804b0c1a 0xeb43ed878b0e56) (w 0x1ffc1d58411074e 0x120c0bd850f07da 0x1d3c3fb80dd0092 0x199432b85c10bfa)) (q (w 0x134437b80210d4e 0x66405c86f91486 0x106c04b404989b6 0x25e11e860b04ea) (w 0x7540e4875b195d 0x1f6404b87890c1a 0x1fe43fe87d70eda 0xf2c20883c70906))) (q (q (w 0x143c1f687ff0f0e 0x1140be875902a6 0x1c9407b804b0082 0x170402380490f8e) (w 0x8435386650cae 0x29340cc80b9157e 0x1afc37c84d10ed2 0x5fa022c4db0dee)) (q (w 0x9dc13c80970082 0x1d743b887d90482 0x1062e08e0d0272 0x1d1413b806b012d) (w 0x1ca43c48773105e 0x3774020872b0e62 0x136c20a83cb082e 0x383a020c6a70b82)))) (q (q (q (w 0xfb402083b10ebe 0x112c22680d90a1e 0x17046f3804508f2 0x1afc01086650cae) (w 0x1be452184d10dee 0x136c0cc87690172 0x205c3bf880d0292 0x1ecc3da87b70f76)) (q (w 0x38247028199069e 0x195c5b8819915da 0x2702020c4db0dee 0x11e4ea804588f2) (w 0x1a6c34a8dd70542 0x11e44ea40498082 0x25e23c89be80d7 0x364458381d115c9))) (q (q (w 0x375c0248aed008e 0x10432a869b0d2a 0x136c37c8b710bfa 0x1e411840418332) (w 0x2e60f78c868093 0x1060cc87630081 0x14bc2ff8577162d 0x76c398877281ef)) (q (w 0x54e03c81288273 0x1ddc0ff417b8356 0x10645da417d8f12 0x90620c863a82ff) (w 0x213a13cc4d30df1 0x27ec00a800b0022 0xf1e39983b08757 0x2cca1e5c66d0ab5))))) (q (q (q (q (w 0xfb60fd860b1196 0xfd621e811308c9 0xaf416ec1d105b9 0x105e33b86e68823) (w 0x106e34a86971439 0x120e137826d02e1 0x53606484970299 0x167e08680530245)) (q (w 0x1686670839b08d1 0xb6416d80210271 0x90c125832c8273 0x195613a860c8b47) (w 0xc1c4ca82031671 0x12dc06c8b7e8cc3 0x305a37bca4f1546 0x2aac385474381d2))) (q (q (w 0xf7c1eb85228e8b 0x23e137808e87bf 0x1d2e17a8a8f1475 0x273a3acc6931b91) (w 0x1d6e4d089bb08fa 0x4aa1e3c36b078d 0x1d761bf802f0072 0x1bd4111877f10ed)) (q (w 0x1a7c2ff858303ee 0x7bc2b9475f8d6e 0x1db60e8822a8ec7 0x4aa3b8c10f0609) (w 0x2d3a3b9c1290176 0x1de634984b70ba2 0x2aa3c3c6b714a1 0x13745eb47c18bfe)))) (q (q (q (w 0x153a3e3c6f51486 0x88c0e387d78eba 0x160c2e585c70772 0x15823ecc9491442) (w 0x17643b2456199de 0x1ff60e882d68fef 0xaf41158b0d05b1 0x15223ffc69103a2)) (q (w 0xe62415c54b1b5e 0x11f44ec482f8216 0x1745f04839938a 0x24060ca8c3a9197) (w 0x4a241cc8391449 0x1eac5b94a25821e 0x1192528c85d10a6 0x41c5364ac3958a))) (q (q (w 0x116e22d82f0961b 0x1f0259cca7f0699 0x6d448747c18aee 0x30dc0fe8609121f) (w 0x1bd462c82db0daa 0x297c5518a4f1666 0xd343d987b5149a 0x1adc349869b057a)) (q (w 0xba40738330969f 0x32b45974b7385ca 0x21743d5869b03ee 0x1f325bfc853157e) (w 0x1cce1f8838d0e66 0x21223e6c36f1921 0x1a0c3544bb5985a 0x2f8623789d897af)))))) (q (q (q (q (q (w 0x2c7a616c10908d1 0x2944354865b0cae 0xd32652c4cf190f 0x20740914cad851e) (w 0x1eac22d481d88ce 0x1a6c42e8b7f14a2 0x184684445b83ee 0x32d6030839a94a3)) (q (w 0x2bea677c6030ec9 0x34265268afb853e 0x4e26c9c6b70da9 0x57416d82f5016e) (w 0x2d2c04a81fd057a 0x1eac35b868d166a 0x21d4527887d0f3e 0x1a6c3c34daf8f0e))) (q (q (w 0x372665a8ac29b6f 0x1194234806117b9 0x25c44114bdd9586 0x11e44ec48238d6e) (w 0x1c544ecc9fb12e3 0x27626eec6af138a 0x379635789c50e36 0x211429f839d0c65)) (q (w 0x1e1c43a8879102e 0x1a242e888231226 0x1a6c2ff8de51452 0x28842978ddd145a) (w 0x16dc50a8a09138a 0x15d44a485af0b6a 0x1c7c4ec49498d62 0x276651089c50d5e)))) (q (q (q (w 0x2712510c4cf1ae5 0x174c3b2497192e2 0x2a2c5d84de58baa 0x352c51486b706aa) (w 0x276414f8349145a 0x28544a4897113f6 0x38166ce80949bcf 0x28244a489d9053e)) (q (w 0x382e3fa887c9413 0x377451686b71411 0x4245f88ce09413 0x2f844f54e0d834e) (w 0x352c5048a2893d7 0x1f62504c97113f6 0x1ec23ecc21b03ee 0x246c0948bf11336))) (q (q (w 0x1e0c3ec8981021e 0x379c5d8819110fa 0x25244ec829f0c56 0x282435885a7142a) (w 0x27ec6a58a290d6e 0x1ec66ee8a2d12e2 0x10fc0e381910fad 0x172c2e383b90ebe)) (q (w 0x37246fe43b9853e 0x133c1dc8981021e 0x25244ec83bf0f62 0x169c50a8ddd145a) (w 0x352c51486b11412 0x27144f5897113f6 0xefe588822a8773 0x1e1a2e3c69b1b5d))))) (q (q (q (q (w 0xe6a2e5c69b1c16 0x71c2a7475f80b6 0x1ec639788308f0f 0x150a0f9c1f30abd) (w 0x1caa2a1c1d306ee 0x1f663c487d783ea 0xd32418c29f0c79 0x1aec36a4949853e)) (q (w 0x2606303878892e3 0x2ec24e2c05f0731 0x29c452149d98d6e 0xd324f5c6810d2a) (w 0x1cdc3ba49fb8536 0xf261e4863c8eeb 0x63a100c7750401 0x2f945e94775971e))) (q (q (w 0x1aa43fa885c9413 0xee61dc8838942b 0x156a41cc29d0699 0x3ec3954a298cca) (w 0xd3410e8b3281f7 0x359c0018754843b 0x1d560e88cc08007 0x1e32516c0db0e55)) (q (w 0x18ea588c7ad039a 0x7e21f5c3f307d6 0x200c25d4bb18e22 0x128c65044bb8f22) (w 0x1cea3c8c7db0f12 0x18cc50f473b8e3a 0x2f86151863c9007 0x30c25f2cc4f11bd)))) (q (q (q (w 0xee416383050382 0x3306161878c989f 0x15c2554c0e71551 0x2f944bc4d079a0e) (w 0x36be14f8c7897cb 0x330a6e4c2110add 0x841154cc38036 0xb1c182401b8036)) (q (w 0x69c0d888809bbb 0x382e0e482d69bcf 0x1e22707c6070df1 0x1f6a14cc2990526) (w 0x22f270ac4b30946 0x22d270bc9f5098e 0x229270cc9bd098e 0xf441e44e1b834e))) (q (q (w 0xf261f584870976 0x38760e181c10601 0x260a70fc2bf1095 0x1522710c9790e3a) (w 0x3cc63f4e238b4a 0x38962fa81e898ff 0x93a711c5331c45 0xee4430424f8772)) (q (w 0xc8e1dc832290c3 0x2c925afc3b916bd 0xee43674b258772 0x2aae1dc8aaa8d9f) (w 0x3152593c3b9164d 0xee459b4c558772 0x30661dc8c18966f 0x2652618c3b91861))))))) (q (q (q (q (q (q (w 0xee400549958772 0x461dc80108017 0x33d200ac3b90029 0xee46fa4cf58772) (w 0x37ce1dc8df29beb 0x3682671c3b919c5 0xee43a24da18772 0xee61dc86608e8b)) (q (w 0x198635d82c31095 0x2f964af8be51405 0x211a713c00b10a1 0x13b2714c00b002a) (w 0x544094e2b8bfe 0x38be33987029c5b 0x389e00a80111c4d 0x38c600580150fc1))) (q (q (w 0x93a719c52f0a81 0xb244d54e35867e 0x38e66fc818e9c6f 0x38b271dc0870079) (w 0xd32716c00b0022 0x38f616c813904a6 0x38fe0e181bf05d1 0x63a720c33f03f1)) (q (w 0xcfc6694e439c02 0x2acc70d88ba99a7 0x6840d2887e9567 0x22940d588809c37) (w 0x1e40954e1b9c36 0x15162e885449c8b 0x213a723c7110a49 0x2d52724c0df01ca)))) (q (q (q (w 0xccc1274e4b83c2 0x2aac1dc43338672 0x5400880168773 0x99c3774e4d8016) (w 0x6b40d8887e9c9f 0x38c60088e309ca3 0x2322714c0111c51 0x180c31d4e538956)) (q (w 0xc7618e824e9cab 0x1bd21b8c371078d 0x19945e943c78c0e 0x396612d82d89caf) (w 0x195637a86550699 0x396e38e84230a4d 0x397608381a70249 0x6f62d781bd0add))) (q (q (w 0x204a72fcaa10ad9 0x398608581011a96 0x272253bc70d14ed 0x1ddc3c84e6388e2) (w 0xa6c4ce8a4f03fe 0x2e646ca887504e6 0x11541c4838b13b2 0x17fc4118913183e)) (q (w 0x30944e686b70e5a 0x1a842978d4b0692 0x26fc4e089bd138e 0x1ac42db85af0b6a) (w 0xbbc10d84531cc6 0x7fe0a4846f08da 0x1dde35885b5137d 0x1a3c238846f1392))))) (q (q (q (q (w 0x18542b641ff83fe 0x398e25f88a88f23 0x399621284291151 0x1c74733c42d0a55) (w 0x186e30d864e9cd3 0x2fd2735c71d07c1 0x9f40c74bf58652 0x39be1ec837e9cdb)) (q (w 0x2722738c2a31885 0x39d62388e7388de 0x39061768e41164d 0x204a73bc0ff108d) (w 0x17ea73cc07700e2 0x39ee2a6854b07b6 0x39f60738b5f05d9 0xc8471f8e411355))) (q (q (w 0x1ef442449ab85da 0x39fe41f8dec9c83 0xa8c0f780491121 0x208c0558c1f051e) (w 0x1ac42d789c10bfe 0x5144e38349139a 0x205452f8bd28157 0x1ac42d789c11b36)) (q (w 0x5144e38349139a 0x26fc39680ab038e 0xd244e686b7028a 0x25cc34586a509ee) (w 0x11b42298c25137a 0x352c4de40ab88de 0x11b423780ab1d03 0x2d8a055ce7503fe)))) (q (q (q (w 0x7fe2a6854b0072 0x2d8e17a86690de9 0x156a741c7ab14be 0x1fda742c60303f6) (w 0x131400a47f78bae 0x11bc4ac4e87897e 0x3a2e311870a9d13 0x36aa746c37f1649)) (q (w 0x2afc5374e8f898e 0x3a4e6dd8a189d23 0x398a74ac61d0085 0xd245194e63898a) (w 0x112c36b4e9793fa 0xe1c4894e9985b6 0x63c700870a9d37 0x1ef43cf8e3c9c03))) (q (q (w 0x6d429886709d3b 0x14c60828e76836b 0xd8a338cd97183d 0x9ec10c4e7797a2) (w 0x3a8611d82371d3f 0x12dc3ac87990db9 0x128c3b24ea38d26 0x1ec42f04ea58966)) (q (w 0x30dc5308b9a8f63 0x3a9e19c83089737 0x1d62754c4270a55 0x13e46d54eab9546) (w 0x3aae75587a29b57 0x2e4a756c41f0c75 0x1cfc1a64eaf833e 0x3ac60cf83548e7f)))))) (q (q (q (q (q (w 0x3ace25e84c31151 0x2a226b1c2a31ac5 0x352c4fb4eb58bea 0x3ae606c88c89d6f) (w 0x1b0c382840503f1 0xd661ac83709d77 0x31521b8c285060d 0x7e419f8b271d6a)) (q (w 0x178e35085e283f3 0x31562a48e250a99 0x285a712c05d0add 0x7a75ac9450b32) (w 0x205c3c088270a86 0x14bc34787a30f4e 0x300a75ec2bd03a2 0x15ba601c1590102))) (q (q (w 0x444004e5f9cbe 0x57275fc0150016 0x38ca75ec57d1d7a 0x2dc2719c81b0afa) (w 0x18fc6f94ec19516 0xafc0f9463f8bde 0x38d2160c66d0582 0x33641274337866e)) (q (w 0x360a66cc6730d8e 0x9bc0b54d838b4a 0x2dde3128b7684df 0x2cca6f9c1070251) (w 0x7c454b87a18f42 0x219c3da834c9c6b 0x17cc26486e69d87 0x24e61eb89389d8b)))) (q (q (q (w 0x2dda763c1ad0a55 0xc3c1964b779d76 0x24e649c86e69d93 0x3152753c20f1d4d) (w 0x3b2e0028c5586fe 0x2dbe2fa8e4f16dd 0x33ba727c2bd0eb1 0x390c5bc4cef8c02)) (q (w 0x2db25bcc33d020e 0x3b045a14b6d81ca 0x125624a814e9c87 0x32606484970881) (w 0x297c5518b7105b5 0x125e1a687b30f6a 0xb6a032c0650451 0x26ba760c2bd1672))) (q (q (w 0xf8c0474ecd80da 0x1d0e1638742811f 0x26d2298c1070a61 0x15f464849b58e22) (w 0x269e38b89a69923 0x31fa3d7c71d0f5d 0x16646d74c7f8d4a 0x3b3e34f87f29b5f)) (q (w 0xbf26ecc6871bb1 0x1a8436042fd8d02 0x1f0634d87c08d83 0x5723e6c5950f99) (w 0x1a3c2a1415d8d46 0x151634485448a87 0x2e22768c68d0db9 0x1a8c7424b898d12))))) (q (q (q (q (w 0x18fe322863e9d0b 0x1bda322c68d1bfd 0x1a7c1f646f78d1a 0x37fe2798e0c87db) (w 0x1fda706c2c71c6d 0x16fc6f247f78b7e 0x33be2e08cee9bcb 0x1de271bce3f166d)) (q (w 0x74400f477981b2 0xf2663c83c8803f 0xbca1e7cca9079d 0x1a346d64c798d46) (w 0x36b6194880e9953 0x7e2360c57b0d81 0x6ac09541f989f2 0x30f60c88c3c9da7))) (q (q (w 0x2c5c43e866d16ad 0x2f6a5abc5ff1ad6 0x15aa76ac5cf0cb2 0x162450b4ed787ee) (w 0x10947184ed98b36 0x38ce719879a9db7 0x3b763ca8a4d02b9 0x11bc7404edf8eb2)) (q (w 0x11b45d34e8188da 0x2afc3c0801e974f 0xbcc67c855e9dc3 0x322e6458a889dc7) (w 0x1ee2772c5830445 0x632053c0a70e9a 0x37dc092413d827a 0x390e721834e9dcf)))) (q (q (q (w 0x39ca774c6bd0ec9 0xcfc7454e819d02 0x18746a24e8b8a0e 0x25626a2c5330b4e) (w 0x25b2775c8b501b2 0x36445e4eed9d72 0x39b41a14eef92c2 0x3bc644781269cdb)) (q (w 0x252a779cde50a7d 0xdfa77ac57f0b0e 0x11c47404ef787a6 0x2c9c642824e9d03) (w 0x16442bc89c0990b 0x26fc2c28a049df3 0x19cc3754ef99df2 0x3bf60778ece9df7))) (q (q (w 0x3bfe4e3857f1381 0x3c060e181c10609 0x3c0e38e870f1405 0x22da13ec27d049d) (w 0xafc16d4f05898e 0x3c262128c969e0f 0x3b0216ec69105b9 0x163c4df4f0b8536)) (q (w 0x525aecb5d138e 0x1d3c06e41418282 0x2602392c1490e4a 0x104c31e863b0bb6) (w 0x221a14cc7db0532 0x255a2edc29f0546 0x10c4291474f977a 0x26062138e2892af)))))))))) (q (q (q (q (q (q (w 0x126a41ec78f1079 0xaf424d4e299672 0x17bc130864e9e1b 0x90c12383408bdf) (w 0x3c463cf849a9e1f 0x13560e284d51231 0x36ea134c26905ad 0x11dc4e64f1389d6)) (q (w 0x3c5e0fb8b809e2b 0x15aa6f8cdf11dfd 0x160c4e04eff87f6 0x251276cced9138e) (w 0x3b644a5893b0b02 0x20a43cf8f0c9e33 0x3c4678888289e37 0x321274ac4f51d29))) (q (q (w 0x1a40c147c58f8a 0x62618881888307 0x287a155c2ab049d 0x12442f4c859b5e) (w 0x2400781bf0382 0x3cc07d4daf8026 0x16fc2e0880281e7 0x200e2cb89cc81f7)) (q (w 0x3c764c1859712e5 0x3c7e1eb83d30a91 0x164445e442f885e 0x200e4018a329e43) (w 0x3c8e45a85971185 0x3c9650e85851399 0x2fb2793c45b0d51 0x6c42914f298d06)))) (q (q (q (w 0x138407c8a589e57 0x297c72b85e29e5b 0x26f22f1c5ff157e 0x48a72bc9f50b22) (w 0x92c3e24f2f97fe 0x2dc3924f31849a 0x3c5e78d8f169e67 0x3c6e0ce819f10fd)) (q (w 0x6741aa8a7f0935 0xd341d483be94ff 0xefe0e885951d86 0x2b7a393c8670e4d) (w 0x10043124ec38322 0x287c20c80fa8c4b 0x2d9c0878c3081f7 0x247e4f482c7123e))) (q (q (w 0x287c51388fd140d 0x3cd6681835b17e6 0x3cde4eb847d1385 0x37ec07082110fbd) (w 0xb1c48f8ddd189e 0xa844a38f3512ca 0x288c50989e9021e 0x247e515897f1e6e)) (q (w 0x3cd64e1847913ad 0x6b43de8a3b1181 0x1a5c2b18bf11052 0x288c0f788e50fbe) (w 0xd245618d0b17a2 0xe0c1fa85c30b82 0x308c33e84f1114e 0x1aa22b1c97f021e))))) (q (q (q (q (w 0x158c4fc47df90ae 0x247c51589e91e6a 0x9ac31f85f88ac7 0x2d5468689230a8e) (w 0x29ca2a3c6ad1832 0x293c31fc5bf0b8a 0x15d407d89c290af 0x2b0c26786f881f7)) (q (w 0x284c2b384689183 0x171437c8bd3099e 0x20fc52f88c10b82 0x27e43588a1f01f6) (w 0x43c2e08d4b1abe 0x33341b789d681f7 0x2fcc50389c30d12 0x170c2ba8b171426))) (q (q (w 0x170437c8875102e 0x3ec51381ef0d62 0x1a6c6cb855c91cb 0x1ac42ba85671426) (w 0x239426784690706 0x43c2e185c10b8a 0x215c43a456783de 0xc1416389651182)) (q (w 0x170407d8a270ace 0x161c48e40fb821e 0x288a2b3c5c30b82 0x3ee4bf80fb1e6e) (w 0x31022e1c43d1a9d 0xdbc3bc48578c26 0x27a407d85628ef3 0x158e02088d281f7)))) (q (q (q (w 0x1f6226cc4d90a1d 0x17f437d47d983e2 0x3854253872491cb 0x24760a4872b0fb6) (w 0x247e500871f1461 0x21bc37a862d14e5 0x3b043ca879f14be 0x1adc34682bd05b6)) (q (w 0x12dc4e849658d3e 0x2c5e2cd824092ff 0x152a60cc0d91685 0x88c2ad81c70a5a) (w 0xc22111c781104e 0x24ac4ef452d821e 0x5146e08c4193a2 0x218c1a882a313b6))) (q (q (w 0x18ea666c19b0f66 0x1ac4150857517fa 0xd443dc884513b6 0x268c4ed82a3083e) (w 0x224c53689d1033a 0x37cc0d088b7034a 0x11cc4e74351820e 0x19f44d1ca5d083f)) (q (w 0x41c53689d114f2 0xd461a889e11372 0x342e182822d0d61 0x1dc0388807059e) (w 0x342a1a8c10706a2 0x1c440382cf0202 0x18045d94d0b80ee 0x1d9c55f81570aba)))))) (q (q (q (w 0xdb41cf886f10c6 0x174414a8ceb0dba 0x12c44e98c430a5e 0xd2435889d10b6a) (w 0x334445b895b0d1a 0xc140f782091a62 0xd4446d898f13ae 0x49c06681290322)) (q (w 0x24241dc82511a16 0x276c2c0835b13be 0xa844ea89b9167a 0x43c28787230442) (w 0x27744e7880d0d5e 0x1b7423f847310da 0x1b44315819d0962 0x106428585d10d12))) (q (q (w 0x2ed448b42219372 0x5ee0bd88930546 0x4ac0d6847313a1 0x43c08589cf1a62) (w 0x5ee4e98d0b02f6 0x1b445d48a611939 0x24f4147804884a3 0xe9c0e388310c7a)) (w 0x2e0465b8d9b03de 0x21a440c8863157e 0x224c2c685d10d12 0x1264358845122e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509978373944357034608642608848748548),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,10920940892388331790341),(15,7261835529744121302002566739337220),(19,126033025614159698469126149),(32,69825498357791),(33,1148557009174143198),(34,126450683093077),(35,15435874401),(36,943348093036750813585996415049),(41,122060220211335),(50,89464347903039054343880711),(53,126450683093065),(71,130302598054029),(72,66800826099900788803485832),(73,47522051017481405818504279895360806916),(74,1711436586065731685),(75,125351037247573),(80,4503205020737253030085446568378502),(83,97019248719316160239206408),(85,761166618121920597),(92,886415545467305669203459891301),(94,1491011),(99,1153045214564941981),(100,14363025563),(121,14647106643980540108804),(123,4685981958111746572326),(125,7181353014),(151,963869282008637492),(156,51177630844841241789245522049671249926),(158,67103463518288104782012566),(160,75566055071188231870718099),(162,136905372737705),(164,67),(165,531454995955187734),(166,116010960257179),(169,92919471194257),(174,1396172513025105961),(180,9335178524913900683425),(189,41376846211332276412156204646494969888),(190,262460819745340580137078677510),(191,314470926191642827008533667888),(193,10920940906132227260433),(195,9445746397715132317841),(196,57430950143215849929097358),(218,39461904714024042221186353470050882394204309463046),(219,9445881507354093740192),(220,2555860942180513008015369606545454),(221,1945624866401976412),(222,75264155684703894810968198),(236,10773132750418941878276),(237,10773348923201055662084),(244,810742502202318980),(245,1026919682631073957),(246,1026915284316102788),(249,32702415023542671729326757736682564768141433520132),(252,633902378470199082677146239135),(255,1044961022799282325),(256,262474118076930293647676858374),(265,819750800968704134),(266,1035923583082487942),(267,1035927981128999046),(268,1035927981531652230),(270,96725503081951030055084069),(272,453137136106522879412839022621),(273,578519240697557083158538168222716399001638),(275,77077913344508114605703313),(288,111225344864159682557190192),(295,102266259734690),(296,68913457754040666851803167),(302,15680218877804174147596),(303,1153060604975915181),(305,9335178533710866424028),(308,196266382622740),(311,71635791567149200395419796),(316,1720444884026662999),(318,860289795288826018),(323,549707643026093256057979797638),(332,4416048466056957611287766147088211074752135209),(336,16711999657),(341,8892168410377017901201),(352,3991994021428548795075370103158827757202644996),(361,837769598330101906),(363,169328347742228),(366,11363649242107862130708),(368,14130714927699797540944),(376,170427993604118),(380,4686035995256873599008),(382,13872514559911377379369),(390,1950125712820551706),(396,118211594543254),(397,2353039321721917269672125079879748),(398,619027450555899340452879679642),(401,1139514621251829917),(409,860288145685758111),(411,1148522919883980959),(417,628940642055360348704992313486),(418,139650796011678),(420,17114800353),(424,1121496923871895636),(427,2039913),(428,262470492295739760873408970758),(429,17114833145),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,15436906723),(440,1076464776828543126),(444,14832672933),(446,15302492357),(447,13691822212),(448,15302434948),(450,108203214796074095909396553),(454,12027664488512367419398),(455,12027736550504854511622),(460,117661570228358),(461,126457663250566),(464,257522057164172478927826354196),(469,1008926177124515936),(472,15053020595190753755202),(474,923326993851793540),(477,932334193106534532),(479,454903698095996969),(480,986377388634980484),(481,119860593524899),(483,14093884496544902553647),(484,61147003104702867452716371966354128924),(485,108203214782563847118413862),(487,3969690555134157295794631275832246199942234148),(495,1067476821644779680),(496,9445872513900143747292),(501,13577312602189103489072),(502,4686022490505305563183),(506,122060220588179),(511,139104932995304),(520,93091568209845349559640084),(523,1153060608667254963),(525,139653412757623),(527,117654254420041),(535,72544109497576526230200526),(540,886458764233279465124794916902),(543,4686036006804966998048),(544,119861130453138),(557,113945944440104513876451369),(559,69521167678161807717236870),(560,14966907031),(570,15034138745),(577,8744747577974843482260),(582,126035018123768025208995866),(586,1004404982089474194),(587,4685995463959604756500),(589,1387164214124494889),(598,309519165886913842518499336224),(605,2515281263158786803703400460992540),(616,1720444884563533915),(618,1148554810351706214),(620,106389051208812818512216095),(627,2555846082063747991168796903096350),(630,13577312605488242360361),(635,16711983273),(649,8412530547011920068756),(653,1607853794032132188),(662,968378385771675814),(664,87421308928054),(666,1144046262788145326),(673,107598235323386772274356229),(674,107599010140684363212816420),(675,77380661434361466257318050),(688,7261652348470038079608838326902822),(689,6715326481396899692597),(691,36574359997420315548655654),(719,999917325514866823),(720,67103316016394208050987140),(721,103915929854108),(733,1117020816129425449),(737,8486515702030119624841),(739,38388006967746290856157237),(740,1139542110049312935),(741,572025879736934448),(742,1144052860663316666),(749,92368641335345),(752,13429734148748914294828),(753,124826276857169123924959305),(754,307042076661112988414421516332),(759,77380587593335930254500013),(764,1080994217999302828),(765,1135039063399170220),(774,13503521126143398363182),(775,13691822245),(781,77380144848943670346776751),(786,1080995317645107374),(787,100067639189659),(788,1144045712428351662),(792,118211594469559),(799,208915598762037),(802,15385147558008279416877),(808,77380661380308928101482672),(810,7748786737422446591978165595062350),(816,1022576255735541137062188507191),(824,314473646569911890550188711974),(829,124806717800596),(864,13208364209366677250121),(870,1017933926738911410),(871,105015844151461),(877,7707625167042290613445145177653268),(879,9482765988851342614706),(889,2576175540341064627155384631164976),(891,1878069769794920477),(892,210015244632158),(893,572017632124207136),(914,3099179116718851145732),(915,31435797858557162812678176),(916,1769950938648330244),(917,1787965337157812228),(918,1080989263283986504),(919,1751958533056086060),(920,1823994134176776196),(921,274848683283127074027672223748),(922,2150158270771006118234128973406212),(923,1769972931565568044),(924,15385147571205036220436),(925,9335137994716411764893),(926,3514653),(927,508966138500743216),(928,1026940575633997924),(929,125906363785349),(930,77078245444448234050519202),(931,2535588435190407518493647915483156),(932,2400525),(933,4353679326864830865430),(934,3481873),(935,9372026958370261155984),(936,3350805),(937,3252503),(938,15975402840918275301417),(939,3350807),(940,1387155418031472669),(941,1753209),(942,13691822240),(943,126457663250575),(944,3416349),(945,1071983720075411495),(946,262470492037476332793191841836),(947,3547421),(948,3383583),(950,89464348029142593159110664),(951,3252517),(952,118209782366374),(953,10738622600),(954,549707644132933932576710770832),(955,136900539875400),(956,2535581006341135292618279110483997),(959,3449129),(960,3481897),(961,3547433),(962,1878068118782623770),(963,1062975421309026341),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(968,8892375605650314879142),(971,1711436585461653596),(972,3121461),(975,3547445),(976,1337633964206497830),(978,3137847),(981,3547447),(982,14942340130748496445506),(983,9335137996365679403184),(984,277331515939669825596911108140),(990,3547457),(991,3187015),(992,4686036006804967432240),(993,1148557008368713906),(994,77380587593326032837787810),(995,519972560685230351204675234093909852651551),(996,3252551),(997,3318087),(998,107598198429891477224464425),(999,572025878327500832),(1000,21475631133),(1001,3449161),(1002,8486502191235264528518),(1003,119988322814690197361541124),(1004,2150098843603716459575852614696964),(1005,14610298737421724516418),(1006,1153045214430617760),(1007,1715937986401435752),(1008,756685010740740136),(1012,21475631135),(1013,940942028867029693286547226677),(1014,128150748948012475185659933),(1015,3514709),(1016,3383639),(1017,1396180759362314262),(1018,3547184),(1019,309519165997544756919495245870),(1021,1026900988382969956),(1022,1387164214124421140),(1023,31435797800010367656861704),(1024,80273342496840),(1025,1144046255204147305),(1027,80273342496852),(1030,3514721),(1031,103366241001619),(1033,1134987379439861884),(1035,3416421),(1036,3449189),(1037,3481957),(1038,69521167673662054836912276),(1040,31133566412661804285370376),(1041,1616862093603905637),(1042,3449191),(1043,3481959),(1045,71335183677961894102401192),(1046,1143994578694602878),(1047,963883583311110295),(1048,13577312604388730732585),(1050,1080944183911415920),(1052,21475172369),(1053,963850593599782998),(1054,277332120402588641210264829996),(1058,3481969),(1059,819735405523927094),(1061,124826092412252981700476978),(1062,1035908187637710950),(1063,1008886589873487968),(1064,810728206269186100),(1067,8892375605650516467910),(1068,14429905059),(1071,657604719426961424),(1072,4422080338314117699579800034803847),(1074,1927609366165757972),(1075,15385052987364913618985),(1080,3137845),(1081,125352446599209),(1085,1135039063399170237),(1089,13245334269153927553118),(1090,51177630859696522260652070950018383878),(1094,122060489285782),(1095,8412530547011919970441),(1107,1148541614467629239),(1108,1117012568181407864),(1112,572024230804963360),(1113,4612068853535994019869),(1120,115460348697398782632910958),(1125,11208491143),(1126,711649014467035166),(1130,1040432131183288470),(1131,118207634505758),(1138,1076430136238538784),(1143,1153054010859307153),(1145,13872496543863466238055),(1147,64987326793604341106286724),(1148,1116993323036344440),(1149,138554573168781),(1150,563012082606710825),(1152,38387859407305048609513501),(1153,1148550411231920335),(1155,8301958157414907936913),(1157,881448370657337264749968695332),(1159,2211017883516157902312198535028742),(1161,13208440776058035019846),(1163,13577366650332836864017),(1165,126458266828947),(1166,2535563671855190644012429787316228),(1167,9482761497890326970464),(1168,77380144857964065217847501),(1169,1148557009912176828),(1171,1400686012485501032),(1173,14020097521897922011165),(1175,563017031416029213),(1180,77380587633869427754893521),(1188,21475762217),(1194,13221675141),(1195,594279229125681128751108456592),(1202,4686036006801745813524),(1207,123705595445396),(1208,1711436585663037499),(1215,1008875042450939933),(1216,72846082648514208632062006),(1222,1724947384947843173),(1224,544992733207896084),(1226,9408663734191759048854),(1228,545000433883349024),(1229,118209782030471),(1230,37783433336941040001228877),(1231,9371954918370355814558),(1232,991319),(1233,9408785320931303784521),(1234,15301812341),(1235,1148550411231879313),(1236,139104932995303),(1237,633902378470167533840254664852),(1239,1116972980930379896),(1241,1144039658134085701),(1242,1148557009375469775),(1243,36574359997423614150574097),(1250,117661570228375),(1260,14093884498193834369118),(1269,572025880273813598),(1277,21475762221),(1284,7748766872050815147557787527864390),(1290,545000433883349040),(1296,118208708272223),(1298,118209782218888),(1300,108203399286036679835312166),(1302,119989023840511190087385094),(1309,21475090461),(1310,991329),(1311,104465887043734),(1312,9335137996365948010660),(1313,1720444885033467998),(1314,1720444885033271351),(1315,6383316631413488566420),(1316,4686036006802551136309),(1317,1148536116574019782),(1318,3383607),(1319,3416445),(1320,118211594215559),(1321,4464643554372395196445),(1322,1153061708313116883),(1323,544759509646406076895413289100),(1324,1860056471401062422),(1325,1148557009912430812),(1326,140202162667679),(1327,3383679),(1328,3137917),(1329,1153045214564941983),(1330,83021986971678),(1331,2535603292889062655211326757535792),(1332,2576175539736601708340871393149008),(1333,1067421288924741716),(1334,123705729663112),(1335,108203214782563847118823494),(1336,1724945185656176744),(1337,1711436586065690677),(1338,12950091770787864870978),(1339,1148557009912299708),(1340,1148518522240098454),(1341,3416405),(1342,3137895),(1343,30528955852337957577236509),(1344,20737032224),(1345,238717170945884180),(1346,14130642861308592652320),(1347,123709488251039),(1348,1153061709319864508),(1349,3137857),(1350,102763159193687218027266068),(1351,2629943),(1352,1139531116677685405),(1353,4464359792956691103764),(1354,9445872508951536042172),(1355,10920981453922841731110),(1356,815249400431542405),(1357,1144039658134380649),(1358,9445872513899069612189),(1359,81919253839900),(1360,1144046262788087982),(1361,3416373),(1362,9445872508950931939516),(1363,9445872508949925167261),(1364,139100503318685),(1365,1148522920622260386),(1366,25703088160),(1367,70428452356703584127434902),(1368,1720497661725851703),(1369,88517128732700),(1370,3449209),(1371,3088705),(1372,1026907584580100126),(1373,4464643554372395335712),(1374,1013428126947205270),(1375,3383655),(1376,107900983300638041969311782),(1377,999917327058518166),(1378,116010759012502),(1379,1139534415481462938),(1380,9445872500154973159629),(1381,9445872508951267623117),(1382,1153045213624926301),(1383,1153061707440586911),(1384,37782916805584029322084372),(1385,85838345315523856779345932),(1386,9408663734191356371094),(1387,8781695141208258961583),(1388,122060489285767),(1389,1391681012522451036),(1390,37783433390979284707082260),(1391,4169419053360532946964),(1392,572017632325533727),(1393,125351037247561),(1394,15301640289),(1395,3407904),(1396,8892344050210917433480),(1397,16912449633),(1398,522446697188851744),(1399,12080390196),(1400,38388007008286937195577438),(1401,1031436478075805861),(1402,38388006981251041686077478),(1403,4686035998005652791334),(1404,12214607926),(1405,27649777705),(1406,9335097462319832539309),(1407,3375136),(1408,136904701436071),(1409,571987392601571360),(1410,92365486891048),(1411,11275083816),(1412,3121473),(1413,572025879938170912),(1414,123707340349576),(1415,87971467427973),(1416,17614319690372888063741565640026431525),(1417,794711),(1418,37783433390979284707196964),(1419,111225344864155832655675433),(1420,13540387581146570522690),(1421,2271904730338006202848682145497134),(1422,1153061709319880926),(1423,4686022485557503213606),(1424,1144032512986611838),(1425,138003139313814),(1426,76171182117838041390874820),(1427,1139514621721690274),(1428,1387172460595945508),(1429,7708197100478817968404084491591716),(1430,100617461989524),(1431,1396185707164614694),(1432,98966516703367),(1433,1396180759362314278),(1434,1396185707164639270),(1435,9371770247692936200340),(1436,2531376),(1437,1139534965237235890),(1438,140204444623017),(1439,107598124629397786098835497),(1440,115466288296764196480933943),(1441,522446697188818964),(1442,9445818464106941382829),(1443,1148555905367113890),(1444,563017031416119328),(1445,14020088513050675388461),(1446,7748821399743546596138861078675569),(1447,314474552710761668426156384304),(1448,1026919676791791668),(1449,114852565098911131373248581),(1450,103366375415972),(1451,314472437459597813035794096166),(1452,1040423327975784488),(1453,114861087508179586827198532),(1454,131956697014313),(1455,851279847053607069),(1456,4612208498112744235040),(1457,115463853326544817350959126),(1458,8412562074958963245224),(1459,99517749108884),(1460,936835043887792261),(1461,79172421296209),(1462,8117414157133615865989),(1463,77380587552798587014054061),(1464,210015244501043),(1465,9297996782198054027428),(1466,1396163716931960863),(1467,77380661434356521609183406),(1468,631424986754742959874925396127),(1469,531454996156563488),(1470,62870636653085369849487502),(1471,113945944440104512735600681),(1473,38388006967745192619745316),(1474,87421241925768),(1475,10067542049),(1476,14020088513050473963612),(1477,124258908332187),(1478,1135011022027194523),(1479,113260906021007),(1480,67101286662874168734933134),(1481,175929444007953),(1482,175924612169745),(1483,9298019300196190748820),(1484,314474553079800153585719427120),(1485,4686036008453832147031),(1486,247724370334842902),(1487,1044961022799618212),(1488,8302025743298712887456),(1489,3137893),(1490,2621601),(1491,15033098325),(1492,1720444885033213983),(1493,104465887019167),(1494,125352446664809),(1495,113260906135695),(1496,1148557008301703358),(1497,2150128559605231334346751075393563),(1498,24763564064),(1499,9445746393866908729503),(1500,136905372795105),(1501,136905372786913),(1502,139650795937950),(1503,1044962122512515238),(1504,138546787311689),(1505,3121509),(1506,1607853794636234860),(1507,9372081014208897974367),(1508,1135012122142802076),(1509,1013428127752904902),(1510,123709756727494),(1511,122060220784775),(1512,109413689344135),(1513,1720444884832100455),(1514,66497856833789775383339156),(1515,1693419988264484965),(1516,77077802650529023699435670),(1517,2393604140929220610521119093817382),(1518,69521425950584441060737174),(1519,15200626083974682902576),(1520,13577312604388730732561),(1521,99517749002373),(1522,8264708851355110244382),(1523,118209782243382),(1524,9445818456958974943392),(1525,9445746396066401747101),(1526,572023680915013664),(1527,309521885896220996390659399721),(1528,10738647173),(1529,16711999717),(1530,139100368961693),(1531,126451958226985),(1532,16912425077),(1533,9445872513900143747260),(1534,1080990362929848404),(1535,1044962122310688903),(1536,124807187701924),(1537,386578382959305066760764996040463898279953),(1538,2576175539736601708340870654853168),(1539,1148541614467629206),(1540,1040432131183132807),(1541,9372026932528314458153),(1542,8855256897381701705751),(1543,4464634540572782354461),(1544,1144019321397559454),(1545,14020088513050675159069),(1546,1135011021691650204),(1547,1031423832416747653),(1548,4280027460209356308509),(1549,100617462079638),(1550,38387564200843728252043295),(1551,108203214782563847118823462),(1552,76775202085084813036077206),(1553,1148541614467727510),(1554,16913186940),(1555,131951059410985),(1556,1017928977191755954),(1557,4686035992510107738141),(1558,122060220711071),(1559,1026920778719633462),(1560,9408663735841026490518),(1561,72846082459336082153635976),(1562,1720444884832165982),(1563,1711437685778710620),(1564,104465887043719),(1565,4686017994055792066592),(1566,1153045214429700129),(1567,6051198665896525602885),(1568,114857251031279062368034845),(1569,4612194980716792381472),(1570,4686035992507624718367),(1571,1720444885033468014),(1572,77380661380303427791585442),(1573,131949516365865),(1574,140200014921887),(1575,1148518522441531542),(1576,1130533264211607716),(1577,8302034746649542385821),(1578,626467786025566779028117192836),(1579,1135032458745126981),(1580,1720444884831944759),(1581,125352446599252),(1582,287233222680611878381157646344),(1583,138553766912117),(1584,9445818456959444811983),(1585,114861087508177387602190381),(1586,1135032458745421929),(1587,824257697989820468),(1588,1720444882952609847),(1589,6493974569610130817105),(1590,7047444454062500708488),(1591,77380661420845722727334094),(1592,881448370989392170525762625604),(1593,99516540919941),(1594,1153061709117513823),(1595,175929444081696),(1596,1396172513025081382),(1597,13208364209366676987945),(1598,968373436358566035),(1599,170430141227027),(1600,1117018059497611305),(1601,1080994217999442092),(1602,1657456612388724777),(1603,38387859416312250951458854),(1604,8560320698774405283972),(1605,9445881522749269713084),(1606,1396183512369258534),(1607,1144034165945630846),(1608,13134545706772720951337),(1609,126455112474729),(1610,107599010140684363347304516),(1611,119860593524820),(1612,208924121661547),(1613,1711437685778686053),(1614,14020660528478205911124),(1615,968387732626989206),(1616,1711436585662906427),(1617,14093884496544902029359),(1618,67402300461510731793621030),(1619,1148557009375576286),(1620,4237560836368527143661732561939059442133909510),(1621,1148557009375445182),(1622,2621617),(1623,108203214755541699262603271),(1624,118209648001171),(1625,9298163434072474353694),(1626,126457663250599),(1627,107598678076773038438522948),(1628,107598678076773038304034867),(1629,8228216230858358964254),(1630,14020088513050675290157),(1631,108312969494662),(1632,14905446623357811671084),(1633,10920940888539839766533),(1634,139650191532151),(1635,7932955736241568268447),(1636,118207567093831),(1637,131956697145449),(1638,1020137854238995857432553693201),(1639,1720444884563640379),(1640,99515802632276),(1641,9408965504507206557855),(1642,2271899778577775274351287710793772),(1643,12064648055249806393410),(1644,626473528865958842727098843298),(1645,981902380337037398),(1646,11843278096073809510408),(1647,3837138962656239288328),(1648,8523395679379461947524),(1649,76473265944715673285705885),(1650,309520072839564499020589793316),(1651,1148557009912447198),(1652,9335178530961348853917),(1653,309519165813126866775161995317),(1654,9408852905719624155286),(1655,279808000370424893023302664236),(1656,122060219670551),(1657,9445872508951535780027),(1658,633901773896662832675353378978),(1659,17114800369),(1660,2941239),(1661,19931725856),(1662,1720444884832075831),(1663,1004420922860011550),(1664,1004420922859913246),(1665,140204444623079),(1666,140204444623080),(1667,115460976102887664131235934),(1668,20871782441),(1669,1121496923871715412),(1671,6161680921371267563528),(1672,1148557009912316094),(1673,70126220933327874010955926),(1674,9297978721614351212598),(1675,1040449725516660871),(1676,108202698242201285109932073),(1677,1080983771162443888),(1678,531454995955318806),(1679,25568870432),(1680,70126220951332925597876358),(1681,27649245216),(1682,77380144799411770892746909),(1683,3800277003554703802390),(1684,31435871586983913246162952),(1685,77380661434356521609445582),(1686,13577312602188096593959),(1687,170434436194342),(1688,86321663098964),(1689,66498484090639526938181777),(1690,1144052860529279200),(1691,531454996156645398),(1692,107599010100150317097787465),(1693,12027664488512367419431),(1694,1396172513025081391),(1695,93696104915636158038458375),(1696,7674638256168252850309),(1697,140202431144134),(1698,1148554809681158351),(1699,131407076188294),(1700,981886983952621719),(1701,16980582625),(1702,129661574212671980068962324),(1704,16712081633),(1705,571987392802979862),(1706,8892375604549394137252),(1707,77380144830940816776732848),(1708,122060220809399),(1709,87970863521925),(1710,87971467501701),(1711,16980582641),(1712,118210789040294),(1713,13577312604388730871825),(1714,126458804101254),(1715,767606849055217928368432594962),(1716,10671497351),(1717,1720444884228038750),(1718,14093884491596093464607),(1719,9932300297),(1720,118208238592135),(1721,122060220457095),(1722,1040455223410417811),(1723,10738630791),(1724,8412530547011919970436),(1725,1720444884563509307),(1726,8892375604550803300525),(1727,756691059061342248),(1728,100617260753055),(1729,1085497268072390820),(1730,140754200436965),(1731,140204444623077),(1732,720658413684662405),(1733,720662262109577349),(1734,1121526065091354820),(1735,139104932995301),(1736,136905171460325),(1737,1711437685778710636),(1738,314473646385435442613838397520),(1739,1616862093402620014),(1740,1031423832416821381),(1741,107598678099293235598630948),(1742,3121200),(1743,1126026915805282482),(1744,1013429776952729733),(1745,140754200355045),(1746,16712081637),(1747,999917328669073543),(1748,92919471251589),(1749,9445881507354093281437),(1750,139100368904339),(1751,96768365977616),(1752,38387896242240903784579113),(1753,136347495702613),(1754,4686036008453026349085),(1755,1720444885033427047),(1756,86871083065377),(1757,9445881521099398504670),(1758,170432154492950),(1759,4462669916623847844076646281920645),(1761,9445881516150522241214),(1762,77380144857966262831538351),(1763,122060220809351),(1764,8560329705973257527431),(1765,175928370397215),(1766,1616862088905768998),(1767,9335178527112722751676),(1768,1387177408398270484),(1769,8117414157133615906949),(1770,138003609215111),(1771,16643981409),(1772,1387175209375014932),(1773,8892344075504718553248),(1774,100617462005910),(1775,118209647952019),(1776,9445881507354093740240),(1777,123709488226439),(1778,279807395833728110513388732462),(1779,123705862897680),(1780,9408852908469007302810),(1781,136904298979549),(1782,13577312605488242302993),(1783,981889732597473426),(1784,131956831363177),(1785,100616052662408),(1786,77380587633858430155210914),(1787,1116979029250982008),(1788,4503234731599910820776388678795406),(1789,99517749108869),(1790,122060220711095),(1791,1040455223410442399),(1792,5172633491494854327299237135769750),(1793,138551150149807),(1794,563017031214735408),(1795,252559716987521837668862312452),(1796,2031713),(1797,1387137825308483604),(1798,77380661434346622716108958),(1799,1720444884227964975),(1800,92367097700392),(1801,262463237744553761983627837444),(1802,119688268305299409180672066),(1803,9335079443514820132892),(1804,1139532208202645532),(1805,88512699531280),(1806,12752183459),(1807,1022575349041176426090307477557),(1808,9482765964655509372982),(1809,1085497268072390852),(1810,8560329705973257265287),(1811,981897982156111924),(1812,454892702778392617),(1813,111225861386504545709457449),(1814,1135026966690889852),(1815,1153061708313157854),(1816,981897982156013608),(1817,93393799696300595745202212),(1818,35667481097686021503836201),(1819,1144014922813980820),(1820,549711269803552101045015560334),(1821,59243416400319521383055493),(1822,53175367100786874325550383670960996358),(1823,12148039828),(1824,3023169),(1825,4685995463959604625428),(1826,92919471177873),(1827,9408979012007554154656),(1828,1008892638194090080),(1829,1031427681043259561),(1830,981897982155915292),(1831,1387155418165714973),(1832,123705862881296),(1833,9371648620262064889941),(1834,111225344837137533896097839),(1835,1026943868463816800),(1836,11363716826888799666221),(1837,76473450434700800018735264),(1838,123707340349588),(1839,76775645027646455489609894),(1840,9187491959238963527804),(1841,9150598491985956544632),(1842,9150598490336890331256),(1843,9445818456959310102673),(1844,9335137992517052792977),(1845,9335178533710396661980),(1846,628940642055373859503874424974),(1847,14832672900),(1848,4612194980716792250385),(1849,136347495620693),(1850,16643711061),(1851,7342628397935618048132),(1852,1135000024628928636),(1853,76171182117838041390612644),(1854,815247201072857245),(1855,15200626083974682845201),(1856,16979255381),(1857,130881457555910523496095766),(1858,108203030288100962167349295),(1859,1013431426018943123),(1860,98961885667380),(1861,1148555357825917087),(1862,76171182117838041390874756),(1863,9445872500154972758173),(1864,124825944802264998271033414),(1865,633902378359604195426653110374),(1866,1148557008704381135),(1867,1121528257067221088),(1868,940927521757234856729092988978),(1869,108203546837467422882717769),(1870,8782570590695868201094666157965318),(1871,1035927981732978822),(1872,70126183859670450447646854),(1873,4612172453919945277469),(1874,2535563671855448907461402672087084),(1875,8523220018653901873302),(1876,9445818456959310471328),(1877,1400666216913584157),(1878,111225344864159682556985361),(1879,175929444540433),(1880,175928370397201),(1881,9335169517714511872120),(1882,8855473075661977755750),(1883,1139547610358268000),(1884,9371648620261259255829),(1885,1153061709319626942),(1886,35667112162821040121487401),(1887,119860593524808),(1888,522447796901904404),(1889,5940360554021262794772),(1890,9445872513899338244253),(1891,1153045214430625949),(1892,860291444757594268),(1893,626467786025566779028117192839),(1894,9150242665829321703544),(1895,1396185707164639254),(1896,1711436585126035509),(1897,86321596080264),(1898,4807223265279966923562076994928678),(1899,8781695141208057848015),(1900,131956831232041),(1901,68010121075103512023670824),(1902,1391668913397735465),(1903,31132976049296351791751197),(1904,8621046651157975999391358970568708),(1905,292185285143130395668983988262),(1906,89464680079540369936924708),(1907,9150305722822047088760),(1908,2576170584952838601561957374214188),(1909,810733700538499093),(1910,9371756723147742289941),(1911,8412526031313100775445),(1912,8412530547011919986836),(1913,3969690555134157295794631275832247299990831150),(1914,1080956277666685031),(1915,14027366532),(1916,126459139006569),(1917,1153060608063275196),(1918,1396198906136027189),(1919,8560329705973995921606),(1920,12282257558),(1921,1157564208629399648),(1922,1139534415614607388),(1923,1387172460864380948),(1924,8302016732800721494100),(1925,4280153562098635743252),(1926,1387164214258737193),(1927,105015575683230),(1928,1616847795120390185),(1929,77380661420846272550281435),(1930,139646433435735),(1931,31133566489232894025179177),(1932,131956831748201),(1933,85771571437601),(1934,1080963974248079414),(1935,1044961022799651021),(1936,8412417925680925843484),(1937,1080949680596918300),(1938,1144040757646008425),(1939,2576165636820860997555479705477161),(1940,572023680109682720),(1941,1013431976714698897),(1942,1860056470931300383),(1943,70126220951312032729301127),(1944,9445872508950931792053),(1945,3099179117818564100100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750126,get4 s2750126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb634f81fb0ce1 0x15b42b580610425 0x15763888d2a8773 0x30c188815b028d) (w 0x12f4531415b8302 0x11a4006839a8303 0x1bac188815b028e 0x3bac54989588ce3)) (q (w 0x86c0e3847d16b2 0xf041dc856d007a 0x3cc404786470c86 0x3bec377824d0496) (w 0x43c08e811f028e 0x371c07780c302b6 0x10ec5638671111a 0x39ac1be81ad0302))) (q (q (w 0x148429281b10862 0xedc25e86c5077a 0x56c375408f8eb6 0x1494362811f911a) (w 0x1aca0a3cac7097a 0x56e4f786e70c8e 0x261415e8eab1d9d 0x56c08f8ac68c87)) (q (w 0x3a0404781b10862 0x149436283b7077a 0x1d6a047c4bd0a42 0xa7c60e411f828e) (w 0x31bc4ea893d13c2 0x24e44ed8da30b6a 0x64429086ab0c8e 0x273c4ee86e70a4a)))) (q (q (q (w 0xef40a3811f11b6 0x23c0c084bd0d8a 0x47e7208830811f 0x32da0a3c0610611) (w 0xdbc65b415b902e 0x336c7408c968303 0x118c33c85728c8f 0xfdc008839a8ce3)) (q (w 0x61e27781868ddf 0x1b9a49cc4e9011d 0x195c36e4a639646 0x124c28446d98db2) (w 0x1be2249c46908ce 0x15aa26bc4d70c0a 0x2ec236ec61d0722 0xc441984a9389e2))) (q (q (w 0x2b2c75f416382c6 0x19f42314acb9272 0xd8c1b2846296b3 0x2ec626789ea9703) (w 0x3b4260ec6b71c09 0x102c5278521093a 0x1c541a6873f0f6a 0x174460e882d09e2)) (q (w 0x2ad46de86a8992f 0x34363d987b7149a 0x276c695c29f0b95 0x208c74d4d4f93aa) (w 0x353c49e85b513a6 0x352c4ef86b113aa 0x35444ed834913c2 0xa7c6ce8c9c9a9f))))) (q (q (q (q (w 0x1ac42d78bf3127a 0x35444ed834913c2 0x353c4dc4dc19a96 0x14644654d4f9b82) (w 0x38dc1828cd11ae6 0x1abc6a789cf021e 0x21826a7c2c70692 0xecc1fc8da5056e)) (q (w 0x14246108bbd0366 0x232c37f843b030a 0x35cc528899b0412 0x28fc35780e719a2) (w 0xb1c08783051836 0x2d9c5558b3694a3 0x273c0878a3f14a2 0x29466a782c71212))) (q (q (w 0x274459bc4731371 0x29465288d4f1b83 0x276c6af8bbb1881 0x1e7c3c0886f152e) (w 0x31344f087fd0f36 0xc140f78a5112b6 0x2fcc4e988d5127a 0x277c47e89da952f)) (q (w 0x256c1ad8d031883 0x353e5f989d314a2 0x27446a58bbb1881 0x236c6a789e10082) (w 0x22dc5f989d3152e 0x2354108893d1a62 0x334528895b060a 0xb7c3cc8c9c91ab)))) (q (q (q (w 0x2a5e4e986910da2 0x16ac0c88adf13b5 0x1ac45f889d3127a 0x29444ad8bf30542) (w 0x32762d3854c9883 0x29440a88c4101d9 0x310646a82cf019a 0x27442398d17139d)) (q (w 0x34c446a867d1a96 0x23564dc8c41116e 0x2354620c8fd13bd 0x16ac2d789db127a) (w 0x23563588a5112b6 0x23546a7cbf313a5 0x27841ad8c4091ab 0x2fcc4e98a5112b6))) (q (q (w 0x16bc49e85ab13b6 0x19b440c85409883 0x174404a8a9710d2 0x2a5e4e986910d6e) (w 0x277c6a5804113a1 0x24f40e88c41152e 0x15d42d585af13b6 0x236c0668a5112b6)) (q (w 0x23545f989d3020e 0x33ec11548d58d62 0x4940318191152f 0x7442ba88d5024e) (w 0x24f42d389d3053e 0x276c528895b0b5e 0x43c20f48d58b56 0x277c6a589d111aa)))))) (q (q (q (q (q (w 0x24f44e989b911fa 0x16ac2d785a713b6 0x107e3588a5112b6 0x278246ac04111b5) (w 0x65c14e8c4519ee 0x4ac49e80731126 0x236c08789cf1b52 0x34c40808807020e)) (q (w 0x357c4ef810b116e 0x31040d68dc09883 0x310608789cf116e 0x2a5e14e8069152d) (w 0x28ea622cd5f13bd 0x277c5d4887d0f7a 0x278402089d11a96 0x29444ad8c4119ee))) (q (q (w 0x41c46d810f139e 0x33ee6a88dc09883 0x2fc4094899b100d 0xa7468f892a9a63) (w 0x6940d08893116e 0x10446d8d310322 0x1abc38989e11236 0x2744622895b127a)) (q (w 0x294420f8c411aa2 0x2782389ccfb139e 0x1c4c59e835111aa 0x29444ad8d5113a2) (w 0x5ec11088b68e27 0x1ac42da89d31372 0x4a40c8871313b6 0x1044f0417b9a16)))) (q (q (q (w 0x256c0bd89df06b6 0x297c666417b94a2 0x1a6c35b8bfd0dea 0x107c4ea8a5112b6) (w 0xd244f042218e26 0x22dc44982211257 0x352c0d681b113be 0x342c094817b13a2)) (q (w 0x88635c87f682f7 0x31062588ca10dae 0x372110c6bb0441 0xb6c3c2801b026e) (w 0x1fdc1d882bf0ea2 0x310411086d7093e 0x18f430086030bae 0x293c3bf884509da))) (q (q (w 0x1ed43db87b91546 0x274420c819906aa 0xa7c34683491372 0x275c4c7835b13be) (w 0x24f42c18a5112b6 0x275438989db02f6 0x2f744e7401b883e 0x242426784e101bb)) (q (w 0x8863de8948826f 0x276c49e89d910fa 0x278409b871313aa 0x127e20f817b0036) (w 0x27440cc829f0df5 0x4dc24f89df1a96 0x24f400d89e117fa 0x1c4c4ed841f02f6))))) (q (q (q (q (w 0x160c0bf89b88037 0x134c06e4137853e 0x27845fe8137099e 0x277c6a5835b13a2) (w 0x276c20f89d51212 0x236c1a8893d0e26 0x172c4ea40dd8036 0xd4449e829f083e)) (q (w 0x1c4c4ed801b11b6 0x268c4e840dd81ba 0x278462683490cfa 0x6c46d89b901ba) (w 0x43c59b89ce8037 0x31d436040dd8036 0x1a843f88abf08ba 0x33bc3194137870e))) (q (q (w 0x1fac2a083a703aa 0x4dc40a883f1a72 0x1c5435a86670d72 0x1244f0809512e2) (w 0x274c128852f0ba2 0x1262c0868d131e 0x27842da8d2b1279 0x107c4ea83490d62)) (q (w 0x352c4ef871313b6 0x26e402480dd13a2 0x3744e88d4b13be 0x43c08389cf11b6) (w 0x1c4c4ed801b01de 0x29444ad841f13aa 0x12674089d08037 0x15ba06ec78705ad)))) (q (q (q (w 0xf0a09bc1c1038a 0x9145b9417b897e 0x94612681bf0386 0xd463fd8f1118f5) (w 0x8cc75080790571 0x7040df800f048a 0x1ef475842b98492 0x37b464b88491222)) (q (w 0x3c00480130546 0x1fd442443a78b1a 0xe9c6d7828f0c6a 0x24521d3c58d0ba2) (w 0x31e21d3c3a709ee 0x2c5c0fb88490f56 0xd245f98911109a 0x1f8447e829f122a))) (q (q (w 0x216442382bd074e 0x24b4009800f0012 0xd443f043a786b6 0x20d459e8d8709aa) (w 0x216442382bd074e 0xd46009800f0012 0xe9e3ca8a4d1665 0x3bc532874b002d)) (q (w 0x4ac093885f0356 0x24009806300d2 0x1e8411443c3801e 0xe9c16d80cd0786) (w 0x2fcc42681f70d46 0x23f42cd829f122a 0xaf400780090026 0x60448443a78d1a))))))) (q (q (q (q (q (q (w 0x106431e8841102e 0x240098c971222 0x17442c0868d001e 0xa3c1518dae8787) (w 0xae42da8914883f 0x23c420f85530786 0x33dc4928453074e 0x214442c8847125a)) (q (w 0x4c400835b04a2 0x15b215cc00f0012 0x23c415c89190b5e 0x17f467b8925074e) (w 0x211c496885106a2 0x70442c835b04a2 0x244008453038a 0x39ea15cc013001e))) (q (q (w 0x1b4447e89150b4e 0x24940e281bf048a 0x242423c8910848b 0xe9e76e8b2886a3) (w 0x240098be7108d 0x7441d343c3801e 0x16dc3fd87e1074f 0x4c2e388350b62)) (q (w 0x1a3447f800f0012 0x16bc12287e0883f 0x4c20f89190b56 0x23d220fc00f0012) (w 0x1b44358841f04a2 0xae61e182b91262 0xd464008d4b06a1 0x24b40098009001e)))) (q (q (q (w 0x11cc48842b98572 0x3c5c47881450787 0x3c042988346883f 0x2400988471c3a) (w 0x9261268249001e 0x3342126c41f1209 0x70c17482511d02 0xae448681bf001e)) (q (w 0x243412682488387 0x3c0e188510572 0x93667b80130012 0x15bc2b686130731) (w 0x70412689190b56 0x3c49482b9038a 0x1aac38f83c2849b 0x3c00480131002))) (q (q (w 0x243412689150b62 0x24b2126c9290572 0x1bc412485c706a2 0x24a40e1885111fe) (w 0x24940098009001e 0x1c345bb4249849a 0x2444239890484a3 0x92441686af0e2a)) (q (w 0x3c49482b9121a 0x6f2124c0130012 0x6f60e281c1001e 0x9144968e81100d) (w 0x92448c81bd0fc2 0x24340e18851049a 0x2400989290572 0x179c6c141bd801e))))) (q (q (q (q (w 0x5ee262817a8387 0x1adc34a8a710de9 0x29d427242458d02 0x10e27880428493) (w 0x201a126c4290a45 0xae600780090026 0x4c1a8c47d1001 0x6f415c800f0012)) (q (w 0x6f62f9854e801f 0xae6361870f17f5 0xa1e1c6090491 0x107e15e80d301b6) (w 0xa960cb87930549 0x63c201840717b1 0x127e0698a2c88bb 0x11a414384030315))) (q (q (w 0x14c61fb839a89ab 0x7160e281bf173d 0x2b82300cbb50481 0x34ec2ac46ab8bfe) (w 0x3b843cd46c18ab6 0x1492389c2bd0f2a 0x1b24637475187aa 0x1a0435b8b4c8f27)) (q (w 0x1fae0848abc8f43 0x2e021a8c351135d 0x165c75f47f1801e 0x1a1452c88530d52) (w 0x352c45447f58d3e 0x3bc08788470fea 0x201c1da83bb0782 0x1fc423384cf001e)))) (q (q (q (w 0x1fd6007836506c6 0x20b4426c4f11701 0x1f823fac00f0fea 0x39c09580791292) (w 0x1ef43d58ecf10a2 0x43c4238a4510fa 0x393442f846701de 0x20b44668195032e)) (q (w 0x1fc426784f109e6 0xd8c1e087f51026 0x3c1b283b50776 0xd8c23347f18322) (w 0x664532800f06ca 0xeec1e087f10756 0x1fc6229800f076a 0x21323fac4a30dad))) (q (q (w 0xaf40a5484d801e 0x201c23c8ebe90b3 0xf041dd884d0756 0x2e02426c00f076a) (w 0xe7429f485f8a0a 0x14fe2678b80873b 0x43c4238a5915fd 0xd941b1846701de)) (q (w 0x3c426882d0fe2 0x1fc60078b81099e 0x14d2416c3850ec9 0x21362b7856b050a) (w 0x201a3cbca4f0f2d 0xeec3f88cdb08de 0x200400783c1076a 0x153c1338bd491ff)))))) (q (q (q (q (q (w 0x13a46e342678906 0x384074883a920b 0x404085883a921b 0x1cc036883a922b) (w 0x249638a8daa9233 0x31da494ca4f0db1 0x2e524c7c6d91612 0x65c1aa49a3833e)) (q (w 0x11bc4e64a2d853a 0x323a532c9f314a3 0x215a538c4250852 0xff405448578722) (w 0xa7c77243fd8166 0x2af627e888c94eb 0x1802570c68d15d9 0x25257fc29f0b36))) (q (q (w 0x21ac16c8b178cd2 0x366c40f881b0f3e 0x27ca59bc68d0ba2 0x10142344b3d9e2a) (w 0x389469044058802 0x2dce1c88bca969b 0x5aa5cac52f0741 0x53a061c0bb0186)) (q (w 0x176436c44918922 0x5b45c681708bb3 0x2e360cd835482db 0x2e525cfc71f1b09) (w 0x13a44464b9583a2 0x108c38f8520976b 0x2f562998c9c9797 0x27845ecc4791399)))) (q (q (q (w 0x32440fb8ac097bb 0x1c4a5f3c57d0a5e 0xaf424d8be706e6 0x2fc1b143738d46) (w 0xfcc37a40bf806e 0x12c52f891d148a 0x12e43d98021019e 0xd3c5708b430296)) (q (w 0x1adc15e8b031616 0x168248ec68d0d3e 0xd245004be789e6 0x36424b4c4186b6) (w 0x2da2622c693118e 0x1c5c3284c4d8146 0x31d608184668ca3 0x31e6034819b19bd))) (q (q (w 0x210264bce8912b9 0x1ee41a649299252 0x1e4a64ec2290f02 0xf2c5974793877a) (w 0x17fc34d81f70b06 0x16d469589328797 0x25b438f89670d62 0x1abc38d896b0e2a)) (q (w 0xedc2628dbe999b 0x33345f9896299b7 0x33ee14f8c1c999b 0xeba685c1b10255) (w 0xa2c0514d318fa6 0x1a6c6cb8c7a9a77 0x343e0348d0e9b0b 0x256a6cbcd4b12d5))))) (q (q (q (q (w 0x28b24aec95d08de 0x2ca6d5c9171c82 0x10b409580318062 0xa7444481b100e6) (w 0x36be14781451266 0x256c43488190301 0x24cc2d789630db2 0x36bc4b385d1053e)) (q (w 0x365c34486b10aea 0x1d1a6d7cccd12c2 0x1a24066895b16a2 0xd244b6474792c2) (w 0x1cc444841d180a 0x25646d786890256 0x12744b085d10e8e 0x333435885751b2e))) (q (q (w 0x222449489168e8f 0x25842e887470362 0x256424e8d97199a 0x22266a889668e8f) (w 0x29845c447478e8e 0x263a494c6b7148a 0x6b445684b70322 0x333467d896096a3)) (q (w 0x13c40974c059b2e 0x30144b687150a4a 0x25643a3895b16a2 0x365c66689610ba2) (w 0x6045d18db6825f 0x2564344857512b6 0x365c66689610ba2 0x25b435885af12c6)))) (q (q (q (w 0x222409789330692 0x16be64b895a825f 0x2c2a3a3c96d09e2 0x13cc4688933832a) (w 0x25843448747115a 0x25722d7c5af199a 0x25642138e2709d2 0x37ac38f852b0fba)) (q (w 0x297c55848d1835a 0x23444b38b8910c6 0x25843a386b70b5e 0x266c64b48d1999a) (w 0x4a406f8a9f10a2 0x254c6338ab192de 0x16bc0a881ad11a2 0x6b455845af825e))) (q (q (w 0x4bc4a98c6702a2 0x22b425b895a91a3 0x29122d7c5af11a2 0x33344b086b7131a) (w 0x16be2d78747099e 0x399a3a3c6051d49 0x16bc44448ad8362 0x40c42845af9b2e)) (q (w 0x208c4894851821a 0x33841c189631113 0x214647a885108d2 0x234635b898d1751) (w 0x1c6c4b5885112b9 0x1c7c4b3871512da 0x258409785af0d5e 0x37c4b7412f999a)))))))) (q (q (q (q (q (q (q (w 0x4be09789588b5f 0x3612428ce2f0ae5 0x1eac0fb869f191a 0x2d5a47acc7b1052) (w 0x254e2c1869b03ee 0x338408b81111701 0x1eac41284388223 0x2bbc097895e822f)) (q (w 0x25762988462825f 0x2afc40c839d14dd 0xe76297886310d2 0x21da4afc2c30fb1) (w 0x1a7c37a887d022e 0x19fc24c85cc822f 0x65c61d44999716 0x32e16880ca92c3))) (q (q (w 0xe6a168c5e91c45 0x11aa4b1cd4315b2 0x101c69d49678232 0x25b623e8958880f) (w 0xfdc4c6ca551495 0x4244464ab187f6 0x54e0d8815295b3 0x17fc55f8a5f1411)) (q (w 0x1a543ef8c369413 0x33bc2ac4aef8d02 0x2d5e6578d3e96a3 0x2e8e37686410dd5) (w 0xbfe33e82ff08d5 0x267a2aec4f10ab9 0x1404653499f8766 0x169442b46178c2e)))) (q (q (q (w 0xb3c089830490af 0x56e0ad88409753 0x1a242bd89170ba2 0x30ee0ca8bec980b) (w 0x1a6c411857714dd 0x31ee3408d9298cf 0x1c1c6fa82891639 0x6bc2914c8d8d86)) (q (w 0x45c3328bda992f 0x2d6a5edc6a30bfe 0x14d25adc817149e 0x56c31a4ca78512) (w 0x336a0adc5ff0aee 0x32be0d6800701ca 0x313c07081e51659 0xd41ee837e989f))) (q (q (w 0x256407388b486ff 0x35ac53e891292b3 0xe343df87e294fb 0x13c1f482a30842) (w 0x156c6338d951732 0x1a6c2ff85771046 0xfa62e886b70a5e 0x1efe0858101100d)) (q (w 0x9f6187826104f9 0x13b411485fd0ec5 0xb1c1734763853e 0x2b5c14483088fc7) (w 0xc3c1734b99841e 0x31451f4c67858e 0xe62060c0c118ce 0x2ec51f40c58226))))) (q (q (q (q (w 0x19fc18983170fc6 0x30616385330182 0x152c13681ff05d5 0x83c127831783ca) (w 0x30400982c70a66 0xb1c05d83048fc7 0x9b417540bb8fc6 0x2e62633c1e50a96)) (q (w 0x2ec633824f018a 0x1f8c2b7856d0802 0x14cc00680130182 0x7fc60b4013858e) (w 0x110461440bb83ce 0x17ac1de82eb049e 0x79c2a5839903fe 0x39bc2a440c1800a))) (q (q (w 0x2c9c2f38cd91746 0x17c1ca8b990a6a 0xb1c108856f0ada 0x20ea062c53315fa) (w 0x4c06288071d02 0x18841cc856e818b 0xbac593820f15ae 0x31400281e703fe)) (q (w 0x93a062c2c70a66 0x319c17585fb0642 0x15342a581ff06f6 0x8441b181e70182) (w 0x15b42b58ad70382 0x30600982c70a66 0x2aac0648b270639 0x3143e186c30c3e)))) (q (q (q (w 0x304163853315fa 0x2c94579854a818b 0x19fc22083b70bf6 0x4c1638533168e) (w 0x3160608611018a 0x3261638533062d 0x14cc1088bd10add 0x11c44d741c1858e)) (q (w 0x21342a486410d5a 0xeec403883b06c2 0x4c29981c106c6 0x2ec06480c50182) (w 0x15ba05dc2c70a66 0x83c3108b99138a 0x30416385330176 0x23fc41a40bb801e))) (q (q (w 0x3161cb8dc88183 0x2c19086130bf5 0x32fc1bd82eb0a96 0xe629983610072) (w 0x20d432086ad06a1 0x15240f387f1100e 0x93c36680390a9a 0x15ac09b820f0192)) (q (w 0x31400982c70ade 0x17ea01cc5330176 0x19fc10787910dc2 0x2c366843b049e) (w 0x152c0ff837b05d6 0x3241b181e70a9a 0x14cc0628013058e 0x4e05d80390722)))))) (q (q (q (q (q (w 0x240df81c51911 0x271a004c5330026 0x10ec59d401388fa 0x2c1bd81bc8073) (w 0xdec2a740bb83ce 0x21ec2a740c983ce 0x6f63ad89dc826f 0x30220e0c4e10df5)) (q (w 0xc5e16381c58216 0x169418b87430181 0x265471b43178012 0x24ea18ec2c716ce) (w 0x44c3ad435188fa 0xd86007831d062e 0xd841cac0e1062d 0x38c07580c086c3))) (q (q (w 0x313c1ca8e3681c7 0x169c3a188f9062e 0x24fa004c3610012 0x237a075c93d1d02) (w 0x27ba18bc897032e 0x36321b0c9dd1d02 0x387a1cac3e307ba 0x1e2c39b835d06be)) (q (w 0xf4412b860d106e 0xfcc24382750c5e 0x1aa461b8a731932 0x21bc61a86f5069a) (w 0x1e7c52f87b510aa 0x1b4434a87951546 0x2c6a1aec6b70d02 0x9d431683f3090e)))) (q (q (q (w 0x1a541a68c350dea 0x214c52f885d0f7a 0x29cc1e886d11932 0x293c3408c370d6e) (w 0xb34367427590aa 0xe6614e8b8c86bf 0x179c71183790385 0x195c4938b2e86f3)) (q (w 0x2c621eec6950cd2 0x2bbc36a865507a2 0x121c35b86950d02 0x21743de86b70dae) (w 0x214c52f8855149e 0xfcc34086950d52 0x23fa1f1c24513d6 0xbb40f382e70596))) (q (q (w 0x89e0d782268883 0x1b52270cbb51b41 0x30da2b5c34d04ae 0x2c7a306c34d1612) (w 0x3bd475a462d857a 0x19fe08789148cab 0x2b6205fc1bf017d 0x6ac5b641bf89fa)) (q (w 0x1ab6346897089fb 0x31d2367c43b1209 0x1a7c66746e1887a 0x1f8e2808ab08f87) (w 0x6022e3ca490b8d 0x1c342a341818d1e 0x1176283845c8a8f 0x336a283c68f1215))))) (q (q (q (q (w 0x14044c64835800e 0x20f62e0883c906f 0x178a00fc2bd003d 0x1a5c2b345e38b02) (w 0x241634c8d0c8acf 0x2822485c57d1729 0x38fc18e49158d36 0x249e3518ebc863b)) (q (w 0xe724c6c71d1595 0x1a8c5ab439d8af6 0x207618c881c932b 0x300a3d0c6950f41) (w 0x166c14c49c58326 0x107e0a4841e8533 0x28264b9858512f9 0x120e47d848302d9))) (q (q (w 0x19342b6827b0771 0x1c5c3648f128773 0x29265558c4891f7 0x212a558c00f1555) (w 0x9ec2b645398a72 0x1022565c673168e 0x161445f44098846 0x165c4734ad7916a)) (q (w 0x2c0604ad991b2 0x2bf61218c1495e7 0xd8c1b28631108d 0x1ae424386d68c63) (w 0x279474089d2908f 0x131c19481709633 0x2cee35b8b88964b 0x213a5a3c47d1379)))) (q (q (q (w 0x3afa5abc103021a 0x31a5b3c4250852 0x293c64d40c7897e 0x25cc67e8b6d90ea) (w 0x307c1c181ef1ac2 0x16d44df88231112 0x270c05589bb0d62 0x1a6c38d89cb0d6e)) (q (w 0x273415089c10bfe 0xd5c38f89c70692 0x367436a40ab9372 0x2e2635b8bf30e5a) (w 0x1a2c5c485cb1381 0x2ac49d829f1372 0x1c6c38f89cb138e 0x2ae3578349139a))) (q (q (w 0x371a5c4c4f11c8d 0x3bdc1dc4b9589e2 0x360c29981e703c2 0x2eda1dcc5a51c46) (w 0x2f9a3a8c4f30ea2 0x69c5f8812900ae 0x27525ccc1090fd6 0x11f44e04ba39d02)) (q (w 0x1094277852297cf 0x2e8e5d189e69807 0x19d41d98dd50fa9 0x270423e89d4982b) (w 0x31266a58a191853 0x14a2627c7e30a51 0x231a633c52507aa 0xaf40c881ad1832))))))) (q (q (q (q (q (q (w 0x31d623789ca9833 0x209c3d5887916c5 0x24543d94b639052 0x12262448de49913) (w 0x1fc45ac8a99025d 0x4ac08685191832 0x28c43708e79024e 0x283c4ef868f028a)) (q (w 0x1abc4a786b10b6a 0x6c47224a99984a 0x358454c8986997f 0x307c48981ef0706) (w 0x22846f6883f157e 0x283c2ba89cb197e 0x17fc34d86b10b6a 0xd2451c82a11436))) (q (q (w 0x253c61281451462 0x33f42448d6a9533 0xe0c6b089871d0a 0x244c1c28ccf03de) (w 0x56c55f8a5f183e 0x26c46f682a3107e 0x122629785ff0d36 0x654666c2bd1685)) (q (w 0x36a463988c712d6 0x4244c387f111d6 0x4a43b9810f021a 0x122445081b100f2) (w 0x315c3478a99019a 0x16d450d8a0f13be 0x28e451889cb0aea 0xd240a286b10542)))) (q (q (q (w 0x1db2244c94f184a 0x31d44f8476d8b2a 0x2a663358d4c92d7 0x3b3a3b6c76d141d) (w 0x3bc4c38a2d151e 0x1fac2348dfd11d6 0x336621283f71142 0x1db266dc0ef1aa5)) (q (w 0x1edc50d877f1b1a 0x1a40cb8a2d1a52 0x10a41e9859b1142 0x2ed471689cb07be) (w 0x147c48f829f19b6 0x1c5451c851519b2 0x1db624486af0a16 0x168266dc92d1731))) (q (q (w 0x43c0948bf100a6 0x336c475876d130e 0x28e4244892d19b2 0x1abc28f85150e2a) (w 0x14c612476d92d6 0x4945f880e11026 0x3092496c12f0252 0x65c0a54cd9821a)) (q (w 0x2f8c63982bb1142 0x32c4084881311d6 0x1a7c4e58bc113e2 0x3bc35787151472) (w 0xb1c5f14cd999b2 0x33644c38cdb9cc2 0x147c3b6812f125a 0x4ba28fc6af0a2a))))) (q (q (q (q (w 0x33644c3476d99b6 0x272a3b6c12f0eda 0xba42ba81c7152e 0x1a7c17a82bb0d62) (w 0x28e451687b3149a 0x24b624486af0e2a 0x283c2ea807f04b9 0x643a181c70126)) (q (w 0x43c7308b2d178e 0x1ee43b4892d130e 0x23ac4508a2d0f66 0x69c0d8811d118e) (w 0x4bc3b68191035a 0xa7c38a89b1144e 0x122428586af123e 0x43c4b5409381de))) (q (q (w 0x9746a9898684bb 0x1c5451c80ef0126 0x142c357891f053e 0x17346cf40938912) (w 0xf9418886270702 0x1ec045890702e2 0x311450d80df0906 0x38b4267851112a6)) (q (w 0x204c21e831908ca 0x122414f871f0436 0x306417782d50a3e 0x1abc48f87151472) (w 0x24c5da86930a16 0x120e422876284bb 0x1edc3dc8a1b0efe 0x107433c859b12a6)))) (q (q (q (w 0x119c4e584cf145a 0x1b402b80531142 0x2fc412e451180c6 0x3064244851104bb) (w 0x1abc48f87151472 0x23ac04986930a16 0x2f6c2e782228a3f 0x17fc0fb869f053e)) (q (w 0x24c09442238b06 0x9722e6c6931832 0x173428f87eb00ae 0x30943498c190126) (w 0x4a44cd8c2484bb 0xc140f78c9c8a3f 0x18c28f8813059e 0x166c14f812917e2))) (q (q (w 0x343c561451f9396 0x6c46228bc71142 0x64428c81ad034e 0x261c4e5859b0a3e) (w 0xa7c38a8a3904ba 0x122428586af123e 0x7044f8425d8126 0x286c4758d730bfe)) (q (w 0x84453681910a32 0x3a440980551196 0xb1c18e830501c2 0x247c14f87151472) (w 0x24c244850b0d5e 0xeba0e0c25d025e 0x272c62b8069083a 0x11a45f985750706)))))) (q (q (q (q (q (w 0xf2c4f88a1b0d62 0x293455f8f2d0fa6 0x23ac45087b30f6e 0x14640d381b106a6) (w 0x122448f829f0322 0x142c0e089870126 0xf2e35787151472 0x27c43f5851111d5)) (q (w 0x204c02b89cb1782 0x4a40928bf101c2 0x4bc0e089870796 0x247c244809304ba) (w 0x1abc38a8a390a16 0x19dc53c409393be 0x97623e89ca8383 0x1ef410e43cb93be))) (q (q (w 0x14746421d8f56 0x14cc4268d210766 0x14461bb87128913 0x1c1a28fc29d19bd) (w 0x3b8a2e6c6c909fe 0x2dfc354865b0cb2 0x39da2eac1f70d32 0x196616380e901c2)) (q (w 0x280232dc1911575 0xf2c51a809315d6 0x1d8e0e685068e27 0x1da6081843d1845) (w 0x1a643548ab71459 0xba40e38ce48edb 0xa8c5c648138ba2 0x247e4b6895a920f)))) (q (q (q (w 0x4be48f812f12d1 0xaaa48fc2c30295 0x12dc30642ab8562 0x32f24adc68b125b) (w 0x25a634482971a3e 0xe444b5c4ef1bf9 0x153c0f185bc92db 0x33c417849b18a92)) (q (w 0x1eac0fb858716fe 0x15410c4a2790ba 0x1a640cb89b694f3 0x3460688e12956f) (w 0x37623afc4030ebd 0x2a0416d4b8d81b2 0x2d4a540c0d9057a 0xf7408b43cd879a))) (q (q (w 0x16946be43dd83ee 0xb0c3c24b538a66 0x12ac4ef46bf8d7e 0x2b2638e8ac88f0b) (w 0x8407880f50e49 0x26fa0a5c14b0e4b 0x8745944bc188fa 0x345c060421d8f3e)) (q (w 0x2f6e0818bb4978f 0x3024afc2c512bd 0x3840604c1981fe 0x13ec3c94c459af2) (w 0xb74288890a98af 0x1adc5784511857a 0x13ec446490b8d1a 0x2e3425b8ada911b))))) (q (q (q (q (w 0x44c0604adb8d0e 0x13c45244af18236 0x1f7e3ef8c7a9493 0x4ba5c6c4db11b1) (w 0x96c16b4c9d99ea 0x12c445b425b98f6 0x9b41374c7b8952 0x29ca136ca470a96)) (q (w 0x25e2137c34d1612 0xb4c01c4a4795f2 0x32f62fd882a85a7 0x24e209ec4ff0279) (w 0xdec00544ff8e36 0x33661218aa086f7 0x280266dc66914e5 0x3a044f14ce58126))) (q (q (w 0x27cc5c189ce99e3 0x20da5c1c9e513da 0x14aa41bc61d0722 0x19e45a64cf58852) (w 0xe442778b7308d2 0x343647e812e969b 0x222a687c46f12e5 0x1fc40398b49032e)) (q (w 0x39c658812b1aee 0x1a3c25b88af035a 0x2cea68fc97b0ba2 0xa7c35b8d1f1b3a) (w 0x25ec49a83491312 0x234c6868d4b130e 0x3c6a58dff130e 0x25dc49a898312f6)))) (q (q (q (w 0x291c5f982a11a1e 0x32e416d4a4792ea 0x21bc434879f1032 0x254449d8c9b06de) (w 0x174435883490aea 0x11bc49d4cb98d12 0xa8465c4d0f927e 0x43c6874cb991fa)) (q (w 0x33406c88ab12de 0x6c15088fd1972 0x11bc0554cb9948e 0x71c055810f1706) (w 0xd2400d8e37165a 0x302447f4b83825e 0xb1c07480e10cfe 0x3840e288fe9a3f))) (q (q (w 0x4bc1638b8301d2 0x2e0e5238bf31972 0x1fea65cc1951165 0x16bc65781291336) (w 0x1d0465c88bd035a 0x37fc08788e1176a 0x11bc4df474192da 0x3c14f874113ca)) (q (w 0x6b407385128e83 0x144c49688bc8a27 0x4bc16383491422 0xa7c00d868b0e82) (w 0x291c5f98b831286 0x336c16d47418542 0x46427085228ff7 0x2f245b244e189e6))))))))) (q (q (q (q (q (q (q (q (w 0x30e46048115177a 0x13cc7474115858e 0x2d962148e30925b 0x1d063a08d4b0125) (w 0x362c09485af11ed 0x28ec6138e511186 0x219c3da834d145a 0x346c4a5810f001e)) (q (w 0x37fc08788e7176a 0x27b22d7c00f12da 0xdbc2d7886788de 0x282c09789c716ba) (w 0x31122d7c9db1296 0xe6444e81b118e6 0x12dc61b886f0f7a 0x3a5c04981151186))) (q (q (w 0x1a3c6a583490a26 0x252c2d782c713b6 0x2fcc28587411416 0x271a08aca470542) (w 0x2f1a2d7c9fd08e6 0x11e44ed474195e2 0x4545c1c9fd11ef 0x11e44e34bc7938e)) (q (w 0x1d041678aae9793 0x2c042334aaf95e2 0x43c5d583070cfa 0x302623c893a9757) (w 0x336e52382a10036 0x1b863708b011751 0x1d0447f82111589 0x202c3c18482958b)))) (q (q (q (w 0x2dac031850f1022 0x59c0d580e5007a 0x17e4376849d0996 0x1c8c4cf830f03d6) (w 0x1bfc1a38bbd1842 0x10ec26786af0606 0x2c8c23485650cfa 0x83c58086b108ce)) (q (w 0x2fc40c8895516ba 0x27320b3c6e1158a 0x1abc37f84790082 0x37741838ac3025e) (w 0x291c150801b02ce 0x2fcc0b98bc7022a 0x59e523810f19b6 0x7ae0878d1f0639))) (q (q (w 0x43c5618b0108d1 0x83c0c28baa841f 0x120e23c88d8841f 0x6c5628bf1041e) (w 0x2f1c0b3810f0dc2 0x10f45574167948e 0x64463b420f958a 0x17e615f8e288acb)) (q (w 0x23fa370c8fd13e1 0x4ac6bb810100e6 0x11e44dd480b824a 0x6a4cfc9cf1023) (w 0x291c0b3899f174e 0x293c5954167822a 0x2abe2e88689102e 0x210411283ad1061))))) (q (q (q (q (w 0x71c0f78aaf0efa 0x3a45558b2d0602 0x3c0e28c451bf6 0xb1c4fa85d10b1e) (w 0x7164de8941053e 0x7160e286d11a69 0x278c0e280491401 0x71422981ea838b)) (q (w 0x25044fa8d0d038b 0x2fc40c8872683d7 0x43c358820f053e 0x3a044f189bd06de) (w 0x27d42c781eb1402 0x27440e2812f1282 0x2fcc1508a47178e 0x5aa08ac167022a))) (q (q (w 0x16ac35841678922 0x2a08ac115038b 0x30da0f5c4c5097e 0x2a6459f420f8f32) (w 0x1fb416b881b0f3a 0x89625b81d101b2 0x1c9e345868913a5 0x1df621384c51d8d)) (q (w 0x15c630983910ae1 0x2d345f5877d191d 0x6b451985ab0e3e 0x11e440d8a030a8a) (w 0xdbc08a82ef0f36 0x894464849b14ca 0x27342ca836f03a2 0x45410d8693057a)))) (q (q (q (w 0x122466c85fa8a8b 0x2f542a583db0c82 0xbbc6d182d9038e 0x45410d8693057a) (w 0x36442d385330da2 0x280a2d5c5451422 0x27345cf85fb88f2 0x18da320c5451422)) (q (w 0x2b460588a3083a 0xf5c5ea81e9005a 0x20ac1ca85cf07b6 0x90c13f828b197a) (w 0x28cc2448aa10b36 0x16ac3cd88450c82 0x14cc2d38d910bfa 0xbbc36885451422))) (q (q (w 0x86c16a89cd022a 0x323c00382d2815b 0x188441585f318aa 0x9fe29982430496) (w 0x14d469083b31d95 0x9fc6c785331542 0x45417785a71b22 0x1a43ff427f94ca)) (q (w 0x131c7638a711146 0xa2e38d84ff0b2a 0x11440d88a711599 0x19ac03487ef1146) (w 0x1d641d087ff0f3a 0x1c6c14588c91dda 0xa7c23c8a0309fe 0x16540e889a91466)))))) (q (q (q (q (q (w 0x28e413f8a111366 0x2734532821b015a 0x1a4c08a82bd05aa 0x2b41508950815b) (w 0x9fe20e873e815b 0x25bc5908c731146 0x310a145c0e7035a 0x2324169c4b7032a)) (q (w 0x284447685d10516 0x352c5f98dff1472 0xa844a8829f0b36 0x29944988bbb1466) (w 0x17ec056812f139a 0x1b41b240ad939a 0x2782145c1231b16 0x2f7450140ad815a))) (q (q (w 0xe8660c8124872b 0x2b42244c5050221 0x1e7c42582df0a76 0x36436b886f10c6) (w 0x107a16fc68b096e 0x1eac76785358096 0x2bdc0208c3710de 0xbca29dc6930d3e)) (q (w 0x14d615e82f50a6a 0x2cd407781ef1a25 0x43406045459d9e 0x17ee67889d08b57) (w 0x2f417a895f05e1 0x1814779462185de 0x31a433286bd0c0e 0xbbc05e8c590df2)))) (q (q (q (w 0x1ed440b87b314be 0x241c72089168c6f 0x213c1658c448c83 0x69432088968e7f) (w 0x1cfa3bec8df1566 0x225a3f6cc731ad2 0x174414f87ed04fe 0x27d447e812f0b1e)) (q (w 0x9fe4de894113fa 0x35dc07382d31175 0x225c639873f13a2 0xa7c13f88df1b56) (w 0x27d447e812f137a 0x27f41ad8ce517e6 0x310a13fc9411a06 0x225c0d588bb12fe))) (q (q (w 0x9fc0c8877d1b56 0xd6c4fa8ce5137a 0x340c4fe829f17e6 0xdbc5ad427f9282) (w 0xa8413f42d38ba2 0x30746d189f484ff 0x2504315829f0e46 0x9fc05686d10542)) (q (w 0xa4471485e08e7f 0x1eb458d8833047a 0x1bd424383d107e6 0x7144fe423d948a) (w 0x3a477845e18e7e 0x1d8c4af473f99c2 0xbc417a80190cda 0xbbc05e80ef16ae))))) (q (q (q (q (w 0x19f439f476393f2 0x133c3b184650e7f 0x2744347836f0c6e 0x4bc4de804913c6) (w 0x2fcc4fa858f1e1a 0x1ed45268aa3102e 0x2b434f834d0f66 0x26a44fe829f022a)) (q (w 0x9fc2f08ce51282 0xd2a024c00f0542 0x9fe0c881b1184e 0x4400a87f10c8d) (w 0x29ca2f0c4c30016 0x21f461b8c99047a 0x1a7c35b821d10de 0x1a3415e82ef017a))) (q (q (w 0x18741fb8850847b 0x271c28389da8c8f 0x1d8e505865f16ba 0x13c427c8c0d13d9) (w 0x27b423789c68efb 0x2ed4415c9db0fdb 0x14a463386471a36 0xbd40f780ef0efa)) (q (w 0x1ed413f87631666 0x1e6c5518a4d1036 0x282c0e88f0d0f2a 0x340c38a82bd05de) (w 0x352c672823d015a 0x368c0248553022a 0x154c11e80ad0e2a 0x1246a58ce5022a)))) (q (q (q (w 0x191c5dd894a8c8f 0x302323c2a10092 0x28b444e8c731ae2 0x27b42798cb111ce) (w 0x291443e87bd08de 0x33823b1c4cf0a32 0x2a3c51645ab8b56 0xaec44e82f50efb)) (q (w 0x2fc45f18c7301de 0x37fc65888e70b56 0xaec6138d1c9067 0x4140608be318e6) (w 0x219a428c0ef01fe 0x230a419c69f1066 0x6c40d68c2712b6 0x2ac4ed87631066))) (q (q (w 0x1abc5dd8e971296 0x339408a8647025e 0xa8400780491a96 0x23843be88988c8f) (w 0x214447f807305ea 0x4ac15d82cb01de 0x39c289896f1aee 0x256c67d88bd035a)) (q (w 0x1d8e14f869f0c56 0xa7c3b18c1d13a5 0x1cc2ed8c1c8ec7 0x35dc09582cb11fe) (w 0x144e0d680e70a26 0x37fc3bec46f127d 0x22ac5a48195119e 0x250c49e85d10a26))))))) (q (q (q (q (q (q (w 0x45405587270ec6 0x352c67286b70c8e 0x1245f982a1001e 0x1eac77e81248a27) (w 0x2545a4886f0322 0x33434686b70ba2 0x7d4654476392ca 0x291467e8b350c0a)) (q (w 0x2dc419ca4d1546 0x1ecc3da886f10fa 0xa7c4a4821d1aa6 0x25943b18a071286) (w 0x144c09782bd0d1a 0x191c17780bd17e6 0x339435b81150d3e 0x144e15080491a96))) (q (q (w 0x21f405b85bf1065 0x9bc3d987b510de 0xa7c4a4821d1aa6 0x1adc34f82ef017a) (w 0x9be4b2868d057a 0x12428983490159 0x16ac0818ce08093 0x16ae0848c9e8a27)) (q (w 0x2364323c47911b5 0x20ce0848bf08ec7 0x152c55181c71651 0x18e41aa85cf0f6a) (w 0x122428c5db16d6 0x267c02448679626 0x35a463983a09263 0x12a43cb43a1834a)))) (q (q (q (w 0x219e43389308f2f 0x12b64e184ad1275 0x39c6398d770fe1 0x1462647f19962) (w 0x187c37e842f0a26 0x36446d187231a8a 0x23f447085330b4e 0x22946dc87f1025e)) (q (w 0x142c15088e7119e 0x64443386d1001e 0x250a217c049033a 0x368c13786fd8ba2) (w 0x2b4391869f1216 0x142c2898489099e 0x454150800f0092 0x1c8a485c8670da2))) (q (q (w 0x4243578bf10912 0x1b4400780490a16 0x10be217819110ce 0x12211ec6d10479) (w 0x1cfa244c9c711ee 0x2fcc3918a5d0a0a 0x12428582a10d5e 0x219c08486d1001e)) (q (w 0x310c77789d28e7f 0x6842ed8c7b1686 0x1241508bf1034a 0x4bc3468115057a) (w 0x2142498c8670212 0x48c3cd81a5108a 0x71c01b802d05b2 0x36441bd85fd17aa))))) (q (q (q (q (w 0x11a41c889310b4e 0xa8452e85050cf2 0x219c08481bf0092 0x4bc3468115057a) (w 0x9bc37e8b48806f 0x2b439186b71b46 0x1224346890b006e 0xa84285873f025e)) (q (w 0x1d8c02486d1022a 0xd4a01bc42f0092 0x26e414f8419023e 0x1245f98096823f) (w 0x2f423c84ac812f 0x66408a82a105de 0x24f2137c0970092 0x1ac41378575023e))) (q (q (w 0x12401b81990ba2 0x25c6a740378542 0x276a01bc037012f 0x12401b811f9792) (w 0x2bac0244037838a 0xd6c0564037806e 0x2b426d8636838b 0x3bc6de86af0e1a)) (q (w 0x45401b80970092 0x1ea137c7b3149a 0x6ac016867d1a2e 0x2fd4092812705ce) (w 0x3c34583442f8652 0x6641a987b51546 0xd4c137842f025e 0x45415080490332)))) (q (q (q (w 0x295a137c037012e 0x9bc3b144ad8992 0xa7c583426f8092 0x9be150804904de) (w 0x169e49d836f1279 0x20c429e83a90455 0x3232115c29f0832 0x136c05683a98e1a)) (q (w 0x14f60078049099e 0x132438688371d7d 0x136c29e80ad0982 0x1044097453d8092) (w 0x11345b581ab0fe2 0x4ba208c68f0a1e 0x1bf60d586378fe2 0x26e429e84490821))) (q (q (w 0x1dfc422880d0456 0x1edc3dc87bb1546 0x1240cc83530f6a 0x169c14f8037022a) (w 0x2362115c2a1012e 0x9bc11588db06de 0x163449d422b812e 0x14dc150822b16ba)) (q (w 0x122401b89a9012e 0x1222115c0371352 0x1ffa137c0371352 0x163408a8411853e) (w 0xa840248b05012e 0x24ec5ae84108893 0x4bc031826f0892 0x4240d0842f0246)))))) (q (q (q (q (q (w 0x14dc08a82a10456 0x8ae01b89a9012e 0x1d5c09881351acd 0x37941d882c30d7e) (w 0x211426888310ba6 0x1ed43dc8a4d14be 0xd4c30386050f66 0x275c45b819d15fe)) (q (w 0x1c34056869f08f2 0x45417780bd0d5e 0x1634024841908a6 0x22da09ac29f012e) (w 0x4d401b441188f2 0xa84582822b04de 0x1cc5b541358092 0x345c26788ff0a1e))) (q (q (w 0x223c33e82cb08ca 0x203417a80ef024e 0xd4c3d987bb149a 0x1abc38680ad0d3e) (w 0x14dc08a8a7f025e 0x24ec14f8037012e 0x12ac0ce826f0542 0x26e4024822b116a)) (q (w 0x2e3452c442f826a 0x31dc07781090f66 0x1c3444780ad024e 0xaec15e812f0d5e) (w 0x24ec45a819d085e 0x124115826f026a 0x25c29b81150542 0x105458840ad806e)))) (q (q (q (w 0x195c332863d0a82 0x134462c8c691bca 0x181452f8817108a 0x1ed43dc85c10c0e) (w 0x2f41a986fb0f66 0x4d634f829f05de 0x674115c4111169 0x14dc5ae8049026a)) (q (w 0x9bc01b89a9012e 0x29fc1154135822a 0x144c074812f057a 0x4540078135099e) (w 0x26a404b8049015a 0x4d6137829f006e 0x135c62c8665079d 0x1e6c52f881b09a2))) (q (q (w 0x38d416e84cf0f2a 0xaf434881d10bf2 0x39c072812f0a26 0xbbc05e869f026a) (w 0x2b40668115001e 0x25c29b8b5d0092 0x9bc14f80371352 0xa845838037038a)) (q (w 0xd8a01bc8670092 0x2bca024c1eb1d0e 0x3a1c25f80978022 0x5404b40ad898a) (w 0x4560d78cf4812f 0x4545f58187012d 0x10a464b4115835e 0x7162638114826b))))) (q (q (q (q (w 0x33f2115c641116d 0x140458e426f8f4a 0x18143fb42a18c3a 0x1bac2478096879f) (w 0x1056361870d1246 0x9de13982770c01 0x10be26084c9012d 0x7bc10082711cbd)) (q (w 0x9bc76744498aa6 0x396436a426f8d6e 0x11bc4ed44898d1a 0x13265b689d88983) (w 0x247461b815505b5 0x1b620aac68d057a 0x293c5ad82db089e 0x36da227c68d1546))) (q (q (w 0x134659d886314be 0xfbc36087c91c29 0x15dc26884b307d2 0x24c41188890bfe) (w 0x142c38f871b138e 0x14bc34d89c31316 0xfa635780371382 0x148429481ad0999)) (q (w 0x132226bc3bd0766 0x24c1f4888908aa 0x27040a28d4b138e 0x26e41a489cd006e) (w 0x15dc67543e98eee 0x2c5c22744558a5e 0x29d2227c5d1149e 0x13ac3c944c983ee)))) (q (q (q (w 0x15dc64a44eb806e 0x217474188528a7b 0x36d445545a78d3e 0x174e34588ab032a) (w 0x25322fcc3511299 0x1df449e460188fa 0x38c42618ea88d83 0x13bc5e5473f97d2)) (q (w 0x1d8e2138ac88eaf 0x1c1630c8dc50e09 0x2b0c234806108bd 0x4ba22fc10f1ab2) (w 0x1a3439c47779026 0x39e073812e8e73 0x36223beca3f025d 0x13ec4b147bb834a))) (q (q (w 0xb2c09747c9877a 0x33f422f89348597 0x18ec267883f14be 0x1a6c35b85ff0de6) (w 0x10fa22fc037128a 0x328c31d443f832e 0x10a478446f38c0e 0xc96192812e8fe3)) (q (w 0x4ba0eec1dd025d 0xba409742e585ca 0xb9e173812e85d3 0x4ba175c2eb025d) (w 0xb5407642ed85da 0x386070812e81db 0x4ba074c0e9025d 0xb1c09741df83be)))))))) (q (q (q (q (q (q (w 0xcb616a832c858f 0x4ba164c2c9025d 0xc84097431f863e 0x7860f0812e8643) (w 0x4ba0f2c1e5025d 0xb540f441e783ce 0xcbe16a832e83d3 0x4ba171c2e3025d)) (q (w 0xc9c09743298652 0x204e5aa812e864f 0x4ba418cb5f025d 0xb543134837965a) (w 0x97e12f812e8c4f 0x4ba428cb97025d 0x38dc0974867964e 0x23fe618812e911f))) (q (q (w 0x4ba485cc1b025d 0x305c097492397c6 0x250e600812e9263 0x4ba33dc67b025d) (w 0x1724097495f98fa 0x258e54e812e8b93 0x4ba4bfcc39025d 0x3664097499f9bbe)) (q (w 0x28fe668812e9353 0x4ba523c2d51c05 0x32c4097473b8e76 0x2996639812e94b3) (w 0x4ba538c2d51661 0xb542d147438e86 0x29d6554812e8b47 0x4ba53fcddd025d)))) (q (q (q (w 0x203c0974a999c1a 0x2a76725812e901f 0x4ba550ce7d025d 0x2fd409749ab9356) (w 0x7e60fc812e9553 0x3baa557cdad025d 0xb547644ab385aa 0x1f163e2812e958b)) (q (w 0x5b22a3c547025d 0xc74097416d85aa 0x326064812e85ab 0x4ba05dc0bb025d) (w 0x110409740e381c6 0x26004812e863b 0x4ba1dcc3b9025d 0x19640974441964a))) (q (q (w 0x2436486812e8cb3 0x4ba564cb53025d 0x10ac059412f8742 0x277401b89d48743) (w 0x2b3607c88588857 0x922579ca711aed 0x1adc37a8a4307e6 0x2c060728e3a8493)) (q (w 0x8523efc6950fbd 0x4a418288cb045a 0x2c463438bec845b 0x2c5e63b87390f69) (w 0x2c6e164831f05d5 0x30b2514c65d1451 0x1943984b1d8a0a 0x75459b40658fb2))))) (q (q (q (q (w 0xbe60fb82f88e63 0x1a2465b8bc30db5 0x2a8c52787fa8db7 0x3c31847d98d1a) (w 0x1f1e35b87c68c63 0xf0a3fdc7290ff1 0x2bbc12289eb094e 0xf0c25c8aee8787)) (q (w 0x2c960d18d248787 0x2c9e38e86af13b9 0x2afc179866d1a31 0x217442987ab1657) (w 0x2cc651f8124965b 0x1c0e36484fb0e05 0x15ca59bce8118e9 0x2d641744573994e))) (q (q (w 0x2d3608782d4967f 0x304a5a9c1b114c9 0x13c46274b558d16 0x7dc3518b2c96bb) (w 0x59e0b38170965b 0x2d7e0fa80f505ed 0xecc1de84cd0fb9 0x2fa4759852a8fbb)) (q (w 0x11ac0848d48971b 0x37c1da446b9716 0x1b844f64b8b81ca 0x2bda370c71b0e3e) (w 0x10fc4f94b9783ee 0x39741a489ed11ba 0x2eae01b89e7173e 0x2cd459782bb05d1)))) (q (q (q (w 0x2f1e1a489f29777 0x8a43bd8a4d1776 0x2eac4bb81f717ab 0x279c14e8d4b13e2) (w 0x162449f8063006e 0x246449f89bb112a 0x278c015802d00ee 0x2eae003803713ce)) (q (w 0x2254602836f139d 0x14bc3bc4be3997e 0x352c4f847798b02 0x13dc4f2877917e7) (w 0x39448688b9139e 0xfa40a289ed000a 0x27923bcc03713ce 0x352c27b89f10c82))) (q (q (w 0x32fc0d688951172 0x5144f687790256 0x10fc5e3477987d2 0x27c414e803713ce) (w 0x10fc6a889ec887f 0x6c446e88951a96 0x1de449f812b034e 0x2fd615e8ede887f)) (q (w 0x2c344f88cb911b9 0xa7c76089771a96 0x3343498b9f13da 0x26ea600c9cf1172) (w 0x1ff43cd881b0f9a 0x24344e78c0113ca 0x24fc21f80cd01ca 0x1401b89e70ef2)))))) (q (q (q (q (q (w 0x1b8637086ae887f 0x2794016802b106e 0x1dc49f850b1756 0xa745ea4779887e) (w 0x2254016802b00c6 0x26ec2c480071232 0x24fc3bc897703ee 0xdc4f3843f00ee)) (q (w 0x2794370893e800f 0x245c0a98894887f 0x2f8c06687d91082 0x352c33f89f10ba2) (w 0xfa4003803713ce 0x2f1a0a9c14513da 0x279c0a289ed0b8e 0x2fcc0a98977006e))) (q (q (w 0x54e4f789e5087e 0x297c5e98ccf1dd1 0xa5414d840d0826 0x6040ad831b102a) (w 0x1a6c297836f0d1e 0x2fca0adc5ff0af6 0x264c4f4815b0ba2 0xfa44f2803713ce)) (q (w 0xd244f9814513da 0x17fc4f64145939e 0xdc4f3871f11ea 0x27940a2893f0d5e) (w 0x2e20a2c34913e6 0xc142ba89ed1046 0xb1c3588d5113e2 0x5144bb8d4b0cfe)))) (q (q (q (w 0x54c1a489f30d36 0x27bc003803713ce 0x2db46db400793ca 0x19a46e68a288173) (w 0x209c5144145822e 0x2cd42ff87a7022e 0x56e684815c82a7 0x10fe51d8a8f1665)) (q (w 0x45a370c49d1879 0x34ac4f6411783ee 0x1c5438f89f113e6 0x279c49f86af0e36) (w 0x1c27b89ef006e 0x83c16d400793de 0x13de25482bd0a76 0x273c003881113c5))) (q (q (w 0x10bc7458322800f 0x10be36186e70dd2 0xb746488023003d 0x39c173401f857a) (w 0xb2c17340238652 0x14ee073812a85bb 0x3f23bcc75b000d 0x2cbc178804d058a)) (q (w 0x1d4c0fb8587165a 0x21743d58789107a 0xa4e1498e5481fb 0x23a202fc05f028d) (w 0x1c5c6e14147867a 0x1e6e0f282ea8ea7 0x35aa3ecc68705b5 0x266c6bf47fd950a))))) (q (q (q (q (w 0x24d4087880b0252 0x6bc31bc6370b8e 0x11bc6f6893f110e 0x18ac2a9893b1e32) (w 0x250443c88450bfe 0x30dc25b88ab0952 0x1a2c4ec8875149e 0x1a6c479480b927a)) (q (w 0x214c52f86f89023 0x17fc49e86851022 0x5f6027817c9023 0x253c6a58c091281) (w 0x202c49e8811129a 0x2c1c5cf89409017 0x206e405894b1023 0x20de4a68c9313d5))) (q (q (w 0x1ad439f81911161 0x250438e82631272 0x253c49f85e71c22 0x206c4a68837166e) (w 0x252c34d8553127a 0x13c4646473f9016 0x23c4075880b8e22 0x31bc60a8e3081d7)) (q (w 0x2e7c62b85210fc6 0xd4449e481b89e2 0x154c40d85f886a3 0x300c7184837927a) (w 0x93441ec1b10f92 0x22ac48388870362 0x2e544ae48f189e2 0x148c2de8f1f0cf2)))) (q (q (q (w 0x1ef447884f1035a 0x253c34586a910ba 0x252c32a8697127a 0x20dc38a894d0e2e) (w 0x2544583894101d6 0x26c2479c5530e7e 0x1f8433c8a57006a 0x2f3c52585ab1afe)) (q (w 0x173c3e484310dde 0x148c2ed840b0c7a 0x23cc3b481ad107a 0x216c3de884511e2) (w 0x195434b86a910ba 0x1c5438b894d1296 0x253c3458553106e 0x2544278893d01d6))) (q (w 0xd658389410e7e 0x343a075c46f1279 0x17e201ac93d006a 0x24f401a8945006e) (w 0x94e1298b28806b 0x25322fcc2bb165d 0x195601b835186a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509978373944357034608642608848748548),(3,14362280022),(4,127008962437172),(5,119860593524869),(7,163),(8,119860593524871),(9,131949516423253),(10,119860593524883),(11,702641815212294172),(13,16711606356),(15,7261984144513478249273217291558953),(17,139100167577652),(19,126033025614159698469126149),(24,62870636594532526574338181),(26,1031445272221958184),(27,2040039),(28,1139534965237276850),(32,69825498357791),(33,1148557009174143191),(34,126450683093077),(35,15435874401),(36,68010231742054406217244806),(41,122060220211335),(47,896320791733747847),(50,36997560849524867668458158712465202537038277132292),(53,126450683093065),(71,1153060607929073883),(72,66800826099900788803485832),(73,138555177050236),(74,1711436586065731685),(75,131956026753228),(80,4503205020737253030085446568378502),(83,97019248719316160239206408),(85,16711950408),(86,1080987620459790493),(92,572025879736934501),(93,76473007717344430653481012),(94,1491011),(95,896314743211597958),(96,131951194325124),(97,6936696433976968110220),(98,8560329705974398378119),(99,1153045214564933789),(100,8707894651364148551732),(101,7748474768760792842387),(104,17613995112392062015314716584002502660),(110,93095996004977809996292116),(112,10000425012),(113,1080950232232017972),(115,10537312308),(116,10000310324),(117,92364815802408),(118,702643465285042229),(121,14647106643980540108804),(123,4685981958111746572326),(125,7181353014),(126,282116494062754068381933173276087810645080288526671902),(136,8523395679379462021252),(138,77380107905922524633079953),(139,38387896273771601955577897),(143,16107044961),(151,1080951331676626996),(154,8302034753246612136081),(155,623994323798635247737742270628),(156,51177630844841241789245522049671249926),(158,77077101530108795473338518),(160,75566055071188231870718099),(162,4685968447862754172966),(163,9408956475315101564958),(164,67),(165,2393532323782071914671261291347989),(166,116010960257179),(169,38387564205356124442370086),(170,940927521831035338323241902109),(173,508963386433118249),(174,1396172513025105961),(177,1135028614817218715),(179,465521675725584822268471689356),(180,9335178524913900683425),(182,623988277066311086771828523061),(189,1013431426018992285),(190,262464748901864310168371920935),(191,314470926191642827008533667888),(192,107598382910852910686052425),(193,10920940906132227260433),(195,9445746393866841620625),(196,57430950143215849929097358),(218,39461904714024042221186353470050882394204309463046),(219,9445881507354093740192),(220,2555860942180513008015369606545454),(221,1945624866401976412),(222,16644751444),(223,14698602655),(224,1148555905970987158),(225,1139543212379906212),(226,77380587588825184271048849),(236,10773132750418941878276),(237,10773348923201055662084),(238,95119098552372),(239,92919806599220),(240,125905424130100),(242,125905692565556),(243,125905155432500),(244,774711505958502453),(245,1013431426018943109),(246,1026915284316102788),(249,32702415023542671729326757736682564768141433520132),(252,633902378470199082675871146036),(255,1044961022799282325),(256,262474118076930293647676858374),(263,1391682112235405404),(265,819750800968704134),(266,1035923583082487942),(267,1035927981128999046),(268,1035927981531652230),(270,15975411856363867250729),(272,29059063849),(273,1052319159539291687197358874665),(274,2535588433074086231779260043173917),(275,77077913344508114605678737),(277,47152719159951254069256209),(278,70428415319082655842304150),(286,38388006963242140734758953),(288,111225344864159682557190192),(290,572025880273862760),(292,519972560685220444057325300852182309421086),(294,8302034753246612160657),(295,102266259734690),(296,77078356174462170967818414),(297,11363716797201985708077),(301,940927521831035346569444827156),(302,138546787590229),(303,1153060604707446836),(305,9335178533710866424028),(307,567044850418962585529831628948),(308,196266382622740),(310,574473397570296917097165570196),(311,4686036005152478371862),(314,113945944534690002662604853),(315,34155991763769904955973664),(316,1720444884026662999),(318,105016045478050),(319,1441283837254705193),(323,549707643026093256057979797638),(325,522459663977790119690865098897),(329,111225344837137533896089641),(332,539068416266718458408634578121970246172713),(336,9445881522747994726607),(338,980482362844958496335333695519),(341,1085469776657268881),(348,1148557009375502524),(352,3991994021428548795075370103158827757202644996),(355,12282388532),(356,12550823988),(357,12013690932),(360,1085494519158907076),(361,126035128889807458127224905),(362,100615381483572),(363,169328347742228),(366,103364026327092),(367,20771662180297450013018200686637498397),(368,14130714927699797540944),(369,103914923008052),(370,103366039732276),(371,103366039601204),(372,97867541938228),(373,846774597487591476),(374,103365100077108),(376,170427993604118),(380,38388006922704246530187296),(382,13872514559911377379369),(383,8191322751510859112615),(390,1950125712820551706),(395,1008893187614048289),(396,118211594543254),(397,2353039321721917269672125079879748),(398,8449455543861774262324),(399,103916399468596),(400,139100906020916),(401,1139514621251829917),(402,103915459944500),(403,139100905906228),(404,139100905775156),(406,851282595698409525),(407,1135011022429847605),(409,860288145685758111),(411,1148522919883980959),(417,628940642055360348704992313486),(418,139650796011678),(420,17114800353),(424,16644374568),(427,2039913),(428,262470492295739760873408970758),(429,17114833145),(430,11400659863432776695861),(431,860288146155643045),(432,139104865665144),(433,896305396087570564),(434,950348591616016516),(435,15436906723),(438,314473646274736963223181254703),(440,1076464776828543126),(441,31133566426180849974550569),(444,1139543212379906269),(445,1031444175261311109),(446,15302492357),(447,1613965),(448,15302434948),(450,108203214796074095909396553),(454,12027664488512367419398),(455,12027736550504854511622),(458,17047486590),(460,175924612145169),(461,126457663250566),(462,7727890247903465320234632484626505),(464,72845344589573133771571336),(467,4280108551391263760425),(468,9408979025201693687970),(469,1008926177124515936),(472,15053020595190753755202),(474,923326993851793540),(476,72846562344937014544482356),(477,932334193106534532),(479,454903698095996969),(480,986377388634980484),(481,172884214037704915515960816128941518733341),(483,14093884496544902553647),(484,61147003104702867452716371966354128924),(485,16912449657),(486,14020088513050675093573),(487,2576175538829833561149505236582446),(494,38387859380283454536474665),(495,1067476821644779680),(496,9445872513900143747292),(497,314474553374966074263160537154),(500,136904298537032),(501,13577312602189103489072),(502,4686022490505305563183),(506,122060220588179),(510,7637744768020833730696),(511,139104932995304),(514,131406069620886),(515,131402243891334),(516,72846562295392469364818062),(520,85768417124380),(522,77078356174462170498187452),(523,1153060608667254963),(525,139653412757623),(527,6287839156976330497102700548890630),(533,8053899348),(535,633902378470248628319086174365),(540,886458764233279465124794916902),(543,4353679328514568085533),(544,76472859846120726573711412),(548,345766766337638051008532878608395730739206),(551,126035128889807458127224885),(554,37783101291044113199169589),(557,113945944440104513876451369),(558,77076954032733892203765910),(559,41376582502856532860127662617909395496),(560,14966907031),(565,68312500144498205773054107),(570,15034138745),(577,86867928850462),(580,114859316620756203868667949),(582,126035018123768025208995866),(584,995397782834733202),(585,76775054655261157344133270),(586,1004404982089474194),(587,4685995463959604756500),(588,9372081020809457844379),(589,1387164214124494889),(591,14647097636781151133702),(598,5131989433544352968066905574359180),(605,2515281263158786803703400460992540),(608,131948912238665),(612,10920981455022487576612),(616,4686036006804967432284),(618,549710363109187388973622886534),(619,9445867996555345789135),(620,106389051208812818512216095),(624,557139516531424126707732455557),(627,2555846082063747991168796903096350),(629,9445881520549575532763),(630,13577312605488242360361),(635,314474553190431068535262732341),(638,990895282651799685),(639,1139547610023682263),(643,107598235323386772274618404),(648,31133566480215799031472148),(649,8855477608954727776388),(653,1607853794032132188),(655,3837107435809177477128),(662,968378385771675814),(664,126457864577158),(666,767558490841837218884607000597),(668,8376937259345317314067443151683621),(669,87971467427892),(670,13134644792563942072388),(671,7932829615108083712095),(673,107598235323386772274356229),(674,6288121451133903653367543031586869),(675,9408979025199075967028),(686,77078356133924276428005582),(688,7261652348470038079608838326902822),(689,6715326481396899692597),(690,175932665897001),(691,4464634542225271103526),(693,14020966716627682754605),(696,8892375605649576943782),(697,628946084029563746231822835878),(719,999917325514866823),(720,67103316016394208050987140),(721,103915594154037),(723,1697926885889466390),(725,118211393142943),(727,131956428636247),(733,1117020816129425449),(737,8486515702030119624841),(739,4686036006804967055413),(740,1139542110049198132),(741,572025879736934448),(742,1153061707037786271),(745,50780640379991300575133727),(746,38387859353261304801845289),(748,1711436585461579821),(749,92368641335345),(752,9335065932723857768561),(753,15237582624166085582921),(754,307042076661112988414421516332),(759,77380587593335930254500013),(764,1396214299298816038),(765,139103255052384),(768,1116985072269467688),(774,572025879938170928),(775,13691822245),(779,1148557009375387855),(781,77380144848943670346776751),(784,767558491579571867796048625668),(786,1080995317645107374),(787,100067571884085),(788,1144045712428351662),(790,4686022485557503238182),(792,968354193227153462),(795,35726410227721295824790407301584183336),(799,208915598762037),(800,4612194980715517157393),(801,614073270296354555387726503958),(802,15385147558008279416877),(803,86867928752158),(808,77077913376038260135559344),(810,15503523880),(812,896316942033526836),(813,5940396592168358969392),(816,1022576255735541137062188507191),(824,8781690632659889864870),(829,124805576818740),(831,100615448461398),(853,4685981958111477760031),(854,1711436585125765173),(863,1878070867561734170),(864,117659019059240),(870,1017933926738911410),(871,123709756727431),(876,208915598770268),(877,2535568626940816239306472935686164),(878,9408884439714182652111),(879,9482765988851342614706),(880,1153045206041075745),(887,1035947775090065607),(889,7748791630851748451635522590867503),(891,1878069769794920477),(892,210015244632158),(893,572017632124207136),(894,968360241279148084),(897,1153061708313092311),(898,77380661420846272885686447),(905,2064508),(914,25389471520405551241682965),(915,15301845109),(916,1769950938648330244),(917,1787965337157812228),(918,1080989263283986504),(919,1751958533056086060),(920,4612194981816908029997),(921,274848683283127074027672223748),(922,2150158270771006118234128973406212),(923,1769972931565568044),(924,1878069770264682516),(925,9335137994716411568180),(926,3514653),(928,72544072541029185182908548),(929,125906363392052),(930,77078245444448234050519202),(931,172884213875458018691234231915361341915180),(932,2400525),(933,4353679326864830865430),(934,3481873),(935,9372026958370261155984),(936,9445746393866707402911),(937,1148550411231813822),(938,15975402840918275301417),(939,9187564039927376830671),(940,1387155418031472669),(941,1753209),(942,13691822240),(943,15436669071),(944,3416349),(945,1139543211977195725),(946,262470492037476332793191841836),(947,3547421),(948,140202833797267),(950,36574286156372233718849553),(951,3252517),(952,118209782366374),(953,10738622600),(954,549707644132933932576710770832),(955,3610635377484837824569632715669556),(956,1753174),(958,104465886789684),(959,3449129),(960,3481897),(961,3547433),(962,1134975282328608797),(963,1062975421309026341),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(968,8892375605650314879142),(969,9445881515601102094555),(971,15385147569556373119061),(972,3121461),(973,8449455560357066211380),(975,3547445),(976,115466436739914813580189809),(978,3137847),(981,3547447),(982,14942340130748496445506),(983,9335137996365679403184),(984,277331515939669825596911108140),(989,716154814057291909),(990,3547457),(991,100615448461396),(992,4686036006804967432240),(993,1720444884026351671),(994,77380587593326032367927348),(995,63473212974270073626695917758358847519),(996,140203169374423),(997,3318087),(998,107598198429891477224464425),(999,572025878327500832),(1000,21475631133),(1001,3449161),(1002,8486502191235264528518),(1003,119988322814690197361541124),(1004,1387175209240772628),(1005,14610298737421724516418),(1006,9445867996554338762908),(1007,4686036011203886415976),(1009,1153061706769506511),(1012,21475631135),(1013,123709488152735),(1014,131955757547605),(1015,3514709),(1016,1013429776952729684),(1017,1396180759362314262),(1018,14020088513050675208277),(1019,309519165997544756919495245870),(1021,1553778156534546436),(1022,314470925933356883129806749728),(1023,31435797800010367656861704),(1024,80273342496840),(1025,1144046255204147305),(1027,80273342496852),(1029,9408979012007419895970),(1030,3514721),(1031,103364630306868),(1032,1121528813735706664),(1033,103366375276596),(1035,3416421),(1036,3449189),(1037,42540468496129900357249367191200268328),(1038,8486470663285737963668),(1040,31133566412661804285370376),(1041,1616862093603905637),(1042,3449191),(1043,3481959),(1045,16107880560),(1046,32702415033070910310111986987623380248706257633324),(1047,963883583311110295),(1048,851275997957562420),(1049,118208238706821),(1050,68009641239055924328562821),(1052,21475172369),(1053,963850593599782998),(1058,3481969),(1059,1711436585662931035),(1061,124826092412252981700476978),(1062,76775645027646455489872070),(1063,1008886589873487968),(1064,9298019298545446846516),(1067,1085494519158989007),(1068,531454996156514326),(1071,77076953830054865602134148),(1072,4422080338314117699579800034803847),(1074,1927609366165757972),(1075,1139514621251829812),(1080,3137845),(1081,125352446599209),(1085,1135039063399170237),(1089,13245334269153927553118),(1090,51177630859696522260652070950018383878),(1092,4686036006804967432262),(1094,140202431144086),(1095,1144014920733589556),(1107,1148541614467629239),(1108,1117012568181407864),(1110,1153054010859290769),(1112,572024230804963360),(1113,4612068853535994019869),(1120,115460348697398782632910958),(1125,11208491143),(1126,711649014467035166),(1128,4686036006804833099807),(1130,711638566623150133),(1131,118207634505758),(1138,1076430136238538784),(1143,1153054010859307153),(1146,4685968447312864141353),(1147,131948912320585),(1148,1116993323036344440),(1149,1148550411634614491),(1150,563012082606710825),(1151,9408663730892552978484),(1152,38387859407305048609513501),(1153,1148550411231920335),(1154,1445722007819182102),(1155,175929443983377),(1157,100617059221556),(1158,963852242866847796),(1159,2211017883516157902312198535028742),(1161,13208440776058035019846),(1162,15237582624166152822854),(1163,13577366650332836864017),(1165,126458266828947),(1166,38388006936194704312893469),(1167,531457195313987606),(1168,77380144857964065217847501),(1169,97867273379892),(1170,9408960997608909955229),(1171,3800484189479467655209),(1172,38388006967745193223880759),(1173,136904298184788),(1174,9445872500154502996125),(1175,563017031416029213),(1176,1031422181135917108),(1177,4686036008453496102941),(1180,1153060607929049303),(1185,124807187562548),(1188,21475762217),(1193,4685981958111276490793),(1194,13221675141),(1195,594279229125681128751108456592),(1196,81918448533532),(1197,572025877857435677),(1199,968361341596360756),(1200,38387859407305048609513489),(1201,9445872513899069415476),(1202,4686036006801745813524),(1203,8191322758108935544991),(1204,4612235513110284541984),(1205,1013428127551504567),(1206,1040455223410811063),(1207,123705595445396),(1208,1711436585663037499),(1215,104465886666804),(1216,72846082648514208632062006),(1222,76473450434700799683182664),(1223,4612194984565083021344),(1224,544992733207896084),(1226,886458763716739102561779728391),(1228,545000433883349024),(1229,118209782030471),(1230,37783433336941040001228877),(1231,118207835955252),(1232,991319),(1233,175928370339857),(1234,15301812341),(1235,1148550411231879313),(1236,1031422181739896884),(1237,633902378470167533839113682996),(1239,1116972980930379896),(1241,1144039658134085701),(1242,1148557009375469775),(1243,36574359997423614150574097),(1250,47189744013587044282319945255830585361),(1269,572025880273813598),(1277,21475762221),(1284,1035927977974374454),(1290,545000433883349040),(1296,118208708272223),(1298,118209782218888),(1299,933473892936837314568285249577),(1300,13208422760010325221414),(1302,175924612161553),(1309,21475090461),(1310,991329),(1311,81922609545268),(1312,9335137996365948010660),(1313,1720444885033467998),(1314,1720444885033271351),(1315,138551150108725),(1316,633902378027459205012183679138),(1317,1148536116574019782),(1318,3383607),(1319,3416445),(1320,139646433157205),(1321,4464643554372395196445),(1322,1153061708313116883),(1323,544759509646406076895413289100),(1324,118208238608436),(1325,1148557009912430812),(1326,140202162667679),(1327,3383679),(1328,3137917),(1329,77380587570808036982833302),(1330,87970662096948),(1331,2535603292889062655211326757535792),(1332,2576175539736601708340871393149008),(1333,1067421288924741716),(1334,123705729663112),(1335,108203214782563847118823494),(1336,85771907293237),(1337,1711436586065690677),(1338,139100503121972),(1339,1148557009912299708),(1340,1035927981531652233),(1341,3416405),(1342,4685981958111746572358),(1343,100616455241780),(1344,35061984963043896475254813),(1345,238717170945884180),(1347,123709488251039),(1348,1153061709319864508),(1349,3137857),(1350,102763159193687218027266068),(1351,2629943),(1352,1139531116677685405),(1353,1148557008301646014),(1354,9445872508951536042172),(1355,3837251552646789333009),(1356,77380661434346622581719092),(1357,1144039658134380649),(1358,1031427681043161140),(1359,81919253839900),(1360,783716505988866100),(1361,3416373),(1362,9445872508950931939516),(1363,9445872508949925167261),(1364,139099228053556),(1365,1148522920622260386),(1366,25703088160),(1367,139098758209588),(1368,140200551833772),(1369,702608275946250261),(1370,3449209),(1371,36574286196931569339588625),(1372,1026907584580100126),(1373,4464643554372395335712),(1374,120410952949910),(1375,3383655),(1376,107900983300638041969311782),(1377,999917327058518166),(1378,860291444220592181),(1379,1139534415481462938),(1380,1085494519158644788),(1381,631425288912419899384035377314),(1382,4353823444803162210335),(1383,1153061707440586911),(1384,37782916805584029322084372),(1385,85838345315523856779345932),(1386,9408663734191356371094),(1387,1035913684323213340),(1388,1080950780108546078),(1389,37783433413493434687594525),(1390,37783433390979284707082260),(1391,4169419053360532946964),(1392,562979093835186208),(1393,125351037247561),(1394,15301640289),(1395,3407904),(1396,8892344050210917433480),(1397,16912449633),(1398,522446697188851744),(1399,572025880273813596),(1400,1080982120351064196),(1401,87971400310837),(1402,38388006981251041686077478),(1403,4686035998005652791334),(1404,12214607926),(1405,27649777705),(1406,138551150108828),(1407,4169459609948582649888),(1408,7231862353554427674757),(1409,571987392601571360),(1410,92365486891048),(1411,11275083816),(1412,3121473),(1413,572025879938170912),(1414,123707340349576),(1415,87971467427973),(1416,572023680109289504),(1417,794711),(1418,37783433390979284707196964),(1419,37783101241478125596180500),(1420,139103523487844),(1421,842263300809064500),(1422,140202162569375),(1423,4686022485557503213606),(1424,1144032512986611838),(1425,138003139313814),(1426,77380144799411770892738717),(1427,1139543211976360020),(1428,1387172460595945508),(1429,8377402724799645886168792696168486),(1430,13909313462567795351593),(1431,1396185707164614694),(1432,720658412744638516),(1433,1396180759362314278),(1434,1396185707164639270),(1435,8322211925),(1436,2531376),(1437,14020097521898996146268),(1438,139652339056761),(1439,8191322751509583790132),(1440,115466288296764196480933943),(1441,522446697188818964),(1442,9445818464106941382829),(1443,123153423269973),(1444,563017031416119328),(1445,14020088513050675388461),(1446,118209782120500),(1447,314474552710761668426156384304),(1448,3991994022591623291395634858234270115495886892),(1449,123704789999668),(1450,1711436586065502237),(1451,1008924524165496928),(1452,122060220711091),(1453,15385147566807795408964),(1454,9445881507353758130336),(1455,93696104699460626541699079),(1456,4612208498112744235040),(1457,13245334266954702577686),(1458,68010121075104611535298600),(1459,1013429776952729672),(1460,936835043887792261),(1461,79172421296209),(1463,77380587552798587014054061),(1464,210015244501043),(1465,1040455223410835663),(1466,1396163716931960863),(1467,77380661434356521609183406),(1468,631424986754742959874925396127),(1469,531454996156563488),(1470,62870636653085369849487502),(1471,113945944440104512735600681),(1472,8191322731717166416004),(1473,131956428636233),(1474,87421241925768),(1475,10067542049),(1476,9408979012007419895968),(1477,923326994590113926),(1478,5192923331156999191128259740041336),(1479,113260906021007),(1480,67101286662874168734933134),(1481,175929444007953),(1482,1148541614467727495),(1483,38388006922706995309355049),(1484,1013428127484100767),(1485,4686036008453832147031),(1486,247724370334842902),(1487,136905372770529),(1488,8302025743298712887456),(1489,139103657705574),(1490,2621601),(1491,15033098325),(1492,118209782268051),(1494,125352446664809),(1495,113260906135695),(1496,1004372544281583720),(1497,2150128559605231334346751075393563),(1498,123709756727446),(1499,9445746393866908729503),(1500,136905372795105),(1501,11437719997411194495014),(1502,139650795937950),(1503,1044962122512515238),(1504,125352446558293),(1505,3121509),(1506,1607853794636234860),(1508,131948912320597),(1509,9187564039927511089359),(1510,123709756727494),(1511,122060220784775),(1512,109413689344135),(1513,1720444884832100455),(1515,1693419988264484965),(1516,139646433239125),(1517,123709756727443),(1518,17046683745),(1519,15200626083974682902576),(1520,13577312604388730732561),(1522,8264708851355110244382),(1523,126451958202453),(1524,9445818456958974943392),(1525,9445746396066401747101),(1526,572023680915013664),(1527,309521885896220996390659399721),(1528,10738647173),(1530,3800412115392620994589),(1531,126451958226985),(1532,16912425077),(1533,9445872513900143747260),(1534,1080990362929848404),(1535,1044962122310688903),(1537,8302025743298712567953),(1538,37783101291044111924101137),(1539,1148541614467629206),(1543,4464634540572782354461),(1544,1144019321397559454),(1546,1130529965207118029),(1550,572025879736918064),(1551,108203214782563847118823462),(1553,1148541614467727510),(1554,16913186940),(1555,131951059410985),(1556,15436030054),(1557,4686035992510107738141),(1558,122060220711071),(1559,1026920778719633462),(1561,72846082459336082153635976),(1562,1720444884832165982),(1563,1711437685778710620),(1565,4686017994055791927325),(1566,1153045214429700129),(1567,6051198665896525602885),(1568,140204443664480),(1569,4612194980716792381472),(1571,1720444885033468014),(1572,139103657795686),(1573,131949516365865),(1576,1130533264211607716),(1577,8302034746649542385821),(1580,1720444884831944759),(1581,125352446599252),(1582,287233222680611878381157646344),(1583,138553766912117),(1584,9445818456959444811983),(1585,114861087508177387602190381),(1586,1135032458745421929),(1587,1153045214564819104),(1589,6493974569610130817105),(1590,7047444454062500708488),(1591,77380661420845722727334094),(1592,881448370989392170525762625604),(1595,175929444081696),(1596,31434764750810444789424145),(1597,85770296369245),(1599,170430141227027),(1600,1117018059497611305),(1601,1080994217999442092),(1602,1657456612388724777),(1603,38387859416312250951458854),(1604,11843381714603595325510),(1605,9445881522749269713084),(1606,9445881522747390787746),(1613,1711437685778686053),(1614,633901773896662832674883518516),(1616,1711436585662906427),(1618,67402300461510731793621030),(1621,1148557009375445182),(1622,2621617),(1623,1013422626704695429),(1625,9298163434072474353694),(1626,126457663250599),(1628,4612068853535994011677),(1629,8228216230858358964254),(1632,14905446623357811671084),(1633,10920940888539839766533),(1634,139650191532151),(1635,7932955736241568268447),(1636,118207567093831),(1637,131956697145449),(1638,522447796901773332),(1639,1720444884563640379),(1641,9408965504507206557855),(1642,2271899778577775274351287710793772),(1643,12064648055249806393410),(1646,11843278096073809510408),(1647,3837138962656239288328),(1648,8523395679379461947524),(1649,76473265944715673285705885),(1650,138555176222816),(1651,1148557009912447198),(1652,9335178530961348853917),(1653,309519165813126866775161995317),(1654,9408852905719624155286),(1655,279808000370424893023302664236),(1657,9445872508951535780027),(1659,17114800369),(1660,2941239),(1661,572025879736918057),(1662,1720444884832075831),(1663,1004420922860011550),(1664,1004420922859913246),(1666,140204444623080),(1667,115460976102887664131235934),(1668,20871782441),(1669,123704991424648),(1671,117659019157544),(1672,1148557009912316094),(1674,9297978721614351212598),(1676,108202698242201285109932073),(1681,27649245216),(1683,3800277003554703802390),(1684,31435871586983913246162952),(1685,572025879736934441),(1686,13577312602188096593959),(1687,170434436194342),(1688,127243279797535159286792200),(1689,66498484090639526938181777),(1690,1144052860529279200),(1691,531454996156645398),(1692,107599010100150317097787465),(1694,1396172513025081391),(1696,7674638256168252850309),(1699,131407076188294),(1701,16980582625),(1704,16712081633),(1705,571987392802979862),(1706,8892375604549394137252),(1707,77380144830940816776732848),(1708,122060220809399),(1709,87970863521925),(1710,87971467501701),(1711,16980582641),(1712,118210789040294),(1713,13577312604388730871825),(1714,126458804101254),(1716,10671497351),(1717,1720444884228038750),(1718,14093884491596093464607),(1719,9932300297),(1721,122060220457095),(1722,1040455223410417811),(1723,10738630791),(1725,1720444884563509307),(1728,100617260753055),(1729,1085497268072390820),(1731,140204444623077),(1733,720662262109577349),(1741,107598678099293235598630948),(1746,16712081637),(1747,999917328669073543),(1749,37783101282021517358784529),(1752,38387896242240903784579113),(1753,136347495702613),(1754,4686036008453026349085),(1755,1720444885033427047),(1756,86871083065377),(1757,9445881521099398504670),(1758,170432154492950),(1760,15033098324),(1763,122060220809351),(1765,175928370397215),(1767,9335178527112722751676),(1768,1387177408398270484),(1769,8117414157133615906949),(1770,138003609215111),(1771,16643981409),(1773,8892344075504718553248),(1776,9445881507354093740240),(1777,123709488226439),(1778,279807395833728110513388732462),(1779,123705862897680),(1780,9408852908469007302810),(1782,13577312605488242302993),(1783,981889732597473426),(1784,131956831363177),(1785,100616052662408),(1787,1116979029250982008),(1788,4503234731599910820776388678795406),(1790,122060220711095),(1791,1040455223410442399),(1792,5172633491494854327299237135769750),(1795,252559716987521837668862312452),(1796,2031713),(1797,1387137825308483604),(1799,1720444884227964975),(1801,262463237744553761983627837444),(1803,9335079443514820132892),(1804,1139532208202645532),(1805,88512699531280),(1808,9482765964655509372982),(1809,1085497268072390852),(1812,454892702778392617),(1813,111225861386504545709457449),(1816,981897982156013608),(1817,93393799696300595745202212),(1820,549711269803552101045015560334),(1822,53175367100786874325550383670960996358),(1824,3023169),(1825,4685995463959604625428),(1828,1008892638194090080),(1831,1387155418165714973),(1832,123705862881296),(1833,9371648620262064889941),(1835,1026943868463816800),(1837,76473450434700800018735264),(1838,123707340349588),(1841,9150598491985956544632),(1842,9150598490336890331256),(1844,9335137992517052792977),(1846,628940642055373859503874424974),(1848,4612194980716792250385),(1849,136347495620693),(1850,16643711061),(1851,7342628397935618048132),(1855,15200626083974682845201),(1856,16979255381),(1858,108203030288100962167349295),(1864,124825944802264998271033414),(1865,633902378359604195426653110374),(1866,1148557008704381135),(1867,1121528257067221088),(1868,940927521757234856729092988978),(1869,108203546837467422882717769),(1870,8782570590695868201094666157965318),(1871,1035927981732978822),(1873,4612172453919945277469),(1874,2535563671855448907461402672087084),(1875,8523220018653901873302),(1878,111225344864159682556985361),(1879,175929444540433),(1881,9335169517714511872120),(1883,1139547610358268000),(1884,9371648620261259255829),(1885,1153061709319626942),(1888,522447796901904404),(1889,5940360554021262794772),(1890,9445872513899338244253),(1891,1153045214430625949),(1894,9150242665829321703544),(1895,1396185707164639254),(1896,1711436585126035509),(1897,86321596080264),(1898,4807223265279966923562076994928678),(1899,8781695141208057848015),(1900,131956831232041),(1901,68010121075103512023670824),(1902,1391668913397735465),(1907,9150305722822047088760),(1916,126459139006569),(1918,1396198906136027189),(1919,8560329705973995921606),(1921,1157564208629399648),(1922,1139534415614607388),(1923,1387172460864380948),(1925,4280153562098635743252),(1926,1387164214258737193),(1927,105015575683230),(1931,31133566489232894025179177),(1932,131956831748201),(1933,85771571437601),(1934,1080963974248079414),(1935,1044961022799651021),(1936,8412417925680925843484),(1937,1080949680596918300),(1938,1144040757646008425),(1939,2576165636820860997555479705477161),(1940,572023680109682720),(1941,1013431976714698897),(1943,70126220951312032729301127),(1945,3099179117818564100100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2750126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6a39fc6011279 0x9323f0cbcd0d9e 0x20fc6f688870352 0x233c3f08e31122a) (w 0x133c1f383ef09c6 0x9364a285ff0b02 0x12142918c0316c9 0x133c46784e50352)) (q (w 0x14820d4c94108a6 0xf1438d84ff1db6 0x13743fb8765129e 0x95c39b88050352) (w 0x37b431d8633110e 0x25042678937128e 0x1c6c5d285248353 0x21243de8db7129e))) (q (q (w 0x3caa12bc83f14be 0x37b40d488870816 0x250439f824d04ae 0x160401a84cf160a) (w 0x6a632a89450bfe 0x38c2126cba50a45 0x93421484250fc2 0x1ef44228ded110e)) (q (w 0x1a6c667887d10f2 0x9364a285ff0b02 0x9341f7c4791281 0x30b2126c4cf127a) (w 0x90441f89150706 0x9062ff8581052a 0x12163798d2d1451 0x133c26d8241119d)))) (q (q (q (w 0x1a6c2424241928a 0x214c52f8abf0bfe 0x221a242c85b108a 0x133c205841d1e56) (w 0x9340d482411282 0x18ea272c0350caa 0x11f44a68257052a 0x6a4120894109ca)) (q (w 0x24f42c085ff049a 0x19544a28035099e 0x148460a86ee806b 0x333a0d4c67508c6) (w 0x90666a87b107e6 0xd44a588110c01 0x138c1d84035927a 0xd449d424d89ba))) (q (q (w 0x195438a881a806b 0x2c1c4a0803512a2 0xd649e893b0c02 0xd601a8d0f1279) (w 0x1fac21e875f1c71 0x24fc0df8a870212 0x95e01b893b01d6 0x24f42e98d4b129d)) (q (w 0x13966158b3687e7 0x95e12b83f3119d 0x3ac7188b5d127d 0x254438a8c670f26) (w 0xdc49d8b9f04ae 0xdc1de87e084af 0x6543e7894e87e7 0x13bc46789510bc2))))) (q (q (q (q (w 0x252c36084f309e2 0x127449e848f173e 0x1aba247c8ab006a 0xd424782570a3a) (w 0x24ec49e86011276 0x123e23e893c84af 0x221c2ed841d08bd 0x251478c894b0c6e)) (q (w 0x123c4a68037173e 0xd4263894f1276 0x1cfa22fc257035a 0x12fc7188b5d0e2a) (w 0x25440d68035098a 0x95c075893f08be 0x12c3f940359276 0xd41f740eb9666))) (q (q (w 0x1ac201ac93d1276 0xd601b80350b72 0x199c3ac879916a9 0x21943f784510cde) (w 0xfbc6a8803484af 0x3caa01ac93d1276 0xd41a843ef8852 0xd462618aa4806b)) (q (w 0x117e56386270071 0x3b5a247c4e91151 0x1943c644bf87f6 0xd82032c2ef017a) (w 0x2dc17a451d9a96 0x1a05bc699057a 0x174e4e78e8108fa 0x14762e984770a39)))) (q (q (q (w 0x2f415e86871c79 0x65456645d385de 0x168c37545db8d4a 0x244a2f0c6c316ee) (w 0x320c37546019106 0x1bc4d746278dd2 0xa7c054803500ea 0x4241b0406f851e)) (q (w 0xef41db843080eb 0x297c5148bd28c6f 0xd232ac5ff157e 0x1ae43fa46a5953a) (w 0x127c02785588d83 0x1ce43c486651452 0x13e5278ca10dae 0x147a24fc68114a5))) (q (q (w 0x15ec0c0451f80d2 0x1bae68a89748303 0x1bce63d8785118d 0x1cde4f08e8113e5) (w 0x1cfe005837b1aa9 0x1a3c2c9071125 0xef426547938d4e 0x3b1419644cb8766)) (q (w 0x90c1258415012e 0x94475d8d110b9a 0x92e38686c3006e 0x2f82128c2e10de9) (w 0x36412b42e1883a 0xcb628e89ba84af 0xd211dc23b0069 0x19f417341e183c2)))))) (q (q (q (q (q (w 0x38416582e885cf 0x1e6679088b4882b 0x1f3e4dc84ab1169 0xb723f0ccf91a31) (w 0x299444f42dd81c2 0x1fde087890a8feb 0x26ba402ccf905f5 0xf92408c103021a)) (q (w 0xb9c23343e58b9e 0xb9e086812700ae 0x13b440dc655107d 0x34241bc5ff03ee) (w 0x34634585d91942 0x35dc095802d0181 0x219600d89dc907b 0x246a038c0710069))) (q (q (w 0xd2441c0370206 0x2d421f4c3e911fa 0x8dc01a48878cca 0x9ce1398e06846f) (w 0x3cca455c10f11fd 0x165c50c48c78042 0x30c0b348cf8b02 0x30e12383250112)) (q (w 0x38a0b3c7f5135d 0x224a113c171044e 0x91e44a889f08e2 0x1fd6427819d002d) (w 0x23c60ce81991149 0x236c479c47d11b1 0x244e073812491ff 0x38400b81951199)))) (q (q (q (w 0x11c446e491981d2 0x1cc44048dd91b6 0x220645288cd0336 0x65c00b807310fd) (w 0x4ac0808881032a 0x5e0c881251aee 0x246408588cb0609 0x5e0c882c7002e)) (q (w 0x41c16380550609 0x41c0c88129002e 0x11c44544881802e 0x18c41e08d51121a) (w 0x28fc1da80c10776 0x3c17780e901c2 0x5e00b88811cba 0xed600b80e71cb9))) (q (q (w 0x18c600b80e7170d 0x644474819702cd 0x354449180c082cf 0x11c43df4881858e) (w 0x65c46e47bf8cfe 0x59c3df8073048e 0x43c08581011102 0x4ac1da81910c62)) (q (w 0x5e0c8801701ce 0x59e42781991199 0x2994123cdb9062d 0x41c085810102ce) (w 0x22ea0b3c0170322 0x2a8478d88970336 0x484039802d1216 0x5c007819101d2))))) (q (q (q (q (w 0x39c16a431782ce 0x6440b38124876b 0x1efe6b487f48c63 0x66c44b863101c2) (w 0x5c46f83b51176 0x3c6a1dac31702ce 0x39c07088f10f7e 0xed45c38317002e)) (q (w 0x244c45d431782ce 0x59c18b81950332 0x6a00bc191002e 0x1c741a8416788de) (w 0xd463618c8a862f 0xed627d8501012d 0x362a318cc510dd9 0xedc25647bf8356))) (q (q (w 0x12b638b8de0876f 0x1fd6400847d100d 0x369a275c71509d5 0xdc75b45038a06) (w 0x1fce34c87f2909f 0x4d2024c17b0091 0x1cc5804135898a 0x1b0634586c082f7)) (q (w 0x2922440c03718dd 0x3c28948cd8e2e 0x3ae34c80ea8a27 0xa4a3d8c5bf0f61) (w 0x1c440fc42938b06 0xdb6305836c83f3 0x335246ec69f16c5 0x1634169490d8b7e)))) (q (q (q (w 0x244e0ca8b1085a7 0xf721e7c607079d 0x6ac14543dd8b0e 0x89634682248517) (w 0x1dda217c00f085d 0x16dc01a47778d12 0xab615680348b6f 0xd2157c2af0069)) (q (w 0x16d401a41dd83ba 0x16ce2d980348b6b 0xd22d4c5a90069 0xacc01a45ad8b5a) (w 0xaa615480348567 0xd2153c2a70069 0x1dc01a407980f2 0x77e0ef803480ef))) (q (q (w 0xd2101c2030069 0x81c01a4205840a 0x82e1058034840f 0xd20f1c1e30069) (w 0x82401a422f845e 0x8ce11980348413 0xd2118c2310069 0x8d401a42398472)) (q (w 0x85e10d8216806b 0x852109c21b0425 0x86c0f642158436 0x7a610d81e883db) (w 0xada11ac21b0569 0x86c2de42b58436 0x16e610d85b8856f 0x1f1a03dc21b00f5))))))) (q (q (q (q (q (q (w 0x7842a6421b8d36 0x153413581e88b7b 0xa0410947c78a92 0x16f62d985bc9233) (w 0x142248dc5b71771 0x35445c084670212 0xf041b183650182 0x1fd44d7800f0776)) (q (w 0xd8c237883a86c7 0x26bc400880719ee 0x30ca1b1c0c10fea 0xf0604382b3035e) (w 0x142603b8ba906c5 0x2b5419e845d0ee9 0x8241b141198232 0x1c2c2b48dfc88bb))) (q (q (w 0xe8615983a08eeb 0x1fd651180371425 0xabe15782a9049d 0x21c0bd83b706f9) (w 0x6ac03a88110206 0x1a8c29a82da80eb 0x1a4c3cf87ab057a 0x19d43af846a82f7)) (q (w 0x38040c7818d0ce6 0x6840848505027a 0x5745478dca827b 0x103c26c418d853e) (w 0x12dc1b786da86fb 0x11ae277848e881f 0xd8a247c69f05e9 0x2e00a80110016)))) (q (q (q (w 0x1c7c6338be907e6 0x13662cb89ba802b 0x2ba403c2090601 0x7a2028c0b300a2) (w 0x1f7c4f940338066 0x1c41b147df93e2 0x248e06f83629077 0x24d6104811b060d)) (q (w 0x24de45a847d116d 0x248a49dc0790251 0x43c09481251336 0x148a49ecbf11247) (w 0x4041b1493f9dfe 0x3fc1b1410b8216 0x4fc06540ff820a 0x41628281188197))) (q (q (w 0x4664de847d13a1 0x5944a0cc3f1809 0x16d409582ed13ea 0x1ac4693807703be) (w 0x91c50088590546 0x2da467386a3112e 0x3bc5ab89791c92 0x371c1fb84030802)) (q (w 0x140452583191ab2 0xfde52e803713ee 0xf44fa83691809 0x225c35881df0b6a) (w 0x4ac0c881ab10b2 0x2e2c04680770d46 0x43c0868b5712f2 0xdc4fb891101de))))) (q (q (q (q (w 0x23637f86ae807b 0x1a346668979126a 0x4a406680e70322 0x119c1cd8071024e) (w 0xd6c500803d08ca 0x1f244de83f70756 0x234183403d806e 0x43c6ac8467196a)) (q (w 0x6445bd408d806e 0x1a8c093812901ce 0x27da1d5c03713ee 0x337a232c03702b6) (w 0x1bf444b824700d2 0x2344bc81f708ca 0x16041fb803d053e 0x297401b89bd13ee))) (q (q (w 0x23618c808c807b 0xf601e8cf713f9 0x1e7c22a844b1ba1 0x25e21fbc53d103e) (w 0x23f41fb8079144a 0x301444b81ab0dfa 0x27f4357870d1402 0x27dc4fa836f19ee)) (q (w 0x27fc4e889bd006e 0x35cc10a43f78232 0x16d419d86ff08cb 0x1abc35883050606) (w 0x337a280c037021e 0x15c0368b1d048e 0x2ccc4d446ff80c6 0x1dec52686ff06c6)))) (q (q (q (w 0x1a8c1d580630452 0x7dc6c389fd053e 0xeae4ff803713ee 0x26a437fcd091665) (w 0x361c4fe83ab16ae 0xdc4fb81f70d46 0x27f42c0888313fe 0x14044bc89bd1b0e)) (q (w 0xdc4fb803d0cfa 0x16d4358403d93fe 0x27fc1fb803d0757 0x116468c403d8232) (w 0x1a845268abf05ee 0x3cc69b42f783ee 0x1b6435c85d70fb6 0x2dd2079c68d0dae))) (q (q (w 0x27421fbc1f71a12 0xf422cc9e3174e 0x3c3417b8794807b 0xbde2be852f057a) (w 0x27fa35cc06d06c5 0x274401b8935968e 0x8961b78224928b 0x2bcc46f883310bd)) (q (w 0x27f458b8191032a 0x12dc11289f51b0e 0x364488835b1402 0x278c44188bb13a2) (w 0x274401e89bd174e 0x2caa419c11913fe 0x7dc351885f949a 0x2c741c18afb1223)))))) (q (q (q (q (q (w 0x1bc446f8be5128f 0xa4c65080649297 0x19c527877f108a 0x1edc3dc80f1075a) (w 0x2e745b08cdf0f6a 0x65414f81f71476 0x25e4163850080cb 0x16e44f1894b00ca)) (q (w 0x27dc4fc89bd174e 0x15d467b89fd128a 0x310425b868b0d62 0x22ec08c89ff1066) (w 0x55a032c9d1007a 0x24d2149c1951766 0x16dc49a48339a0a 0x3412419c0651066))) (q (q (w 0x20cc4e849358b6e 0x12dc28d853c9067 0x27dc4fa8a0106de 0x27fc01b83ab06b6) (w 0x20cc4fe89bd08fa 0x2744032803d1176 0x133c0f78560807b 0x2afc52f8d6b1182)) (q (w 0x1d7c0c740658bfe 0x1f840ae451b88d2 0x8e416682ae8ac3 0x6444cc47e18ee2) (w 0x2452460c6871067 0x251652f8d6b1992 0xd5e08c835713fd 0x8a24a5c0e91261)))) (q (q (q (w 0x20dc32a83ad0ef6 0x15921d6c29f03ee 0x43c03281290f66 0x27f41d689790d36) (w 0xf450189f7137a 0xdc1ab8a011abe 0x2bea1d6c11913fe 0xeb44f18387122a)) (q (w 0x27dc4de8d5f13fa 0xd5c01e8a03006e 0xeb608c89ff1402 0x27dc01e85e31405) (w 0x3bc2474565806e 0x25e467e89450cd2 0x307c1c181ef1ac2 0x278c1d589f514de))) (q (q (w 0x293455f8a5f0aca 0xf450185ff0d36 0x27422b2c03713ee 0xa3c11881c70a0e) (w 0x307c1d181ef0c76 0x280c2ff869b14de 0xeac4fa852f007a 0x4644ff803713ee)) (q (w 0x138c6f281808a0f 0x69469e88df13a2 0x1be409486690d7a 0x265c46e80ef19fa) (w 0x21e466788290f56 0x27dc34d85ff104e 0x280c08c89ff006e 0x28ec45d45e3807a))))) (q (q (q (q (w 0x4a40d281ab11be 0x141c2f18979021e 0x20543d983ab13ea 0x159441f8ded112e) (w 0xf450185ff075a 0x4644ff803713ee 0x141e50085fb06ae 0x159638c85b70d65)) (q (w 0x15944fe85071379 0x4644ff8a01075a 0xe7c1d1831a875b 0x14bc34488890ba2) (w 0x1acc2da89bd13ea 0x27dc31585ff0e46 0xf450186d1006e 0x141e2db86b08637))) (q (q (w 0x27fc1ab831b13fa 0x27fa18dc3ad0232 0x1f322dbc1190d62 0x34d2134c1d104d2) (w 0x9a44e845e38b62 0xdc4fb8127019a 0x17ee18d811913fe 0x43c4f1846f13a1)) (q (w 0x16dc2f189f50bf6 0x4644ff83ad0da2 0x22ea2dbc9bd007a 0x49c07385fb9b6a) (w 0x274423789e3021e 0x178c4fa89bd0d12 0x280c2db80170d62 0x1b4408c89ff007a)))) (q (q (q (w 0x6442fd45b7875a 0x280c093812901ce 0x178e1d6868b007a 0x12dc0c8853b1175) (w 0x293c3d98c37069e 0x3bc17887a3149a 0x7dc01e8a030bc6 0xdc4fb85b712f2)) (q (w 0x1a2c08c89ff0636 0x9022f1c9d1075a 0x1ecc539856b07a2 0x2934437887d108e) (w 0xe9c10e8b1f15ea 0x178c34682bd02ba 0x7dc08b860b0bfe 0x1adc18d85b712f2))) (q (q (w 0x27e44cb8357075a 0x27fc01b89f70d36 0x46601e8a030232 0x90607481df05d9) (w 0xd218dc805183d 0x1bd201ac1ef038e 0x25143d94357955a 0xeb61058508874f)) (q (w 0x357c52f8a451401 0x254c11489fd0ef6 0x18c01e8a0303ee 0xdc4fb85890232) (w 0x266c4bc4509937a 0x11f414e89ff0a12 0x1c403689bd112e 0x274408c8053099e)))))))) (q (q (q (q (q (q (q (w 0x35846b28ac28a13 0x4940c88cdf03de 0x2eea2dbc037021e 0x7dc114877b149a) (w 0x162414e85b712f2 0xb40158077112e 0x220c4fb836300e6 0x26f423e89ff006e)) (q (w 0x464031803d1406 0x85208cc50913a2 0x44c5d483030502 0x46422c4113859e) (w 0x116603b812a8503 0x142611d8e9f046d 0xc1c182835f0471 0xd7e20985e48473))) (q (q (w 0x1dc117841506c5 0x5dc4cc422f80e2 0x82c2d48bbe8b6f 0xd8c555897e8bc7) (w 0x8da2f2c1df03ba 0x182c62342398472 0x160c0fb81528bf7 0x177c0ea854082a7)) (q (w 0x177c5e281d58d1a 0xf5438245df8d1a 0x17b41a886e710ce 0x77411d43518d86) (w 0xf561028055049e 0x1ace2d682070f21 0xd04787830f0c4d 0x1eac0fb8438861f)))) (q (q (q (w 0xd064298abf10ba 0x10e626184bd0015 0x152452087af0c1d 0xf841898673055e) (w 0x16cc2f3800f152a 0xf862778c608627 0x27a25ec6591699 0x2f3c3f586710506)) (q (w 0x13bc1c8840911de 0x17bc11a864e813f 0x10e464642358c52 0x13c400782a10987) (w 0x2dbc01d81e88543 0x179c00483b88077 0x135e21184d68a93 0x17be2788b950fa9))) (q (q (w 0x2b2a307c5a51241 0x189e3088651168a 0x17f40778a5519d9 0x2cb41a082f10706) (w 0x21743d584f103ee 0xf561ea82328ca3 0x193a373c4230015 0x2a2f8c4270be2)) (q (w 0x1dc1b146f997d2 0x8ea3c8c0710e0b 0xf2132c26504d6 0xb3c3c8426b947a) (w 0x20160ee88128fab 0x40608080e105a9 0xb5453f80e908b9 0x46c53f445d8202))))) (q (q (q (q (w 0xc9c402411b8412 0x1176087845c864f 0x118a402c2ad0461 0x1c2433a8dd51a8e) (w 0x1e411d44638e0e 0x1c1411d47078566 0x2a8458d82a907aa 0x78420a85b301ce)) (q (w 0x2ccc0fe85d287ab 0x69c18745d38d2e 0x2a4c021862316ba 0x1c44187c6c30aba) (w 0x2de408381c08c47 0xfec29341c189f2 0x1c442ae8043098e 0x23045ae43fb89e2))) (q (q (w 0x26ec4e587110aba 0x270434b8df108e2 0x13c2eb8cee8a4f 0x112c6508ed10c8a) (w 0x25cc15e8dd11a7a 0x1da40d68791144a 0x149c37b88b50d82 0x1eac3cf8a4f157e)) (q (w 0x1aa442e885510a6 0x27044e389bb0d2e 0x37c423e898b1386 0x13e342826b08e2) (w 0x10140f0811d167d 0x10c3118b5d0802 0x1c4c22e87110aba 0x1c14095452789e2)))) (q (q (q (w 0x191607381ad0b3e 0x2c40458099012d 0x109404b409980a2 0x200204bc0990852) (w 0x4245cc8bf1179e 0x25cc60788d9034e 0x1da4322845d116a 0x26ec2788df1001e)) (q (w 0x9ac238804f0d0a 0x20cc512404f88fa 0x2e945ae40998d0e 0x1fca058c7110aba) (w 0x20cc091455d81de 0x25d44c880cd0aba 0x1eac3b487910132 0x157634386a910ba))) (q (q (w 0x1c264ea86971be2 0x4245cc83931661 0x303c46d87eb034e 0x117434088b712ea) (w 0x3c3b485270c8a 0x13c38484f11be2 0x69c0e0404f84d6 0x13e027875a8383)) (q (w 0x10e21c9c7630015 0x2a22ecc8d136a 0x26d44c645278bda 0x1c26278847d1396) (w 0x1d6c414c26b009e 0x6b4633800a906f 0x13c438b87c909ae 0x19f45e8839a908f)))))) (q (q (q (q (q (w 0xe6e6ac8dfd09ae 0x22d4559819b1685 0xaf44d388471122 0xe6c4b948978d0a) (w 0x1c5c278847d112e 0x20dc368826b009e 0x173400548378eb6 0x25ca2e6c7170ea6)) (q (w 0x1a644cc475388fa 0xf642de8ef90ea6 0x109c63384ad0322 0x135c2f7800b0cf2) (w 0x13c38b87c90736 0x9ac27888370d0a 0xe6e3ad88290da2 0x1176278871708b9))) (q (q (w 0x211c45b819b1331 0x23bc449845d17f2 0x9ac027871709e2 0x1a5c4dc85851212) (w 0x13e3ad839b13aa 0x8c21cdc2a31d59 0x11ec01e445d83de 0x16f61ba8c70807b)) (q (w 0x12f600784bd114d 0x258a29dc1ad0a75 0xaa411d48298d86 0x8dc0308508906f) (w 0x225e27d800a80c3 0x15b42b78397080d 0xeb411c4407975e 0x14cc062820b021e)))) (q (q (q (w 0xdec2a643ad8b52 0x1c44150456f911a 0x21c14780a88543 0x65c3d98891069a) (w 0x216449b8a4d0322 0x2364203874b0fe6 0x1b742b780ef0212 0x13c29985a903c6)) (q (w 0xaf434c87690f22 0x113c42a456f92e6 0x15bc66589bf0d52 0x271c4b989cb0d32) (w 0x13c23e85130542 0x1d6c13584f10d0a 0x1fce0878ac28adf 0x13c10588c189e2))) (q (q (w 0x1d6c135856f11bb 0x237e213800a8adf 0x36ec33986270dba 0x242647d871709e2) (w 0xf400789218eb6 0x15be027856f0b5a 0x7fc1ed887b05d9 0x16a40f0854b0a9a)) (q (w 0x1c0c00543db8a66 0x1c0e30b870f06a2 0x7fc12782c905d1 0x14cc56481e10d66) (w 0xb92359c5ad001e 0x1c4426142e58592 0x3a54261487b89e2 0x974261c4f10e22))))) (q (q (q (q (w 0x2536007804f007a 0x191627887690c89 0x253e23e84bd12e5 0x13a4a8c03d0ade) (w 0x127c46c495d87b6 0x11f43228dff126e 0x254434c895d1996 0x13c00784c3129a)) (q (w 0x15be3ad803d0ade 0x15bc322c5ad1241 0x15be01e804f001e 0x15bc490ca3d13a1) (w 0x26e42cb855c929b 0x1d6a2aec94d0ade 0x15744ed48dd91ba 0x253446e89750d32))) (q (q (w 0x2534322875b0ade 0x31aa2aec04f001e 0x18ce31a8633051e 0x144a322c8dd1299) (w 0x245c44988dd96a6 0x1aa44e9885b108a 0x2fe44ef859712ba 0x3c27884c31372)) (q (w 0x25344ed855d009e 0x15bc32289750d32 0x2424490455d8eb6 0x15742d6856f001e) (w 0x1d12027c75b009e 0xdc6121833b06e2 0xc0c385862505fd 0x25ea17fc371060e)))) (q (q (q (w 0x19dc17f43718f9a 0x11a41c1891085ff 0xc2414282148abb 0x85202fc05f0e16) (w 0x252402742858506 0x1a5c354885d0f7a 0x270402785990d0a 0x15be23e89c708fa)) (q (w 0xb3c16d80cd076d 0x6ac69942cf8576 0x191634c821c8c4b 0x1d164578d5d1115) (w 0x24da3bac7750a59 0x22340058caf1972 0x11f44b9896d021e 0x13c12e8173053e))) (q (q (w 0x2536322885c9117 0x222c4a8c69905fa 0x976027868504ba 0x234a445cdff11d5) (w 0xcf4479495d9bfe 0x356433a867d0eea 0x25444ae48f389e2 0x144c12e888b11e6)) (q (w 0x15bc342800f0542 0x976027803d09e2 0x4a2b7cc4b009d 0x32ea12ec75b04ba) (w 0xb2c24a488b8332 0x27415a44958592 0x9744a7803c813b 0x1b2c18a870a91e7))))))) (q (q (q (q (q (q (w 0x5ac0f584910c3a 0x21c00284f1044e 0x1b245b9800a82d7 0x31b438541eb8cea) (w 0x21c0b588310c3e 0x3a43b484f100e6 0x15720b5ccaf03d6 0x27ec31042279a5e)) (q (w 0x12460778699190a 0x1aa4110c22110b9 0x166447986990c3f 0x20c2364c685009e) (w 0x2b41758a5719a6 0x19f41c8802d0052 0x223423481230cea 0x39c2cf80c11846))) (q (q (w 0x1e6a365c76909e2 0x250c0ff4325864a 0x23ce1c884688f37 0x1b3218ec0e30639) (w 0x1c4441446cd8592 0x25463b6889c9053 0x257612e84bd0079 0x1eac0fb84f1044d)) (q (w 0x161c354885d10a6 0x89e34c8685142e 0x424473816b12a1 0x1a1400781ad0d96) (w 0x89c27885130ade 0x1b2401e895d1306 0x1eea0b5c04f04ba 0x303c47347bb8212)))) (q (q (q (w 0x230c1cc889d0f76 0x13c428980e902d6 0x15bc354885d0f7a 0x260c34c825d044e) (w 0x13c01e86c912ba 0x212a0b5c75b0d0a 0x2482113c2c5086e 0x101443d425d82d6)) (q (w 0x25244ed44058086 0x33841bd854e886f 0x27542e781c712da 0x1a5c36a89d305b2) (w 0xbf447e86630cba 0x2a8c5278ab513be 0x19e43da87b7080a 0x356421b8687111a))) (q (q (w 0x276c00784bd021e 0x13c4027816b12ea 0x2534354456f84ba 0x5ac4ed85990d0e) (w 0x1b262b78699009e 0x7dc3548ed51511 0xa244ea834110ce 0x2a4c261829f0bfa)) (q (w 0x3c4ef87110086 0x1a640b589db0b32 0x1b2412e804f0ade 0x1eec3c288b68513) (w 0x275428986cb01d2 0x3c0d381090aba 0x1efa1a0c4f113b6 0x167c1b180190922))))) (q (q (q (q (w 0x127c0d888b7153e 0xd0446d876d1126 0x97427885990ed2 0x1ef442986810d92) (w 0x216c422885d0f56 0x15bc34c828905fa 0x976027816b13b6 0x5ac12e89a1139d)) (q (w 0x97602c828482d7 0x225a142c10f0ef9 0x1c3c655861706a2 0x1b5425987b08513) (w 0x24245fb43418dae 0x15d40b5804f001e 0x1246027859d1376 0xe4a261c0cd02d9))) (q (q (w 0x13c438b89b5011e 0xf4384816a811f 0x3a621c9c4710ef2 0x2ad435486630cba) (w 0x1ed43db8aa3149e 0x253c2b7c685069a 0xe4e3ad803d0726 0x1b262788c6703d5)) (q (w 0x1a141c986991429 0xe4c23884908727 0x18644334393807a 0x224215cc2b90e06) (w 0xa7423e816b134e 0x1d6c01e8393009e 0x9ac047875a807b 0x269c0b5439382d6)))) (q (q (q (w 0x9ac51688930eb6 0x2fe4354885d0f7a 0x275434b804f0726 0x109c5674393807a) (w 0xe4c46d833d0b9a 0x5ac1358717007a 0x13c452a8d588727 0x1d6c0b586110e2e)) (q (w 0x1aa21c9c26b0726 0x13c0478bf90ca2 0x1d6c34c816b0e2e 0xf41c9897504d6) (w 0x2fe441986c88923 0x1c5c278808f1b76 0xe4c4ba869904d6 0x5ac01e849113aa))) (q (q (w 0x183c005426b8eb6 0xe4e308871711f6 0x9ac248c59d1371 0xc0a01ec03d009e) (w 0x21ea027c00f05fe 0xab4054426b801e 0xbfe04583a08153 0x8fe11f890d0d59)) (q (w 0xe8600785ad1211 0x27822e6c5b31aad 0x37c065460f9ca6 0x1e42065c43d0206) (w 0x16b410587e11752 0x170467e80fa8c33 0xeb454d46518b8a 0x1a5e01e8f251312)))))) (q (q (q (q (q (w 0x234c55c83ad11c5 0x332a356c8d90b0a 0x1542364cdf1075a 0x1064715455183c6) (w 0x28743e68a108d97 0xcc31846d5939a 0x5c4339837f04ce 0x2d6418440338dda)) (q (w 0xce40c782830ebe 0xafc5a14267821e 0x6843c88df28673 0x39041cd46319106) (w 0xd6c4e646739d5e 0x2362384c4791392 0x272431887858082 0x4a2318c4790e12))) (q (q (w 0x68403c87098212 0x1c260d087088f63 0x33323f0c8830f22 0x2362425c6930896) (w 0x67c0cc88910f62 0x11e431889731096 0x186600786188c63 0x26fa33bc6770dd9)) (q (w 0x18c44ee484b8756 0x22361ad89e090f7 0x21ec44687e111a9 0x1ec446d46318c62) (w 0x1ec60cf81991126 0x18c446284ab13b9 0xea427d852690f7 0x13ee007861714b6)))) (q (q (q (w 0x2b12293c4790f9d 0x1c341da85e10bee 0xdc52d83a914ee 0x15d41d345e1801e) (w 0x10ac08486b10fa2 0x22dc02088db13b6 0x12742b285e10c1e 0x149e318887b0a4e)) (q (w 0x2b8227dc4fb0bc1 0xaf466686a30296 0x12a44ee414b8d1a 0x152a2f0c527146a) (w 0x52c37545f78b52 0x10ac379815110ca 0x1f8446d460f8952 0x1bcc25487b10c1e))) (q (q (w 0x149c57585270bc2 0x93c16683028a4f 0x52a166c00f0666 0x361c21b414b8332) (w 0xdcc2ae89d30f66 0x2c741c189b90b12 0x52c46d8cff0212 0x21943758b9713c2)) (q (w 0x12a425889dd0856 0x4f21b9c5270da2 0x3b141da413d867e 0x3c36183a90e1a) (w 0xed623c842a867f 0x10de6eb80371382 0x54c2f0c01b12e9 0x277c4ed888d0c1f))))) (q (q (q (q (w 0x10dc6eb83730a4e 0x183e30789da8c63 0x2362361c10f1279 0x1b0a3d8c6c30342) (w 0x14444c387e19d86 0x222c56f487b8896 0x21ec3f089890752 0x3c225849d0a22)) (q (w 0x140433e808c8753 0x157457d408d821e 0x6344758cb30212 0x28e4507808d0dd6) (w 0x2f621d4c3a90b06 0xea61d4850186b6 0x282c0e88e3305ad 0x28cc52d833f0b9e))) (q (q (w 0x1a4c24e83a91462 0x1ec44b9433f8896 0x54c14f86ab08f2 0x22d219fcbc9067e) (w 0x18c4255833f08f2 0x10dc6eb83730a4e 0xea60fb8b34867f 0x375c19f8d5f15d5)) (q (w 0x31244fb433f86e6 0xcfc6a589d086e7 0x12ae1f988de886f 0x14463ab871f1d8e) (w 0x1a3424b452793a2 0x1f8c0d488808c63 0x1c5427584f10a42 0x6de38a81b68353)))) (q (q (q (w 0x25d40d685c713c2 0x6c21589db13a2 0x127421b8ce50a4e 0x3bf44a24437867e) (w 0xf4425d4527949a 0x1ec619f81188dd7 0x3408947e19a96 0x10a40054113806e)) (q (w 0xdc0d447e3884a 0x21ee5d08b988353 0x220600781ad0fd6 0x222e4c182bd1b61) (w 0x21bc3b28927047d 0xfb410e84e3052e 0x260c473888b169e 0x1a4c34d8d2b143e))) (q (q (w 0x111c0da423f8d6e 0x1bfc10e8ec103ea 0x23f414f82bd0d3e 0x220411f8a1712fa) (w 0x128c34980370d6e 0x6b436181490966 0x26220dac49d0a22 0x6dc50e8a3302b6)) (q (w 0x6b43618511036a 0x339421b8037093a 0x6d63d8833f0fc2 0xd8a0dbc77306c5) (w 0x4a4095810d01ca 0x6d40d688830f22 0xaac2f841b58f62 0x8d4363824f0c52))))))))) (q (q (q (q (q (q (q (q (w 0x109c18b82630b46 0xdc3ab800b0bda 0x3c27f871b09f6 0x14845e584aa83eb) (w 0x6a638a84f10352 0x644458869b13a9 0x109c290852b099e 0x1d5c38f83f30016)) (q (w 0x275435b860f006e 0xa0401b8d4b19ca 0x8fe14081a913c2 0x2782131c91b13b5) (w 0x10ac00d89750b8e 0x8fc6a58ce504c6 0x22c211fc2810352 0x22fc26781910d36))) (q (q (w 0x12dc35b85210a56 0x7d40058ce5084e 0x12743ab871f07e6 0x125a0fac119006e) (w 0x34ac4614263899e 0x4646a58ce5096e 0x213c67241f583ea 0xdc0fa88bf096e)) (q (w 0xa5e6a58ce483eb 0x6a40fa88c9096e 0x22f20fac49d0232 0x22fc46488c30172) (w 0xeac6a58ce5096e 0x4640d481f51236 0x127401b81b5047e 0x396c0054119867e)))) (q (q (q (w 0x1c7427981a3164a 0x160c1e48d6a836b 0x21c1b141f5853e 0x25e0d783fd012e) (w 0x99a0d7ca5f188d 0x1c8437683231d4e 0x356433a867d020a 0x3742082c00f0212)) (q (w 0x5846748a351672 0x167c6ea818b019a 0x37fc4c285310ebe 0xf7c51782a3020a) (w 0x3994005889f084e 0x14942918ba1176a 0x6b427987eb0212 0x109c2354161801e))) (q (q (w 0x8fe38e8b8d0a4a 0xa3c15884c30c61 0x99c0288ee684cf 0x1ea133ca350116) (w 0x28342d2853317fe 0x2a8c091849b1432 0x1ed406686630d36 0x65c5168e431162)) (q (w 0x1adc4088267113e 0x11ac51b8caf084e 0x58447484cf09e2 0x8fc51a89dd0d26) (w 0x57411e4267835a 0x35643d98985149a 0x22a444f843b145a 0x108c213842d146e))))) (q (q (q (q (w 0x99c29285230e2e 0x28d4315816111d2 0xbfa133c1ad047e 0x33409242b180f2) (w 0xac444f81971c86 0x11ac51b8caf1022 0x23a40d684cf09e2 0x12c271890e85ff)) (q (w 0x2c0c42c8b491162 0x261415e869f199a 0x1adc21d81971ab2 0x10b451b88a9113e) (w 0x148c38b8423084e 0x28d413382ff0a4a 0x26b44ee8693047e 0x27fc0b088e9035a))) (q (q (w 0xbfe08c849d067e 0x28dc267844b092d 0x27fc27889dd0d26 0xbfc517829f067e) (w 0xa3c24b43c98232 0x1e409180b3019a 0x22c4ee86930792 0x13a426781ad1cca)) (q (w 0x32bc40884f1146e 0x27fc24e816108d6 0x12ea1e4c119067e 0x297c62c86bd148a) (w 0xd4c37d87b30c0a 0x65c1518923130a 0xf1465783c9113e 0x133c278846b146e)))) (q (q (q (w 0x6b40a889ad1446 0xcfc4ff816111d2 0x46417f8a2f093a 0x28646ae8512878b) (w 0x10ec6ac898502a6 0xf2651781ad1cca 0x2fc21efc96d0861 0x32bc1ef89851dfa)) (q (w 0x21140fa8a190a26 0x1ecc3dc8a4d14be 0x1b441e4889f145a 0x5444d686f10e42) (w 0xbfc517816111d2 0x6b41e285250a46 0x127419f811913fe 0x144c6fb8d5a83eb))) (q (q (w 0x148c73287c90d9e 0x144c15b43c9835a 0x19e42188f1f195e 0x148c4538d591742) (w 0x18dc52b43df835a 0x286409585130052 0x26146e8815d019a 0x1ed45268aa307be)) (q (w 0xf2444f8a2d0f66 0x2e2451a88fd141a 0x23a40fa8a370ed2 0x148c17f8a2f02c2) (w 0x4644ff81ad078a 0x2f7a0fac49d067e 0x17fc293815f00de 0x233c234812500b6)))))) (q (q (q (q (q (w 0x144c40883631432 0x76a02dc985145e 0x71c3b780750a6e 0x2a8c35f8b290f12) (w 0x354c13887a30536 0x13f407783231d9e 0x16c00c80e50f7e 0x28940a0812d130a)) (q (w 0x1e44e486c5158e 0x288c6018e650852 0x1a4c291840b145e 0x1494378872113ba) (w 0x1baa02dc00f035a 0x35ac31c848709c6 0x32bc218406f8bfe 0x2e840378a190a26))) (q (q (w 0x211476780ef08d2 0x1ecc3dc8a4d14be 0x227c0cb82a306a6 0x1bc439086d100b6) (w 0x23a40a889ad1446 0x149417f8a2f02c2 0x12741e285230816 0x6b40fa86c3130a)) (q (w 0x1be08c833f13fe 0x291c19780a30151 0x50c28984fd010e 0x10ec6f487c90d9e) (w 0x2e242918c031cca 0x1d63b48791035a 0x16a429986dd0861 0x1a8c04a8a19141a)))) (q (q (q (w 0x3bc65788590cba 0x293c2cf812306c6 0xd4c66687b5019a 0x1d444f81970546) (w 0x2e243c88a350d1a 0x26140378a370ed2 0xf1429181f50d86 0x58447482ff145e)) (q (w 0x4644ff849d035a 0x2ef4562406f867e 0x24e41f0800a812b 0x2832054c71d0ec6) (w 0x2a0c0e381d10386 0x50644f829d046a 0x2614327828f1501 0x50e34983030c52))) (q (q (w 0x15a454087711309 0x16b4329864b051e 0x17b420b8a630286 0x43c32141438d26) (w 0x3640a0415f81de 0x2544ee815f0286 0x145c2f683170b46 0x13cc23581910362)) (q (w 0x2a411f871d09de 0x24ea0a0c6f1118a 0x1a4c72141438362 0x23a40ca84cf13ba) (w 0x3644ee41db89e6 0x3c0d3887a83eb 0x72410587f2846b 0x2f4c16b878d1432))))) (q (q (q (q (w 0x297c55187ad078e 0x1ed4331866909c6 0x2d0c72183390f66 0x288c11a88e91476) (w 0x28bc6668985135a 0x2ed4732423588d2 0x6440cd8523113e 0x129425a815f046a)) (q (w 0x7d40ed89dd0d26 0x1bc462849d0282 0x7d619f811913fe 0x8d651a84b713b9) (w 0x46403788c503ea 0x2c47d87c883eb 0xb5e2568903084e 0x28dc11a800f1015))) (q (q (w 0x27fc03788c503ea 0x1be24e833f0232 0x46634d85ff04a1 0x20420fac6070e8d) (w 0x1734506423580ee 0xbfe3468b0a84a3 0xc22191c1330e69 0x1d7c4b3867d04ba)) (q (w 0x93e007824e84bb 0x219a184c00f1061 0x3c1b2432f801e 0xcfe00783ba8673) (w 0x33821b2c00f1939 0x3c67143bb801e 0xf7e00785a0878b 0xcca1f6c00f1bfd)))) (q (q (q (w 0x3c5504333801e 0x7e600781f887fb 0x151a20bc00f0f89 0x3c0884429801e) (w 0x10de007853e8223 0x9f219bc00f066d 0x3c73b427d801e 0x111e0078b988877)) (q (w 0x1962155c00f0555 0x3c1454487801e 0x125e00788cc8517 0x22aa255c00f1715) (w 0x3c1ea44ad801e 0xd46007835087ab 0xaba25ac00f0bc9 0x3c31342af801e))) (q (q (w 0x130e00789088977 0x101227dc00f0e05 0x3c1444405801e 0x3e00782b88513) (w 0xae6263871d0625 0x13fe51a86f715cd 0x20fa12ec25d031d 0x1ecc3e8451180ca)) (q (w 0x375c4ff45218a4e 0x35435d8e128a7f 0x24bc0fe827701e2 0x67421f874b199a) (w 0x9de35182bd0d1a 0x17fc032883f0735 0xcf402745478d36 0x393c4ee404f8a0a))))))) (q (q (q (q (q (q (w 0x23142938795067b 0xdac4434569945e 0x2d5465086c10706 0x28d43f582570bb2) (w 0x21bc51d80b111d2 0x2a8c3cf8abf0f6a 0x27743498e4f0f2a 0x272446789ad00de)) (q (w 0x28dc50c86a3145e 0x2864462853f0ad2 0x2c651789c9119e 0x17fc34d85110c75) (w 0x27143018dec8a23 0x1ed43dc8761108a 0x27741f380d91726 0x229c46088e9196a))) (q (q (w 0x1bc2888a370382 0x233c50c89ad1446 0x227c20e82a30336 0x28bc4e4810f0286) (w 0x231429f80b1130a 0x399401885128383 0x227c0ed8079024a 0x2ed40c8819b051e)) (q (w 0x3640af8ccd1d82 0xc64c289dd0d26 0x173c50685a90aa1 0x95c751836906de) (w 0x144c51a868d13ba 0xc451b84f10542 0x261415e89c900de 0x49c05f82308063)))) (q (q (q (w 0x35843c8874f072e 0x23045d48307060a 0x43c10583ed0286 0x14fc0e08031017f) (w 0x2a8c19e4031918a 0xfb44748a3b0f6a 0x231429f89850162 0x69c6fc825c8163)) (q (w 0x1d7c1fa810f176a 0x32241aa415f9bfa 0xe0c0af88e9032a 0x166c14f88c51bfa) (w 0x3641318a191392 0xc414f89dd0d26 0x2c451788c50a7e 0x10140ca84fe8383))) (q (q (w 0x13c40af89dd11d2 0x43c29f8031118a 0x70451b425d8162 0xdec06e41c184ba) (w 0x1ed45068aa30be6 0x227c0cd835515be 0x356428983ef0cf2 0x28bc14f81db1d66)) (q (w 0x43c5da896d0016 0x23a206ec9dd01b2 0x13fc0c881950ea2 0x1bc44ee80dd0e42) (w 0x43c5da896d0016 0x1dd40ca814681bb 0x277433a867d1166 0x13c41508c23146a))))) (q (q (q (q (w 0x43c0e080dd146e 0x2314018829f0162 0x143a018c53f145e 0x18b433285610746) (w 0x203426d858903ee 0xc6a058c15d0f52 0x35400140dd8d46 0x3744001c2bd019e)) (q (w 0x21bc0fe87ab0f3e 0x247461b8af5032a 0x33e34686a3057a 0x69c44f89c511d1) (w 0xf9c2778be911de 0x23c51b81411d66 0x26b4511806f0e3a 0x94206ac8c50062))) (q (q (w 0x2a04228828f06de 0x17bc0cd84270866 0xb5c26b889f099a 0x13c438b89a70f92) (w 0x35451a80cf146e 0x293439e87ef1a7a 0x36472787950f3a 0x1bc22989dd0d26)) (q (w 0xc446289ad1446 0x375c4ff82bd1392 0x2fd44ee40cf9432 0x33e50c88c5019e) (w 0x14bc2bd8ac10301 0x2fec3748a0d0b9e 0xe0c0f78303012a 0x1fcc0d386750cfa)))) (q (q (q (w 0x13bc5f483191bfa 0x277434d81411d66 0xc438e808f146e 0x14fc0878a191392) (w 0x153204ac0cf130a 0xd8c33c895503c6 0x13bc5e7831907ea 0x4c410d40d5821e)) (q (w 0x69c57984d4828f 0x2040a388e909e6 0x55c0ac812d00fe 0x21bc431876714be) (w 0x66c4d6806f186e 0x277406c868d113e 0x135c65a407f918a 0x13c438b88a71182))) (q (q (w 0x25451a807f146e 0x43c50c80310286 0x1fe29f80cf130a 0x28d42b88eb30281) (w 0x21bc5978c3703de 0x1a4c3ca879f149a 0x28dc15e89dd1c9e 0x18642d683a1130a)) (q (w 0x2314018806f00fe 0xb043ac407f8a7e 0x73c3cf8abf073e 0x21bc43182570392) (w 0x1a6c35b8c3715ba 0x20634980d90b12 0x64c1ec8787152d 0x57c44f84cd11d2)))))) (q (q (q (q (q (w 0x269c16b86790bd6 0x28dc611849709e2 0x283404a8a350102 0x2ed44ee80d904d2) (w 0x33c2c48985021e 0x288c4d6806f1432 0x14fc46289c90062 0x184c04f408180fe)) (q (w 0x28dc0a08eb3012b 0x14fc018871d011e 0x16946aa409f8102 0x2b745068369038e) (w 0x22a406c822504ae 0x43c4b68bb513ba 0x1bc11e86b7130a 0x23144e480310c56))) (q (q (w 0x2042a9807f0a7e 0x27e04f8a350d1a 0xa7450687ff1309 0x15d42d28d5900d2) (w 0x269c2618a55113e 0x28dc308871709e2 0x14fc03f8081013e 0x1ff2018c0311392)) (q (w 0x1e4203fc19909b6 0x206094812501be 0x27e40e843d0515 0x33e07a80f10e55) (w 0xab415385cf0789 0x145404580b30c66 0x1e402d811508d6 0x20fc2638ded113e)))) (q (q (q (w 0x17fc2e38527146a 0x14fc0d686c3130a 0x286451785810062 0x140c6fb412d9392) (w 0x5840848e630246 0x227a0a0c031035a 0x2f3c0088197026a 0x26140668df7199a)) (q (w 0x4601881ad0d86 0x227c3d98cad012d 0x32bc0cb8a4d1152 0x3bc408885905ea) (w 0x50447480110246 0xfec3c88a350d1a 0x28dc3e4876909e2 0x261435182bd025a))) (q (q (w 0xc429f81ad0d86 0x2e443c840119432 0x13cc3f581410ebe 0x14fc01881ad0212) (w 0x28d41078dd0825b 0x1a4c6f18e63047e 0x48c4ee80cd1bee 0x4d601881ad00de)) (q (w 0x4d20a0c4c7047d 0x227c03c83c11022 0x261403782ff032e 0x6b40a08a350d86) (w 0x211c51b41358062 0x4b44748141026a 0xc429f81ad0022 0x43c4a28afa8023))))) (q (q (q (q (w 0x162451b8153130a 0x4451789c91432 0x1d745f887c6825b 0x42452e84c50cf2) (w 0x23f450682b702c2 0x6b409683fb146a 0x28bc00880310a7e 0x9b406687388327)) (q (w 0x2ac44a4814f0f6a 0x19f433c805f066a 0x13c46118c070cea 0x64c0ad8985021e) (w 0xfec51a88fd141a 0xadc09687c90ed2 0x6b450c806f145e 0x17e00880310a7e))) (q (q (w 0x2f3c6fb81090249 0x441338e6309de 0xc429f81ad00be 0x2614087809e825b) (w 0x23a4516815d113e 0x21bc3de87ab025a 0x1a3451b8df7186e 0x28d442384ef179e)) (q (w 0x17c13381411cc6 0x6b450c806f0022 0x28da008c0310a7e 0x36cc4ff405f826a) (w 0x4b61c88e62813f 0x4d61c884ef127d 0x1eac74e80f505e9 0xaf434f8c3710de)))) (q (q (q (w 0x32bc03a89568283 0x13c436e85131cc6 0x14cc2d48141146e 0x1a4c4d6806f141a) (w 0xfb4474898513ba 0xc40d680110d86 0xa409540758a7e 0x10f42898df714ae)) (q (w 0x6b45b984ef179e 0x4940668ec0829f 0x53c4548caf1022 0xa7c0d682ef08be) (w 0xc42638161145e 0x64e0088a0d0a66 0xc40b0812d0fd5 0x2c244a4412d8022))) (q (q (w 0xef40a74161986e 0xc40d68080829f 0x18dc29141c18a7e 0x11ac454805b0393) (w 0x53c0e08811195e 0x4426382a1146e 0x14fc0968031035a 0x24a40bb8ece80b7)) (q (w 0x34c43780750f56 0x1bc4b282ff186e 0x26144ee8693145e 0x23a401881ad0d86) (w 0x16c51a853f025a 0x1e44587851280b7 0x16c51b876909e2 0x14fc01881ad0022)))))))) (q (q (q (q (q (q (w 0x440a7803080b7 0xaf4714819280eb 0x28bc14f89dd0d26 0x14b20a7c53f00b6) (w 0x84433e86790ae6 0x37c6fb8741072e 0x14ac21e86de8327 0xdfc1e982cf076e)) (q (w 0x7a43da854f1546 0x17cc019832b1292 0x28bc0d68a0d0a66 0x32bc0c989dd0d26) (w 0x26140878bb51152 0x16c2638075029e 0x4429f82a1025a 0xa7c4e483bf0062))) (q (q (w 0x19c2019ca2f00b6 0x18741c8870b1232 0x72203ac4f112da 0x1d473188a90792) (w 0x144c0028caf03d6 0x28d40b08a3709e2 0x4b4349805b0066 0x440378a2f13ba)) (q (w 0xce018853f035a 0x23a400883a100bd 0x16e29f8033025a 0x102433882830425) (w 0xe442778bcf00bf 0x99c731896d0c26 0xc429f803300b6 0x17d419b40118022)))) (q (q (q (w 0x171408c8a2a8063 0x163450240338b7e 0xe74534405b8b02 0x174459d85ff0d36) (w 0x1a340b08a1c825b 0x64e01b806a829f 0x42446b80e51149 0x19cc70d812b0252)) (q (w 0x2be40e0c5ff0a42 0x220c3c8819300fe 0x11e400d41c98832 0x11e44f041c98392) (w 0x15d403781c9039f 0xa0447b80110d62 0x224c11589de8393 0x1c2409481a508f2))) (q (q (w 0x9dc0a541db8212 0x275c4ef88db0e62 0x2b8c0ed84790292 0x76e23c85e08297) (w 0xdc02d806b0296 0xd6c44187910756 0x440e4828111ee 0x334728812a8297)) (q (w 0x19ac568891705be 0x33ac420866d0cbe 0x1adc1b782d30ba2 0x16c50e89d5140a) (w 0x27844d984548393 0x43c03241e39422 0x30dc34d897b10c6 0x7240f1812d0b8e))))) (q (q (q (q (w 0x107a02dc68d00b6 0x291417f899502ee 0x1a6c15e8ecf1ba2 0x230c0a38156825b) (w 0x6440d688e7019a 0x43c5128b0d024e 0x206469c812d1306 0x1e7c3b38abf14be)) (q (w 0x21bc43188690f56 0x15ec29786d70bbe 0x28cc4ed8a0b0d6e 0xdc229805b142e) (w 0x220c3c883ab0292 0x352c2858ce50d1a 0x44037814b0692 0x7043d987e880b7))) (q (q (w 0x1e12096c5770a4e 0x28942a38891034a 0x26f40968973021e 0x273426889cb1a96) (w 0x26fc2bb88830f22 0xdc4e089c70756 0x22d40668ed2825b 0x55a0a3ce4f1ba2)) (q (w 0x22d41be8ad30646 0x6440d580cd11b2 0x43c5128127009e 0x26e41ba814712e6) (w 0x366c6b181d71122 0x2064422880d03aa 0x21b44de879f0ece 0xfa4437886910d6)))) (q (q (q (w 0x272c39684551da2 0x15dc297812d06b6 0x27044e389bf0d22 0xeac3c8805b1386) (w 0x44441803700de 0x54c0e7404f8292 0x2bea02dc1db0326 0x54c4bc810f00ca)) (q (w 0x16c4fb8a030d36 0x146a02dc0371db2 0x19608484f3034e 0x1fac5db87510ddd) (w 0x1a7c10e81ba825b 0x51c6248a1a828f 0xdc50e89d50d26 0x4b60d3812c8297))) (q (q (w 0x44027815b0295 0x24f40af414b80de 0x24a0bbc4f3034e 0x142c01b884f029e) (w 0x64e1d38352829f 0xa7c6a585cb0125 0x43c01b81768377 0x6b475c8b1682ef)) (q (w 0x2fc406041c18322 0x17840e0893d15e6 0x26240878d4b0126 0x220c0a5814f0376) (w 0x1bc008804f00b6 0x230c0e2889c80b7 0x276c4738bf5145a 0x1ecc1f9871b025a)))))) (q (q (q (q (w 0x285c0fb8b2f149a 0x51a060c2bd006e 0x1bc06080930d1a 0x3060088a33009e) (w 0x6440ca893d1185 0x24c473868d1616 0x260c0878d4b02ee 0x16c5198b830182)) (q (w 0x16e027801100de 0x251a060c06b13ed 0xa040c686471db2 0x76c060c0370182) (w 0x23f404689f48297 0xd6c0a58a0112f2 0x1ac2060c3490182 0xdc046814b8b72))) (q (q (w 0x5de0608b82829f 0x9fc4618b5d0159 0x293455187b31c9e 0x1c5459989db0f46) (w 0x7dc35181770352 0x30450b814f1306 0x13c008803700b6 0x35a45f8880080b7)) (q (w 0x1aac5b588d9034a 0x272c34981608183 0x3044de8d4b1372 0x54c4b9810f0a22) (w 0x270476c8883139a 0x3064e3829f006e 0x3040a7815b12e5 0x13c02d89c1138e)))) (q (q (q (w 0x13e008803700de 0x16e1198a790475 0x3062b08665163d 0x1e04413801f15c9) (w 0x1e8c3d38aa3102e 0xdc57c804702ba 0x286a00fc5070b62 0x2e5c575414f847a)) (q (w 0xffc5ee8af9029e 0x141c3158037003e 0x2dc45f88436803f 0x224424d81a51ad2) (w 0x297c4d18479137e 0x21bc43187bd0f3e 0x4244418aeb186e 0x357c5ee801b0d26))) (w 0x7e283801f1b4a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51509978373944357034622153408469180422),(3,14362280022),(4,127008962437172),(5,14631420108),(7,9408979020804116897844),(8,136353871233077),(9,131949516423253),(10,9187564039927511048352),(11,12281348129),(13,16711606356),(15,628948804481543195180453822517),(17,139100167577652),(19,126033025614159698469126149),(24,9408979018605093445791),(25,9371454955033197338704),(26,8560081958505124519973),(27,2040039),(28,1139534965237276850),(29,42540427889220429376047691204699529257),(30,2089081),(32,69825498357791),(33,1148557009174143191),(34,126450683093077),(35,15435874401),(36,8302030241950000717958),(39,131955824721973),(40,7674638256168252833927),(41,122060220211335),(45,70126183859674299409661992),(47,328071750930453038590442319797388584206377),(48,70126183936238790938525736),(50,1035951623783301279),(53,126450683093065),(55,118205553811509),(56,9195020328),(58,631424986422679044703336316969),(59,9195003944),(60,9731907624),(61,648593671881523241),(63,38387564200849228763365407),(64,87971467542568),(70,1148554809546825911),(71,1148557009375469783),(72,66800826099900788803485832),(73,138555177050236),(74,9445818460258180980943),(75,4868335443788174236634706569470088),(76,64986514925173373531914293),(78,72543186926155968013262889),(79,136354475212885),(80,4503205020737253030085446568378502),(83,97019248719316160239206408),(84,9335137992517187502295),(85,16711950408),(86,1080987620459790493),(88,21103583761462891213088875331191046175),(91,11437526291494960537619),(92,572025879736934501),(93,76473007717344430653481012),(94,1491011),(95,8855477610603995389992),(96,21103604058728379688413205450165919782),(97,428375616455404435738861903924),(98,8560329705974398378119),(99,1153045214564933789),(100,8707894651364148551732),(101,118210050629779),(103,14647012062339440762884),(104,4237311747681774469810101278292298413587349508),(106,70126147159862378658979880),(110,272378244514577813822807261206),(112,10000425012),(113,1080950232232017972),(115,10537312308),(116,10000310324),(117,1396182408629755911),(118,702643465285042229),(121,34712057843815907153570502702141484092432425811972),(123,4685981958111746572326),(125,7181353014),(126,282116494062754068381933173276087810645080288526671902),(127,10671546500),(128,12282126388),(130,2865983358000797716568909742691995185635893392),(133,12282159236),(136,1040453574142976132),(137,1121514516997365801),(138,77380107905922524633079953),(139,38387896273771601955577897),(140,38387896287284599928447056),(141,968374534258720808),(143,16107044961),(150,9445768917363275260063),(151,1080951331676626996),(154,574474002033440944581617770656),(155,623994323798635247737742270628),(156,51177630844841241789245522049671249926),(158,77077876473534114012848285),(160,172884213936278008589088336874836033003538),(161,123705125642280),(162,4685968447862754172966),(163,38388006981251041686102057),(164,67),(165,1121528264047493161),(166,116010960257179),(167,623991297720436953685980258345),(169,4685981958108659228713),(170,940927521831035338323241902109),(175,569520428339950992607585468457),(177,1135028614817218715),(179,136901479293001),(180,9335178524913900683425),(181,17114726521),(182,623988277066311086771828523061),(189,130870020389919093219041310),(190,262464748901864310168371920935),(191,314470926191642827008533667888),(192,13134568225872584286281),(193,10920940906132227260433),(195,9445746393866841620625),(196,57430950143215849929097358),(198,34155954870271862334890015),(201,532359556296931025462311125024),(215,1860056473481953390),(218,626470505961059945455249776797),(219,87970058125444),(220,2555860942180513008015369606545454),(222,16644751444),(223,14698602655),(225,1139543212379906212),(236,10773132750418941878276),(237,136895707815990),(238,95118829191208),(239,90718635196456),(240,125905154768936),(242,125905692565556),(243,125905155432500),(245,9408970008107035582668),(246,1026915284114505769),(249,32702415023542671729326757736682564768141433520132),(250,21104030014093996422269803700605632556),(252,9408979014206778236980),(255,1044961022799282325),(256,262474118076930293647676858374),(257,100617059360808),(258,96218475716648),(259,127005338427432),(260,100616522227752),(261,127005875298344),(266,1035923583015108649),(267,1035927981061619753),(268,1035927981531652230),(269,7748194943147648823083879702560799),(270,15975411856363867250729),(272,25300967465),(273,1052319159539291687197358874665),(275,1022575349041176426090508771347),(278,70428415319082655842304150),(279,128102298976296),(280,792724804889280552),(282,9150553417502145052712),(283,1044926384022028328),(284,8560113500202573299752),(285,1044931881580167208),(286,38388006963242140734758953),(287,626472622171562600512659652728),(288,103363018915880),(290,572025880273862760),(291,123155906691105),(292,519972560685220444057325300852182309421086),(293,631425893781194104018612510773),(294,123315119551120690450546719),(295,12483674284),(297,11363716797201985708077),(301,940927521831035346569444827156),(303,1153060604707446836),(306,1067480666646577192),(309,1148557008301646030),(311,4686036005152478371862),(313,252559717098202302111119622148),(314,113945944534690002662604853),(316,1720444884026662999),(318,12819341489),(320,1835104),(322,118210252169268),(323,549707643026093256057979797638),(324,9408979020803177168948),(325,7785233146720233341073),(329,386578382959305069783817477897526960168980),(331,136904298168416),(332,539068416266718458408634578121970246172713),(336,1148557008704381143),(338,980482362844958496335333695519),(339,97318524297256),(340,132503030849576),(341,132503634845841),(343,132503634845736),(344,8892253969423082332200),(345,132503030603816),(346,1080961229026328617),(347,1117024664621465641),(348,9335137994716411568168),(355,12282388532),(356,12550823988),(357,12013690932),(358,824254400864444566),(360,1085494519158907076),(362,100615381483572),(366,12617670708),(368,13577312604388730675217),(369,103914923008052),(370,103366643712052),(371,968377283910885428),(372,97867541938228),(373,846774597487591476),(374,103365100077108),(376,170427993604118),(379,3800484190578979282985),(380,38388006922704246530187296),(382,13872514559911377379369),(388,103915527053364),(390,1950125712820551706),(391,5192928284428276736204644489552054),(393,77380587593330983593279528),(395,1139543211977056444),(398,72543998632426560058957876),(399,103916399468596),(400,139100906020916),(402,8449410521610939695156),(403,1139511322648936488),(404,139100905775156),(406,139103322161238),(407,139100905914420),(409,105015642783903),(412,116008275722372),(415,113809252466820),(416,63140865403076392988656519297993392172),(417,628940642055360348704992313486),(418,139650796011678),(420,17114800353),(424,9445881522748665733172),(427,4686022498755333718048),(428,262470492295739760873408970758),(429,17114833145),(430,11400659863432776695861),(431,20605326116852563699248948854506668076),(432,139104865665144),(433,9798992004),(434,77380587633869974691758132),(435,15436906723),(438,38387896246749454301323311),(440,7221102374567834008921491200450601),(441,139103656788064),(444,1139543212379906269),(445,1031444175261311109),(446,106389641527147772424486943),(448,15302434948),(450,108203214796074095909396553),(454,12027664488512367419398),(455,12027736550504854511622),(457,9408924972111030395086),(458,17047486590),(460,175924612145169),(461,13577312605488242499601),(464,9408924972110761877544),(468,11437553339481138307113),(469,16711983144),(470,1040457422433869864),(472,15053020595190753755202),(474,65977543565385),(476,72846562344937014544482356),(477,1040453574142902404),(481,172884214037704915515960816128941518733341),(483,14093884496544902553647),(485,16912449657),(486,14020088513050675093573),(487,314474553079813667132507963450),(490,1085493414814187560),(493,9298240004069144297512),(494,4686017990757190131753),(495,8191322755906690662532),(496,9445818456959310553295),(497,314474553374966074263160537154),(498,8117504253867792105581),(500,75263933868855918030553141),(501,13577312602189103489072),(502,127008694263967),(506,122060220588179),(507,4169428079252424957983),(510,95668518756404),(514,1148557008301645974),(515,70126220951342273057243279),(519,2535568626940816239302623839363092),(520,85768417124380),(522,11007057972),(523,9445872508950931685428),(525,139653412757623),(532,1148557009911996468),(533,8053899348),(535,77380661434356522011582621),(540,139103322218702),(541,896316943107244164),(543,4353679328514568085533),(544,76472859846120726573711412),(547,123709488218271),(548,345766766337638051008532878608395730739206),(551,126035128889807458127224885),(556,87970863423528),(557,113945944440104513876451369),(558,792723703497818151),(559,76472897032376939128995893),(560,14966907031),(561,9445881510103007027390),(562,8486502191232848289833),(565,9150598493086072537208),(570,15034138745),(577,86867928850462),(578,113945944480637461352546351),(579,109413689106484),(580,114859316620756203868667949),(582,126035018123768025208995866),(583,1396185707164614678),(584,66527500599337),(585,76775054655261157344133270),(586,1004401133798776884),(588,9372081020809457844379),(591,4612231018860465348637),(597,112710479159430),(598,1148536114761793588),(602,9408663727043187736616),(605,633902378396466153429483135184),(606,1148541614467506228),(607,1044962122311278799),(608,131948912238665),(612,10920981455022487576612),(613,123160135065756),(618,549710363109187388973622886534),(619,9445868005351640252623),(620,963836848294928470),(624,557139516531424126707732455557),(626,572004987136368669),(627,2555846082063747991168796903096350),(629,1148554810285105371),(630,13577312605488242360361),(635,314474553190431068535262732341),(637,9408979020804720877620),(638,990895282651799685),(640,1139547603378905173),(643,16712081448),(644,70126183859667699789512744),(649,1080990919061856388),(654,139103322161225),(655,3837251552646923550737),(659,1022603456898510352046453350453),(664,126457864577158),(666,767558490841837218884607000597),(668,8376937259345317314067443151683621),(669,123705595330612),(670,13134644792563942072388),(671,16644833400),(673,107598235323386772274356229),(674,6288121451133903653367543031586869),(676,9335137999664617136180),(686,1022605575765488267806602879017),(689,6715326481396899692597),(690,139104932995112),(691,4464634542225271103526),(693,14020966716627682754605),(695,4612231011162609066032),(719,999917325514866823),(723,1697926885889466390),(724,128108608659496),(725,118211393142943),(726,132506789404712),(727,131956428636247),(729,132506789388328),(730,136904835899432),(731,36574359997418665744261143),(732,1080992019110461481),(733,1117020816129425449),(734,881448370989392170525762691149),(737,8486515702030119624841),(739,4686036006804967055413),(740,1139542110049198132),(741,572025879736934448),(745,53175408140981404940300967316539375634),(746,38387859353261304801845289),(749,391843407708020765),(752,16710795318),(753,1040457421293019176),(759,9408875429215654789326),(763,8707903660214080274472),(764,1396214299298816038),(765,14093884498194169913391),(768,38387896287281850947977286),(774,572025879938170928),(779,1148557009375387855),(780,1085494518219202600),(781,77380144848943670346776751),(783,4464643554372999774249),(784,767558491579571867796048625668),(785,631425893449107674148160331958),(786,8117490733720443977873),(799,208915598762037),(800,4612194980715517157393),(802,15975425367162749362217),(808,210015244607574),(810,15237582624166152822822),(813,5940396592168358969392),(816,1022576255735541137062188507191),(827,1139540462862303411),(829,124805576818740),(831,100615448461398),(843,7932667471775656230952),(850,1031427681042202664),(854,64985592520406893255262238),(857,1085494519157653544),(860,80274080735364),(863,1878070867561734170),(864,208915598630997),(868,8855405529913904406568),(869,911162256478245238453016535081),(870,1017933926738911284),(874,881490083247265448577141743657),(876,208915598770268),(877,2535568626940816239306472935686164),(880,1153045206041075745),(883,1085491219885859020),(889,138548934877277),(892,77380144799409572540940448),(894,968360241279148084),(898,80273543839784),(899,1085495064552153128),(905,2064508),(914,25389471520405551241682965),(915,15301845109),(916,1769950938648330244),(917,1787965337157812228),(918,1080989263283986504),(919,1751958533056086060),(921,274848683283127074027672223748),(923,139654957023358),(925,9335137994716411568180),(927,72846340952475784269037701),(929,125906363392052),(930,6715335491891803422736),(932,2400525),(933,4353679326864830865430),(934,3481873),(937,100063678996534),(938,15975402840918275301417),(941,1753209),(943,15436669071),(945,1139543211977195725),(946,262470492037476332793191841836),(947,3547421),(948,140202833797267),(950,36574286156372233718849553),(955,440751388853116100960460701748),(956,1753174),(958,104465886789684),(959,3449129),(961,3547433),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(968,9799016488),(969,16711860310),(971,15385147569556373119061),(972,1026906485068472348),(973,8560320677880999878708),(975,3547445),(976,115466436739914813580189809),(978,3137847),(981,3547447),(982,14942340130748496445506),(983,9335137996365679403184),(989,968361340992364677),(990,3547457),(991,86321730297989),(992,4686036006804967432240),(993,1720444884026351671),(996,140203169374423),(997,3318087),(998,107598198429891477224464425),(999,85768417288264),(1000,21475631133),(1001,3449161),(1002,100617327550504),(1003,119988322814690197361541124),(1004,1387175209240772628),(1005,14610298737421724516418),(1006,9445867996554338762908),(1007,628949710179360364168284536918),(1009,123709689569425),(1013,123709488152735),(1014,131955757547605),(1016,1013429776952729684),(1018,8053940326),(1019,118209782341684),(1021,1553778156534546436),(1025,1144046255204147305),(1026,6383321137211333738536),(1027,855784546460819496),(1030,3514721),(1031,103364630306868),(1032,1117010915222388856),(1033,103366375276596),(1035,3416421),(1036,3449189),(1037,13614269145679712280614),(1040,31133566412661804285370376),(1041,1616862093603905637),(1042,3449191),(1044,1148557008301170740),(1045,16107880560),(1046,32702415033070910310111986987623380248706257633324),(1047,963883583311110295),(1049,725146068379926632),(1050,68009641239055924328562821),(1051,8892375574859828232232),(1052,21475172369),(1053,80273543823400),(1054,1080954631016841362),(1058,3481969),(1059,77078319244939728636272797),(1061,136895909134376),(1062,76775645027646455489872070),(1064,9298019298545446846516),(1067,1085494519158989007),(1068,531454996156514326),(1071,1022574139598789415207134634022),(1072,4422080338314117699579800034803847),(1074,12281905236),(1080,3137845),(1081,125352446599209),(1089,16711868563),(1090,51177630859696522260652070950018383878),(1092,4686036006804967432262),(1095,1144014920733589556),(1110,1153054010859290769),(1112,572024230804963360),(1123,3099219652964123844614),(1125,11208491143),(1127,1117019159009239113),(1128,4686036006804833099807),(1134,72544072586071780673855540),(1135,1085491219885859022),(1138,1076430136238538784),(1143,1153054010859307153),(1144,86871888371745),(1145,1040453574143369366),(1146,4685968447312864141353),(1148,1116993323036344440),(1151,10604191774),(1152,38387859407305048609513501),(1154,1445722007819182102),(1155,175929443983377),(1157,100617059221556),(1158,277331515718263861816842534956),(1160,15237479035874883067945),(1161,4686017987455299608605),(1162,15237582624166152822854),(1163,13577366650332836864017),(1165,136905372737576),(1166,38388006936194704312893469),(1167,531457195313987606),(1168,15033376852),(1170,9408960997608909955229),(1173,136904298184788),(1174,9445872500154502996125),(1175,563017031416029213),(1176,1031422181135917108),(1177,4686036008453496102941),(1178,140204444622888),(1179,10469974044),(1180,1153060607929049303),(1182,968374535937302678),(1184,223249826257931757378937642861479842095121),(1185,124807187562548),(1186,124829523650771928073699431),(1188,21475762217),(1189,125906027847732),(1193,4685981958111276490793),(1196,81918448533532),(1197,572025877857435677),(1199,968361341596360756),(1200,38387859407305048609513489),(1202,4686036006801745813524),(1204,4612235513110284541984),(1205,1013428127551504567),(1206,1040455223410811063),(1207,123705595445396),(1208,1711436585663037499),(1216,72846082648514208632062006),(1222,76473450434700799683182664),(1223,4612194984565083021344),(1228,545000433883349024),(1230,37783433336941040001228877),(1231,118207835955252),(1232,991319),(1234,15301812341),(1235,1148550411231879313),(1237,633902378470167533839113682996),(1241,1144039658134085701),(1243,36574359997423614150574097),(1269,572025880273813598),(1277,21475762221),(1284,1035927977974374454),(1296,118208708272223),(1299,933473892936837314568285249577),(1300,13208422760010325221414),(1302,175924612161553),(1309,21475090461),(1310,991329),(1311,81922609545268),(1312,9335137996365948010660),(1313,1720444885033467998),(1314,1720444885033271351),(1315,138551150108725),(1318,3383607),(1319,3416445),(1320,139646433157205),(1321,4464643554372395196445),(1322,1153061708313116883),(1324,118208238608436),(1326,140202162667679),(1327,3383679),(1328,3137917),(1330,87970662096948),(1331,2535603292889062655211326757535792),(1333,1067421288924741716),(1334,123705729663112),(1336,85771907293237),(1337,1711436586065690677),(1338,139100503121972),(1341,3416405),(1342,4685981958111746572358),(1343,100616455241780),(1347,123709488251039),(1349,3137857),(1350,102763159193687218027266068),(1352,1139531116677685405),(1355,3837251552646789333009),(1356,77380661434346622581719092),(1357,1144039658134380649),(1359,81919253839900),(1361,3416373),(1363,9445872508949925167261),(1364,139099228053556),(1367,139098758209588),(1370,3449209),(1371,36574286196931569339588625),(1372,1026907584580100126),(1373,4464643554372395335712),(1374,120410952949910),(1375,3383655),(1380,1085494519158644788),(1383,1153061707440586911),(1385,85838345315523856779345932),(1387,1035913684323213340),(1388,1080950780108546078),(1389,37783433413493434687594525),(1394,15301640289),(1396,8892344050210917433480),(1398,522446697188851744),(1399,572025880273813596),(1400,1080982120351064196),(1401,87971400310837),(1402,38388006981251041686077478),(1403,4686035998005652791334),(1404,12214607926),(1406,138551150108828),(1407,4169459609948582649888),(1409,571987392601571360),(1413,572025879938170912),(1414,123707340349576),(1415,87971467427973),(1417,794711),(1418,37783433390979284707196964),(1420,139103523487844),(1421,842263300809064500),(1422,140202162569375),(1423,4686022485557503213606),(1424,1144032512986611838),(1425,138003139313814),(1427,1139543211976360020),(1428,1387172460595945508),(1431,1396185707164614694),(1433,1396180759362314278),(1434,1396185707164639270),(1435,8322211925),(1437,14020097521898996146268),(1438,139652339056761),(1439,8191322751509583790132),(1440,115466288296764196480933943),(1444,563017031416119328),(1445,14020088513050675388461),(1447,314474552710761668426156384304),(1449,123704789999668),(1450,1711436586065502237),(1452,122060220711091),(1453,15385147566807795408964),(1455,93696104699460626541699079),(1456,4612208498112744235040),(1459,1013429776952729672),(1460,936835043887792261),(1469,531454996156563488),(1470,62870636653085369849487502),(1471,113945944440104512735600681),(1474,87421241925768),(1478,5192923331156999191128259740041336),(1479,113260906021007),(1483,38388006922706995309355049),(1485,4686036008453832147031),(1486,247724370334842902),(1487,136905372770529),(1488,8302025743298712887456),(1489,139103657705574),(1491,15033098325),(1494,125352446664809),(1496,1004372544281583720),(1498,123709756727446),(1500,136905372795105),(1502,139650795937950),(1504,125352446558293),(1505,3121509),(1515,1693419988264484965),(1517,123709756727443),(1518,17046683745),(1523,126451958202453),(1524,9445818456958974943392),(1525,9445746396066401747101),(1526,572023680915013664),(1527,309521885896220996390659399721),(1528,10738647173),(1531,126451958226985),(1532,16912425077),(1534,1080990362929848404),(1535,1044962122310688903),(1537,8302025743298712567953),(1538,37783101291044111924101137),(1539,1148541614467629206),(1543,4464634540572782354461),(1544,1144019321397559454),(1550,572025879736918064),(1554,16913186940),(1555,131951059410985),(1556,15436030054),(1559,1026920778719633462),(1562,1720444884832165982),(1563,1711437685778710620),(1565,4686017994055791927325),(1566,1153045214429700129),(1569,4612194980716792381472),(1571,1720444885033468014),(1572,139103657795686),(1573,131949516365865),(1577,8302034746649542385821),(1580,1720444884831944759),(1581,125352446599252),(1582,287233222680611878381157646344),(1583,138553766912117),(1585,114861087508177387602190381),(1586,1135032458745421929),(1587,1153045214564819104),(1595,175929444081696),(1596,31434764750810444789424145),(1597,85770296369245),(1599,170430141227027),(1600,1117018059497611305),(1603,38387859416312250951458854),(1613,1711437685778686053),(1616,1711436585662906427),(1618,67402300461510731793621030),(1622,2621617),(1623,1013422626704695429),(1632,14905446623357811671084),(1633,10920940888539839766533),(1634,139650191532151),(1635,7932955736241568268447),(1637,131956697145449),(1638,522447796901773332),(1639,1720444884563640379),(1643,12064648055249806393410),(1646,11843278096073809510408),(1647,3837138962656239288328),(1650,138555176222816),(1657,9445872508951535780027),(1659,17114800369),(1661,572025879736918057),(1662,1720444884832075831),(1663,1004420922860011550),(1664,1004420922859913246),(1667,115460976102887664131235934),(1669,123704991424648),(1676,108202698242201285109932073),(1681,27649245216),(1683,3800277003554703802390),(1684,31435871586983913246162952),(1685,572025879736934441),(1688,127243279797535159286792200),(1690,1144052860529279200),(1692,107599010100150317097787465),(1694,1396172513025081391),(1696,7674638256168252850309),(1701,16980582625),(1704,16712081633),(1708,122060220809399),(1711,16980582641),(1713,13577312604388730871825),(1716,10671497351),(1717,1720444884228038750),(1718,14093884491596093464607),(1719,9932300297),(1721,122060220457095),(1722,1040455223410417811),(1723,10738630791),(1725,1720444884563509307),(1728,100617260753055),(1729,1085497268072390820),(1731,140204444623077),(1741,107598678099293235598630948),(1746,16712081637),(1749,37783101282021517358784529),(1753,136347495702613),(1754,4686036008453026349085),(1755,1720444885033427047),(1757,9445881521099398504670),(1758,170432154492950),(1760,15033098324),(1765,175928370397215),(1767,9335178527112722751676),(1768,1387177408398270484),(1769,8117414157133615906949),(1773,8892344075504718553248),(1777,123709488226439),(1778,279807395833728110513388732462),(1779,123705862897680),(1782,13577312605488242302993),(1783,981889732597473426),(1784,131956831363177),(1788,4503234731599910820776388678795406),(1790,122060220711095),(1796,2031713),(1797,1387137825308483604),(1799,1720444884227964975),(1803,9335079443514820132892),(1804,1139532208202645532),(1808,9482765964655509372982),(1809,1085497268072390852),(1831,1387155418165714973),(1832,123705862881296),(1835,1026943868463816800),(1841,9150598491985956544632),(1844,9335137992517052792977),(1846,628940642055373859503874424974),(1848,4612194980716792250385),(1849,136347495620693),(1850,16643711061),(1855,15200626083974682845201),(1858,108203030288100962167349295),(1864,124825944802264998271033414),(1865,633902378359604195426653110374),(1867,1121528257067221088),(1869,108203546837467422882717769),(1870,8782570590695868201094666157965318),(1874,2535563671855448907461402672087084),(1875,8523220018653901873302),(1888,522447796901904404),(1894,9150242665829321703544),(1895,1396185707164639254),(1900,131956831232041),(1902,1391668913397735465),(1916,126459139006569),(1921,1157564208629399648),(1922,1139534415614607388),(1923,1387172460864380948),(1925,4280153562098635743252),(1926,1387164214258737193),(1931,31133566489232894025179177),(1934,1080963974248079414),(1935,1044961022799651021),(1937,1080949680596918300),(1938,1144040757646008425),(1939,2576165636820860997555479705477161),(1940,572023680109682720),(1941,1013431976714698897),(1943,70126220951312032729301127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2750126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c20adc14f12f9 0x2e5c47589cb0332 0x120a058c15b0ac6 0xdc058801b0082) (w 0x357c00f85070c56 0x1c7c096401f97ba 0x7c14081bf006e 0x64449e88be8163)) (q (w 0x238c0878b0b1476 0x21bc3de803712fa 0xdc20adc68d186e 0x5764bc8973173e) (w 0x58646c87cd11c1 0x133c49e80151175 0x2c2c51d8a430322 0x5740878da502c2))) (q (q (w 0x20642f0815b0d36 0x21a40a387bd14be 0x1a3461b886f10c6 0x7c0588d5f19ca) (w 0x2fc41b140158a0e 0x6c4087893d15e6 0x60c3aa88a31312 0x284440f81d10f06)) (q (w 0x16243498b9f0daa 0x28744e689e11406 0xdc00f8507002a 0x440278cf71106) (w 0x137c300401180de 0x17da00ac6b70712 0x16a42b6401f8a66 0xce2027c5330416)))) (q (q (q (w 0x302036c06d00e6 0xaf41c3858903ee 0x2e6c28688b080df 0x8e2058c68d0d6e) (w 0x16b410583050faa 0x1ce0398ecc8183 0x27240a3c46f13b9 0x28a0adc01113de)) (q (w 0x9840448b7d00a2 0x1460b8816d148e 0x2261a68a8b188d 0x1a051c19b1239) (w 0x26e40aec01108e6 0x5b6008800682c3 0x444dd8ba71371 0x260a0aec28102ba))) (q (q (w 0x5de50b8a3305f2 0x60e285829702b5 0x6962e3846f12e9 0x1f7463387f10861) (w 0x1c5427584f9159e 0x11bc46d89e1034e 0x27540d289750bb6 0xdc0c186d108de)) (q (w 0x44003815d02b6 0x6a659b89b8834b 0x319c5b387dd0861 0x13ac27c8acf034e) (w 0x176c4e688d90e2a 0x25cc0d486d10b8e 0x56c01b81a51382 0x696008800702ba))))) (q (q (q (q (w 0x44003816702b5 0x6a61f4884a82cf 0x27320ddc15b02ce 0x59c4e083491a56) (w 0xdc0d281830376 0x271a0b3c15d02b6 0x1c0b381838982 0x11bc45b41678022)) (q (w 0x440b388b9116a 0x123c3d2827882cf 0x1cda0d2c5ff057a 0xdc5d181a506b6) (w 0x1e4c59b85e113be 0x2020d2c15b0022 0x3bc07c88db0342 0x2cdc2f08167034a))) (q (q (w 0x3e60ad80110f26 0x3c3458c80310495 0x1cdc46d870d085e 0x3e40a9818d1dba) (w 0x277c5d189d10bc2 0x1e4c59b8167006e 0x1e4c2d7801102b6 0x26e2018c01102b6)) (q (w 0xc404980f98a3a 0x56c0088793166e 0x275423789c08063 0x25d42e3892a8127) (w 0x56c01b89d50036 0x5b4237803102ba 0xc40ae815b0352 0x56c01b809282a7)))) (q (q (q (w 0x172c049c011000e 0x5b60a9829f0062 0xf9c079821d10dd 0x2494010849d015a) (w 0x3b7446d8dd11652 0x275c4f085e107ee 0x1a840a4829f0d1a 0x11bc1a489cc81e7)) (q (w 0x1c0b6809301e6 0x5740b3815b0022 0x20aa018c03102a6 0x26f2018c0310022) (w 0x24e4df85b11772 0x2872079c5651395 0x18ac0ad8037029e 0x30f45bd414f8062))) (q (q (w 0x1a3457a806f093a 0xc2037c1f7057a 0x2782049c15b0126 0x3c5c03789d31b0e) (w 0x275435085e10e3e 0x246c0088007006e 0x3ca037c03102b6 0x56c48d828108e6)) (q (w 0x2c400880070062 0x56c48d828109a6 0x44003869d0062 0x56c48d828117ba) (w 0x2c9c67240b18062 0x56c01881610502 0x584140806f01e7 0x53c17b809280df)))))) (q (q (q (q (q (w 0x440b080b1000e 0x178407986d100de 0x3604116406f82b6 0x24e01b81a7020e) (w 0x1bc2368d510501 0xc40ad8011000e 0x460ad803119ee 0x42018c0eb0401)) (q (w 0x12fc005406f947a 0x14cc2d4845f1e3e 0x3ec67e8a2a8163 0xc32079c5c50b82) (w 0x217415f8d7b02ea 0x4434a885314be 0x80c18041078d6e 0x54e54881b4829f))) (q (q (w 0x28720adc03d1311 0xde4189415d807a 0x13a400541618e3a 0x5b601e8a3882cf) (w 0x280a0bac03d11d9 0x22c028418d807a 0x69621386e680a3 0x6a600886871e0d)) (q (w 0x3b3c62c85b70a69 0x214c52f885d0f56 0x4434a86870d52 0x1a1c129834c836b) (w 0x6d446341bb8022 0x5546e88b2901d6 0x1adc00886871d9e 0x388c21c803a82ab)))) (q (q (q (w 0x14cc2d281c30bce 0x286a01dc71d10ae 0xc459a41b586e6 0xf450840318022) (w 0x70601e8a32837f 0x15140f784cf1a0d 0x297c42e87ab166a 0xf439b41c590a6)) (q (w 0x26fc15c89c68393 0xf44e641cf916a 0x75601e88c883a3 0x24320f1c03d13c1) (w 0x138c5518a4f04b6 0x1ed41e884a30896 0xd3c5a48b0b1162 0x4435b86950d0e))) (q (q (w 0x26ec2c889e483d3 0x4466586190403 0x302101c0111df2 0xeb420089ed105e) (w 0x30a4027c04f0bc6 0x42060c0110406 0xeb44dd4203975a 0x18ac2cb82031be2)) (q (w 0x2ba2060c0110182 0x122409c420b8566 0x1eac3cf8a4f01d6 0x133c521887d10ea) (w 0x1dc05a810307be 0xaf40a486870f22 0x4e635b80110d32 0x1b5c0a0853910c5))))) (q (q (q (q (w 0xb64222844b01a6 0xfb455c835d1ba2 0xaf40a486870d6e 0xf454d8c2f0d32) (w 0x65c472420f8022 0x133c448864b051e 0x22b421385ed0f5e 0x24e421c800b131a)) (q (w 0x64447242118e3a 0x133c295864b051e 0x2a421385ed0f5e 0x24e404a84390016) (w 0x316c1078c650e3a 0x2a6c0608ccb0aea 0x395c0088201007a 0x83e0088ef90022))) (q (q (w 0x42109c4bb1b75 0x8764ba897308fa 0x69c6ba87910245 0x1c409c42258212) (w 0x65c39288588273 0x275c46d88930146 0x34c0a088d88147 0x82c051847d0896)) (q (w 0x33411284070272 0x1a1c1ae82db1652 0x331400882bd0292 0x3a72051c011007a) (w 0x11f44f0413981d6 0x874051820b83a2 0x14cc29b857510ae 0x276a051c011007a)))) (q (q (q (w 0x28c112c9c708fa 0x1de410782810022 0x5841e540a38182 0x17f43e141618022) (w 0x3ac0f784490ada 0x892115c1bb166a 0xa040b0c01102c2 0x44614820f0146)) (q (w 0x18bc3e180308147 0x3b045268a5f052a 0x393c06c87951e16 0x42107c0110d0e) (w 0x502119c0a309b2 0x1a1c4b2844b01a6 0x2020a0c0110292 0x148c09a884d08c2))) (q (q (w 0x5044e580b11c32 0x3c8c0d683ed15b2 0x14cc2c58575041e 0x3c744e1803d1006) (w 0x165c31589bd1372 0x30410182330022 0x18ac6f840b18146 0x28e05880110146)) (q (w 0x25d2058c03d13e5 0x9d2060c97308fa 0x30209ac0110292 0x1f620a0c0110c32) (w 0x1e7c0a489130006 0x21743d580eb057a 0x80e00886870d52 0xf2c107ccad0f5d))))))) (q (q (q (q (q (q (w 0x3bc1c88bb50016 0x4d40a08ecf038a 0x21743d587bd0b5a 0x186466286870d52) (w 0xd320a0c011007a 0x75c59980eb04e6 0x1a1c6e88b29016e 0x4401e8cc50292)) (q (w 0x14ac147865a816f 0x2c21c84270f5e 0x5b47818939012a 0x5040df815b016e) (w 0x21743de87ab0f3e 0x16b405186870d52 0x4401e8619198a 0x2dc1128010816f))) (q (q (w 0x9d40da40b78ef2 0x106c34386a90292 0x5740518011007a 0xa0405b81418022) (w 0x19fc03b8b0e816f 0x27c2040c1ad0102 0x21545278c9b065a 0xa0434386950d52)) (q (w 0x4405889e50022 0x8720dfc0b70146 0x2dc31580bf817e 0x24da0e2c1bf0282) (w 0x28c00886950406 0x87647f801083af 0x133c0d48e0f0061 0x1efc0928513019a)))) (q (q (q (w 0xc676780ef0c56 0xc4448847d1125 0x6b41f6821d156e 0x19440e281bb03ae) (w 0x1ef43d5879f14be 0x504354885d10a6 0x6fc05b80a30d0e 0x82a018c0110d2a)) (q (w 0x6ee00880b7807a 0x84a018c2810062 0x1aa20dfc42309ea 0x4434a8687026a) (w 0x4d601880a302c2 0x1e7c6e880d30271 0x1aa44f0885d0f56 0x33140ad8161057a))) (q (q (w 0xf40a0804f026a 0x28c0a480110d0e 0x42027c0310a6e 0x8ac05f41358eb6) (w 0x1eac3cf8a5f0ca2 0x1aa442e88530f7a 0x4434a803d0d0e 0xc405185330b52)) (q (w 0x50409a804f0c56 0xa04008803d0416 0x1c5c0df83928063 0xc44d08010809f) (w 0xb6446382da8147 0xa05fc0110d0e 0x33343d9804b149a 0x1043e888591606))))) (q (q (q (q (w 0xaf40a48687033a 0x28a001c0110d32 0x12e0088553147a 0x2bd2051c47b0501) (w 0x1adc3438b15006a 0x1e3a01ac2bd0022 0x2fb412681070ad6 0x4435b81490d0e)) (q (w 0x2154527885d0f7a 0x1a1c36b83d113d6 0x293c00886b714e6 0x237c295410790aa) (w 0x271c38e8be91272 0xf2c26380bf08fa 0xa042938937035a 0x1bc018879f10a6))) (q (q (w 0x3b3c2298203057a 0x1aa442e87ab01d6 0x4d401e841b0d0e 0x2602075c0110096) (w 0x388449c852b07c2 0x121209cc9791306 0x133c0be85230816 0x245432a89fb199e)) (q (w 0x6b409c85ff1ad6 0x1ef448988af098e 0x297c328803110ba 0x106c34386a910a6) (w 0x44229804b007a 0x4b209cc13512f2 0x251471081419272 0x25e409c88d30212)))) (q (q (q (w 0x1aa442980eb130e 0x12c01e841b0d0e 0x114c03780310022 0x11f40e840eb826a) (w 0x4407580b68273 0x41c1e88248816f 0x29cc4ba8aef0d82 0x1eac0a481550bf6)) (q (w 0x2154527885d0f3e 0x1a1c354885314be 0x44025803d0836 0x1adc09a84530062) (w 0x293c05b863f00de 0x106c34386a910aa 0x3ae008804b007a 0x113c63180cf0549))) (q (q (w 0x174c17a834f0ade 0x293c40b87bd0292 0x1eac15e8d3d10aa 0x1e7c6e880db01a6) (w 0x106c34386a910ba 0x14d4008804b007a 0x3ac4f0815b1ba2 0x1e7c0378031016e)) (q (w 0x1a1c354885d0f56 0x4d401e841b08a6 0x26f205bc0110096 0x16142bc89cb039e) (w 0x114c03780310afe 0x34e00880b7026a 0x36401087fb0901 0x2bb40fe80f1199a)))))) (q (q (q (q (q (w 0x34c21f874b032a 0xf420d81490d0e 0xc42c282bd0096 0x2dc09a845300de) (w 0x1c740a040218022 0x272c6f889bd11b2 0x1bc01885850042 0x4d4229804b0022)) (q (w 0x12c0088a09016e 0x21c405f4021816e 0x7f42aa826f188e 0x11fc4e040bf857a) (w 0x13dc57b8003017e 0xf420d84530d0e 0x2dc008804b026a 0x59c79540038042))) (q (q (w 0xac401a849d1806 0x65c4488079085a 0x26e45a7828f03d2 0x2b5c6f889bd035a) (w 0x15e42ba804b0292 0x4401885850afe 0x6ba05fc13508a6 0x28ec21f87b30aaa)) (q (w 0x12c01e841b017e 0x4d422980310022 0x12cc2518248817f 0x1e440bd803510fa) (w 0x106c0a4813b1372 0x114c0188011007a 0x1fac3af818b1386 0x26f427981a70096)))) (q (q (q (w 0xd609a88d90212 0xd456b8adb1371 0x69c279875f1cda 0x26f446c87eb0212) (w 0xc0188585017e 0x4d401e84530096 0x1adc05b85750022 0x440258a090042)) (q (w 0x12c05b8f25016e 0x42001c011007a 0x170c3c840219226 0x4d4001810f0096) (w 0xf420d8098806b 0x4409a80030096 0x2de03782808133 0x26605b80350131))) (q (q (w 0xc42c280811379 0x4d4229801100de 0x272a040c0990006 0x5240ca821103d2) (w 0x2fc58686ac817f 0x2b5c01a80d51372 0x16142bf8ef90d92 0x2dc28580310af2)) (q (w 0xbbc229804b0022 0x2642ba81350006 0x4404c86970102 0xe09a800305de) (w 0xc45783a9117d 0xd6322815a8063 0x12e00182910699 0xc0c363820d068d))))) (q (q (q (q (w 0x20633b86ed060a 0x524343804b1109 0x2660018e0b0022 0x1d14469829d12c1) (w 0x4400186871d9e 0x4243d58363006a 0x35dc42e80ef0206 0x1a1c66286a9024a)) (q (w 0x544008803d0006 0x271a01ac0b7035a 0x276a069c8911cd2 0x34c23e88931cd2) (w 0x41c4a483cb098e 0x6b447f804b145a 0x1ef422982ef01f6 0x1a1c34a86a910ba))) (q (q (w 0x2dc01a80110006 0x2c21387208097 0x1a9c5d085250a46 0x13cc3f58011007a) (w 0x30dc41c88a081a7 0xc34380d3093a 0x43c5da81ad0022 0x374c371810481ab)) (q (w 0x3542638153125a 0x15c1fa83630516 0x12c3f584f3150e 0x217442a87bd149e) (w 0x1a1c35386950d52 0xd408781230022 0xd60dd80b7035a 0x1e7c52f86510131)))) (q (q (q (w 0x1aa442e88530f7a 0x114c00886870d2a 0x3941b1803f019a 0x4201ac03501be) (w 0xf401a89e10272 0x24dc00840358022 0x4447f80350042 0x30dc1e540218376)) (q (w 0x4245da80d3093a 0x293c05b8021034e 0x1a1c34a86a910aa 0x19b40f9404b8022) (w 0x1f644be80b50002 0xd8c04c81a91c16 0xc402b80cd0406 0xfb4536812517e2))) (q (q (w 0x69c08480350292 0x2dc01087eb0706 0x21743cf87ab0f7a 0x214c52f8651157e) (w 0xc34386950d52 0x282000c01108a6 0x57c6f7896d1d4e 0x48c2cf806d09aa)) (q (w 0x2ed41fa81a70006 0x13cc6ac867d0212 0x331c2018b8e8063 0xfd426a8def031e) (w 0x24404d843880af 0xac02b84e10fc6 0x19f40188a7101da 0x41fa8d59176a)))))))) (q (q (q (q (q (q (q (w 0x4243f580350096 0x2dc01084f3034e 0x6008803d0416 0x43c091807b0005) (w 0x14c06f833e8043 0x29b40928bf1088e 0x26f2015c10909e6 0xc008859d147a)) (q (w 0xec11e89ca8063 0x2fdc43981d112e6 0x16642ce80311896 0x400180110b0e) (w 0x4402081d08063 0x12ac0288020806b 0x22d40d68caf098a 0x2c4dc8427017e))) (q (q (w 0xd44de8bb50076 0x43c2c9859911b2 0x312c42b859d03a2 0x15d44398533018a) (w 0x4001801117ee 0xdec16840218062 0x1bc4de84f30776 0x215c0108abd0016)) (q (w 0x16746258bf710e6 0x43c00880030002 0xe442d540018062 0x600081348007) (w 0x206a008c4cf144d 0x22bc45f86cb03ee 0x8676c88b51186 0x2512018c0010d99)))) (q (q (q (w 0x17fc42985a701de 0xee2ff8afe806b 0x33ca020c2ab0c99 0x152a025c0010642) (w 0x67417c40519286 0x1be2ff811680af 0x166c483806919b9 0x7c46604091853e)) (q (w 0x270204cc2f105ea 0x346204dc1d10446 0x12c402b40a18706 0xd8c03b850880af) (w 0xcbc172824e816b 0x8ec11b825f040a 0xcba05bc00100e2 0x1dc1208237040e))) (q (q (w 0x105405b8363016a 0x444f540b78002 0x289a008c5870d52 0x2fe2c381f7194a) (w 0x26a062c19f0a3d 0x160c037409b856e 0x157c399855a80df 0xbcc264866d003a)) (q (w 0x3c45268abf0efe 0x337c3d987b701ea 0xa7c0cc8dcb1a4e 0x762c181f70d46) (w 0xcba069c205046d 0x2d44a18071106e 0x10542d981c31482 0x14206ac00103c2))))) (q (q (q (q (w 0x78411d826104ca 0x11b400340518002 0x36e6d28e0881b3 0x6ac6bb8a6506c5) (w 0x47a06fc00101ce 0x1e6c17640db81b6 0x10ac01d83aa81cb 0x382201dc9b90d4e)) (q (w 0xe9442f40eb8756 0x1a8c6e58cdf0f66 0x1ecc63b40ed83ee 0x236c67f81090aba) (w 0x160423989cf01da 0xec4dc80eb053e 0x382406d86a70856 0x224c09788da8077))) (q (q (w 0x6740cf8199153e 0x406d862b0076 0x39600080e48077 0x20f2076c1f70ca9) (w 0x11207ac0e70342 0xa7c1a987b301da 0x18ac01b83ab1db2 0x3ee704803b01b6)) (q (w 0x3d600080f51551 0x382438980fb0a01 0x1bc469a40fb8076 0x348a082c62b0a16) (w 0x236468081090aba 0x18ac76c89c1003a 0x1a9c2368007053e 0xdc23c86d1020a)))) (q (q (q (w 0x382405e80fb01d6 0x91a00ec03b01b6 0x428588f10dfa 0x3d401088c881d7) (w 0xeac1ad888301d6 0x36c3158e09006e 0x16d40724021833a 0x1a07ac00103c2)) (q (w 0x1a9c3898b370042 0x8600e803b1c12 0xff4127818911e1 0x9f413d805900ba) (w 0x1c411d8051046e 0x16d407a8415016a 0x38240c8803703c2 0x14c03d40518002))) (q (q (w 0x29740948bf100da 0x3ac39181090a0a 0x18ac28586af1106 0x1a9c02880d90322) (w 0x1b4400e80db1c12 0x20f200ec03b0042 0x860008aa901ce 0x1e4a00ec01d15f1)) (q (w 0x444e7403b966e 0x2fe42c386a908b6 0x1a8c39d83d50e26 0x1202028c00103c6) (w 0x22c43fc858508ae 0x66c3c58999173a 0x224c30484a70972 0xacc0f780890c1a)))))) (q (q (q (q (q (w 0x1adc11d8237051e 0x2d43898bf900e2 0x7842d980d5082a 0x1a8c2a989d7017a) (w 0x274402888b703c6 0xf0a029c001003a 0x1a8c340849f1e4e 0x241451640598b0e)) (q (w 0x23bc47f80ef1126 0x11dc3bc87eb08d2 0x164389871d1372 0x321c2ea84cf0706) (w 0x22dc02981f70b0e 0x275c05e81e300a2 0x146351801d13a2 0x2d240cd87071125))) (q (q (w 0x2fe445b85cf0d6e 0x3541ea854b0e26 0x2e7c4ee81e303c2 0x14e000801d13a2) (w 0x12c12786150a91 0x456487130e3a 0x16424883e280b3 0x275429985a500a6)) (q (w 0x2e7c4ee81e300a2 0x2f44eb89db13a2 0x41744051803a 0x36600082ea80a7) (w 0x38206dc00105d9 0x407440e18002 0x3ae00082ca81d3 0xb1a07ac00103b1)))) (q (q (q (w 0x416440fb8002 0x41e000831e820b 0x792097c0010641 0x40f341358002) (w 0x50600082e28277 0x2a7a0a8c0010651 0x440941538002 0x56e000877c82ab)) (q (w 0x21420afc0010611 0x419741618002 0x5f6000890a82f7 0x19ea0c4c0011261) (w 0x44af418f8002 0x66e00083648333 0x267a0d4c0010b91 0x439d41ab8002))) (q (q (w 0x6ee0008a58835f 0x29d20dfc0010e85 0x444741c38002 0x73e0008a98838b) (w 0x2aa20ebc0011355 0x440741d98002 0x79e00081f883cb 0x105a0f4c001155d)) (q (w 0x421441f38002 0x7f6000895883f3 0x322101c00105a9 0x405d40c98002) (w 0x2600080088177 0x1102102c0010771 0x453f42078002 0x83600087768417))))) (q (q (q (q (w 0x28fa108c001090d 0x437e42138002 0x39e00080e6843b 0x2d4a071c00101c5) (w 0x458d42238002 0x8ae0008b3e844b 0x782011c0010045 0x416e41e18002)) (q (w 0x30e00080c28467 0x77a11cc00105cd 0x400b41df8002 0x8f600084ac802f) (w 0x1fda0eec00103b9 0x420a42478002 0x92e00083d48493 0xd42117c001045d))) (q (q (w 0x4352424d8002 0x906000824084a3 0x402129c0010a75 0x419341018002) (w 0x96e00084b484af 0x252a08dc0010235 0x41ed425d8002 0x986000828884bf)) (q (w 0xc72007c001001d 0x427d42638002 0x99e00088dc84cb 0xc92134c0010d65) (w 0x425e426d8002 0x9ce000882884df 0x125213ac0010509 0x1c406940018002)))) (q (q (q (w 0x92407280b502f6 0x4c51740d383c2 0x1c4c1d580d504ef 0x6bc14040d580a2) (w 0x1aa20d7c713003a 0x1a8c3428587017e 0x6c42168b8c84f3 0x227a13dc71d1abe)) (q (w 0x16240ca827b0a3e 0x9e446289c911d2 0xa0438e8939025a 0x357c0d781f70aa6) (w 0x740288b370ef2 0x28ba0d7c0d50e26 0x27f44f682791a96 0x1c4c00e80d5035e))) (q (q (w 0x28da06ac051166e 0x357c00781af8272 0x1443898b370ef2 0xd24517427f81aa) (w 0x9fc4fe81c11466 0x119a06ac01d01aa 0x17403081ff0cf2 0x92405a8071046e)) (q (w 0x39d43bc405d83c2 0x14c140891b00ba 0x1c411d82af020a 0x154c00e8249016a) (w 0x17602885b303c2 0x1ae2030c01d0501 0x2d607381230f7e 0x4e2050c0a10fd5))))))) (q (q (q (q (q (q (w 0x65c28f41ff84f2 0x89415580b2846f 0x2d4408813b010e 0xd02043c0e700e6) (w 0xb0c3de8a4f0ad6 0x291458f887d10ea 0xa343af8469099e 0x9b409f824f0556)) (q (w 0x3ac0d58103042e 0x227c2168087001a 0x14dc0b98345046e 0x1adc37889c90d16) (w 0x3607381ad1aa2 0x1dec06c8a4d0bf1 0xa74291822902c6 0x227c29882430276))) (q (q (w 0xd0c0c5806300f6 0x1d7c09180b50b3e 0x1fac08484f30332 0x6b4073800d11d2) (w 0x363788d510da2 0x218c4748abf0141 0x2bd461b81950cda 0x3446284b71616)) (q (w 0x1adc08b85fd0c16 0x16240fb868b0aa6 0x366a881ff1392 0x227c462829d18f1) (w 0x3451b89a7108e 0x35440ff89c90b12 0x360fb86d10aa6 0x1cac1e68cc31519)))) (q (q (q (w 0x3f475287890436 0x89c33782c3009a 0x155c59782f10ad6 0x1e0c53d8a4f14be) (w 0x182c30487bd0f56 0x217442a885316fe 0x2cf435486b707ba 0xf42c3856708e2)) (q (w 0x1360fb868b0d46 0x21e0038b9f1ce5 0x18400680bd009a 0x3602880d500ba) (w 0x3402883ab04ed 0x13413c8a3280bb 0x65c66f404d807a 0x18c613889d11ce))) (q (q (w 0x6b412980df0056 0x239c6b483628143 0x5dc61381950446 0x28446184b712b6) (w 0x27f41a488831db2 0x28bc3f6801d1d2e 0x3402e81f7009a 0x14405e855301aa)) (q (w 0x7402c81b4801b 0x16c147895a809b 0x9a457e88bf143a 0x7842d9824b01ca) (w 0x87c04440598da2 0x7bc2b685fd048a 0xf8a02dc5a50a66 0x17605e82450b82))))) (q (q (q (q (w 0x22c1b18bdb0015 0x2ba40578d4117fe 0x442050c42d035a 0x28420384f30f76) (w 0x39c147829d1122 0x8142f4800a815f 0xd5c07785fd176a 0x215c01e8cc5173a)) (q (w 0xb441ec86248167 0xaac01881070016 0x23640cb88910142 0x215c2d28533080e) (w 0x4ec39f403181ce 0x4242798abd0222 0x2ca06ac8570b4a 0x169429980af0062))) (q (q (w 0x24ca018c0d510ae 0xc445a80af896e 0x1742ce80d511b2 0x1a2c35b8be700b6) (w 0x13401e8059198a 0xc6028800d00c2 0xaac59080cb0169 0x394421680a116d2)) (q (w 0x127c3b681d51146 0x7440ba84070b3a 0x14cc2d2885701aa 0x1a2c02c803102ba) (w 0xf4662800d009a 0x11c43bc806100a2 0x1a2c057403180a2 0xd8c4088f2e80b3)))) (q (q (q (w 0x2fac324852280b7 0x32bc6c1873f08d6 0x6b406a85a50276 0x1765cf88571cc6) (w 0x3ac0d5843d0931 0x6b4073805d00b6 0x23a451b8059118a 0x14cc2d280d5009e)) (q (w 0x21c3688b9f1432 0x1840068051009a 0x1b8c07240318062 0x78400f85a9016e) (w 0x18940b38512803f 0x144a026c0e709fa 0x6b408484f31ba6 0x136601804c809f))) (q (q (w 0x13c4738a2d113a 0x13e26381ad02a2 0x30d400586b51b9d 0x16e21c84cf09d2) (w 0x6402ec0cf0c41 0xdc13b40878a26 0x1440068031142e 0x157c1f881b8801b)) (q (w 0x2612018c6651452 0x260c5cf80518182 0x36006801d12f2 0x1af44fd83eb06bd) (w 0x1ecc41f84ed0c6a 0x3b42ff895300de 0x224a050c59b053e 0x36f46f680ef0286)))))) (q (q (q (q (q (w 0x21f443c87ab108a 0x26e401a86a91682 0x18ac4ea8df117fa 0x277400680610d3e) (w 0x2be389801f0756 0x18ac6f880350d51 0x2bc342869f001a 0x1c4c00f80af17ce)) (q (w 0x43412e8362815f 0x15641c1846916b2 0x35ac37a84cf0cca 0x2ce55f8a5f0bfe) (w 0x227c11188110285 0x2cc41f8ded016f 0x34c12489c90aea 0x342ff81e10756))) (q (q (w 0x2bc00f8d4b1432 0x7e030869f0e26 0x1ef45278a5f0f41 0x1aa442e885510a6) (w 0x37c4340869f001a 0x2be00f800d0c56 0x37b446280df113d 0x2cc431883f16aa)) (q (w 0x28644e485ff119e 0x1a7c1d5824913ba 0x3405786b703c2 0x7c368825f003e) (w 0xf7200fc00d0c56 0x26a057c9d517fa 0x1a14354885b08fa 0x1a9c34f862b015e)))) (q (q (q (w 0x26e00f800d0b32 0x2862057c0ab1391 0x28405740b39a96 0x18400680bd0a6e) (w 0x18438980b3003e 0x339451a409b8136 0x44455e80ba8167 0x14cc08484f30006)) (q (w 0x34e342861e8197 0x342cc869f1372 0x65c05340d5803e 0xa7c034841d145a) (w 0x29c0268892814f 0x6b40a8817100fa 0x18ac0a989371e0a 0x23cc05d40e588fa))) (q (q (w 0x31645da84cf0a26 0x1ecc4828a5f01de 0x65448083530cae 0xa7c315853301ca) (w 0x7c00680610b32 0x2ee04d871301aa 0x18404d80cb11fd 0x227a05dc7130176)) (q (w 0x81c03e80a7009a 0x6b407384c702a2 0x1afa03ec0370c56 0x19c1d740a78262) (w 0x33c1c7841306d6 0x1af42478b5f0762 0x3562cd869f0cd2 0x35462c84cf010d))))) (q (q (q (q (w 0x1e343c787890f96 0x154c229869f0c56 0x19c0418026810f 0x33c1ac80d70396) (w 0x123c5af829901e2 0x1ed434f86690d7a 0x1ee442287b3149a 0x9e14f819506a6)) (q (w 0x123c17882c50fad 0x144c14c8019019e 0x9c62c84cf09ba 0x297c526862b010e) (w 0x21143db87d30f66 0xa7c0ca83530f72 0x103430284ec804f 0x19a459740678b36))) (q (q (w 0x293434f81f1078e 0x29c013408394be 0x1ee442280670106 0x6541a987b30f6a) (w 0x32c474807d118a 0x2ec4ee8a231392 0x26c01b80bd0e26 0x7c006829f00c2)) (q (w 0x10d4099848c810f 0x26e35e84dd094a 0x7c34f822105f9 0x270205dc00d010e) (w 0x3404386b700de 0xdc4e440cb803e 0x4da065c0bb0196 0xbc131818f195e)))) (q (q (q (w 0x4ac6bb883d00f6 0x39c44181ad043a 0x22fc368862b02e6 0x286414f842b12b6) (w 0x21c35b801f00de 0xbe03080bb001a 0x238c015c1a30055 0x10ac4ad88bf005e)) (q (w 0x21c35b806f0176 0x18400f800d053e 0x102c24e8a66805f 0x13742948525079e) (w 0x1a7c6238a45099e 0x398c08a407b8d6e 0x247a067c1ad030e 0x291403d80a502f2))) (q (q (w 0x1ecc3dc8a5f0e9a 0x1a420e8a2d032e 0x1a7c0d680cf113e 0x1bc4390859b0d16) (w 0x256c46286d10c56 0x167c024407b853e 0x39c3f580030a4a 0x1ec47481a309e6)) (q (w 0xbc01b8721118a 0x2ec215895b0196 0x18ac05e829f00de 0x1b44030801f0de2) (w 0x7e00680870d6e 0x7c4dc84710ef1 0xd82017c061015e 0x1d6a01dcc250076))))))))) (q (q (q (q (q (q (q (q (w 0x7c3bc8147003e 0x1ee1d58049805e 0x14dc61280a11745 0x1ec0248037017a) (w 0x21e006801f005e 0x1be353806f0855 0x7c017846f0f25 0x1ec02486b700de)) (q (w 0x277200fc087001a 0x6344ff402f83c6 0x7c0e889c88093 0x1ee05889ee80df) (w 0x7c017847d00dd 0x94c11a8124810f 0x2042050c0e7035a 0x1c4420281d701d2))) (q (q (w 0x34f441640a589e2 0x1b0433486650bae 0x293c5aa86d91942 0x1ed45b08a4d157e) (w 0x1a2c51d81950f66 0x37e2058c6a3096e 0x19408481a70ebe 0x1f2405888e9163a)) (q (w 0x1da42788a231432 0x1c4c12f8065918a 0x18ac05e80a1014a 0x1bc01781e1001a) (w 0x28dc4f7801d0092 0x1ba052c01f010e 0xbc05280bb88de 0xa9c11840a5803e)))) (q (q (q (w 0x2961d580a48197 0x132067c19506a5 0x3a43dd404d8362 0x27206bc11101ab) (w 0x2d45b480970186 0x2c44f842500e6 0x39c0b98835046e 0x57c06c4073835a)) (q (w 0x23a452e813d0cfa 0x167c1b1813b00e6 0x1da427880e7035a 0x1ce2a987c903ee) (w 0x10140e7825d1021 0x25e278871103ce 0x1cc04b80650e25 0xbc31580bd0aa6))) (q (q (w 0x342cd801d0502 0x1ce00f8a37014a 0x2b429180df0861 0x143b481eb00ea) (w 0x1d60d684f10a26 0x32bc06483d718a5 0x13c4289853300ea 0x11440f880d080eb)) (q (w 0x199c1b48b5f05e6 0x2d542a786690cba 0x293453d8a4f0b9e 0x6543d987b5131e) (w 0x29400680bd1476 0x53204bc4b70d16 0x19f426a80d90622 0x297408481a70f76))))) (q (q (q (q (w 0x1d4462809711d2 0x1400c80e90276 0x14cc15085130e26 0x28dc27880731432) (w 0x18ac03780871446 0x7c140802f001a 0x7c03d80a5003a 0x1600f802f0176)) (q (w 0x87447682371145 0x28742c181f70056 0x1b4094402b806e 0x228c6f38109150e) (w 0x2324058809111da 0x7dc38d8ce50056 0x287435788830156 0x7405e89e11456))) (q (q (w 0x29401b801f001a 0x1841a4800500c2 0x29444f0402b800a 0x1a9c003801f00c3) (w 0x2ba00fc02b000a 0xd2400f402b88de 0x16002801d0502 0x25d41d587531309)) (q (w 0x3314069401f800a 0x2244c3406d930a 0x25f46a5869b0bfe 0xa7c4bc806d006e) (w 0x354289406d9312 0x1b6036897480df 0x144b9859b003a 0x261200fc01f001a)))) (q (q (q (w 0x18ac00f816b0692 0x740028979001a 0x6fc1248362800b 0x8c2006c00503c2) (w 0x1c4104880704fa 0x9440f080fb001a 0x132c249400d800a 0x55409a82cd0102)) (q (w 0x91c1b1843b02f6 0x6fc0e1867f0202 0x3c002845301f6 0x10ec591819a803b) (w 0x6fc33f8101048e 0x12c002845301f6 0x29ac00e801f8e3a 0x764ef89db0a6e))) (q (q (w 0x64a025c92113b9 0x114c00b81bf0cfe 0x342c1829f000a 0x275400e802f00e3) (w 0x1400d80050012 0x1ce00b8998803b 0x1b445fc803d0836 0x27540068587003a)) (q (w 0x764ee80050012 0x3ec0c48af10405 0x6c00e4075800a 0x4d40aa401d800a) (w 0x28c00e408182f6 0x27fc6d9801c810f 0x3c51b4087810e 0xf2a007ca2f146a)))))) (q (q (q (q (q (w 0x378c02d4089803e 0x10ec1b1817b1bfa 0x3ec0df8101048e 0x1aa44298a5f000a) (w 0x22450b8a310b0e 0x14004841b0d0a 0x1bc40068087003a 0x28bc00f8a3480b7)) (q (w 0x5b202dc08700b6 0x16c04381c1003e 0x2aea007c05b001e 0x7e20d86850b32) (w 0x7400280170012 0x16e378800d053e 0x2402d80711431 0x7a02dc00f000a))) (q (q (w 0x1400b8009007a 0x34007829f003a 0x91c040823c801f 0x28d402d8a37000a) (w 0x10ec6fe400f801e 0x7e00280fb037e 0x14006800917ed 0x4045d8801e80b7)) (q (w 0x1ca02dc05b000a 0xf420d801d0d16 0x2402d815d0b0e 0x16e007800d000a) (w 0x39c038cdb51189 0x5c0df88f90406 0x16c007801d0d16 0x9bc043400f800a)))) (q (q (q (w 0x16c0078a37000a 0xad41fc8860801f 0x1540d983b3077a 0x82c2498bbd08d2) (w 0x91c1088363045a 0x16c44e3405b84ea 0x7414086b108f2 0x1464116401d801e)) (q (w 0x6fc0858247003e 0x1ac4002800901f6 0x34089801f8d5e 0x76007801d000a) (w 0x6fc08581c300b5 0x44c00480fb0d62 0x140fc8075001a 0x614007801d0c56))) (q (q (w 0x1abc0948d730e46 0x5f410a8055011a 0x18ac087815b0416 0x3c004800d003a) (w 0x3c089801f000a 0x2192004c005001a 0x143bc846d08ea 0x1a9c01580090502)) (q (w 0x30940e4803a801b 0x760048778801f 0x11bc23680af0501 0x240de401f88e2) (w 0x6c004c01d003e 0x340044005800a 0x2612002c01d000a 0x482004c6950d3e))))) (q (q (q (q (w 0x39c0d081df1076 0x3608481d90332 0x12a00ec10d06c5 0x93a00fc53f0146) (w 0x6ac06d831503ba 0xae120836301c2 0xee101821108d1 0x38c1b181df01b5)) (q (w 0x34d4283801e8097 0x8e202ac01f0de2 0x14572405b81ce 0x159402d804a80e7) (w 0x1543c9815103d2 0x4245c2404b803e 0xe3404d8cd680b7 0xdf46b68a7d10ea))) (q (q (w 0x224402d88d909b6 0x205441f85bd0736 0xfc08689451012 0x1a3c2ff85770a5e) (w 0x7bc065403f833a 0x42415d80dd0366 0x49c029817b01de 0x3a40ef82410256)) (q (w 0x1cc2bb803f06c6 0x22d43e789b90bfe 0x1ac411788830096 0xfe00f80550f26) (w 0x91c01583331821 0x25cc08d825704ea 0x47c0a489c3007e 0x1543c985650de2)))) (q (q (q (w 0x29c46d403f803e 0x224c1c2805b0eca 0x21dc151829b104a 0x35ac0bf81fb10ea) (w 0x15dc297869b01ee 0x1d625784a10bfe 0x16c4a28e7f1125 0x1fa02dc5ff0212)) (q (w 0x16c46d84db00ea 0x11e420c8577116e 0x1ac411781db0292 0x10640198565023e) (w 0x1bc408f8577007e 0x1543c980730aca 0xdc023804b003e 0x5ec0154033803e))) (q (q (w 0xfe08d8275048e 0x34a2019c0330501 0x712023cd271ade 0x11c4b9804b821e) (w 0x37c448829d033e 0x26fc2be86f101ce 0x288410a4047800a 0x91c52f820b1486)) (q (w 0x1b5c4b98863021e 0x12a402388b500ae 0x357c44189cb0d6e 0x271c4dc869b0d1e) (w 0xcc01b89bf1382 0x224a023c005003e 0x15d40fb80c508f2 0x1ac358888301be))))))) (q (q (q (q (q (q (w 0x7c01981db006e 0x24bc2084055808e 0x1c4c00287270d6e 0x1ac42dc86af0e32) (w 0x11c02a8005006e 0x11e140801f0066 0xcc02ac0370295 0x14023862b003e)) (q (w 0x17fc0fb81448067 0x1a9c0198006808f 0xce1408b13003e 0x1402bcbc113a5) (w 0x16c6a88a0c80b7 0x16e00280331416 0x7cc108896b0871 0x1c7437882470096))) (q (q (w 0x35dc382406b8066 0x2832039c2530376 0x11bc4e9405780ae 0x40b74075937e) (w 0x7a40d680210152 0x340a8802301ce 0x378c1b14001898e 0xc5c12082330016)) (q (w 0x460788b6801b 0x1c7449c800c8043 0x21fc21c8e68801b 0x26640c8819717d2) (w 0x21743de871d1476 0x23fa011c0010d52 0xcc38e8939025a 0x4a45f8883a80ff)))) (q (q (q (w 0x69c08481bb0103 0x840118012810f 0xcc34a805b0d06 0x16b4107800a8027) (w 0x1c7403f8939012a 0xcc043801311ce 0x1a0c354885d0f7a 0x1be2009c69500b6)) (q (w 0x1c4a010c71d1272 0x25400540138026 0x5ec15487af1df2 0x15d438e800d1272) (w 0x146658023800a 0x4e38980330026 0x5440d68aa70041 0x303c43f407f8e3a))) (q (q (w 0x312404a8439115a 0x22603f871d145a 0x14aa046c12d11c5 0x10e400584271066) (w 0x24e4044808d012a 0x1aa442e87bd0e3a 0x23602e87888113 0x303c47384f300dd)) (q (w 0x13c4618399113a 0xcc05f8089142e 0x164c354885d0f7a 0x4c34a805b0d06) (w 0x234a009c7790e26 0x1ac01188af14a6 0xcc04380010d2a 0x8c01f89828047))))) (q (q (q (q (w 0x22ba011c05b0d06 0xcc03f806b1876 0x69c3b18020807f 0xfc469804f89e6) (w 0xd8a01fc03300d6 0x5ec07481691196 0x84401d820b1646 0x43c123804b0202)) (q (w 0x1bc401f89830077 0x16c2c986830066 0x1c4c3bc80130046 0x167c0dd87048027) (w 0x8e07381ad04a6 0x8c34a849f126d 0x23fc01989eb099e 0x1ca011c033010e))) (q (q (w 0x1640fe8799035a 0x8c62d85911572 0x14019808700b6 0xf8a011c75b0026) (w 0x194400981490022 0x164c354885314be 0x4634a805b0d06 0xf8c267855308c9)) (q (w 0x43c123830513d6 0x30402d859301f6 0x194400981490022 0x164c354885314be) (w 0x1a5402d86830046 0x108c30d40118eb6 0x5ec38e84390dca 0x50440881268027)))) (q (q (q (w 0x8bc0d4823103be 0x145c2f687af0c9e 0x4c11f80a908d6 0x1c74006817b0552) (w 0x11a2006cd4b145e 0xe0c009c22b023a 0x286462e8821038e 0x1d8c21c8021012a)) (q (w 0x2774347871d0152 0x29c04640219aa2 0x74c3d987b5149a 0x9c454b834b039a) (w 0x84277843903e6 0xa744e4836f00d2 0x277444f88c5032e 0x354413d807f1446))) (q (q (w 0x8634f80330e3a 0x84011c595015d 0x13c03588e9130a 0x1c4c0068d4b145e) (w 0x360a4805b0066 0x23a4462805913b9 0x8601980870142 0x94c461805913b5)) (q (w 0x354435888e7045e 0x3401980870042 0x1b4c5e18180807f 0xe4402f404f8d12) (w 0x641ef405f8c26 0x26402e842301de 0x1f6c526859f0a46 0x1ecc26784e30f5a)))))) (q (q (q (q (q (w 0x22c424e84a30966 0x1adc4b48b0b069e 0x288c34f805b0d12 0x16446281ad01ce) (w 0x660198d5113ba 0x21d41c083e516b5 0x11ac5228caf0116 0xdbc2168f2b099e)) (q (w 0x35444ee81731392 0x172035c0050066 0x21d43d588170a86 0x1e242ee821b10fa) (w 0x1adc297836d009e 0xc2c020405d8d3e 0x13c02e85fd0b9e 0x17c50c85bb11ea))) (q (q (w 0x398c5f7846b1bc6 0xdbc035849d098a 0x65c44f842d1392 0xbbc35b805b0032) (w 0x277402c88c51446 0x6600280331aa2 0xc7318ddb0015 0x227c14e88211432)) (q (w 0x66409180b500c6 0x13cc6a880e7176a 0x1fac1c18109034e 0x244406b8a188083) (w 0xa7461b889f10c6 0x23144ee895b096e 0x13cc3f583830082 0x3544011801911d2)))) (q (q (q (w 0x3434480330292 0x28ba00cc03f00b6 0xfc00c802380aa 0x39c4b74019800a) (w 0x43c4ee80710083 0x13e0198985002e 0x13c01b8d510295 0x34344803f0032)) (q (w 0x1c002805b0066 0x3044015400d8022 0x4608d8275048e 0x3200cc8110775) (w 0x39d4006402b9342 0x236a015c02b13ba 0x3544015403f88de 0x3600681830066))) (q (q (w 0x2694354402b808e 0x3bc0a14047800a 0x26dc01a85a7112a 0x17fc019868317ae) (w 0x226201ac00d0aee 0x26943b68151009a 0x27945068e17117a 0x320431580330a16)) (q (w 0x2f5a026c005001a 0x1a02cc00d0442 0x16446280af00fa 0x142c01581b5009a) (w 0x3464087130066 0x1bc4640806d000a 0x2400680330a16 0x445e404d800a))))) (q (q (q (q (w 0x50a02cc00513ca 0x21fc0dd8223003a 0x3c8c3418ab71ca2 0x18ac1968001118a) (w 0x760198059001a 0x744bb8001115d 0x63898033009a 0x28344d28bad17d9)) (q (w 0x33a00ec005001a 0x37b415188490f7a 0xd405780b7009b 0xcc0ca800d0bfe) (w 0xb840538de4806b 0x1ed43dc809b108a 0x13406786070c0a 0x2bc05b800d0546))) (q (q (w 0x52401a8f290856 0x654019832d003a 0x162c2c680ae806b 0x654006801d006a) (w 0x30bc794401d8066 0x2400e897b130a 0x9a00ec005032a 0x10ac50c80af00ce)) (q (w 0x2ad40a48033008e 0xac3dc88450f6e 0x29c3d980831902 0x3414f83530f6a) (w 0xcc1968005032a 0x25ec5eb8984804f 0x297c55a80f3004e 0xa7c1a987b30f6e)))) (q (q (q (w 0x40ca801d1902 0x1c4c004800d0de2 0x23fc4744001800a 0x4bc0a640018002) (w 0xa4016820701b2 0x1eec09482870cfa 0x4441cb8a8701d2 0x320401581b50006)) (q (w 0x69c04381090fd6 0xcc279800d0a16 0x1c4c019832d000a 0x2662000c0510002) (w 0xcc4f58aef0dc2 0x3462f8bad0007 0x8200ec0050da2 0x1c8400e8a0d19f6))) (q (q (w 0x1bc4006862b0da2 0x17443ef401d800a 0x279400382010d06 0x1b44004801d0043) (w 0x14378800d0002 0xcc378803a8003 0x1c000875b0013 0xa004c0010012)) (q (w 0x1c9c02786951996 0x14177800d0c56 0x3437880208007 0xc00280090e26) (w 0x400487210e26 0x6006862b0de2 0x144bd802b1409 0x281405889d28007)))))))) (q (q (q (q (q (w 0x281c4bd88e1117a 0x65445f4009800a 0x1adc05c8b4911c6 0x1400685d10e4e) (w 0x21c11782530012 0x1c4c35880af0b72 0x524006862b1a96 0x43538007006e)) (q (w 0x4a004c0050066 0x445de851903da 0x24c11680e90422 0x43c13a82470096) (w 0x1abc07d80370de2 0x2400280330d62 0x600086a7000e 0x20440880e908b1))) (q (q (w 0x29845aa40098376 0x22f450289d31b6e 0x4e00286b7001a 0x2d2c59d897103e9) (w 0x1ed452f8a4f188e 0x174434486b70f66 0xac215401d801a 0x1dac07a402192ea)) (q (w 0x268400040278e5e 0x342c180028053 0xa45068037140a 0x943944003800a) (w 0x31fc29e85410fca 0x26743d588170842 0x46443e88750546 0xcc2858cfd0f82)))) (q (q (q (w 0x542e886890d6e 0x208c74d852f0bfe 0x400688890716 0x3e405940158aee) (w 0x114c019850b166e 0x2012c0290002 0xae01489dd1cea 0xb600280750001)) (q (w 0x1dc07f88d1007d 0xcc1298041015e 0x940148001001a 0x54006402d805a) (w 0x88c6b481b6802b 0x238c44d8de700f2 0x22fc00e84e5120e 0xcc00a87f513aa))) (q (q (w 0xa400680010d3a 0x25f200ac037004a 0xb400980150172 0x34012802b006e) (w 0x307459b4013817a 0xa7c001858f0042 0xa4000800d0026 0xa405780328007)) (q (w 0xa4000886508de 0x1402b40018006 0x409c802e8007 0x4e04380a2801b) (w 0x1c0400581cf0071 0x9843878617049a 0x188c024400b84ca 0xd9c00589c908f2))))) (q (q (q (w 0x40028a370aa6 0x2c043809e8017 0x1c4c017800f001a 0x964013400b8002) (w 0x110c226866115a6 0x1f9c1c18e90801f 0x33408e8451180e 0x10cc52a81610bfa)) (q (w 0x135c23185ef0cfa 0x12dc6028a2f0e2e 0x27242bd802f06de 0x231400481b1113e) (w 0x382402480a109e2 0x28dc4c289ef0d46 0x1a243688553001a 0xe00080030016))) (w 0xc004c471005d 0x39cc017400b8002 0xe000800b0006 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,136351656501288),(2,229),(3,14362280022),(4,136347898552407),(6,2031737),(7,169912607884893401504130359573870401491227714546497900326917742596),(8,1144032515134308392),(9,968361339179933736),(11,1499169),(12,9150625514134080356472),(13,16711606356),(15,2031840),(17,1080989262948466729),(23,16644030548),(24,32702504249664993133997266748570980147811265658918),(27,2040039),(30,2089081),(33,1148557009174143191),(34,126450683093077),(36,136354475262048),(41,11946721428),(42,136905305653289),(48,17046683735),(50,23295447950463049521889954456437397716161897447479),(60,9731907624),(61,136353804173398),(64,87970997747752),(67,123709487833128),(71,1148557009375469783),(79,136354475212885),(80,9150598488684133023784),(89,138546787582048),(94,1491011),(99,1153045214564933789),(106,118208171483269),(111,10537287825),(115,1286293),(116,1220741),(122,1315075283132653572),(125,1499315),(130,1532083),(167,855784546461147176),(169,9999908892),(170,12617965732),(175,12685000861),(210,132506252427473),(215,139654620758101),(224,131949852041328),(239,11074052136),(242,12617752723),(252,140204713124023),(254,9999810588),(262,53802659772108899043024988),(265,10000318548),(268,1035927981531652230),(270,118208037265521),(279,15637487656),(288,12617556008),(301,1148518521367576616),(307,8855477610604465414289),(309,1148557008301646030),(311,140202833797303),(313,140204712927389),(320,1835104),(329,386578382959305069783817477897526960168980),(336,1148557008704381143),(391,5192928284428276736204644489552054),(420,17114800353),(429,17114833145),(433,9798992004),(450,108203214796074095909396553),(458,17047486590),(460,175924612145169),(464,9408924972110761877544),(474,65977543565385),(519,2535568626940816239302623839363092),(533,8053899348),(558,792723703497818151),(627,2555846082063747991168796903096350),(800,4612194980715517157393),(864,208915598630997),(876,208915598770268),(877,2535568626940816239306472935686164),(889,138548934877277),(905,2064508),(915,15301845109),(918,1080989263283986504),(932,2400525),(947,3547421),(948,140202833797267),(971,15385147569556373119061),(1026,6383321137211333738536),(1030,3514721),(1036,3449189),(1058,3481969),(1089,16711868563),(1163,13577366650332836864017),(1165,136905372737576),(1178,140204444622888),(1184,223249826257931757378937642861479842095121),(1223,4612194984565083021344),(1235,1148550411231879313),(1241,1144039658134085701),(1318,3383607),(1319,3416445),(1375,3383655),(1406,138551150108828),(1422,140202162569375),(1424,1144032512986611838),(1453,15385147566807795408964),(1491,15033098325),(1518,17046683745),(1538,37783101291044111924101137),(1569,4612194980716792381472),(1597,85770296369245),(1659,17114800369),(1669,123704991424648),(1688,127243279797535159286792200),(1692,107599010100150317097787465),(1694,1396172513025081391),(1701,16980582625),(1704,16712081633),(1713,13577312604388730871825),(1741,107598678099293235598630948),(1749,37783101282021517358784529),(1760,15033098324),(1848,4612194980716792250385),(1849,136347495620693),(1858,108203030288100962167349295),(1865,633902378359604195426653110374),(1867,1121528257067221088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2750126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xf403d80130021 0xc0048001005e 0xcec0a740098002 0x9bc04f400b81f6) (w 0x240018a37005e 0x39cc000807b0002 0xe0008009005e 0xa04004c3b51391)) (q (w 0x286451b89ef0742 0x22008c0010006 0x39c2004c00d0006 0x28d425b889f032a) (w 0x10ac462826711d2 0x28427880870542 0x4451780090092 0xc50c8a37141a))) (q (q (w 0x14000800d13de 0x4603c8d0a8013 0x10ac4e4846f0011 0xe52001c003001a) (w 0x2600080031236 0x352c51c85d1081d 0x278446484791406 0x15dc09380cd01ce)) (q (w 0x8bc5088037143a 0x400189cd0d62 0x3014451400d800a 0x280c6a580111472) (w 0x3a44f089b308f2 0x1c4e6800d1642 0xc01b8a1d0d4e 0x140008a331422)))) (q (q (q (w 0x26000800900c2 0x139a006c22f0d61 0x143c12a848b0526 0x3a141c28d390c7a) (w 0x2114406815902ae 0x21b43b38abf1032 0x21bc431886910d6 0x31ec29785d10db2)) (q (w 0x275c4e986a30832 0x276c0a989d513a2 0x644066897501ce 0x49c2ba87131372) (w 0x1ac41ad88830102 0x2f43538037000e 0xc0048349126a 0xd246e080050002))) (q (q (w 0x224a008c0030012 0x275410e81651282 0x4e00289d3006e 0x6cc19882191009) (w 0x14c082801315fa 0x84c12081df0256 0x42438989b906c6 0x1c1ad8883021a)) (q (w 0x276c1a486a7006e 0xc00489350022 0x26fc23c89f48027 0x3c2a04015800a) (w 0x1d9c55f88191d0a 0xddc437886310d2 0x1a8c25b86db0db2 0x7f44e3872d137a))))) (q (q (q (q (w 0x1ac42ba89c312e6 0x1c4c06680150a5e 0x2449a834906b6 0x3a5a007c0050006) (w 0x76000800308f2 0x174423c840f1175 0x1ac42ba800f003a 0x33407380150e4e)) (q (w 0xd241ad87130322 0x140018009126a 0x3c02289f6801f 0x1c4418081024e) (w 0x241a486a7006e 0x445d380110006 0x3e00180090692 0x241a48dc10025))) (q (q (w 0x117417d40118006 0x12a462187a3051e 0x271c4de87970d46 0xdc4df89c112e6) (w 0x1400180530576 0x4c23c82808027 0x3a40ef812b0322 0x220c086871306c6)) (q (w 0x241a4893506b6 0x4400780ef0006 0x3c5d38006801f 0x241a486a70022) (w 0x8344e340078006 0x3e00289bf1382 0x1e001800d000d 0x2f72006c0011399)))) (q (q (q (w 0x24d44e340118002 0x96a009c0030022 0x2c0af815503ca 0x1d24042400b800e) (w 0x366c6b1825901ea 0x1d9c40c884502b2 0x21a4435837506ee 0x33436c86db10de)) (q (w 0x1cb445a868b0aee 0x272c4df89c1001e 0x340fc800b0de6 0xdc009862b1372) (w 0x1c00b80fb0006 0x6c001400b800a 0x1e0058479000e 0x1c00483490501))) (q (q (w 0x34f401840038006 0xc000866903ee 0x278467b802e800f 0x70401140098002) (w 0x240008003000a 0x2e000802e8013 0x18ac00280550005 0x6ba004c00b0012)) (q (w 0x2722005c0090002 0xc3a006c00b007a 0x1c44021826b0c3a 0x2c00f803d146a) (w 0x694294400f800a 0x1c5c27881ad018e 0x28d2009c00b003e 0x3a4a00ac03d011e)))))) (q (q (q (q (w 0x177435a865d000e 0x293c5ad86c10dae 0x1ecc3da8a4d157e 0x283434789ad1446) (w 0x14004862b007a 0xe644d3889e800f 0x4c46284b7000e 0x342ca836f130a)) (q (w 0x1c5c278803d141a 0xc005801f002a 0x7c13780050012 0x1da406f40078016) (w 0x28346d5889f0027 0x142c13980b3145e 0x560028003007a 0x245c20e8d311085))) (q (q (w 0x2c7444f838300d2 0x28342ca836f0026 0x142c13980b3145e 0x240028003007a) (w 0x7c006801511d2 0x4e005803d000e 0x23a2007c007001d 0x1940ca801901aa)) (q (w 0x174425b889f131e 0x28344c2800f0c82 0x7c278800d135a 0x4c4628007145e) (w 0xc004800b007a 0x7c005826f000a 0x1c237807a800f 0x1e0008009001a)))) (q (w 0x40088d511405 0x14001800700aa 0x467b80068003 0x402a80068003) (w 0x50006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h32 h44 h64 h76 h92 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2750126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,Z4139,Z959,Z959⟩,(R u101 Z1996 101),Z2812⟩,⟨⟨Z262,Z3897,Z262,Z262⟩,(R u85 Z1166 85),(R u44 (R Z2245 u12 12) 44),(R u57 Z2947 57)⟩,⟨⟨(R u76 Z541 76),Z3992,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1389 u92 92) u123 123),Z2425,Z3257⟩,⟨⟨Z751,Z4060,Z751,Z751⟩,(R (R Z1762 u100 100) u106 106),Z2653,Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1010 u28 28),Z4155,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z2033,Z2851⟩,⟨⟨(R Z349 u69 69),Z3916,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1201,Z2333,(R u57 Z3013 57)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4008,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1533,(R Z2482 u108 108),(R Z3312 u96 96)⟩,⟨⟨(R u76 Z804 76),Z4090,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1822,Z2672,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2112 u106 106),Z2887⟩,⟨⟨(R u65 Z441 65),Z3955,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),Z2365,(R u57 Z3124 57)⟩,⟨⟨Z651,Z4025,Z651,Z651⟩,(R Z1600 u96 96),Z2563,Z3341⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4107 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),Z2214,(R u57 Z2921 57)⟩,⟨⟨(R u76 Z488 76),Z3973,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1314 u28 28) u30 30),Z2401,Z3193⟩,⟨⟨Z703,Z4042,Z703,Z703⟩,(R u101 (R u65 Z1692 65) 101),Z2619,Z3452⟩,⟨⟨Z924,(R Z4123 u106 106),Z924,Z924⟩,(R u101 Z1940 101),Z2776,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z4143,Z970,Z970⟩,Z2009,Z2823⟩,⟨⟨Z287,Z3901,Z287,Z287⟩,(R u85 Z1170 85),(R u37 Z2290 37),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z545 76),(R Z3996 u106 106),(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1393 u123 123),Z2432,(R Z3262 u123 123)⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,Z1782,Z2657,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u28 28),Z4159,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z2052,Z2858⟩,⟨⟨Z400,Z3942,Z400,Z400⟩,Z1215,Z2341,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4012,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1545,(R Z2486 u108 108),Z3319⟩,⟨⟨Z812,Z4095,Z812,Z812⟩,(R u44 Z1833 44),Z2677,Z3578⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1065 85),(R u44 Z2128 44),Z2899⟩,⟨⟨(R u65 Z450 65),Z3960,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2375,(R u121 Z3143 121)⟩,⟨⟨(R Z666 u69 69),Z4029,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1604 u96 96),(R Z2588 u122 122),Z3375⟩,⟨⟨Z894,(R Z4111 u100 100),Z894,Z894⟩,(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z3645⟩⟩,⟨⟨⟨Z160,Z3876,Z160,Z160⟩,(R u85 Z1108 85),(R (R Z2221 u108 108) u123 123),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z499 76),Z3978,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1338 u92 92) u122 122),Z2409,(R Z3206 u122 122)⟩,⟨⟨Z715,Z4047,Z715,Z715⟩,Z1712,Z2639,Z3460⟩,⟨⟨Z930,Z4127,Z930,Z930⟩,(R u37 Z1959 37),Z2791,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4147,Z982,Z982⟩,Z2022,Z2837⟩,⟨⟨(R Z298 u69 69),(R Z3906 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1187 32),(R u101 Z2311 101),(R u57 Z2955 57)⟩,⟨⟨Z551,Z4000,Z551,Z551⟩,(R u85 Z1481 85),Z2464,Z3293⟩,⟨⟨Z777,(R Z4082 u106 106),Z777,Z777⟩,Z1808,Z2661,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u92 92),Z4163,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R Z2060 u100 100),Z2875⟩,⟨⟨Z404,Z3947,Z404,Z404⟩,Z1224,Z2345,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z621,Z4016,Z621,Z621⟩,(R Z1550 u96 96),Z2511,Z3325⟩,⟨⟨(R u76 Z821 76),Z4099,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u37 (R Z1888 u5 5) 37),Z2684,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2142,Z2910⟩,⟨⟨Z466,Z3964,Z466,Z466⟩,(R u121 Z1280 121),Z2385,Z3158⟩,⟨⟨Z671,Z4033,Z671,Z671⟩,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z2593 u122 122),Z3420⟩,⟨⟨Z898,(R Z4115 u106 106),Z898,Z898⟩,(R u37 Z1913 37),Z2764,Z3653⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3880,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1129,(R u44 Z2226 44),(R u57 Z2929 57)⟩,⟨⟨Z524,Z3982,Z524,Z524⟩,(R (R Z1362 u28 28) u31 31),Z2414,Z3211⟩,⟨⟨Z723,Z4052,Z723,Z723⟩,Z1727,(R Z2645 u123 123),Z3493⟩,⟨⟨Z941,Z4131,Z941,Z941⟩,(R u37 Z1970 37),Z2795,Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨Z988,Z4151,Z988,Z988⟩,Z2028,Z2841⟩,⟨⟨Z333,Z3910,Z333,Z333⟩,Z1195,(R u101 Z2322 101),(R u57 Z3003 57)⟩,⟨⟨Z557,Z4004,Z557,Z557⟩,(R u85 Z1490 85),Z2471,Z3301⟩,⟨⟨(R u32 Z787 32),Z4086,(R u32 Z787 32),(R u32 Z787 32)⟩,(R Z1813 u100 100),Z2665,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u92 92),Z4167,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u57 Z2083 57),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z411 1),Z3951,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1232 u96 96),Z2349,(R u57 Z3111 57)⟩,⟨⟨(R Z643 u5 5),Z4021,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1596,Z2545,Z3331⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4103 u100 100) u106 106),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z1892 101),(R Z2696 u100 100),Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1082 21),(R u44 Z2179 44),(R u57 Z2916 57)⟩,⟨⟨Z478,(R Z3969 u100 100),Z478,Z478⟩,(R (R Z1310 u28 28) u30 30),Z2391,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z697 u30 30),(R Z4038 u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,(R u37 (R u1 Z1666 1) 37),Z2615,Z3441⟩,⟨⟨Z904,(R Z4119 u106 106),Z904,Z904⟩,(R u101 Z1936 101),Z2768,Z3663⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3884,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1145 21),(R u44 Z2234 44),(R u121 Z2942 121)⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,(R (R Z1366 u28 28) u31 31),Z2418,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z742,Z4056,Z742,Z742⟩,Z1734,Z2649,Z3505⟩,⟨⟨Z946,Z4135,Z946,Z946⟩,(R u101 Z1986 101),Z2802,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z967,Z4140,Z967,Z967⟩,(R u101 Z1997 101),Z2813⟩,⟨⟨Z264,Z3898,Z264,Z264⟩,(R u85 Z1167 85),(R u44 (R Z2247 u12 12) 44),(R u57 Z2948 57)⟩,⟨⟨(R u76 Z542 76),(R Z3993 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1390 u92 92) u123 123),Z2426,(R Z3258 u123 123)⟩,⟨⟨Z754,Z4061,Z754,Z754⟩,Z1765,Z2654,Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u28 28),Z4156,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z2045,Z2852⟩,⟨⟨(R Z352 u69 69),Z3917,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1202 32),Z2335,(R u57 Z3014 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4009,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1536,(R Z2483 u108 108),(R Z3314 u96 96)⟩,⟨⟨Z807,Z4092,Z807,Z807⟩,(R u44 Z1823 44),Z2673,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u44 Z2119 44),Z2888⟩,⟨⟨(R u65 Z443 65),Z3957,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),Z2369,(R u121 Z3132 121)⟩,⟨⟨Z654,Z4026,Z654,Z654⟩,(R Z1601 u96 96),Z2565,Z3351⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4108 u100 100),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z3635⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u85 Z1105 85),(R (R Z2217 u108 108) u123 123),(R u57 Z2922 57)⟩,⟨⟨Z491,Z3974,Z491,Z491⟩,Z1331,Z2402,Z3199⟩,⟨⟨Z707,Z4043,Z707,Z707⟩,(R u101 (R u65 Z1698 65) 101),Z2620,Z3454⟩,⟨⟨Z925,Z4124,Z925,Z925⟩,(R u101 Z1941 101),Z2777,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z4144,Z971,Z971⟩,Z2011,Z2824⟩,⟨⟨Z288,Z3902,Z288,Z288⟩,(R u85 Z1171 85),(R u37 Z2291 37),(R u57 Z2952 57)⟩,⟨⟨(R u76 Z546 76),Z3997,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1447,Z2435,(R Z3263 u123 123)⟩,⟨⟨Z772,(R Z4079 u100 100),Z772,Z772⟩,Z1785,Z2658,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1015 u28 28),Z4160,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z2053,Z2859⟩,⟨⟨Z401,Z3943,Z401,Z401⟩,Z1218,Z2342,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4013,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1546,(R Z2487 u108 108),Z3321⟩,⟨⟨(R u76 Z814 76),Z4096,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u44 Z1835 44),Z2678,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3833,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u44 Z2130 44),Z2906⟩,⟨⟨Z455,Z3961,Z455,Z455⟩,(R u121 Z1271 121),(R Z2377 u106 106),(R u121 Z3144 121)⟩,⟨⟨(R Z668 u69 69),Z4030,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R Z2589 u122 122),Z3385⟩,⟨⟨Z895,(R Z4112 u100 100),Z895,Z895⟩,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3649⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1109 85),(R Z2222 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z502,Z3979,Z502,Z502⟩,(R Z1339 u122 122),Z2411,(R Z3207 u122 122)⟩,⟨⟨Z718,Z4048,Z718,Z718⟩,Z1723,(R Z2641 u123 123),Z3488⟩,⟨⟨Z931,Z4128,Z931,Z931⟩,(R u37 Z1960 37),Z2792,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z4148,Z983,Z983⟩,Z2023,Z2838⟩,⟨⟨Z305,(R Z3907 u106 106),Z305,Z305⟩,Z1189,(R u101 Z2313 101),(R u57 Z2956 57)⟩,⟨⟨Z554,Z4001,Z554,Z554⟩,(R u85 Z1482 85),Z2465,Z3295⟩,⟨⟨Z779,Z4083,Z779,Z779⟩,Z1809,Z2662,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u92 92),Z4164,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2064,(R Z2880 u64 64)⟩,⟨⟨Z405,Z3948,Z405,Z405⟩,Z1227,Z2346,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z622,Z4017,Z622,Z622⟩,Z1591,(R u121 Z2516 121),Z3327⟩,⟨⟨(R Z827 u96 96),Z4100,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u101 Z1889 101),Z2686,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),Z2170,Z2911⟩,⟨⟨Z469,Z3965,Z469,Z469⟩,Z1282,Z2388,(R Z3179 u64 64)⟩,⟨⟨Z678,Z4034,Z678,Z678⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2594,Z3425⟩,⟨⟨Z899,(R Z4116 u106 106),Z899,Z899⟩,(R u101 Z1932 101),Z2765,Z3654⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3881,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1130 21),(R u44 Z2228 44),(R u121 Z2939 121)⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,(R (R Z1363 u28 28) u31 31),Z2415,(R Z3232 u64 64)⟩,⟨⟨Z724,(R Z4053 u100 100),Z724,Z724⟩,Z1728,(R Z2646 u123 123),Z3495⟩,⟨⟨Z943,Z4132,Z943,Z943⟩,(R u37 Z1972 37),Z2796,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z4152,Z989,Z989⟩,Z2029,Z2842⟩,⟨⟨Z335,Z3911,Z335,Z335⟩,(R u32 Z1197 32),Z2325,(R u57 Z3010 57)⟩,⟨⟨Z558,Z4005,Z558,Z558⟩,(R u85 Z1493 85),Z2475,Z3302⟩,⟨⟨(R u32 Z791 32),Z4087,(R u32 Z791 32),(R u32 Z791 32)⟩,(R Z1814 u100 100),Z2666,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),(R u121 Z2102 121),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z434 65),Z3952,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2353,(R u57 Z3112 57)⟩,⟨⟨Z645,(R Z4022 u100 100),Z645,Z645⟩,Z1597,Z2551,Z3333⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4104 u100 100),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 Z1894 101),(R Z2697 u100 100),Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),Z2188,(R u57 Z2918 57)⟩,⟨⟨Z479,(R Z3970 u106 106),Z479,Z479⟩,(R (R Z1311 u28 28) u30 30),Z2392,(R Z3183 u30 30)⟩,⟨⟨Z700,(R Z4039 u106 106),Z700,Z700⟩,(R u37 (R u1 Z1672 1) 37),Z2616,Z3445⟩,⟨⟨Z906,(R Z4120 u106 106),Z906,Z906⟩,(R u101 Z1937 101),Z2769,Z3665⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3885,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1156 85),(R u44 Z2235 44),(R u121 Z2943 121)⟩,⟨⟨Z532,Z3989,Z532,Z532⟩,(R Z1367 u31 31),Z2420,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R Z747 u31 31),Z4057,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1757,Z2650,Z3508⟩,⟨⟨Z954,Z4136,Z954,Z954⟩,(R u101 Z1987 101),Z2803,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z968,Z4141,Z968,Z968⟩,(R u101 Z1998 101),Z2814⟩,⟨⟨(R Z270 u5 5),Z3899,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),Z2276,(R u57 Z2949 57)⟩,⟨⟨(R u76 Z543 76),(R Z3994 u100 100),(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R Z1391 u92 92) u123 123),Z2427,(R Z3259 u123 123)⟩,⟨⟨Z760,Z4062,Z760,Z760⟩,Z1771,Z2655,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1012,Z4157,Z1012,Z1012⟩,Z2046,Z2855⟩,⟨⟨Z378,Z3940,Z378,Z378⟩,Z1205,Z2336,(R u57 Z3015 57)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4010,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,Z1543,(R Z2484 u108 108),Z3317⟩,⟨⟨(R u76 Z808 76),Z4093,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u44 Z1827 44),Z2674,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1061 85),(R u44 Z2121 44),Z2896⟩,⟨⟨(R u65 Z447 65),Z3958,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1251 57),Z2370,(R u121 Z3137 121)⟩,⟨⟨Z657,Z4027,Z657,Z657⟩,(R Z1602 u96 96),Z2567,Z3352⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4109 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1905,(R u37 (R u21 Z2720 21) 37),Z3639⟩⟩,⟨⟨⟨Z151,Z3874,Z151,Z151⟩,(R u85 Z1106 85),(R (R Z2219 u108 108) u123 123),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z496 76),Z3975,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1336 u92 92) u122 122),Z2404,Z3204⟩,⟨⟨Z711,Z4044,Z711,Z711⟩,(R u101 (R u65 Z1703 65) 101),Z2624,Z3456⟩,⟨⟨Z927,Z4125,Z927,Z927⟩,Z1957,Z2778,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z4145,Z979,Z979⟩,Z2017,Z2829⟩,⟨⟨Z291,Z3904,Z291,Z291⟩,Z1180,Z2299,(R u57 Z2953 57)⟩,⟨⟨(R u76 Z547 76),Z3998,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1470 u30 30) u31 31),(R u44 Z2448 44),Z3291⟩,⟨⟨Z773,(R Z4080 u100 100),Z773,Z773⟩,Z1787,Z2659,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z4161,Z1025,Z1025⟩,Z2057,Z2863⟩,⟨⟨Z402,Z3944,Z402,Z402⟩,Z1220,Z2343,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z618,Z4014,Z618,Z618⟩,(R Z1547 u96 96),Z2488,Z3322⟩,⟨⟨(R u76 Z816 76),Z4097,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u44 Z1836 44),Z2680,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3835,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1069 85),(R u44 Z2132 44),Z2908⟩,⟨⟨Z459,Z3962,Z459,Z459⟩,(R u121 Z1274 121),(R Z2380 u106 106),(R u121 Z3150 121)⟩,⟨⟨(R Z669 u69 69),Z4031,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R Z2591 u122 122),Z3395⟩,⟨⟨Z896,(R Z4113 u100 100),Z896,Z896⟩,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z3651⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3878,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1111 85),(R u44 Z2224 44),(R u57 Z2927 57)⟩,⟨⟨(R Z510 u106 106),Z3980,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1340 u92 92) u122 122),Z2412,(R Z3209 u122 122)⟩,⟨⟨Z719,Z4049,Z719,Z719⟩,Z1724,(R Z2642 u123 123),Z3489⟩,⟨⟨Z932,Z4129,Z932,Z932⟩,(R u37 Z1961 37),Z2793,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4149,Z985,Z985⟩,Z2025,Z2839⟩,⟨⟨Z308,Z3908,Z308,Z308⟩,(R u32 Z1191 32),(R u101 Z2317 101),(R u57 Z3000 57)⟩,⟨⟨Z555,Z4002,Z555,Z555⟩,(R u85 Z1487 85),Z2469,Z3296⟩,⟨⟨(R u32 Z780 32),Z4084,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1810,Z2663,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z4165,Z1038,Z1038⟩,(R u57 Z2070 57),(R Z2881 u64 64)⟩,⟨⟨Z406,(R Z3949 u100 100),Z406,Z406⟩,(R Z1229 u96 96),Z2347,Z3105⟩,⟨⟨Z624,Z4018,Z624,Z624⟩,Z1592,Z2537,Z3328⟩,⟨⟨Z830,Z4101,Z830,Z830⟩,(R u101 Z1890 101),Z2688,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1079 21),(R u44 Z2175 44),(R u57 Z2914 57)⟩,⟨⟨Z476,Z3967,Z476,Z476⟩,Z1288,Z2389,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z684,Z4036,Z684,Z684⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2601,Z3427⟩,⟨⟨Z901,(R Z4117 u106 106),Z901,Z901⟩,(R u101 Z1933 101),Z2766,Z3660⟩⟩,⟨⟨⟨Z179,Z3882,Z179,Z179⟩,(R u21 Z1133 21),(R u44 Z2229 44),(R u121 Z2940 121)⟩,⟨⟨Z529,Z3984,Z529,Z529⟩,(R (R Z1364 u28 28) u31 31),Z2416,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z728,(R Z4054 u106 106),Z728,Z728⟩,Z1729,Z2647,Z3500⟩,⟨⟨Z944,Z4133,Z944,Z944⟩,(R u37 Z1974 37),Z2797,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,Z4153,Z990,Z990⟩,Z2030,Z2849⟩,⟨⟨Z336,Z3914,Z336,Z336⟩,(R u32 Z1199 32),Z2329,(R u57 Z3011 57)⟩,⟨⟨(R u76 Z592 76),Z4006,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1496,Z2477,Z3304⟩,⟨⟨(R u32 Z793 32),Z4088,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1819,Z2667,Z3569⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,(R u21 Z1044 21),(R u121 Z2106 121),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3953,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),Z2358,(R u57 Z3117 57)⟩,⟨⟨Z648,(R Z4023 u106 106),Z648,Z648⟩,Z1598,Z2560,Z3337⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4105 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 Z1895 101),(R Z2698 u100 100),Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1102 u30 30),Z2196,(R u57 Z2919 57)⟩,⟨⟨(R Z481 u12 12),Z3971,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1312 u28 28),Z2398,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z701,Z4040,Z701,Z701⟩,(R u37 (R u1 Z1677 1) 37),Z2617,Z3446⟩,⟨⟨Z920,(R Z4121 u106 106),Z920,Z920⟩,(R u101 Z1938 101),Z2770,Z3666⟩⟩,⟨⟨⟨Z247,Z3886,Z247,Z247⟩,(R u85 Z1157 85),(R u44 Z2237 44),(R u121 Z2944 121)⟩,⟨⟨(R Z534 u12 12),Z3990,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1378,Z2421,Z3245⟩,⟨⟨(R Z748 u31 31),Z4058,(R Z748 u31 31),(R Z748 u31 31)⟩,(R (R Z1759 u100 100) u106 106),Z2651,Z3509⟩,⟨⟨Z956,Z4137,Z956,Z956⟩,(R u101 Z1988 101),Z2806,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z4142,Z969,Z969⟩,(R u101 Z2000 101),Z2815⟩,⟨⟨Z284,Z3900,Z284,Z284⟩,(R u85 Z1169 85),(R u37 Z2278 37),(R u57 Z2950 57)⟩,⟨⟨(R u76 Z544 76),(R Z3995 u106 106),(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1392 u92 92) u123 123),Z2428,(R Z3260 u123 123)⟩,⟨⟨Z763,Z4063,Z763,Z763⟩,Z1773,Z2656,Z3519⟩⟩,⟨⟨⟨Z61,Z3789,Z61,Z61⟩,⟨(R Z1013 u28 28),Z4158,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z2051,Z2856⟩,⟨⟨Z379,Z3941,Z379,Z379⟩,Z1214,Z2339,Z3052⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4011,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1544,Z2485,Z3318⟩,⟨⟨(R u76 Z810 76),Z4094,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u44 Z1829 44),Z2675,Z3577⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1062 85),Z2124,Z2897⟩,⟨⟨(R u65 Z449 65),Z3959,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),Z2371,(R u121 Z3138 121)⟩,⟨⟨(R Z665 u69 69),Z4028,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1603 u96 96),Z2580,Z3372⟩,⟨⟨Z883,(R Z4110 u100 100),Z883,Z883⟩,(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z3642⟩⟩,⟨⟨⟨Z157,Z3875,Z157,Z157⟩,(R u85 Z1107 85),(R (R Z2220 u108 108) u123 123),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z497 76),Z3977,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1337 u92 92) u122 122),Z2408,(R Z3205 u122 122)⟩,⟨⟨Z712,Z4046,Z712,Z712⟩,(R u101 (R u65 Z1704 65) 101),Z2630,Z3458⟩,⟨⟨Z929,Z4126,Z929,Z929⟩,Z1958,Z2790,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z4146,Z980,Z980⟩,Z2019,Z2830⟩,⟨⟨(R Z297 u69 69),Z3905,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1182,(R u101 Z2304 101),(R u57 Z2954 57)⟩,⟨⟨(R u76 Z548 76),Z3999,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1475 85),(R Z2459 u64 64),Z3292⟩,⟨⟨Z775,(R Z4081 u106 106),Z775,Z775⟩,Z1791,Z2660,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z4162,Z1031,Z1031⟩,(R Z2058 u100 100),Z2866⟩,⟨⟨Z403,Z3945,Z403,Z403⟩,Z1221,Z2344,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,(R Z1548 u96 96),(R u57 Z2490 57),Z3323⟩,⟨⟨Z818,Z4098,Z818,Z818⟩,Z1841,Z2682,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3841,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2135,Z2909⟩,⟨⟨Z465,Z3963,Z465,Z465⟩,(R u121 Z1277 121),Z2382,Z3155⟩,⟨⟨(R Z670 u69 69),Z4032,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R Z2592 u122 122),Z3412⟩,⟨⟨Z897,(R Z4114 u106 106),Z897,Z897⟩,(R u37 Z1911 37),Z2753,Z3652⟩⟩,⟨⟨⟨Z173,Z3879,Z173,Z173⟩,(R u85 Z1112 85),(R u44 Z2225 44),(R u57 Z2928 57)⟩,⟨⟨Z512,Z3981,Z512,Z512⟩,Z1341,Z2413,(R Z3210 u122 122)⟩,⟨⟨Z720,Z4051,Z720,Z720⟩,Z1726,(R Z2644 u123 123),Z3491⟩,⟨⟨Z936,Z4130,Z936,Z936⟩,(R u37 Z1969 37),Z2794,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z986,Z4150,Z986,Z986⟩,Z2026,Z2840⟩,⟨⟨(R Z323 u5 5),Z3909,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1193 32),(R u101 Z2320 101),(R u57 Z3001 57)⟩,⟨⟨Z556,Z4003,Z556,Z556⟩,(R u85 Z1488 85),Z2470,Z3298⟩,⟨⟨(R u32 Z785 32),Z4085,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1811,Z2664,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u92 92),Z4166,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u57 Z2074 57),Z2882⟩,⟨⟨(R u1 Z408 1),(R Z3950 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1230 u96 96),Z2348,(R u57 Z3106 57)⟩,⟨⟨Z630,Z4020,Z630,Z630⟩,Z1595,Z2541,Z3330⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4102,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1891 101),Z2691,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u44 Z2177 44),(R u57 Z2915 57)⟩,⟨⟨Z477,Z3968,Z477,Z477⟩,(R (R Z1309 u28 28) u30 30),Z2390,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z694 u30 30),Z4037,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1659,Z2606,Z3430⟩,⟨⟨Z903,(R Z4118 u106 106),Z903,Z903⟩,(R u101 Z1934 101),Z2767,Z3661⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3883,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1142 21),(R u44 Z2231 44),(R u121 Z2941 121)⟩,⟨⟨Z530,Z3985,Z530,Z530⟩,(R Z1365 u28 28),Z2417,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z731,Z4055,Z731,Z731⟩,Z1732,Z2648,Z3501⟩,⟨⟨Z945,Z4134,Z945,Z945⟩,(R u101 Z1985 101),Z2799,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z996,Z4154,Z996,Z996⟩,Z2031,Z2850⟩,⟨⟨(R Z347 u69 69),Z3915,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u32 Z1200 32),Z2332,(R u57 Z3012 57)⟩,⟨⟨(R u76 Z596 76),Z4007,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1532,Z2481,Z3307⟩,⟨⟨(R u32 Z797 32),Z4089,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u44 Z1820 44),Z2668,Z3570⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,(R u21 Z1046 21),(R u121 Z2109 121),Z2886⟩,⟨⟨(R u65 Z440 65),Z3954,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1242 57),Z2359,(R u57 Z3118 57)⟩,⟨⟨Z650,Z4024,Z650,Z650⟩,Z1599,Z2562,Z3339⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4106 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),Z2211,(R u57 Z2920 57)⟩,⟨⟨(R u76 Z486 76),Z3972,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1313 u30 30),Z2399,Z3188⟩,⟨⟨Z702,Z4041,Z702,Z702⟩,(R u37 (R u1 Z1678 1) 37),Z2618,Z3449⟩,⟨⟨Z923,(R Z4122 u106 106),Z923,Z923⟩,(R u101 Z1939 101),Z2771,Z3668⟩⟩,⟨⟨⟨Z261,Z3896,Z261,Z261⟩,(R u85 Z1159 85),(R u44 Z2240 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u76 Z539 76),Z3991,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1381,Z2424,Z3247⟩,⟨⟨(R Z749 u31 31),Z4059,(R Z749 u31 31),(R Z749 u31 31)⟩,(R (R Z1760 u100 100) u106 106),Z2652,Z3510⟩,⟨⟨Z957,Z4138,Z957,Z957⟩,(R u101 Z1995 101),Z2811,Z3732⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
