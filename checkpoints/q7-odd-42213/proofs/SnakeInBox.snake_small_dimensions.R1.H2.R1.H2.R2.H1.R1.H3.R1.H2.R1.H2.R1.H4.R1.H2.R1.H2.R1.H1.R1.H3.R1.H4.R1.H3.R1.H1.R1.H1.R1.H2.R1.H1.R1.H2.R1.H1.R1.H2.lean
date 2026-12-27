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
private def s2749243 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 9664266256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929608) (lf 6241820693) (lf 1007735)) (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849681) (lf 69825498701903) (lf 1153060609606910172)) (node (node (lf 14429905047) (lf 16913031292) (lf 14429905047) (lf 14429905047)) (lf 105015642808479) (lf 108203214782563847118569510) (lf 3260709)) (node (node (lf 2214830097) (lf 138555109113976) (lf 2214830097) (lf 2214830097)) (lf 7315529805) (lf 110016382146554406048989228) (lf 3277149))) (node (node (node (lf 78582687194285503361908741) (lf 123155772080156) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532067) (lf 999917328870719638) (lf 1728691)) (node (node (lf 927837191354310790) (lf 136350717116456) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550824083) (lf 140202833862815) (lf 1153061709118423230)) (node (node (lf 17044376608787) (lf 15301640276) (lf 17044376608787) (lf 17044376608787)) (lf 581699) (lf 62129454243913) (lf 3326251)) (node (lf 811043) (lf 6376005711) (lf 1957999) (lf 3539303))) (node (node (node (lf 2617368583) (lf 117658348077086) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 14832853203) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396180759362289686) (lf 141302345490641) (lf 3187075)) (node (node (lf 51129505521685) (lf 125359358771296) (lf 51129505521685) (lf 51129505521685)) (lf 112163408068740) (lf 108807751488355205487591464) (lf 3522875)) (node (lf 125905424130181) (lf 16040714383) (lf 140203773452463) (lf 3539313))) (node (node (node (lf 40134925950981) (lf 1335368) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 68725718556749) (lf 17114833147)) (node (node (lf 99516339626117) (lf 589891) (lf 99516339626117) (lf 99516339626117)) (lf 12819325083) (lf 107598678076773038304280644) (lf 3244303)) (node (node (lf 52228882915351) (lf 15772467302) (lf 52228882915351) (lf 52228882915351)) (lf 5436416069) (lf 909419) (lf 3195211)) (node (lf 100617059377319) (lf 132506252353741) (lf 13577312604388730732592) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 126453501706256) (lf 1597573) (lf 1597573)) (lf 11342749833) (lf 102762974726246480931749908) (lf 1007715)) (node (node (lf 918828892453732493) (lf 100066832859176) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030800529) (lf 69825364418591) (lf 1153060608667254972)) (node (node (lf 118209782210711) (lf 14362001480) (lf 118209782210711) (lf 118209782210711)) (lf 860289795624386718) (lf 131407143297191) (lf 3309863)) (node (lf 88521357631633) (lf 14027432133) (lf 132507057823949) (lf 3514795))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 3288702989) (lf 6510272585) (lf 8121131093)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387172460461703204) (lf 140202699579599) (lf 141304359002353)) (node (node (lf 87421711769747) (lf 16107044948) (lf 87421711769747) (lf 87421711769747)) (lf 1630403) (lf 57731273269289) (lf 3391797)) (node (lf 1859747) (lf 7449862223) (lf 69826572574799) (lf 3178861))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 7449468943) (lf 14698569883) (lf 7986667575)) (node (node (lf 46732801122323) (lf 12214403126) (lf 46732801122323) (lf 46732801122323)) (lf 1499317) (lf 1153045214564942032) (lf 3260675)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 56630687899719) (lf 128108608659625) (lf 3440961)) (node (lf 6641602578041397330052) (lf 62128917192783) (lf 9372026984762365821102) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 14362632278) (lf 92918464454791) (lf 92918464454791)) (lf 7583703087) (lf 105181121531399715726917660) (lf 17114816699)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021045) (lf 130307766132963) (lf 3227927)) (node (node (lf 10551960966121102950414) (lf 139653412798566) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 99135754491495030974873608) (lf 1958123) (lf 3342667)) (node (lf 127005338427527) (lf 1080987069898670284) (lf 132507057856721) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 139647641436176) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 52232641372183) (lf 811059)) (node (node (lf 87420906365063) (lf 11274977320) (lf 87420906365063) (lf 87420906365063)) (lf 3691421747) (lf 123710025195735) (lf 1720444884832075870)) (node (node (lf 10805764233) (lf 876616) (lf 10805764233) (lf 10805764233)) (lf 1144019320927797406) (lf 1071984270166769830) (lf 3457321)) (node (lf 123705863954577) (lf 14832738501) (lf 132507057627309) (lf 3424613))) (node (node (node (lf 11074183301) (lf 10603487262) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 8120868937) (lf 8389566517)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387172460461588500) (lf 9371954918371161129118) (lf 141304358904033)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 46734412161093) (lf 66527500738633) (lf 3522869)) (node (lf 55528357437477) (lf 14966989007) (lf 110620845065368920025317422) (lf 3244399))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 68725718605909) (lf 17181909224)) (node (node (lf 46732801122309) (lf 125356540198966) (lf 46732801122309) (lf 46732801122309)) (lf 2039989) (lf 1153045214564843680) (lf 3391749)) (node (node (lf 6936696433977169445004) (lf 126459138850916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 127007486173319) (lf 136905372803301) (lf 3547567)) (node (lf 56628003282983) (lf 53331750395921) (lf 62129856946225) (lf 3449251))) (node (node (node (lf 11342520453) (lf 15302156388) (lf 11342520453) (lf 11342520453)) (lf 7583703085) (lf 139103322218701) (lf 14020088513050675347548)) (node (node (lf 47832446984199) (lf 15302418532) (lf 47832446984199) (lf 47832446984199)) (lf 139100905971869) (lf 1062975421309026468) (lf 3277083)) (node (node (lf 8191075032088930599054) (lf 16644923512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1794253) (lf 68727060930661) (lf 3473749)) (node (lf 8486322021408760414342) (lf 5704933395) (lf 8892402629997261095088) (lf 3473791)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 122060220809414) (lf 2056403)) (node (node (lf 113811198713999) (lf 126455112319016) (lf 113811198713999) (lf 113811198713999)) (lf 3691405331) (lf 140202833862871) (lf 141304358887647)) (node (node (lf 1220745) (lf 16912449608) (lf 1220745) (lf 1220745)) (lf 21475229728) (lf 66527500755045) (lf 3195179)) (node (lf 15100813457) (lf 14832738445) (lf 139104127393965) (lf 3359079))) (node (node (node (lf 1105927) (lf 100066161770526) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 1794139) (lf 8523817079)) (node (node (lf 10134659219) (lf 12080472116) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 12986944728738600452128) (lf 141303956250849)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 55531042021381) (lf 66528037642281) (lf 3473719)) (node (lf 55528894341157) (lf 16040714439) (lf 132507192058031) (lf 3408241))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 53332555767837) (lf 8389615675)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (lf 1414197357163462682) (lf 106993846205060452603936802) (lf 3547567)) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (lf 4899528773) (lf 1080992019110461608) (lf 3293511)) (node (lf 56628540203047) (lf 62128917192721) (lf 13577312605488510992432) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 16107462768) (lf 24740957921293) (lf 24740957921293)) (lf 7583703057) (lf 1135028616763637916) (lf 14020088513050675347548)) (node (node (lf 10671546503) (lf 16107724912) (lf 10671546503) (lf 10671546503)) (lf 1135011022429847708) (lf 61029808365639) (lf 3359007)) (node (node (lf 18144022470673) (lf 17047576702) (lf 18144022470673) (lf 18144022470673)) (lf 1053962173398220994) (lf 68727060930605) (lf 3211609)) (node (lf 57727649128487) (lf 14698569875) (lf 974965) (lf 9663963152))))) (node (node (node (node (node (lf 1106053) (lf 9664364560) (lf 1106053) (lf 1106053)) (lf 10920940892388331913224) (lf 5704818709) (lf 974947)) (node (node (lf 112710479126669) (lf 17046683683) (lf 112710479126669) (lf 112710479126669)) (lf 97318390276241) (lf 53332689936415) (lf 1153060609606910140)) (node (node (lf 118208171532435) (lf 17046683715) (lf 118208171532435) (lf 118208171532435)) (lf 140200551833775) (lf 131407277777095) (lf 3309861)) (node (node (lf 6509830173) (lf 139654620758136) (lf 6509830173) (lf 6509830173)) (lf 6241755205) (lf 110016824881924623630434348) (lf 3211615))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 6510272597) (lf 137454121795762)) (node (node (lf 82209907429036952849072136) (lf 138549740404776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 6863008549520194945170) (lf 140202699612375) (lf 1153061708313116862)) (node (node (lf 32437673631771) (lf 15435874388) (lf 32437673631771) (lf 32437673631771)) (lf 680003) (lf 62129454243881) (lf 3457327)) (node (lf 1351843) (lf 7449747535) (lf 69826572574823) (lf 3178857))) (node (node (node (lf 4764852231) (lf 125354929586206) (lf 4764852231) (lf 4764852231)) (lf 3288719399) (lf 16846135515) (lf 8523800631)) (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (lf 11437512780695877238806) (lf 123710025113761) (lf 3195139)) (node (node (lf 10478164982626875818004) (lf 126458870415456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 125357547602052) (lf 108807751488355205353373736) (lf 3350935)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 131407143362735) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 688163) (lf 40134926016521) (lf 40134926016521)) (lf 3288719401) (lf 51132995575837) (lf 16980599003)) (node (node (lf 810733704834072708) (lf 1597512) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824091) (lf 107598678076773038304280612) (lf 3457297)) (node (node (lf 52228882882575) (lf 131956831289446) (lf 52228882882575) (lf 52228882882575)) (lf 4899512329) (lf 876643) (lf 3244363)) (node (lf 127005875314855) (lf 123709085556881) (lf 141303419363565) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 1761367) (lf 1007699)) (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 797232803100295312) (lf 69825364353055) (lf 2089087)) (node (node (lf 118209782145159) (lf 15033172040) (lf 118209782145159) (lf 118209782145159)) (lf 1144019321196298414) (lf 1071984270166999238) (lf 3375401)) (node (lf 123705863954589) (lf 14832771277) (lf 132507057823917) (lf 3342691))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 8120885321) (lf 8121131061)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387172460461703188) (lf 122609976598687) (lf 141304359002337)) (node (node (lf 120407194837147) (lf 16643981396) (lf 120407194837147) (lf 120407194837147)) (lf 1728707) (lf 66528037642341) (lf 3424565)) (node (lf 1351717) (lf 7449731087) (lf 69826572574767) (lf 3309933))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 11142328842871013425166) (lf 16846119067) (lf 2039929)) (node (node (lf 29139004465157) (lf 12214501430) (lf 29139004465157) (lf 29139004465157)) (lf 1499305) (lf 1013431976714698912) (lf 3293443)) (node (node (lf 103914386186389) (lf 136354475212896) (lf 103914386186389) (lf 103914386186389)) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3473729)) (node (lf 8412526040113757855906) (lf 53331750395977) (lf 9372022478413690945710) (lf 3375481))) (node (node (node (lf 11342520455) (lf 15033172003) (lf 11342520455) (lf 11342520455)) (lf 3288703017) (lf 139103322218715) (lf 16846119099)) (node (node (lf 30238650327047) (lf 15033172035) (lf 30238650327047) (lf 30238650327047)) (lf 139100906021021) (lf 1062977070778040516) (lf 3277079)) (node (node (lf 88521357615255) (lf 16107044971) (lf 88521357615255) (lf 88521357615255)) (lf 12175328519692063703106) (lf 1925347) (lf 3359055)) (node (lf 127005875298439) (lf 1080978823360118928) (lf 141303419347153) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 86871887822876) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 103367511432038389123694614) (lf 679987)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 140202833862875) (lf 1720444884563640414)) (node (node (lf 1319063) (lf 1925192) (lf 1319063) (lf 1319063)) (lf 21475229728) (lf 1071983720075411622) (lf 3506473)) (node (lf 10805813393) (lf 15906480325) (lf 139104127590605) (lf 3457381))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 8120967241) (lf 7852564565)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 12685058227) (lf 9371950412022486253726) (lf 141304224751857)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 55531042054213) (lf 66527500738601) (lf 3359031)) (node (lf 29139809902597) (lf 16040730831) (lf 110621361578709332567638062) (lf 3285391))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 51133398294557) (lf 2056315)) (node (node (lf 10182981046450943836164) (lf 126456051843126) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 2039977) (lf 1153045214430625952) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 15301697636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127008023044231) (lf 132506789388457) (lf 3178821)) (node (lf 30239321546759) (lf 62128917192777) (lf 62129856913457) (lf 3473785))) (node (node (node (lf 11342585993) (lf 15436374118) (lf 11342585993) (lf 11342585993)) (lf 3288670225) (lf 123709890863261) (lf 1711436586065756268)) (node (node (lf 10256777031044682629126) (lf 15435874371) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 139100905906333) (lf 1062977070777794724) (lf 3326235)) (node (node (lf 8191210140627843104918) (lf 16912449643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1695939) (lf 62129722662989) (lf 3490133)) (node (lf 1384489) (lf 6107586579) (lf 9445818464107209818288) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 10469572636) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 122060220809366) (lf 2056371)) (node (node (lf 783713206245908614) (lf 11275165736) (lf 783713206245908614) (lf 783713206245908614)) (lf 12550840499) (lf 123710025162911) (lf 141304358887615)) (node (node (lf 1319049) (lf 17046683720) (lf 1319049) (lf 1319049)) (lf 21475229728) (lf 57731273498697) (lf 3244331)) (node (lf 303139) (lf 15906480269) (lf 8855504637150434525356) (lf 3408231))) (node (node (node (lf 1543577607) (lf 13087522846) (lf 1543577607) (lf 1543577607)) (lf 12684992653) (lf 6376104027) (lf 8121147495)) (node (node (lf 10403111059) (lf 15772057652) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 123710025212113) (lf 1157564759124410608)) (node (node (lf 18143888236565) (lf 136353804124246) (lf 18143888236565) (lf 18143888236565)) (lf 97926090784102505085681668) (lf 62129453998121) (lf 3522871)) (node (lf 55528894275589) (lf 13893165199) (lf 140203907735759) (lf 3441009))) (node (node (node (lf 13356032135) (lf 1335363) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 68725987057741) (lf 8523833435)) (node (node (lf 10537312389) (lf 136351656640566) (lf 10537312389) (lf 10537312389)) (lf 12819341499) (lf 15504023779) (lf 3383707)) (node (node (lf 52229017165851) (lf 138553766936676) (lf 52229017165851) (lf 52229017165851)) (lf 40136939708425) (lf 1117020816129425576) (lf 3424585)) (node (lf 56628540137479) (lf 132506252353743) (lf 111225344864161882050265136) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 16643981347) (lf 42333143965709) (lf 42333143965709)) (lf 91882494582086001678942224) (lf 1826911) (lf 1711436585663037532)) (node (node (lf 12282224791) (lf 16643981379) (lf 12282224791) (lf 12282224791)) (lf 105015911309471) (lf 108203214782563847118798918) (lf 3178789)) (node (node (lf 2214846493) (lf 136355548954736) (lf 2214846493) (lf 2214846493)) (lf 1679437) (lf 62129722466349) (lf 3227993)) (node (lf 10920688686960707141640) (lf 981902380672499858) (lf 1007733) (lf 92368640737296))))) (node (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 11879653543) (lf 7852433429) (lf 974931)) (node (node (lf 112710479093893) (lf 17046986878) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833321) (lf 69825498701855) (lf 1153060609606779068)) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (lf 140200551833759) (lf 128108608413863) (lf 3211559)) (node (node (lf 6509830161) (lf 139654889193596) (lf 6509830161) (lf 6509830161)) (lf 7315497029) (lf 110016824868412175078228012) (lf 3318163))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 5839167561) (lf 8389599349)) (node (node (lf 82209907429036952849055752) (lf 139649252048936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 122610245099679) (lf 1148555359906676926)) (node (node (lf 50029859676187) (lf 876628) (lf 50029859676187) (lf 50029859676187)) (lf 811075) (lf 66527500755017) (lf 3244337)) (node (lf 1368227) (lf 6375989319) (lf 62129856897103) (lf 3260777))) (node (node (node (lf 2617434119) (lf 126454441230366) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 14832853147) (lf 7986798679)) (node (node (lf 29139004465171) (lf 12214362166) (lf 29139004465171) (lf 29139004465171)) (lf 1396180759362191382) (lf 123709890896033) (lf 3227907)) (node (node (lf 10478164982626875768844) (lf 15033262176) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1630279) (lf 132506789404901) (lf 3375425)) (node (lf 125905692565637) (lf 1712209) (lf 140203773255855) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 1335380) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941189333009) (lf 68725718556701) (lf 16980598971)) (node (node (lf 1237015) (lf 688195) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 107598678058756990325784612) (lf 3178773)) (node (node (lf 10551960966121102983190) (lf 136354877866086) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 7047094345) (lf 1007723) (lf 3260747)) (node (lf 127004935774343) (lf 132505178579089) (lf 132507192107217) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 136349106503696) (lf 1335431) (lf 1335431)) (lf 385069) (lf 6376054807) (lf 1007667)) (node (node (lf 43433863667727) (lf 13087604776) (lf 43433863667727) (lf 43433863667727)) (lf 1080961229026328744) (lf 105784551419033653416149022) (lf 1720444884832141422)) (node (node (lf 10805764245) (lf 15301640264) (lf 10805764245) (lf 10805764245)) (lf 1144019321196298398) (lf 1071984270166999206) (lf 3408169)) (node (lf 10805829777) (lf 15906513101) (lf 139104396091597) (lf 3375461))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 6510256201) (lf 8389566565)) (node (node (lf 7674638256168252850316) (lf 12080185396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363716796102272647188) (lf 140202699579551) (lf 141304358969585)) (node (node (lf 102814874558611) (lf 16912449620) (lf 102814874558611) (lf 102814874558611)) (lf 1859779) (lf 62129454227529) (lf 3473717)) (node (lf 29140078370853) (lf 100949364644900102929432590) (lf 69826438291535) (lf 3162479))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 9224371956933029675162) (lf 1693419988264583272)) (node (node (lf 46731190509573) (lf 117659958689846) (lf 46731190509573) (lf 46731190509573)) (lf 2039991) (lf 1153045214564941984) (lf 3326211)) (node (node (lf 121508719730843) (lf 138553498501216) (lf 121508719730843) (lf 121508719730843)) (lf 127008023109831) (lf 132506789404841) (lf 3506497)) (node (lf 1368103) (lf 62127843418185) (lf 1974385) (lf 3408249))) (node (node (node (lf 9731907717) (lf 15033720928) (lf 9731907717) (lf 9731907717)) (lf 26941055115281) (lf 123709890977949) (lf 9372081034554964132026)) (node (node (lf 47830836371463) (lf 15033983072) (lf 47830836371463) (lf 47830836371463)) (lf 103915996946589) (lf 1062977070778040484) (lf 3162395)) (node (node (lf 122606218076303) (lf 16108052592) (lf 122606218076303) (lf 122606218076303)) (lf 1695949) (lf 2056427) (lf 3391829)) (node (lf 6715398561535624495238) (lf 1728595) (lf 9445818464107210014928) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 122609976631495) (lf 111830139851395718072385586)) (node (node (lf 96217938927759) (lf 123156577386536) (lf 96217938927759) (lf 96217938927759)) (lf 3557187603) (lf 123710025195679) (lf 141304358985967)) (node (node (lf 1237129) (lf 16107044936) (lf 1237129) (lf 1237129)) (lf 2621488) (lf 1908841) (lf 3522857)) (node (lf 15100813469) (lf 13758931085) (lf 139104127590573) (lf 3506533))) (node (node (node (lf 13221798021) (lf 92369580261406) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 1549291054145634376) (lf 7852564533)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 12148170917) (lf 1843297) (lf 141304224751841)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 46734143692805) (lf 57731139051561) (lf 3408183)) (node (lf 55528894308389) (lf 14027448463) (lf 140203907735783) (lf 3342703))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 68725718605853) (lf 8523849851)) (node (node (lf 10537312403) (lf 12214689846) (lf 10537312403) (lf 10537312403)) (lf 136351657132200) (lf 1859683) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 15772450916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 963883583311200390) (lf 136904835899561) (lf 3227973)) (node (lf 56628540153895) (lf 53331750363153) (lf 62129722695761) (lf 3539321))) (node (node (node (lf 756683911430455428) (lf 1925283) (lf 756683911430455428) (lf 756683911430455428)) (lf 7583703081) (lf 139103322218653) (lf 1711436586065756252)) (node (node (lf 10671546515) (lf 15436636262) (lf 10671546515) (lf 10671546515)) (lf 851282596235411612) (lf 1892455) (lf 3440925)) (node (node (lf 8191210140627843072142) (lf 16913358972) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1794255) (lf 62129722662957) (lf 3359063)) (node (lf 26940786663461) (lf 14698602707) (lf 9445818464106941382832) (lf 85771570872336)))) (node (node (node (node (lf 2483200005) (lf 10469670940) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 118211594469526) (lf 1859795)) (node (node (lf 927837190414786694) (lf 15771959336) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 140202833862863) (lf 1153061709118554334)) (node (node (lf 87970997764232) (lf 14362001492) (lf 87970997764232) (lf 87970997764232)) (lf 21475229728) (lf 57731273498665) (lf 3260715)) (node (lf 319523) (lf 8707854109071898083468) (lf 9298240007368015970476) (lf 3424615))) (node (node (node (lf 4764803079) (lf 10603790366) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 6376087579) (lf 8121147447)) (node (node (lf 12013756563) (lf 131953475846196) (lf 12013756563) (lf 12013756563)) (lf 1396146124410372118) (lf 141302345490653) (lf 1157564759124345056)) (node (node (lf 51129505521691) (lf 138552827412566) (lf 51129505521691) (lf 51129505521691)) (lf 125907840311429) (lf 66527500509225) (lf 3359035)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 140203907735727) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 1597603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 53332555702301) (lf 8523833403)) (node (node (lf 12147990677) (lf 138550679928886) (lf 12147990677) (lf 12147990677)) (lf 12685107355) (lf 1876069) (lf 3178761)) (node (node (lf 52229017165847) (lf 139653278580836) (lf 52229017165847) (lf 52229017165847)) (lf 5436416071) (lf 1117024664621465768) (lf 3490121)) (node (lf 88858040197222780681601030) (lf 123709085573265) (lf 13577312605488510795824) (lf 3391869))) (node (node (node (lf 24740957888517) (lf 16644333688) (lf 24740957888517) (lf 24740957888517)) (lf 97318524493969) (lf 69825498701915) (lf 141304224768189)) (node (node (lf 14429708439) (lf 16644595832) (lf 14429708439) (lf 14429708439)) (lf 140200551866551) (lf 108203214782563847118798886) (lf 3195173)) (node (node (lf 2214846481) (lf 138554572243056) (lf 2214846481) (lf 2214846481)) (lf 5436448837) (lf 68726792429645) (lf 3277145)) (node (lf 10920940892388331929636) (lf 5704933397) (lf 958563) (lf 98965710602256))))) (node (node (node (node (node (lf 1335429) (lf 125353990062096) (lf 1335429) (lf 1335429)) (lf 15637749927) (lf 51132995510293) (lf 974899)) (node (node (lf 774704907479523460) (lf 98967321215016) (lf 774704907479523460) (lf 774704907479523460)) (lf 132503030833297) (lf 69825364451359) (lf 1139548160517701820)) (node (node (lf 118208171532423) (lf 688200) (lf 118208171532423) (lf 118208171532423)) (lf 140200551768223) (lf 127008828350631) (lf 3227943)) (node (lf 10805829789) (lf 7315628109) (lf 139104396091621) (lf 3490145))) (node (node (node (lf 11074084997) (lf 10469859356) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 8120885333) (lf 8121131109)) (node (node (lf 6493974569610265067656) (lf 100067638165556) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387137825643986964) (lf 140202699612319) (lf 141304359002361)) (node (node (lf 10404369013426366930962) (lf 1925204) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1614019) (lf 66527500754985) (lf 3375413)) (node (lf 1466531) (lf 7449731143) (lf 62129856897071) (lf 3309929))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 16846151899) (lf 7986798647)) (node (node (lf 46731190509587) (lf 13087719478) (lf 46731190509587) (lf 46731190509587)) (lf 855784546461073558) (lf 141302345375905) (lf 3252619)) (node (node (lf 103914654638235) (lf 15772418144) (lf 103914654638235) (lf 103914654638235)) (lf 56630151028807) (lf 136904835916005) (lf 3408193)) (node (lf 125906229436549) (lf 62127843434569) (lf 8855513644349823500462) (lf 3539315))) (node (node (node (lf 9731907719) (lf 14362001443) (lf 9731907719) (lf 9731907719)) (lf 62125695688745) (lf 68725718491165) (lf 17114816731)) (node (node (lf 30238650327059) (lf 1597524) (lf 30238650327059) (lf 30238650327059)) (lf 103916399665309) (lf 107598678076773038304034852) (lf 3211543)) (node (node (lf 10551960966121102983182) (lf 138553901154406) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 5436416009) (lf 1941739) (lf 3293515)) (node (lf 127005875364007) (lf 132506252353681) (lf 132507192074449) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (lf 483373) (lf 5839052823) (lf 811091)) (node (node (lf 9961593105863934074886) (lf 11274879016) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466419) (lf 105785658228184424664186910) (lf 1720444884832141406)) (node (node (lf 1237141) (lf 15435874376) (lf 1237141) (lf 1237141)) (lf 1144019321196232862) (lf 1044962122311188646) (lf 3424553)) (node (lf 15100813471) (lf 14027432077) (lf 139104396091565) (lf 3391845))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 8120967253) (lf 8389566549)) (node (node (lf 7674638256168252850312) (lf 12080283700) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716796102272647188) (lf 140202699514015) (lf 141304358969569)) (node (node (lf 120407060603027) (lf 17046683732) (lf 120407060603027) (lf 120407060603027)) (lf 1613893) (lf 62129454227497) (lf 3506485)) (node (lf 24741763391493) (lf 14027448519) (lf 69826438291503) (lf 3211631))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 1810525) (lf 17249018089)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 1482921) (lf 9445746397716005126304) (lf 3350935)) (node (node (lf 121506572181645) (lf 139653010145376) (lf 121506572181645) (lf 121506572181645)) (lf 118211393151111) (lf 136904835915945) (lf 3522881)) (node (lf 30239724216359) (lf 62128917192781) (lf 62129856946281) (lf 3424633))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 62125695672361) (lf 139103053766813) (lf 2072701)) (node (node (lf 47832447049751) (lf 15301640259) (lf 47832447049751) (lf 47832447049751)) (lf 139100905971885) (lf 1044961022799544484) (lf 3244315)) (node (node (lf 7010483411371519295630) (lf 16643981419) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1679555) (lf 1941613) (lf 3424597)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 9445818464107210014896) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 122609976533143) (lf 2056419)) (node (node (lf 113810124972175) (lf 125355600674856) (lf 113810124972175) (lf 113810124972175)) (lf 3959873587) (lf 123710025162959) (lf 141304358985951)) (node (node (lf 1319061) (lf 16643981384) (lf 1319061) (lf 1319061)) (lf 2621472) (lf 62129454243941) (lf 3162411)) (node (lf 123705863938193) (lf 15906611405) (lf 130307497500845) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 98966650126366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 1549304248285167688) (lf 7852433461)) (node (node (lf 1812111379) (lf 126455917625396) (lf 1812111379) (lf 1812111379)) (lf 12685058213) (lf 6510321697) (lf 141304224686305)) (node (node (lf 981886983952621714) (lf 15772336214) (lf 981886983952621714) (lf 981886983952621714)) (lf 55530236715013) (lf 66528037642313) (lf 3424567)) (node (lf 55528088969221) (lf 14966972615) (lf 132507192058063) (lf 3375473))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 68725987057749) (lf 8389615707)) (node (node (lf 12147925139) (lf 15772074038) (lf 12147925139) (lf 12147925139)) (lf 1531963) (lf 6913040483) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 131956697071716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1035941177349128326) (lf 136905372803241) (lf 3293509)) (node (lf 56627600613383) (lf 62127843385361) (lf 13577312605488510992464) (lf 3187075))) (node (node (node (lf 1155085) (lf 16107044899) (lf 1155085) (lf 1155085)) (lf 62125695639569) (lf 139103053652125) (lf 1711436586065690716)) (node (node (lf 14429642899) (lf 16107044931) (lf 14429642899) (lf 14429642899)) (lf 1135011022429913260) (lf 61029942616103) (lf 3490077)) (node (node (lf 1318945) (lf 17046683755) (lf 1318945) (lf 1318945)) (lf 1794243) (lf 68727060930637) (lf 3178841)) (node (lf 26940786663433) (lf 14430134419) (lf 9445818463007429755056) (lf 86871082516496)))) (node (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 122060220711062) (lf 1859763)) (node (node (lf 927837191354318991) (lf 131952670539816) (lf 927837191354318991) (lf 927837191354318991)) (lf 12282388627) (lf 123710025097375) (lf 1153061709118554302)) (node (node (lf 1269787) (lf 15033172052) (lf 1269787) (lf 1269787)) (lf 565315) (lf 66528037642343) (lf 3309867)) (node (lf 417827) (lf 1695823) (lf 9298226494919463764140) (lf 3457383))) (node (node (node (lf 1543626759) (lf 10603888670) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 14967087323) (lf 8523800679)) (node (node (lf 14161240211) (lf 136351522422836) (lf 14161240211) (lf 14161240211)) (lf 1396180759362289702) (lf 123710025212065) (lf 3162371)) (node (node (lf 51129237069845) (lf 139652339056726) (lf 51129237069845) (lf 51129237069845)) (lf 125358017388738) (lf 108807751488355205487820872) (lf 3391803)) (node (lf 125906229469349) (lf 14966972559) (lf 140203773452495) (lf 3482023))) (node (node (node (lf 1122313) (lf 589859) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 68725987057693) (lf 8255135803)) (node (node (lf 12147925125) (lf 139650191573046) (lf 12147925125) (lf 12147925125)) (lf 16845873339) (lf 57731139264549) (lf 3211529)) (node (node (lf 17044242358287) (lf 15435915366) (lf 17044242358287) (lf 17044242358287)) (lf 44535120453641) (lf 893035) (lf 3162443)) (node (lf 88859811084653856798556166) (lf 132505178595473) (lf 13577312605488242360368) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 16912449571) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849705) (lf 69825498701911) (lf 141304224653501)) (node (node (lf 14429642887) (lf 16912449603) (lf 14429642887) (lf 14429642887)) (lf 140200551866527) (lf 108203214755541699262988326) (lf 3227941)) (node (node (lf 6509830175) (lf 139654083887216) (lf 6509830175) (lf 6509830175)) (lf 6241787981) (lf 68726792429613) (lf 3342681)) (node (lf 10920940888539839889416) (lf 51132995624981) (lf 958515) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241a4c3c17b062d 0x524c4c433085e 0x1a3a4c5c06700da 0x263e321898d8caa) (w 0x264611a823702a1 0x1816302860b0d1d 0x1ee43c7c7df0f1d 0x265625484189327)) (q (w 0x1cca3bac7eb0ee9 0x12144c749978fd6 0x266e3ef87dc9333 0x8444cec1cf057d) (w 0x1b1c37d871b037a 0x435f86c50d82 0x97404e499f8c86 0x268e2d1868c9343))) (q (q (w 0x4da4d2c6190d39 0x269e0a9815705ba 0x26a6347860d0581 0x125624f849506f1) (w 0x3bc24fc2910581 0x26b633086809357 0x1fa24d7c0fd0835 0x26ce3ed89b18fd6)) (q (w 0x3e400a49b58d1e 0x266c3dc40f581ea 0x26b635389ac81f3 0x26de45f88c11186) (w 0x24a449685871241 0x1fa43f587ca9373 0x1cac3e886f49377 0x26f63ef87468deb)))) (q (q (q (w 0x1a124dfc7d90ec1 0x1f0c30a49c18cc2 0xb4445047c38db6 0x1a9c32849c3859e) (w 0x1cae3e8872a938b 0x1db24e3c9970e4d 0x1bd4157476d8fbe 0x1b6c39346f5828a)) (q (w 0x1e1e3c487869393 0xc4c4e5c9bd0e51 0x1dba4e7c2a7139b 0x126c20d476f8fa2) (w 0x221c16988be93a3 0x198434149c39386 0x27563f5874493a7 0x1d124ebc6290811))) (q (q (w 0xc6c15f89d9932e 0x1d2439582b093b7 0x273e4e783130bfe 0x277641582d31029) (w 0xafa373c6e701e5 0xa4415649df8e66 0xac42ff82a693c3 0xac63f587b6854f)) (q (w 0xc6a4f1c5870d11 0x1b5c37b49e593b2 0x1c7c3c287668daf 0x1c8237bc21106d6) (w 0x1f32390c2110d9e 0x13924f3c7290fbe 0xbc434249e98c22 0x26be25689ae93d7))))) (q (q (q (q (w 0x22ba374c7c90dd1 0x1ca24f6c81d01ba 0x23f400a49ef8fbe 0x163434448fd90fa) (w 0x245a4f9c47713e3 0x8924fac88f05a6 0x27543f449f785fa 0x10224fcc31b13ab)) (q (w 0x1dca157c2af0c26 0x1f443e747738f12 0x19344fec74913f7 0x107a500c31b13ff) (w 0x1fac3cc4a038936 0x1a3a503c78d140b 0x281c27f4a098cb6 0x282e331844c940f))) (q (q (w 0xf84506c4710991 0x1c7e38f8210941f 0x1342508c44f09a5 0x252a509c18f0942) (w 0x1fa250ac89505a6 0x11d44f542b18562 0xfe4097844c93d7 0xb043698734825f)) (q (w 0x18ac4f082910e52 0x20ec00a43f98c7a 0x3f407f80f71066 0x23a407a88409067) (w 0xc5a07ac83310d2 0x1cac3f0483393b2 0x20ee3e887e08e57 0xa9c4f0c72b0ce9)))) (q (q (q (w 0x6d413a89ce942f 0x190c13a89da9433 0x1a9c359893f1272 0x15c43dc85e093b7) (w 0x24e436983d304ea 0x167c15485f10e52 0x18d426e89370cde 0x5d250dc1b50a6a)) (q (w 0x201442080af022a 0x4560bb818502fe 0x19cc3568655127d 0x6ac276856f0b3a) (w 0x1b4c39487dd0552 0x286c18b89330e8e 0x4544ed893d0c62 0xa441098253049a))) (q (q (w 0x224c46681ed1162 0x194416982cd05a2 0xdb41dd83af076e 0xca4484893706aa) (w 0x45602d81cd034a 0x194c32a86a5125d 0x201633d867308ae 0x276e486842d1241)) (q (w 0x6ac402856f09da 0x18c439487dd0552 0x286e3a38316900b 0x20164028a1d8da6) (w 0x287e48c842d1259 0x28743944805900a 0x6d4510c2a9143b 0x22ba402c8050c6a)))))) (q (q (q (q (q (w 0x2014511c8ad085a 0x1a5c336480585a2 0x111e10f821d088e 0x6d42b784ed1241) (w 0x1ef415485e10d2f 0x1d2c36986d50e52 0x14ec13a831b0e8e 0x1b56483892907a6)) (q (w 0x1f7415f86010ce9 0x1d1c36d86d30e66 0x245413a831b0e8a 0x1ab436a842d08ae) (w 0x190c4da4a258c62 0x115c48d867b0caa 0x26cc33949b5885a 0x19543218a278d1e))) (q (q (w 0x17c42b789b5125e 0x288c3188a250d7a 0x188c15180050392 0x11ec20a8a1f088e) (w 0xaec0f984b5100a 0x1056168821d0426 0x3f40b781291315 0x207441f816f815e)) (q (w 0x5bc41e44479006 0x111a0b7c8011036 0x60c0bf816f085a 0xca420a8177030a) (w 0x10564cb87da82df 0xaa435681ab0da9 0x1ca44cc8a23125e 0x1d1c36d86d30fd2)))) (q (q (q (w 0x20fc0bf83170e8a 0x1a92223ca230c62 0x1b5625689af0c32 0x1f6c18b84b70ce9) (w 0xafc39987eb0e8a 0x24bc25bc6550c86 0x288c31884470daa 0xafa223c2d1143e)) (q (w 0x19543218675082a 0x6d439482a8882b 0x13ac3a3890d0da6 0xe241c6817f0636) (w 0x24541f4883d04ea 0x105448d86ad0daa 0x18bc22b82d11446 0x5bc223842d143e))) (q (q (w 0xb44511416f896a 0x1b5616888ae888f 0x9340b78291088d 0xaec0f6825504a6) (w 0x7cc02d81cd034a 0xb3416888a682df 0x201616688ca888f 0x10b44c5c2cd1191)) (q (w 0x5be0b78805136b 0x2896464842d1195 0x1b6c514c7450629 0x9d415f8a2b8e66) (w 0x73448d89150c86 0x17840d58696945b 0x1b6c38587b703fa 0x14ec13a82bf0e66))))) (q (q (q (q (w 0x24bc494864307a6 0x28941488a2d085a 0x73416682d11446 0x5be0b786b30d4e) (w 0x5ba34bc745062d 0x14242838115069a 0x20cc15f41158a0a 0x10b4448416f8c86)) (q (w 0x192c16989f5145b 0x28c6516888e945f 0xc5c4dec9bd0fb9 0x194408a8a2e9467) (w 0x1f7c38641158a0a 0xaa40fe8a358e52 0x28de0da82750a5e 0x28e638787d10e91))) (q (q (w 0x28ee2148423120d 0x18c425b4115822a 0x19ae3358622896f 0x5ba51ec9e10551) (w 0x26fc3d74a3f8306 0x290e2d88a4186d6 0x1a723adc7d10eb5 0x1f4439b4a458cc2)) (q (w 0x1a3c15f87378fde 0x29263e486c4948f 0x1672525c0010e36 0x293627584ef0472) (w 0x1c3a527c2ef0449 0x29463dd870f8fa2 0x1d8a527c2e9149d 0x29261b580011492)))) (q (q (q (w 0x294e36987dd0ce9 0x138a52ac2910551 0x1b6c4ef4a578c12 0x4ac237844c8db7) (w 0x296632182be93bf 0xafa52dc59309d9 0xa4415f4a5d8c22 0x892530c64314bf)) (q (w 0xc2a531c2eb05e6 0xc2e0ba817105c2 0x7f2366c6cf0d99 0x188a367c52f036a) (w 0x14d42724a658cc6 0x15c446c4a67836a 0x28cc33a4a6991a2 0x287650e82aa94d7))) (q (q (w 0x8ce2fa82330bd9 0x167a4d5c6491355 0x8922cfc5ed0466 0x26f43394a6d8cd2) (w 0x29c6318831d14df 0x1d72539c5790ce5 0x19ca389c7130f12 0x1dbc3f0475d8ba2)) (q (w 0x1b1c36280008edf 0x19ae1fa866a8d8b 0x22d2363c0350391 0x23223c4c8ad0666) (w 0x19c253ac8d10666 0x1b6438a4a77870a 0x1cee36c873a8e2b 0x1b643984a79857e))))))) (q (q (q (q (q (q (w 0x292e52582108e63 0x232238dc71b0421 0x138253dc88f03c6 0x14d44ab4a7d8c12) (w 0x1d8e3b1836a94ff 0x2a0617682e70449 0x1ef2541c9bd0cf5 0x1a9c4ae47bd8f7e)) (q (w 0x1ab44be4a8592b6 0x1acc4bf4a878d4e 0x72a543ca87130a 0x1b3a544c2b7046a) (w 0x1b643e046cf84ea 0xafa36cc74f0bc2 0x188a545c643138e 0x2f4151467d8cfa))) (q (q (w 0xf4c1ec8800817b 0x2a3603f815687b3 0x1a3a547c59509d9 0x2a4e15f8a918c1a) (w 0x1afe36086bf0001 0x1c42360c7470639 0x15b45364a958f7e 0x2a5e32482c494db)) (q (w 0xaf254cc6610d3d 0x19ca15ec2c50c0e 0x9d453842c58c62 0x20ce4198a5e9537) (w 0x2b21aac32906a9 0x183433a4a9d8102 0x1f74550c2ab153f 0x1bb2369c6d30e52)))) (q (q (q (w 0xa1c05646ed8fae 0x1f943978aa09547 0x1b405447e58c62 0x291e3218a46954b) (w 0x1ccc553c7eb0e15 0x2aae16988a29553 0x188a556c5710ce1 0x1e0a172c2e505c6)) (q (w 0x2a924dfc36b137e 0xb7417b4aa580fe 0x2ac612a809c955f 0x1f8a559c12902e1) (w 0x183438886730f7e 0x15c43188a370d9e 0x1f8e4e382aa8e23 0x271e18d89d90579))) (q (q (w 0x13b251bc5050ca1 0xaa40d584ef0726 0xc543a387df0e52 0xa4435a89850c62) (w 0x229413a82cd11be 0x2ad635c897f05a6 0x167452686c709d9 0x84c388895d156a)) (q (w 0xb3416981ed114a 0x25e402d81a5039a 0x1ae44bf86b5130a 0x253c2838505054a) (w 0x132a363ca37022a 0xb444614ab5875e 0x15bc27646c78d8e 0xaa430081ab0ce6))))) (q (q (q (q (w 0x1ccc39487dd14be 0x1d143a387eb0fbe 0x1c441488941062a 0x25340e688b30c62) (w 0x7f2388c94904ea 0xb4438847298e2a 0x141c28282cd119e 0x1abc08a86ad0d4e)) (q (w 0x2852282ca370d8e 0x1b1c35781150c96 0x1e32282c505146e 0xc5a283c7330fd6) (w 0x109448546c782ee 0x1cce244868e8e23 0x17ba3eec61109c5 0x2822f7c5f5071a))) (q (q (w 0x49437b4a3784aa 0xac42ef41258246 0x2ade3e887ee8563 0xc3e1098217061d) (w 0x2ae62a384db0a1d 0x1e4255dc5c10449 0x125c20c4abd9076 0xfd42488418957f)) (q (w 0x2b0e23c84c89583 0x55a562c3b90b91 0x16bc37b4ac7846e 0x1f443dd4ac98b5a) (w 0x177a565c79d0bb2 0x2b2c27e4acd8f6e 0x33c23282ae9597 0x2b3e30484fa855f)))) (q (q (q (w 0x1dbe204876f0cf1 0x177a3c8c7d10f21 0x27243f4435f86be 0x272655b879c8fd3) (w 0x22ac45d8495106d 0x1e7e3df879e892b 0x134255bc49b09a1 0x134a568c3db092e)) (q (w 0x1332569c3e108e6 0x2b5e2488ad588da 0x1e6256cc3c51421 0x15c43394799954e) (w 0x2b6e21288b0954f 0x2b762738abd0cf1 0xabe3b8872d055d 0x1f3a3b8c7bf0f25))) (q (q (w 0x149c48747939076 0x18a449647cf8a7a 0x161c341483b8c4a 0x24a42d1892295bf) (w 0x2b8e028850e95c3 0x1782572c47b02e9 0x134a07cc67101f2 0x1b340004ae7871a)) (q (w 0x51403c81248d9b 0x3e203cc1790286 0x126420f4ae98caa 0x14e4299895695d7) (w 0x25fc13b881095db 0x2364077884695df 0xc0e18189f695e3 0x1a4a4fbc4650ce9)))))) (q (q (q (q (q (w 0x2bce2d1831913aa 0x106a57ac4d709f9 0x12245794af78932 0x9d4139880a8913) (w 0x1d3e3a8874e95e7 0xf5c2f04af98632 0x2bf61f380b095f7 0x13fa57fc02d02ad)) (q (w 0x2032580c34909ae 0x19145804b0384e6 0x2c1632a86749603 0x2c1e407827712f9) (w 0x2c264ab8277100d 0x13323cec7d10f39 0x136c28547d188f6 0xc6654183189617))) (q (q (w 0x27e43994a838ae2 0x1a32399c6410caa 0x16f45364b0d8caa 0x2452587c6a30d42) (w 0x13c2588c53d0a72 0xccc4ad4b138c2e 0xf044d04b159232 0x28de0298a369343)) (q (w 0x7c2558c0531561 0x69c15141f1834a 0x19b62b6866c8547 0x171a2e5c5690b95) (w 0xca41ab45c78ad2 0xcfe193833e86af 0xd021fdc32b07f5 0xc9c1a14341864e)))) (q (q (q (w 0x7b60d281ec8687 0x17220f7c1a503dd 0x159c2cd45c98ad2 0x16762b3859c8b37) (w 0x72a0e4c1a30391 0x68c54441cb8346 0x2f617180bc9513 0x1612171c5691589)) (q (w 0x157c2c145858abe 0x16062af85808b07 0x77a0eec19d03b9 0xc841a541df833a) (w 0x16ce2b085b28697 0x16c219dc31f0675 0x158c26c45b18ac2 0x6f60cd81bc89b3))) (q (q (w 0x2c02552c1931549 0x18fc4d14ac58a36 0x2c5e31c868e9603 0x299a58cc6430d1d) (w 0x3bc54b4a678c6a 0xabe31782ae952f 0x2a0a56ec62d15b9 0x19142444a838c5a)) (q (w 0x2b262b08ac88913 0x24cfc19b133d 0x1b0c00046cb8d96 0x636480008d87) (w 0x842010c6d10041 0x1c6410846c98e2e 0x84638e82108da3 0xb62125c7230495))))) (q (q (q (q (w 0x1cfc16c47178e7a 0xb663a082d88e33 0xdaa38ec75f06d5 0x1d941b547238ec2) (w 0x1cfe3b3836a8e7b 0xeb21b5c76906d5 0x1e2c26c43ad8ed6 0x1d063e2861489b3)) (q (w 0x1be230ac7c70c29 0x1fac38b46f98fd6 0xeb63f583ac8e2f 0x1c62010c7df0041) (w 0x1f7c3a047198fbe 0x1b8e3df86e28e83 0xb62125c7bf0495 0x1f5c3d642d98ea2))) (q (q (w 0x1b263eb86c88ea3 0x1bf238ec7d70e39 0x1f6436146fd8fb2 0x1b463ec86d08d87) (w 0x1bfa391c7d90e45 0x1f2438346ff8f92 0x1d563e487548e0f 0x1c023afc7c90ef5)) (q (w 0x1ecc3d247018f66 0x63d980008ec3 0x1cf2108c7b30421 0x1e143ab473d8f66) (w 0x1d663c287588eaf 0x1cfa365c7850d95 0x1d0c379473f8f0a 0xdce1b980148de7)))) (q (q (q (w 0x52195c32b0029 0xca400a4327864e 0xcb619680148653 0x521b7c36f0029) (w 0x223400a437786ee 0x1d9647880148e87 0x523b3c8e30029 0x240400a476991ce)) (q (w 0x1dee48280148ed7 0x523c2c8f90029 0x231c00a478b91d2 0x1eb647a80148f4b) (w 0x523d9c8ed0029 0x4c1bc40159156 0x1efe42e83788027 0xde2004c00906f1))) (q (q (w 0x21d43df400f801e 0x2f60d380bc86f3 0x13620d3c1a90659 0x21443a1432d8342) (w 0x1d0e438876489b3 0x1da23b2c8610ecd 0x22043b5476790ca 0x1dae442877a8ed3)) (q (w 0x1e2a3bdc8790f09 0x21643d2478590d2 0x1e9643987ac8f17 0x523d6c86d0f65) (w 0x27944d5401590aa 0x6d44f482a88f67 0x14f4299890c8f7f 0xa541498a4a8f8b)))))))) (q (q (q (q (q (q (q (w 0x1f1e15382ab0366 0x18d44f7878f0f7d 0x3c00988fc8f7f 0x1d1a3e4c9710012) (w 0x18dc232831d0da6 0x1f7415447d7819e 0x1f9c3f087310f22 0x6d429785710ce6)) (q (w 0x3bc16047d98c62 0x1f7e3168aa68fbb 0x1fae2c483e10bd9 0x21762cd823d0d09) (w 0x1fb443ac99b0fbd 0x19344f382aa911b 0x27f418b48ab8522 0x15c457d48c78c9a))) (q (q (w 0x10ac48348e384f2 0x189c49048e7884e 0xe1437b48e98c52 0x138c272855f0456) (w 0x22b41a488b691db 0x1a8412d830891e3 0x22da47ac661148a 0x246a47cc8bd0b46)) (q (w 0x2802480c95d0666 0x27fc4c3490584f2 0x246c298895c9357 0x210c298883c93cb) (w 0x14ac29b890c93cf 0x234429888c893d3 0x2484298890693ff 0x217642e8680954f)))) (q (q (q (w 0x2bee312862712b5 0x127458dc3db0991 0x256c2988918963b 0x78e0f1850c963f) (w 0x1824396877109c5 0x18d429787d90552 0x1f643068571036a 0x144c2d0868c8fb3)) (q (w 0x2c62590c6170ca6 0xf140584b238cba 0x93c12c80a6964b 0x2ca63a9833a964f) (w 0x138c270871d036e 0x115c22d83d30792 0x19ec2f086090cae 0x1e3c4cd87bd0fbe))) (q (q (w 0x14bc18e87470e96 0x116e13a85710c5a 0x29261f883ef1491 0x7460e881d71495) (w 0x28220ebc6610d41 0xf3c1b5447d88fa 0x75457a43c98792 0x2cae13a831c9497)) (q (w 0x2cb62af85610bb1 0x2cbe0ce819b03f9 0x198c25283f513bd 0xfdc08180c093bf) (w 0x364094829d1663 0x1cfc3d585849667 0x2cd614c82c08b0b 0x2cde29c852f12b1))))) (q (q (q (q (w 0x1a122cdc3970b35 0x75427f4b398cca 0x2cf61cb86849677 0x1daa59fc60d057d) (w 0x2d064bc8009001e 0x2d0e26b85a309f5 0x25ca4d4c9b11351 0x2d162af85650ce6)) (q (w 0x107a5a3c6550fbd 0x196433a4b498956 0x2d36122868c9697 0x157c38e87a90b05) (w 0x160e1158582969f 0x29125a8c297057d 0x158c2714b538d52 0x2d5e30884fe96ab))) (q (q (w 0x2bd25acc04709fd 0x2d625adc2450486 0x12b44254b59808a 0x2d7e1be833a96bb) (w 0x17d25aecb5d1309 0x135c2704b618b6a 0x2d96256883896c7 0x19ca5aac55f16a9)) (q (w 0x29f43394b678afe 0x2d965b288de94fb 0x2d9a5b4c035064d 0x7fa52bc57f14ae) (w 0x3c3a14b6b803a 0x2da25b6c0090026 0x4241634b698346 0xd1423d841e96df)))) (q (q (q (w 0x2dce32e868c96e3 0x1f4a5bac5bb1489 0x1eac2c04b778f3e 0x1ed42d84b798e7e) (w 0x2400787848f6b 0x8025bdc9370026 0xc5a5bec31b1472 0x18043484b7f8e9e)) (q (w 0xc6c4ea86918d26 0x2e0633286868d27 0x26a25c1c9c90d21 0x191c52549a9932e) (w 0x1e663cc8200970b 0x147452583a709fd 0x292e0ea864709ae 0x2e1e0728345083d))) (q (q (w 0x1a0a519ca331609 0x15fc56e4b898cca 0x1cec3d04add8362 0x29ae22f8a6a9717) (w 0x1c2a537ca6f062d 0x28e418946db8db6 0x25e40098b40971b 0x2e3e321868c9683)) (q (w 0x2e4649784ad107d 0x1942549c9b11525 0x2e563568b938a96 0x1a425cbc6ad0ca1) (w 0x1e6427f4b998b42 0x147426b864703aa 0x2e6e35389d28f33 0x2df253fc53b14fd)))))) (q (q (q (q (q (w 0x1a9c0eb4b9d839a 0x15b434e8978973f 0x18742874ba18ad2 0x115c46e4ba38842) (w 0x2e9e1a9841c974b 0x1dea5d4c6471675 0x2eae4b68013001e 0x2eb63a289970581)) (q (w 0xc624d4c6431351 0x26f418e43198af2 0x142c12b81ec975f 0x1d1418d4bb18a1e) (w 0x7545be4bb39352 0x2ede12d85c6976b 0x2e6a5dcc1d7148a 0x39415e4b9b967a))) (q (q (w 0x2ef61fb832a9777 0x1a4a5dfc08302ad 0x76415f4bc1890a 0x8c0564bc38c8e) (w 0x128c20c4bc5815e 0x1416282850c978f 0xd5a5e4c68b0a16 0xd52281c5030772)) (q (w 0x105e02c83b7082e 0x2725e5c0bb026d 0x9660b9817104b2 0xc36186821d0621) (w 0xac1cc814f0115 0x53e05480af0462 0x1a02118c6b70d01 0x183c3b743118b0e)))) (q (q (q (w 0x1dcc204476f8c12 0x13843058795179b 0x19e6316876f0cf2 0xd5a3b7c5030d39) (w 0x3f44e8479580a2 0x2b8e0278ae2979f 0x17da5e8c58909e5 0x33c40a4bd38b12)) (q (w 0x2f5e080841a97ab 0x2f6644b852b113d 0x294e32a8a530fd9 0x16c12b850903dd) (w 0x106c1db835697b7 0x13ea5eec3f7083a 0x1a421a3c5a5068e 0x149444c4bdf8b46))) (q (q (w 0x2740ba4be1911e 0x2f8e32e868e813b 0x13b25f2ca050a01 0x13625f3c58b0386) (w 0x14325f4c0d501b6 0x13b208ac50b022a 0x136c2754beb89b6 0x136c08a4bed8a8e)) (q (w 0x2fc644c8bef8a8e 0x188a4e4c9c90d19 0xb444544bf389b6 0x23ac21688e097eb) (w 0xc543ae868c97ef 0x1f0c3a387ed0fb6 0xc9419182910e82 0x63c266475d8caa))))) (q (q (q (q (w 0x239421888e097f3 0x2ff61f384ce97f7 0x23ea5ffc4651465 0x16d434e4c0197f6) (w 0x2ad624b8ab49807 0x1a8a602c085134d 0xaaa351c5bb093a 0x8e40e44c07819e)) (q (w 0xc941908b3a9813 0x1ca639487968643 0x36c0ab80230239 0x302e1ee84d09677) (w 0x1072606c7310f2d 0x23921dbc41b076e 0x5dc0ab48e597ee 0x2dfe5bf87f297ef))) (q (q (w 0x30341544c0f8d1e 0xc5a608c1b514ce 0x75452f4c13975a 0x305e3578650982b) (w 0x194260cc74f0629 0x1ae43284c1b8a8e 0x106402c841a983b 0x308639882a8983f)) (q (w 0x41c611c34f083d 0x309e0bf831a984b 0x142c0f483bd0b91 0x2bac20f8c1d0a1e) (w 0x30a61a9850f00ae 0x1332615c58709d9 0x264c2eb4c2d832a 0x165c0e4499389c2)))) (q (q (q (w 0x18c43ae459789de 0x304631a8c108ebb 0x13b2617c18b0999 0x155c3284c31856e) (w 0x1a745db86a09867 0x1e8439d8a58976f 0x30de0ea8a46986b 0x30e614886310555)) (q (w 0x1a2261dc619183d 0xa441554ae795ce 0x30fe1f084ca987b 0x302620c7cb0c99) (w 0x3dc06b829d07ee 0x310e24c84c881af 0x17ca5c4c5871711 0x3fc6114c45849e))) (q (q (w 0x1672623c4971847 0x12445054c49847e 0x124c333844c9417 0x18ac31e88aa889b) (w 0x190c3ae8bf49157 0x1ae448188ff11ee 0x12ca47bc6af0d6a 0x190c3ae4903831e)) (q (w 0x2ece13a8bb28ebb 0x312e239818b0995 0x3042626c6470641 0x23bc16888a90522) (w 0x3134479854711c2 0x23ec4628325063e 0x304628a8a0517f6 0x3044626c2d31115))))))) (q (q (q (q (q (q (w 0x23ec3288bfb11f6 0x194447d4c1197f6 0x297c4624c4f97f6 0xc843d0873b1152) (w 0x1454168864703aa 0x23145fd88fb189e 0xc865fd88fb189a 0x313613c83d70bbd)) (q (w 0x23bc4458a6717e9 0x23cc2a3854f11c2 0x30443c68c4f0642 0x2fec47d8325063e) (w 0x23be11e859c8643 0x23ec46288f70641 0xfd460f432197f6 0x23ce35c8c32918b))) (q (q (w 0xaa2190c32111c9 0x177a472c1b50c6a 0x20c05848f784ea 0xbc44f14bf587ca) (w 0x30463178a3297f7 0xc5a2adc1f30ab5 0xd5c20c4c338306 0x314607282c2989f)) (q (w 0x106a629c17f062d 0x30242754c5587ea 0xb341904c0989de 0x3166139820298af) (w 0x12c2600cc571801 0x12745ba44b186e2 0x315e11b81c896eb 0x24b262dc305058d)))) (q (q (q (w 0x317648c893d084a 0x3c00480130ecd 0xd4c5de4c5f924e 0x54a5dec41f0836) (w 0xdaa630c4730106 0x722631c3870876 0x13ac11a8c65806a 0x278c340861709da)) (q (w 0x772633c6b30b0e 0x31a627d84ff048e 0x1fda1a3c521068d 0xb023fbc18502fe) (w 0x2e02635c5ff0bf2 0x1b325c0c22514c6 0x282a636c0c901a2 0x4d2505c46b07ea))) (q (q (w 0x14dc4b14c6f85c2 0xb6c1124c718a4a 0x31ce3428681047a 0x2eae4b680091755) (w 0x19cc00e86cd18c5 0x31d615486750556 0x5c25e3c3f5178d 0x40420f4c7798de)) (q (w 0x31ee116867a98f3 0x31f612e83c10b8d 0x266c4f78c7b0551 0x84c10e82f698f7) (w 0x66c0cf82a898ff 0x1d0431788629903 0x11fc433841b07da 0x296439a8a4708f6))))) (q (q (q (q (w 0x67416688570c86 0x1d0632a81a1033e 0xc6c02f81770239 0x265c54a874503f6) (w 0x215c13a8a590e72 0x67416982cd109e 0x217a641c19b033e 0x1cc4274c858852)) (q (w 0x1fe613c82750ff2 0x1acc43b80c31905 0x32023a0c74110fe 0x28d46404c87939a) (w 0x214c427863103f6 0x66c0ce82d105a6 0x1ab443b805f0ff2 0x1d0444186a710fe))) (q (q (w 0x214c3188c8683f7 0x1fe608e817705a2 0x9d4643c2d3109d 0x21dc43f81fb0ff2) (w 0x1d0444186ad0d4e 0x320c44141fb8186 0x21ac35c86af10ee 0x32020fdc0c303f6)) (q (w 0xb4442947418c62 0x1ad443f87410ff3 0x1cd44f78c8510d6 0x215c43386490586) (w 0x67c0ce80fb01fa 0x5fc5d940fb81ca 0x220c4358877090a 0x21fc35386b50d66)))) (q (q (q (w 0xaf439a89ef0e82 0xb4c166884f10ae 0x39407d8831033a 0x107207dc1fb0ff2) (w 0x10c442f419d8202 0x126463c41fb90c6 0x1fe619984e48e83 0x13f20d0c1a10336)) (q (w 0x2ba418c64d16ee 0x21ea427c3e70332 0x265c62041fb83f6 0x219e5c184fc90af) (w 0xd0243dc7370d19 0x18642104b778726 0xb440fd4b838d4a 0x16ce52085b29767))) (q (q (w 0x310628683b906a9 0x2f22641c5390c99 0x6844374c858b6a 0x3ec15641a190be) (w 0x214c31b819b033e 0x11d434240fb9766 0x320631b8c8090df 0x134a644c6b50ca1)) (q (w 0x152c6424c8b8762 0x14542a881a0990b 0x18dc39687710ca2 0x67c1548bb310a6) (w 0x2ecc42986370336 0x19543f386748337 0x220c3988457033f 0x1ab407d887f10d6)))))) (q (q (q (q (q (w 0x18dc0cd86b30d72 0x3ee4318bb310a6 0x9d4597853b10bd 0x1cb454a80fb10ee) (w 0x320443140fb990e 0x3ee07d8bb310a6 0xaa20cdc4990999 0xd41a041a193de)) (q (w 0x16341f085f690a7 0x218e2388ae690bf 0x21ae0cc83e709a1 0x7ea43bc51f0c99) (w 0x19b431140fb81f6 0x7ee17280bd0256 0xcb20d0c1a10e69 0xe6c624432d864a))) (q (q (w 0x220e3588b1c90ff 0x318a573c19718c1 0x145c5a14b1d8abe 0x1f7632487dc965f) (w 0x238a3d9c17b0f65 0x2c5ee48e38a5a 0x2e6e3308b9a9687 0x29aa2c2c55f0b09)) (q (w 0x5fc5e04a6b8306 0x2f0631c88c69767 0x28025eec63d1355 0x18b453e4c498c72) (w 0x295e1138a5694fb 0x2e1218cc2710631 0x18fc5974b858a3a 0x2e6e3538b9a965f)))) (q (q (q (w 0x295a630c55118cd 0x18fc4334a578c5a 0x6d431a84e490cf 0x11d45fd4c6389ae) (w 0x2f863e78be097f7 0x7f2633c2911841 0x191c28e8b5b0db6 0x2d436546db83aa)) (q (w 0x1394161801f16b2 0x27bc3c78997055a 0xa4431a870d0e16 0x191c26b82bb0642) (w 0x3ec0ea851d036a 0x195c1f8861496b7 0x17442c186cb0676 0x23b400d835b070a))) (q (q (w 0x319c3cb84e509c6 0x2d6c0ff81fd007a 0x1c7c36487570f52 0x292c15d83210c6a) (w 0x191c0ea851d09fe 0x6d414886db09ae 0x160e07d8b850ac2 0xfce32f83f30c29)) (q (w 0x196419d8a490c29 0xe143b18b4f0eaa 0xfbc594433b81f6 0x197c1f986150d7e) (w 0x174411585830676 0x1394271835b070a 0xc8431a8c670f2e 0x2e142b08a4b0576))))) (q (q (q (q (w 0x13fc0ff803d03fa 0x135c32381d50a3a 0x1aac522403d81f6 0xd6e3588bfc8677) (w 0x13921f7c39110a5 0xfce31a82ad181a 0x2db232fca5d09f9 0xbbc34446db92aa)) (q (w 0x126443542ef8b1e 0x3fc07b876a8eab 0x2c00180e28eaf 0x18e431e88de91db) (w 0x255c29889149493 0x1a543114a4b93d2 0x29762e086a48d2b 0x2aee28985691575))) (q (q (w 0x133225bc291096d 0x1a9c5224b299916 0x2db623a868696b7 0x133a5fec4990841) (w 0x177a640c3e108e6 0xc52643c243048e 0x190c645c291175a 0xafc02280f2991b)) (q (w 0x14420f4c8f8582 0x26ec326404d809a 0x126c0818bbc9377 0x1a42648c011000a) (w 0x15d437b42b18562 0x3ec27284e3070a 0x324e60c87e6870b 0x32561f183dd0011)))) (q (q (q (w 0x49264bc6b30ca1 0x3ec03c412581f6 0x2b2607d8ac880f3 0x7423e3c0fb0f8d) (w 0x3ec35f41d181f6 0x607d80008d7f 0x1b32361c0fb0d85 0x3ec36246cd81f6)) (q (w 0x1b2e07d86ca8d8b 0x1c8238fc0fb0e3d 0x3ec38d472181f6 0x1b2607d86c88e37) (w 0x842368c0fb0da1 0x3ec37b421181f6 0x31d607d8c748def 0x2a4207dc0fb18d9))) (q (q (w 0x10b448b4a918c0e 0x117425c4c6d9256 0x24b435989289933 0x35406d88fc9937) (w 0x2a440bf8a1c993b 0x327e242868f0bf6 0x3286365870903bd 0x1b32651c98918d9)) (q (w 0x3140b28167007e 0x59a652c0cb027e 0x49c653c165007e 0x10bc4484ca981f6) (w 0x32b6365871e9957 0x49c21b83d51931 0x1bbc3b1877f011e 0xf5636286cd0dc2))))))))) (q (q (q (q (q (q (q (q (w 0x10dc2a187610ef9 0x10dc3af87628ddf 0x225a3bfc3d3079e 0x5925f8c2d317e2) (w 0x1b9205bc0b5016e 0x1bb606981270dda 0x1b24517c1ad145d 0x924347865d0ac2)) (q (w 0x1214348817f02d2 0x6e40d68bf09933 0xd74020812509fe 0x10dc1ea83650796) (w 0x92432585610b42 0xf4404740418756 0x10c36286e10ec6 0x32643bb80410826))) (q (q (w 0xeac376813f0972 0x18140b281690492 0x1dd400e86090ac2 0x1be40bf80b7140a) (w 0x1a3c32e869108fa 0x150c6344041890a 0x1c6c2d881b9035a 0x802021c7b10ac2)) (q (w 0x1bec047c1bd0a7e 0x150427041258f46 0x91c0928165836a 0x10c10685af048a) (w 0x1d8c1c083d100ca 0x15841d18b5f0792 0x10e3d187530dba 0x1d8c092c3ab02cd)))) (q (q (q (w 0x10c25c845d027e 0x1b1436586cd0e12 0x1f74214840f01da 0x11f434885611522) (w 0x1a3c32e86090bf6 0x5fc05b86e501a6 0xdaa021c01d090a 0x117409f8ca5024a)) (q (w 0x13845f841258ac2 0x8341228b4f16fa 0x1ebc5ac80450b62 0xd9c3b187230d8a) (w 0x1dfc1b283cb06c2 0x10dc09284b90746 0x1b943bb80d30086 0x18242fd85610b42))) (q (q (w 0x11f4347801d0c96 0x5fc05b8691131a 0x5940474043890a 0x23e10685af048a) (w 0x6e40d686ef16b1 0x1d84047871b0b62 0x1de43be875f0dfa 0xe041e5837d086e)) (q (w 0x12e41d1877f0e3a 0xfc0b386ed027e 0x1afc07680450076 0x158402080430ea2) (w 0x7432586090bf6 0x265c0bf80b7140a 0x1974348847d0df2 0x5a2020c4850d1e))))) (q (q (q (q (w 0x91c124808f0076 0x1bc438087610422 0x10e2b08ca7024e 0x1b7c1238065011d) (w 0x1b0c38d87030f4e 0x28bc02186c50d96 0x12141e7838107a2 0x32a2021c64b0ac2)) (q (w 0xe8c021836b0de6 0x100420180cf0972 0x17ec2b08041085a 0x1a3c32e801d0c12) (w 0x1be405b869108fa 0x1e1c600848502fe 0x1d243a6878f0e1e 0x5fc18b87450e8e))) (q (q (w 0x5fc5108ca3193e 0x121434785fb1522 0x248c216890e8083 0x18e41698c6c8087) (w 0x10b4491408f8082 0x24cc0da8892816f 0x496216890c81db 0x2fbc51881b513b5)) (q (w 0x31b40478a210086 0x1042fc863f0c72 0x12143488a910b42 0x1060bf8b7f02fe) (w 0x1c0a047c6bf0db9 0x772093c1bd0d96 0x177a0b2c71b0e0e 0x3c3d6416987a6)))) (q (q (q (w 0x7764a380130012 0x13f2108c6cd06d5 0x21ec52f42498c22 0x106a1aec1d90b5e) (w 0xab21b0c3f7020a 0x186c3404365836a 0x18e431d896886fb 0x8fc11e81568703)) (q (w 0x2fc22481348747 0x3fc026811c8757 0x2ef41ab841e8797 0xaac00e812687a3) (w 0x87417a41278552 0x9142d843d58426 0x11940678aa08807 0x132a209c99b13de))) (q (q (w 0x22221bc397071a 0x27644c34089847e 0x18dc603445d8582 0x2424218891c8a7f) (w 0xcc4108454191ce 0x150e52882028423 0x80a2fcc1cd0a25 0x2aa41004605836a)) (q (w 0x1b7e32a89a28dbb 0x1a344c684871591 0x1bb615186228dc3 0x2952377c5790ded) (w 0x1bc60da870d13de 0x7f2379c72909c5 0x28d415446fb8de2 0x18d40da82910406)))))) (q (q (q (q (q (w 0x1c060d584ec8dfb 0x1c0e2768c6509d5 0x8662b585670432 0x159e4898431124d) (w 0x25c2383c17b1891 0x15a40f145678ace 0x1cec54941e38ad6 0xaf2384c7d50f96)) (q (w 0x272c18a44118822 0x1ca607d8b1c8e3b 0x19cc58281db0b5a 0x297c3468b190556) (w 0x265c4d889ef1336 0xa4418a87450e8e 0x1d4632a86370c7e 0x7540da86350df5))) (q (q (w 0x2d5c52c46fb8a3a 0x1f5439d863f03aa 0x318a3a9c7cb140a 0x1b0c373475f8666) (w 0x19604780648dcf 0x1932047caf90f81 0x30843f947618c4e 0x1dde07e841e8eeb)) (q (w 0x19342ff85fb148d 0x1dfe23d877d8e12 0x4723d1c2610629 0x10423cac41d0f2a) (w 0x1f543a987090e76 0x1bda208c1d50c7e 0x9d451445a78b4e 0x25523d3c9970e13)))) (q (q (q (w 0x227445d82190fb2 0x1ec632a86728f5b 0x22ec13a86fb12a9 0xb4446b889d0432) (w 0x1acc4b682cd05a6 0x1ad44a3811512c2 0x21ee2b585690ca2 0x25b425b86ad12f1)) (q (w 0x227445d87ad03aa 0xb3416982d111ae 0x15ac2b4811512c2 0x1eb643d89750ca2) (w 0xaac16080b5024d 0x1f7c0ed8291182a 0x19543188a6114e6 0x266c3f987310e76))) (q (q (w 0x29824b8c6df0fda 0x78c28688d7039a 0x1b7a0f1c56b0ad2 0x78c4b0856b8c7e) (w 0x1f6c4d887e70e76 0x1abc4bc86550fbe 0x1ae44b682d11176 0x21ec4ba87ad128e)) (q (w 0x1f6444e41e38ca2 0x194435c896d03c6 0x1eb44a382d11176 0x8620f1c87b12ea) (w 0xb440f1895505a6 0x318c2838c1483c7 0x244c2ab8333113a 0x8660f1851512da))))) (q (q (q (q (w 0x141e32a88750f35 0x15ce2ba85730ded 0x1f7a2bac9f91631 0x30643f947ad9926) (w 0x249a43dc98f10eb 0x235c45d86470432 0x152c4b082cd05a2 0x78c4b6855112aa)) (q (w 0x151c47289548433 0x265c4f78c1512c2 0x1924489c7450e8e 0x9d41488937062a) (w 0xc2444e88bb095a 0xb3416982d111ae 0x25e45d0869f0432 0x88c10f85690ada))) (q (q (w 0x80a10cc1e30c9e 0x18fc4b8421f9472 0x18fc43a86de8447 0x15b602a83568ad3) (w 0x30540da86350341 0x152c2a8896112aa 0x86432182d3113a 0xb4445d829103c6)) (q (w 0xc520d0c2cd11ae 0x6844b682751226 0x227445d86430522 0xb3416982d111ae) (w 0x13c20d0c1e30432 0x2d465641e38356 0x1b243d44219803a 0x1b7e0e884fe8d93)))) (q (q (q (w 0x13960db833909c9 0x1c6c44ec1d30d89 0x235e13a85e09177 0x19ca489c2750629) (w 0x16ac38d49278cb2 0x18e44dd898c926f 0x9c418a49478c4a 0x1c16368870492ab)) (q (w 0x77a1bfc37f0bc1 0x2ac40ba41df8e0a 0x25865678b008e0b 0x25b63268c190fa9) (w 0xc520d0c1a10acd 0x182427e456784e6 0x25d607886c492e3 0x25e618a81f514bd))) (q (q (w 0x664780010dd5 0x1b12375c1b518cd 0x6c438f49a381a2 0xe842ef4a298e7e) (w 0x1aac0eb43a18752 0x1cf43c08468945f 0x1cf635b8bfa88d3 0x14423c0c2970e3d)) (q (w 0x9d45964a359732 0x29460f5850e9473 0x1c6a00cc01916d5 0x6b4153426584ca) (w 0x2a4e2d5869094e7 0x6d414881ad133d 0x9bc133871a933f 0x1184228876284cf))))))) (q (q (q (q (q (q (w 0x996136826484df 0x9b64a084751045 0x2a8648584751035 0xdfe234838706fd) (w 0xdfa564c02d18ad 0x13f21bfc3a10876 0xa4c3e141d183a2 0x233c35b88d8959f)) (q (w 0x2d3e2a284ea963b 0x72259ac0e91669 0x50418b4b578b2a 0x2d3e26d8b4e96b3) (w 0x298a112c1a10449 0x6845404a638342 0x29360d08a4c9503 0xc0a2cfc1a10b3d))) (q (q (w 0x68452743038342 0x260d08008949f 0x4a007c1a1001d 0x68463940138342) (w 0x2dae0d08b8096bf 0x1f0a0d0c1a11929 0x2d441324b7f852e 0x3004362806503ee)) (q (w 0x7de32c8b7e80cb 0x1e2a132c0090029 0x1da25a8c0090026 0x3c3d24b7f8026) (w 0x1a725c0c0090026 0x3c1324b998c2e 0x13625d0c01304cb 0x138a5f8c0090026)))) (q (q (q (w 0xc1c1124bfb89ae 0x306663b8174980f 0xaa2610c07f006d 0x3c5bf4c498c1a) (w 0x89c18a4b7f8012 0x19d262bc2a9024e 0xc1c52e4c499892 0x139e2b884e694bb)) (q (w 0x892632c6ab0999 0x1a2217dc30105f6 0x6e41544c67846a 0x6540cc87f48373) (w 0x2fc60078bf098d3 0x20ba5a8c00f16a1 0xcd41084c7388b2 0xcd62d5868c8423))) (q (q (w 0xc52647c22d0551 0x133a201c68d0806 0x143a649c6b707b6 0x1432620c54f1882) (w 0x1a9c4e04c9585c6 0x21be35a886e9383 0x5d264cc46d0f91 0x1f2264fc25504a6)) (q (w 0x134a652c3dd07c6 0x32a635b8ca787ce 0x5d2657c6b70621 0x9e4541424f849e) (w 0x32ce21289169963 0xe4c2ce4cb5884e 0x32e627784ed196f 0xe3426989030991))))) (q (q (q (q (w 0x2174340836d06e2 0x32ee3a787c09207 0x328265ec5a10a19 0xcc5bb4cbf8b56) (w 0x1bba5bbc4ef09da 0x11cc00946ef8aee 0x18241c24cc188da 0x331621288ac9987)) (q (w 0x2932663c5c50d49 0x11d46174cc98682 0x333660189649997 0x3262667c5bf0675) (w 0x33041324c9988e6 0x11c45d0426588da 0x100433a4cd188d6 0x31f43524cd38556))) (q (q (w 0x1cc462b4c7d82ea 0xcb430a4cd58e9e 0x272457a40fb81f6 0x14fc395867a8c2b) (w 0x1bda57ac63708ca 0x160266bc46108a2 0xc0416346c98d92 0x336e1f084d299b3)) (q (w 0x234a66ec9ef0a7d 0x30ba66fc6450c92 0x337439a4c2f8942 0x1b6636c831499bb) (w 0x338623584710f91 0x234a671c2e317dd 0x33c4174ce5859a 0x33a6502803c99cf)))) (q (q (q (w 0x1924cfc1b3133d 0x1bc40ff803d1716 0x75414881b50df6 0x1bc639d8c1480cb) (w 0x170c1de83c10615 0x23442a888d88df7 0x1e3438a8ce899d7 0x135c0da84e30f2e)) (q (w 0xef40eb478d8522 0x8420ebc6610d3e 0x16a46614211863e 0x2f8c348868f0b56) (w 0x13ac5ab84ee863f 0x15e02b850e8d1f 0x258a576caed17b1 0xf25abc8990a72))) (q (q (w 0x1e3c54a879f09ca 0x135c31987350e72 0x1e25ecc291036a 0x143a03cc14500f6) (w 0x3c3b2407b992a 0x8920a2c0130012 0x2f6460a4c958b1e 0x2324674c51d1987)) (q (w 0x2fea676c90d121e 0x33be3b88bfb8a3a 0x1b7a678c9d51521 0xa5630882950526) (w 0x5d217fc2ff180d 0x15145f542fb85f6 0x8fe11f81508dbf 0x1bc637887f317bd)))))) (q (q (q (q (q (w 0x2c622e3c5c71531 0x194c23d82910eea 0xb3448184cd1192 0x18dc48681b5032a) (w 0x297a3bac68b08ea 0x1b3e0e786cf1552 0x1efc481c7470629 0x164c23b86809533)) (q (w 0x267e4cf82a89553 0x2fae014802709dd 0x134a603c38d10b9 0xfec3764cf3832a) (w 0x23d427484930026 0x65460b8c2f1652 0xbac23a8681059a 0x13a63308aa910de))) (q (q (w 0xbd22e3c1d70b8d 0x301c34046ed85b6 0x21d643a8b0090df 0x1a3a0f3c1e719b1) (w 0x23d6001868f8682 0x2a3a66cc0050d1d 0x14fa633c59518ce 0x16942d34cf58522)) (q (w 0x169e13a8af88b4b 0x2a3257cc1ad0551 0x327408e4a8d81b6 0x33c66788a1c99ef) (w 0x2fe05f844907f5 0x26c44f78a910555 0xfee18a87450e8e 0x1126148871d0555)))) (q (q (q (w 0x222548c06711f9 0x1aac5ba40898736 0x318e28e8c6296eb 0x217a3aac6b10ea9) (w 0x192459a485f8d6e 0x28e629c8a38966b 0x30f267cc643093d 0x18946414cfb8c56)) (q (w 0x1d7e29a875e9907 0x139260ac6471829 0x18d40dc44e58c66 0x139e31684e68373) (w 0x2ab267ec6310cf5 0x18c463d4aad8c5a 0x104e318841298f7 0x1bea1aec64306b9))) (q (q (w 0x157c37746fb8b7e 0x15ce2af85728ddf 0x1e322d2c5610b49 0x6d401e478d8a3a) (w 0x1bc632186f0807b 0xe121bfcb2d06fd 0x18c463a438596aa 0x2d5628e8bd8965b)) (q (w 0x1f423c6c6350f19 0x184453c47d182ee 0x168c5ef88670fe6 0x15bc2fe8aca90cf) (w 0x2f661d7850a94f3 0x31d629d852912c5 0x325267fc3dd17e1 0x298c34286890cca))))) (q (q (q (q (w 0x33be677872c992b 0xecc23584710289 0x284c2508b5b099a 0x265c3ee883d031e) (w 0x6d414882ad0e4e 0x262c44788ad1236 0x1f7635a84250c66 0x340639389971829)) (q (w 0x206c4878d038a7e 0x243414884e91836 0x232448d888f115a 0x242c35a87dd059a) (w 0x1f7621184250816 0x1122388c4230e21 0x23245c9891504ea 0xb3444788ad19da))) (q (q (w 0x190421284dd0c66 0x19063ee87110d6a 0x306c48787e31829 0x232448686370522) (w 0x1904166888f115a 0x190621287110d6a 0x1f765028a950079 0x190616982d10c81)) (q (w 0x13fa30dc61b058d 0x274a3f1c2bf1716 0x1b8c3a54b3d967a 0x4ac0b940a5814a) (w 0x33c6678831699db 0x1c32320c6411965 0xc1c663470d8f7e 0x1b408e47bf895e)))) (q (q (q (w 0x151c2df8bc8998f 0x1dd44564d0589b6 0x1ad448d8b93111e 0x19407882c28eeb) (w 0x3441488b5503aa 0x22b4487851d0192 0x10142128911121a 0x1dd466f88c9111e)) (q (w 0x19621282cd0816 0x22b2202c0cf1031 0x230a3bac81b019e 0x33c4124ce799ce) (w 0x22d406788229a0f 0x19421287749a13 0x301a032c7110c82 0x11d43408cf30bd2))) (q (q (w 0x1dd460b86610d6a 0x1904212871100ca 0x1bc448a406585a2 0x223c46488ad121e) (w 0x654266847b1236 0x306c23a8c61059a 0x190421287750d6a 0x1dd2603c71100ca)) (q (w 0x19042058c0709d2 0x19421287110d6a 0xc2a032ccb305a2 0x15cc270424f849e) (w 0x13a63de873889c3 0x192320c6b31725 0x227a032ccb305a6 0xd02603c51f0a4e)))))))) (q (q (q (q (q (q (q (w 0x109c0324d0b8712 0x293c59c822480cb 0x14c428c890e9673 0x243429289509a1b) (w 0x185c3424d0d9a1a 0x34460728cf89a1f 0x344e48a851f121d 0x345644385351169)) (q (w 0x345e35b86a9129d 0xaaa68cc4751039 0xf7462f4d1b8526 0xd9631a83649a3b) (w 0x243268fc2710891 0x29fe53f89150a5e 0x2c82097c12f0025 0x1b940694b21868a))) (q (q (w 0x24da690cc010d7e 0xf342f085df0af6 0x1fea133c76304ce 0x1722bdc27504f2) (w 0xd461a885130782 0x132a054c0910151 0xf845a8493787d6 0x1ed639087b49a47)) (q (w 0x2392692c71d11c9 0x8bc2f94d278522 0x85c184458f8b1e 0x641b24d298426) (w 0x2fec3cb87150e62 0x18d428e81b50f1a 0x2eaa3c6c1d50522 0x32144394bfb8cc6)))) (q (q (q (w 0x30341534c858352 0x34ae2498c02981b 0x2b12696c42b1235 0x2fec42e4ac583aa) (w 0x2fee6388d1290bb 0x30c2638c3b30a15 0xc444f18c610c2e 0x1b02618c5510b0e)) (q (w 0x154464446c184e6 0x2454291890e9a27 0x1cc46934c7598ea 0x12746674d2f8f42) (w 0xbbe1778b38999f 0x316259ccd011a4d 0xa041124c5980c6 0x28e651c896a8503))) (q (q (w 0x246a074c0e912e9 0x14dc46449758a6e 0xe242754d3191b2 0xfa61f48d33871a) (w 0x25fa69ac5311045 0x14dc414497592ea 0x149448d4d379036 0x10443264d3992d2)) (q (w 0x20544c388349a77 0x34fe0cc84ca9a7b 0x35064a085311215 0xbba6a1cae30239) (w 0x34826a2c221043a 0x34bc5624d47816a 0x60c0c287f49a93 0xc744e588e49a97))))) (q (q (q (q (w 0x34926a6c1831397 0xd8c10f4d4f8522 0x6d429a8a99062a 0xc7e504831e843f) (w 0x18d465081bb0551 0x297c59a82c101e2 0x3c6148873b0e62 0x1ab44b98a9b12d5)) (q (w 0xd8e2b2855f0d4e 0x282649284311221 0x235450482cd12dd 0x1e4e3c9864c9413) (w 0x2a6e2af85650589 0x158c2b085271061 0x20c62db8b0a8ac7 0x2a1e54380411095))) (q (q (w 0x17fc14b86ef0ce5 0x136c28681cd057e 0x121c45b85a1116a 0x1a3419a87df0916) (w 0x19544c786431602 0x1abc35c88c3117a 0xf2424184b89617 0xafc0e787210dde)) (q (w 0xc6430686010cae 0x5ec535867b1696 0x1d1c4cd8745132e 0x117c4c3874d0f0e) (w 0x29ae31788ae8907 0x230c35688bd0906 0x266c58588b31332 0x1d143a389971362)))) (q (q (q (w 0x29aa4ccc8b9130e 0x14ec4564a6b85a2 0x1bbc1e484b90742 0x267445c8c010e42) (w 0x2d2c30686010cae 0x1ef43c386750cf6 0x1d2c3a689971336 0xc6418e87450e8e)) (q (w 0x230c35688bd04ea 0x60c22f8a6b1466 0xb441698887088e 0x7b40728c9e8793) (w 0x14340e6805b057a 0x168445a84db0a16 0x263c34687df08f6 0x1d1c4cb89b11336))) (q (q (w 0x15a418a88b70e8a 0x22f432a864304ea 0x1abc35c818f1186 0x266441b83c91166) (w 0x205c4608887088e 0xb3432782d31802 0x73c45d43c985a2 0x173c2ea83ac8973)) (q (w 0xfc023848f0402 0x1bbc36287830076 0x92a1d6c71b0da2 0xec01f82010b9e) (w 0xaf432483ad0dce 0x1c5c25c82bf14c2 0xb1433a8455027e 0x1d144cb874b1802)))))) (q (q (q (q (q (w 0x6b43a4870f1336 0xaac06282a90366 0x1d1c4f782910c62 0x297a01dc275062a) (w 0xfe30086590972 0x265c60080c50076 0x6cc0d682ab0e8a 0x27bc14886310552)) (q (w 0xee13a83150e8e 0x13b432a856f0589 0x209435784db105e 0x6ac01d88211046) (w 0x193c31882a9168a 0x266c4f782911a4a 0x1d144cb8c150e8e 0x2b9201dc275062a))) (q (q (w 0xb8c348825b04ba 0x73455c850d0b42 0x261467c8a6101ca 0x259c26d86af031e) (w 0xec4ad894d1096 0xa4469285cd0c9e 0x1d144cb8c151362 0xee1e48275062a)) (q (w 0x24b21d6c5a10d25 0x27bc148882d0a7e 0x2cb2247c3150e8e 0x263c07580e70916) (w 0x173e148865519f2 0xea425c824b0e35 0x1b140d68b2d0e2e 0xa4431882a90366)))) (q (q (q (w 0xfc075816302c2 0xaa40d681b301ce 0x5864cb82910c62 0x1d8c13784551a41) (w 0x1c7a125cc010d8a 0x236046815f0e2e 0x57e41086af105d 0x92c046813f02cd)) (q (w 0xb1433a857702c2 0x3ac07386cb007e 0x265c37c874b1802 0x6b4155899b0e8a) (w 0xa4431882a90366 0x9d418a874713de 0x48c38c408d82f6 0x31415e803f0972))) (q (q (w 0x6cc2e7815f011a 0xaa41558b45035a 0x266c01d848f0c62 0x1d1c4cb89b113de) (w 0x300413a83150e8a 0x20a201dc3c90522 0xaf2046c8210d72 0x1ea425c86bf01d6)) (q (w 0xe1c09f85810e2e 0x32c01f82c50cea 0x261c3a28997018a 0x5ec51081ad036a) (w 0x28745a282910c62 0x266c0bd82910c62 0x25f20afc9870e8e 0x12e20b0c94d0d72))))) (q (q (q (q (w 0x28840b78717035a 0x4fc5ac81410e8a 0x59e06580c50522 0x1cec39882d9133d) (w 0x10543f3813b03a6 0x3140b38b051466 0x4ee32a86310522 0xe1c09e87170ded)) (q (w 0x2c14162843b0752 0x26c43f3898f0d1a 0x1c9c398826304d6 0x4ec50e82ab0892) (w 0x25fc09dc6550c86 0xa4435786b912d6 0x4ec4a7413d8c62 0x4f44a289490d5a))) (q (q (w 0xec04681610c62 0xee1e482911802 0x1f9c34685d10589 0x112439387311362) (w 0x195431882910556 0x136c380408d8c86 0x5042b788971442 0x18c458282c50fbe)) (q (w 0x114650413b8caa 0x26c467c8a61066a 0x4ec3f387db0e76 0x226404680c50196) (w 0x227c32a82230c86 0x225435786b9114a 0x300401d88a3102a 0xf24148864f05a6)))) (q (q (q (w 0x206420989028077 0x237446c88cb04ea 0xec46786b91112 0xee1e482cd05a6) (w 0x234c63a85a503a1 0x6cc06284ed09b6 0x195c15482ab0356 0x15dc30686010c12)) (q (w 0x19ec33a8b4b0ade 0x1d1c50289ef1336 0x314c18c88d10e8a 0x237c35688d908b6) (w 0x60c22f86310082 0x235440c88dd1072 0x57c414413b9112 0x353209ec89f108e))) (q (q (w 0x120c41f416784ea 0x18c413a83630fae 0x104c3a341d18306 0x7460e88d3d1122) (w 0x265c4cd803f0ce9 0x1d143a380c901a2 0x314c22b8a1d0632 0x204c4ee881d02fe)) (q (w 0x18c409e81d1104e 0xb3409d82910c96 0xf2460082d30c9e 0xfe01d84b50d7a) (w 0x18dc09ec0cf1439 0x20b4496818303a3 0xec09d8291007e 0x3004169864f059a))))))) (q (q (q (q (q (q (w 0x57c452403f8792 0x60c22f8a33109a 0x104417415f8c62 0x1ab4543815f1026) (w 0x300409d803f0b9a 0xf24166864f05a6 0x1354276403f8076 0x1e7c0fe84fd0356)) (q (w 0x404163413b952a 0x190c0ec861482bf 0x142c02d81ec83b3 0x1aac5dc41fd8a1a) (w 0xb740a3813284df 0x17720a3c16b0176 0x11ac5fc416b9976 0x107c005835686c7))) (q (q (w 0x1a1416e81470266 0x1dd41fc88ac88b7 0x7cc0d5843114f6 0xddc0fe850d006e) (w 0x351404485e90bca 0x343c3448221043a 0x40408681110266 0x307c07280bb028e)) (q (w 0xfd4505845b18aa 0x32bc19f819506c6 0x1324266819907d6 0xdc4235866306ea) (w 0x51c34240898a82 0x1334331810d98aa 0x22c2088ca0b08d6 0x24d42b7878d05a2)))) (q (q (q (w 0x190434088cd1126 0x24ec49982cd11e6 0x337467c4133995e 0x282a0a3c8db0522) (w 0x6641f58133021a 0xdc41ba80650112 0x11ac26484cd0cc6 0x43608885408113)) (q (w 0x224449782750911 0x306c2aa8bb71246 0x19442f4886f1252 0x1a0426681770992) (w 0x43441f891d1256 0x11ac33183750222 0xb1a044c08906c6 0x194458410d80b6))) (q (q (w 0x1e3c5b14111915e 0xd8e1998b628267 0xfe65bd806518bd 0x116e20c861d0a25) (w 0x120e1d7800f06ad 0x222244c4971815 0x17ec33d448f8922 0x16a434844d58cee)) (q (w 0xd3428544818902 0x15c409344fd8b7e 0x126451745558af2 0x136c2a3850a8b9f) (w 0x53416e82f88bab 0x123c5078144829b 0x1796310841885f3 0x17a6194832b0831))))) (q (q (q (q (w 0x16842da868d0ed5 0x19de35c8b928c2b 0x9d429683331531 0x1dec16984d90ece) (w 0x19543d6467b8e86 0x233403288ca8d97 0x27ec635864c8dcf 0x1be63a28749132e)) (q (w 0x13ba380c2750ad1 0x2e34101474d8a8e 0x244a3c3c27300c6 0x78c15347a98e9e) (w 0x1b6456c8a828f5b 0x20862b8881702f6 0xde2413c5511811 0x151c65c437988da))) (q (q (w 0x85433787d910e2 0x22ee43c81a90346 0x22044e285470cf5 0x1d944398c851176) (w 0xb4400a82d309b2 0x23560088007001a 0x3f45ad8503083d 0x21c2481c9c5095a)) (q (w 0xc242e38b390aa2 0x86c4e286a71206 0x5416984d90442 0x1c166878b05a2) (w 0x235427a8011001a 0x154448988788443 0x27bc3a288e510e2 0xa4452f8735132e)))) (q (q (q (w 0xb4400a82d309b2 0x3400382cd0f16 0x2e5c65b49038022 0x239443884ef09da) (w 0x240c52f873513de 0x23540ea86470442 0x136400a878b0522 0x85416982d1059a)) (q (w 0x1c00881a90346 0x30743bd41a3801a 0xb4400a885b0446 0x8560088007001a) (w 0x11405a801d1941 0xaac0fa82430443 0x1cc418a8cf914aa 0x18543f9874f0e76))) (q (q (w 0x443218291096e 0x195442d800d000e 0x1e2a0fac8730c62 0x1c0088615859a) (w 0x7d443648d5801a 0x143c28682e30cee 0x86c0d481a510e6 0xb4c42841f5910a)) (q (w 0x21b425b81d51207 0x5446a81f5042a 0x34003801105a2 0x29520fac1a3110a) (w 0x136410ac1b51a02 0x1dec2a885570e86 0x3400380110446 0x136242dc63110b6)))))) (q (q (q (q (q (w 0x21cc2a5854f1176 0x34003801110b6 0x153c16888548a9f 0x23540d1888503ea) (w 0xb446a7801483eb 0x136443c827511aa 0x44006800705a6 0x6946718ab88a9f)) (q (w 0x13a447b421b8436 0x86c3d285a3182a 0x34003801107a6 0x86e43c853b110a) (w 0x1ef4100835f0a01 0x305439c8a950f3e 0x306c3d285a303aa 0x21c410d886d0d6a))) (q (q (w 0x21e429d82750a9e 0xb4400a88850c86 0x1c16984d911aa 0x1d0a10dc011001a) (w 0x15443d2835f9672 0x136410d8c970c82 0x2204168801505a6 0x1d940d188d503ea)) (q (w 0x68e00680070022 0x23cc0fac42910d9 0x23544308d4910a2 0xb4400a81a310d2) (w 0x86e0088007001a 0x143c28685b706a9 0x69410d88730a96 0x3443e81a30352)))) (q (q (q (w 0x194435c81f48437 0x3400380110eca 0x21a410d88710aa2 0x30520fac87d0346) (w 0x21f416880151456 0x34003801104ea 0x171a10dc1f510f2 0x86c48144e98d4e)) (q (w 0x3443e861510fa 0x310210dc011000e 0x6960d481a5001a 0x22ec44080650ecd) (w 0x86c43981a509b2 0x21a4168801503ea 0x1c008887d0346 0x161c36f41a3801a))) (q (q (w 0x6a62398378834b 0x195431c89bb0d19 0x26fc24641f58c4a 0xcee24c833a8437) (w 0x1d9a1bcc3e30995 0x140600680070022 0x1c00884310ec9 0x1e0d18501001a)) (q (w 0x2b7a006c59309e1 0x86a008c6610d52 0x34400041a38b5a 0x9ea280c2910192) (w 0x2e0a13dc17d0e4a 0x153e0ba83bb0782 0x5c230ac0c91345 0x1c9620f82590776))))) (q (q (q (q (w 0x5a242dc3af06ad 0x1f74396408f811e 0xb8a3eec2910e4e 0x151c55c850d182e) (w 0x21b61c584cc90c3 0x280a438c667176d 0x1c2f4487381fa 0x193429b814490f3)) (q (w 0x190c31489a90f96 0x19ec2a387a490fb 0x5426c87650de2 0x1ad432882d105a6) (w 0x4043c5887d0f92 0xdcc1bb85cd01ca 0x11ec003876706de 0xcac1948879083a))) (q (q (w 0x12642f4467b800e 0x1c33d876b0de3 0x21f416887c88cf7 0x1cec67c80150ece) (w 0x4043c5898f0fe6 0x12643b5841d01ca 0x19ec3b4887908f6 0xdbc1b9832906ee)) (q (w 0x107233dc0070656 0x3d4003832b0652 0xddc33d81dd02fe 0x102c003836f06e6) (w 0x19ee228867481eb 0x304a378c0070de1 0x115c69048798522 0x22165d6831a90fb)))) (q (q (q (w 0x7743b3842d0289 0xdbc1bb83730de2 0x26a434b46f1800e 0x107407281010f16) (w 0x1dac07a832b0652 0x17a423d80070de2 0xd1c37b40f5800e 0x142c12b85c8868f)) (q (w 0x10943b346978a1e 0xdcc07a8b7b0de3 0x1d94003837706de 0x13c411a8ac68ed7) (w 0x124460f48bb8746 0x1cce0be873291ab 0x30ba481c6ab0111 0x266c26a49998d5e))) (q (q (w 0x2caa4cfc747133b 0x31224d1c4d5137a 0x2a7c47249a99336 0x26a24ddc9ef1336) (w 0x5f418e49a993de 0x109448d49bf84e6 0xf8c5a04a03927e 0xd344184a0f87ba)) (q (w 0x75426b86f29063 0x2c41da80a68de7 0x28ae2528c54876b 0x23a517c6311441) (w 0x1f7a047c2750a76 0x84c2e44a6b8c1a 0x2a0e696893e94f7 0x2a1e1dc83bd083d)))))))))) (q (q (q (q (q (w 0x2afa02bc0571761 0x135c1f94a99869a 0x2e405d8150953f 0x111622281368173) (w 0x55a2bcc57909a9 0xc72557c153155e 0x6d454f4abf8302 0x2b1e2488c54953f)) (q (w 0x2b661ed86b90991 0x246a3a6c4db0e99 0x2b964978adf885a 0x135c63181d5140d) (w 0xcdc3ee4a078a3a 0x191c14888e5140e 0x136c28285d4866f 0x263c1d4868c8a0b))) (q (q (w 0x31402289b10496 0x304c2338745003a 0x28cc18b8a2f143a 0x190c32a829102de) (w 0x26440e4424b8c62 0x20b406783fa8bab 0x2845524a078c6e 0x2cd63588b609617)) (q (w 0x10fc1d8838b1741 0x18c0c08b7c8763 0x134c1f0849496b3 0x2f943a24495899a) (w 0x16841a4852903aa 0x22c445b8cdf0626 0x230c4d78c030d3a 0x111c0c082731466)))) (q (q (q (w 0x11b43178817059a 0x22b446084430882 0xf9c6688ba10ffa 0x221c1f083b107b6) (w 0x125422788af11e6 0x263a1d8c159031e 0x22c2220c44714a6 0xec455b8443998a)) (q (w 0x1ee21d8c18f115e 0x284c1e288d7133a 0x15c429786cb1186 0x2ba44614495916a) (w 0x270c13a849491af 0x12561d888bd0c96 0x26761f183dd1741 0x80454a874b0629))) (q (q (w 0x2b52529c27500c6 0x294c3fe899d0926 0x9d42b488c3115a 0x306c45b852303aa) (w 0x127443388c294a7 0x11cc236847b1742 0x148c5298cf309a2 0x306c45b864703aa)) (q (w 0x294e0ca82cd114e 0x22f416987a7110d 0xd3c5db4ad58aa2 0x107c30c89a50a06) (w 0x22c407284990836 0x75456a8a97057a 0xb3445382d3110e 0xd3e2a88c1b116e))))) (q (w 0x11e4281c37510e1 0x284c266838b14a6 0xd3c41b818f0942 0x22f416988871836) (w 0x230a1a7c66f0aa2 0x221c13a834f0ad2 0x22f460d88b705a6 0x34f8aa2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509978373944357034608642608848748548),(3,163),(4,119860593524869),(6,9335083949870273822884),(7,119860593524871),(8,1148557009375502524),(9,119860593524883),(10,810728206269186100),(12,10920940888539839766533),(16,126033025614159698469126149),(29,1157563659410702432),(30,7261835529744121302002566739337220),(31,1157563659410718876),(32,69825498357791),(33,15435874401),(38,122060220211335),(43,70126220951332925597876375),(50,16979255381),(60,386578382959305066760764996040463898279953),(61,76775645027646455489609894),(68,1153060607929073883),(70,4686036006801745813524),(71,4169459609948582649888),(78,4503205020737253030085446568378502),(82,97019248719316160239206408),(84,62870046294216368882516103),(91,126450683093065),(92,6936696433976968110220),(94,100067639189659),(95,14363025563),(107,118209647952019),(116,14647106643980540108804),(118,8412679160296561352741),(120,71946858848762099119222165020403417128),(122,968354193227153521),(124,2535603292889062655211326757535792),(125,39461904714024042221186353470050882394204309463046),(134,7342659925882862485639),(136,139102583685172),(138,9187550532977523703905),(146,125351037247573),(147,51177630844841241789245522049671249926),(151,75566055071188231870718099),(153,126034796825896133352792132),(157,578519240697557083158538168222716399001638),(158,4280027460209356308509),(162,119860593524808),(163,614073270296354555387726503958),(166,1135028614817218715),(167,66800826099900788803485832),(175,968378385771675814),(176,9482761497890326970464),(178,262460819745340580137078677510),(179,34155881083294467783729181),(180,111225344864159682557190192),(181,11843318662559812943920),(183,571987392601571360),(205,9445881507354093740192),(206,118211594469559),(207,1945624866401976412),(208,1013429776952729733),(209,172881887584468717800025651669693069017118),(210,1139543212379906212),(211,124804368744580),(212,1013431426018992285),(220,1387164214124494893),(222,10773348923201055662084),(228,810742502202318980),(229,1026919682631073957),(232,382835108740333597),(235,1153061709319626942),(236,314473646274736963223181254703),(238,1008926177124515936),(239,262474118076930293647676858374),(241,1062975421309026341),(243,8523220018653901873302),(246,819750800968704134),(247,1035923583082487942),(248,1035927981128999046),(250,572025880273862760),(251,1022576255735541137062188507191),(253,5152356029419381379832756267360411),(254,71939646596776408078729384),(264,262470492295739760873408970758),(266,4280108551391263760425),(268,2150098843603384418180325745795078),(269,2150173131189928875084353894891550),(271,454903698095996969),(272,252559716987521837670137520149),(273,38388006967746290856157237),(274,102266259734690),(280,9335178533710866424028),(281,9445818464106941382829),(287,71635791567149200395419796),(292,108203214782563847118413862),(293,38388006936194704312893469),(295,628940642055373859503874424974),(300,549707643026093256057979797638),(306,68010231742057156204273716),(307,4416048466056957611287766147088211074752135209),(310,9335079443514820132892),(311,77078356133924276428062926),(317,980482362844958496335333695519),(320,8892168410377017901201),(330,3991994021428548795075370103158827757202644996),(337,837769598330101906),(339,169328347742228),(343,128150748948012475185659933),(344,38387564232378274579873840),(350,170427993604118),(354,1711436586065690677),(364,1950125712820551706),(369,1144046262788087982),(370,124258908332187),(375,77380587593326032837787810),(380,633901773564549401548034785352),(381,549700692145365843807275499662),(383,1148522919883980959),(385,1148522920622260386),(389,628940642055360348704992313486),(390,139650796011678),(391,139650795937950),(392,9445872513900143747292),(396,4612208498112744235040),(399,4259926916113732481060309594765293313277313060),(400,1491011),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,224307217989731),(410,14093884496544902553647),(411,31133566426180849974550569),(413,1148557009174143191),(415,15302492357),(416,13691822212),(417,15302434948),(419,32702415033070910310111986987623380248706257633324),(421,12027736550504854511622),(423,633900564343599897784934703156),(424,69823804943402543954854023),(426,117661570228358),(427,126457663250566),(429,77077913344508114605703313),(430,4686022490505305563183),(431,564544788650871282852390412329),(432,122060220588179),(433,881448370804924730888380129353),(434,11363649242107862130708),(437,15053020595190753755202),(439,923326993851793540),(441,932334193106534532),(443,986377388634980484),(444,8302034753246612160657),(446,1153060608667254963),(447,61147003104702867452716371966354128924),(448,139653412757623),(450,3969690555134157295794631275832246199942234148),(464,13577312602189103489072),(465,8744747577974843482260),(469,116010960257179),(470,1076430136238538784),(472,77380440019376191873212468),(474,7637744768020833730696),(475,118211594543254),(484,1157563659410702388),(485,999917325514866823),(488,67103316016394208050987140),(490,103915929854108),(492,79172421296209),(500,72544109497576526230200526),(503,14832672933),(505,257522057164172478927826354196),(508,1139530566855147724),(509,4685995463959604756500),(513,7748786737422446591978165595062350),(514,6715317451105015078933),(520,113945944440104513876451369),(521,1878069769794920477),(522,38388006981251041686077478),(523,14966907031),(539,1067476821644779680),(544,75260318307019119756279860),(545,117659824463924),(546,995397782834733202),(547,16710549556),(548,522447796901904404),(550,9408852908469007302810),(557,8781690632659889864870),(558,4353679326864830865430),(564,2515281263158786803703400460992540),(574,1720444884563533915),(576,1720444884227989583),(577,1035947775090065607),(580,9445746393866841620625),(583,1153060607929049303),(586,5192913421591465311509780840022068),(591,1396180759362314262),(600,9371954918370355814558),(603,4686035998005652791334),(604,2150098843603716459575852614696964),(618,208915598770268),(620,756685010740740136),(624,3969690555134157295794631275832247299990831150),(626,107598235323386772274356229),(627,107599010140684363212816420),(628,77078356174462170967818414),(638,9408884439714182652111),(640,51509978373950099838102712362364739590),(641,9445881515601102094555),(642,9187550532977523728510),(643,1616862093603905637),(671,1387155418031472669),(672,1753209),(673,13614165527149926449160),(679,631416523351564853400065794198),(682,419248647587069647715527696895909065539590),(685,1117020816129425449),(689,36574359997420315548655654),(691,21475172369),(692,572025879736934448),(693,1720444885033427047),(694,126457663250575),(697,279807395833728110513388732462),(698,4686022485557503197216),(700,1711436585461579821),(701,92368641335345),(704,13429734148748914294828),(705,886396201694690895436865437737),(706,307042076661112988414421516332),(711,77380587593335930254500013),(715,4807505549463016331527576549130372),(717,1080994217999442092),(718,1135039063399170220),(719,633901471333153050184327495884),(722,279808000370424893023302664236),(723,238051851051040),(728,13503521126143398363182),(729,2555860942180513008015369606545454),(739,77380661434356521609183406),(740,1144046262788145326),(741,1144045712428351662),(743,1148557008301646014),(746,445709195115306919975552450692),(754,122060220711091),(756,8191322731717166416004),(759,9445818464106941358256),(764,1071983720075411495),(770,89464348029142593159110664),(778,14647097636781151133702),(781,1130507972356915350),(800,139104932995303),(815,886458764233279465124794916902),(821,1017933926738911410),(822,1144052860663316666),(827,136905372786913),(828,7707625167042290613445145177653268),(829,14020088513050675208277),(830,9482765988851342614706),(839,626467786025566779028117192836),(840,210015244632158),(841,572017632124207136),(842,9482775003198496850098),(843,76775645027646455489872070),(849,9445881516150522241214),(863,1751936540138848260),(864,228701170302993),(865,1769950938648330244),(866,1787965337157812228),(867,2621601),(868,277331515939669825596911108140),(869,572025879736918064),(870,1842008532686258180),(871,35667481097686021503836201),(872,1769972931565568044),(873,15385147571205036220436),(874,16710795316),(875,3514653),(876,508966138500743216),(877,1026940575633997924),(878,11474343214599618478088),(879,1085497268072390820),(880,519972560685230351204675234093909852651551),(881,3481873),(883,139102583701558),(884,3252503),(885,15975402840918275301417),(886,860291444757594268),(887,309519165997544756919495245870),(888,657599221734236233),(889,2353026940507951205470604225749028),(890,2352987311010934225596850825756684),(891,262470492037476332793191841836),(892,11843354695754609778710),(893,72241841050081336164081814),(894,31435797800010367656861704),(895,3252517),(896,572025879736934441),(897,71335183677961894102401192),(898,549707644132933932576710770832),(899,38387859407305048609513501),(900,27649777705),(902,10957834409674621231145),(903,3449129),(904,15033098325),(905,2695465),(906,3547433),(907,1860053720273141786),(908,1878068118782623770),(909,1783483730447679532),(910,2531376),(911,1819512527466643500),(912,1842030525603495980),(913,14499618272979467206722),(914,549710363109187388973622886534),(916,2211017883516157902312198535028742),(917,3121461),(920,3547445),(921,4686035992507624710161),(923,3137847),(925,3547447),(926,9335137994716411764893),(927,14942340130748496445506),(928,1148541614467629239),(929,1026900988382969956),(934,1121523316177797284),(935,3547457),(936,314474552710761668426156384304),(937,113945944440104512735600681),(938,1148550411231879313),(939,1144032512986611838),(940,3318087),(941,3449161),(942,4686036006802551136309),(943,107598198429891477224464425),(944,1693419988264484965),(945,14610298737421724516418),(946,80273342496840),(947,80273342496852),(948,1134987379439861884),(949,80273342496881),(950,3416405),(951,77380661420841873899577478),(952,3481957),(953,3514709),(954,810733700538499093),(955,122060220711071),(957,1080944183911415920),(958,38387859416312250951458854),(959,67402300461510731793621030),(960,14905446623357811671084),(962,963850593599782998),(963,3837251552646789333009),(964,1026919676791791668),(965,819735405523927094),(966,3984960646211910934569),(967,3416421),(968,3449189),(969,1715937986401435752),(970,69521167673662054836912276),(972,31133566412661804285370376),(974,3449191),(975,3481959),(977,2621617),(978,1035908187637710950),(979,20871782441),(980,29059063849),(982,93095996004977809996292116),(984,1711437685778710636),(985,3209981195945246973981),(986,277332120402588641210264829996),(990,3481969),(991,1148555357825917087),(993,124826092412252981700476978),(994,125352446599209),(995,51177630859696522260652070950018383878),(996,1117012568181407864),(999,126451958226985),(1000,1153045214429700129),(1003,4612068853535994019869),(1004,563012082606710825),(1006,93393320049403090404974596),(1007,1711436586065731685),(1009,292185285143130395668983988262),(1010,1927609366165757972),(1012,3137845),(1013,77380144857964065217847501),(1019,86871083065377),(1020,881448370657337264749968695332),(1026,16710795318),(1040,2854801669453024083705955741983362759338098719),(1043,616566985794377865346520776836),(1048,8892375605650516533455),(1049,531454996156563488),(1053,16912425077),(1063,8892344050210917433480),(1065,13691822245),(1067,1400686012485501032),(1069,126457864577158),(1070,633901773527669423099382169712),(1071,9335137996365679403184),(1072,616566683636723465278641782950),(1073,9445872500153832145056),(1075,314472437459597813035794096166),(1077,1153054010859307153),(1078,9445746397715266904224),(1079,77380587633869427754893521),(1081,123709488152735),(1082,572024230469492784),(1083,13872496543863466238055),(1084,531454996156514326),(1085,572025878461472816),(1086,309514329703691233527890755588),(1087,138554573168781),(1089,1148550411231920335),(1090,4353679326865971740694),(1094,1724947384947843173),(1102,119988322814690197361541124),(1109,544992733207896084),(1117,567044850418962585529831628948),(1122,122060489285767),(1123,545000433883349024),(1130,1013430327111729287),(1131,345756794957167076187641317284855417307184),(1137,13577366650332836864017),(1138,1387164214124494889),(1139,991319),(1140,15301812341),(1142,98966516703367),(1143,1135039063399170237),(1144,1035926876180766772),(1145,136905372737705),(1146,626467786025566779028117192839),(1147,13577312605488242360361),(1148,8855473082259450224692),(1150,1116972980930379896),(1152,1144039658134085701),(1153,1148557008301703387),(1154,36574359997423614150574097),(1161,21475762217),(1171,1711436585663037499),(1179,594279229125681128751108456592),(1187,572025880273813598),(1194,21475762221),(1200,7748766872050815147557787527864390),(1206,545000433883349040),(1208,108203399286036679835312166),(1210,1144046255204147305),(1212,96725503081951030055084069),(1219,21475090461),(1220,991329),(1221,16710697014),(1222,1720444885033467998),(1223,1720444885033271351),(1224,6383316631413488566420),(1225,2353039321721917269672125079879748),(1226,1148536116574019782),(1227,3383607),(1228,9408960997608909955229),(1229,3416445),(1230,8302016732799110881332),(1231,176480005750876),(1232,131401304367238),(1233,4612194984565083021344),(1234,1153061708313116883),(1235,544759509646406076895413289100),(1236,15385147571205036220452),(1237,4464643554372395196445),(1238,1148557009912430812),(1239,140202162667679),(1240,3383679),(1241,3137917),(1242,136895707914294),(1243,71334740735372763992096820),(1244,1067421288924741716),(1245,126035128903316607137652777),(1246,3121473),(1247,175924612161553),(1248,1148557009912299708),(1249,8053489704),(1250,140204713124072),(1251,247724370334842902),(1252,1616862093402620014),(1253,3726481021160592318496),(1254,20737032224),(1255,238717170945884180),(1256,1013428127752511638),(1257,1153061709319864508),(1258,3137857),(1259,102763159193687218027266068),(1260,2629943),(1261,15301640289),(1262,85769960357916),(1263,1139531116677685405),(1264,1391681012522451036),(1265,9445872508951536042172),(1266,1144039658134380649),(1267,1026907584580100126),(1268,125352446664809),(1269,9445872513899069612189),(1270,81919253839900),(1271,3416373),(1272,9445872508950931939516),(1273,9445872508949925167261),(1274,8053653544),(1275,14020088513050675159069),(1276,25703088160),(1277,3449209),(1278,3088705),(1279,1026920778719633462),(1280,4464643554372395335712),(1281,139652339056725),(1282,3383655),(1283,623968932592828121845743394864),(1284,876598),(1285,1139534415481462938),(1286,9445872500154973159629),(1287,9371959419221404950654),(1288,1153045213624926301),(1289,1153061707440586911),(1290,123153356161064),(1291,37783433390979284707082260),(1292,4169419053360532946964),(1293,3407904),(1294,522446697188818964),(1295,16912449633),(1296,522446697188851744),(1297,12080390196),(1298,12214607926),(1299,38388007008286937195577438),(1300,17614319690372888063741565640026431525),(1301,120410952949910),(1302,92365486891048),(1303,562979093835186208),(1304,11275083816),(1305,572025879938170912),(1306,115460976102887664131235934),(1307,113260906135695),(1308,1657456612388724777),(1309,794711),(1310,37783433390979284707196964),(1311,4685909874126006566941),(1312,13540387581146570522690),(1313,2271904730338006202848682145497134),(1314,1153061709319880926),(1315,4686022485557503213606),(1316,139650191532151),(1317,131956697145449),(1318,76171182117838041390874820),(1319,1139514621721690274),(1320,8560329705973257527431),(1322,1387172460595945508),(1323,114861087508177387602190381),(1324,1396185707164614694),(1325,9335097462319832735908),(1326,9408965504507206557855),(1327,1396180759362314278),(1328,1396185707164639270),(1329,1139514621251829917),(1330,1139534965237235890),(1331,107598124629397786098835497),(1332,8855464076159572877366),(1333,1711436585461653555),(1334,1148555905367113890),(1335,563017031416119328),(1336,4612235516959112167456),(1337,1387137825308483604),(1338,1026920776303419446),(1339,114852565098911131373248581),(1340,4807223265279966923562076994928678),(1341,1144046262788145325),(1342,114861087508179586827198532),(1343,131956697014313),(1344,851279847053607069),(1345,139652339056761),(1346,9482747975546707083364),(1347,131406069620886),(1348,125357010518181),(1349,1391682107537244198),(1350,8117414157133615865989),(1351,9335097462319832473764),(1352,9150242665829321703544),(1353,1720444884227964975),(1354,3481897),(1355,1396163716931960863),(1356,1040455223410835663),(1357,208915598762037),(1358,62870636653085369849487502),(1359,257522661737762750684671057940),(1360,1139532208202645532),(1361,72845455256526777146785932),(1362,936835043887792261),(1363,125352446599252),(1364,9445872513899338244253),(1365,138555176222760),(1366,14020088513050473963612),(1367,623988277361513036796581281932),(1368,113260906021007),(1369,67101286662874168734933134),(1370,8302025743298712887456),(1371,9445746393866908729503),(1372,1121523316177813670),(1373,631419243840446821342454792354),(1374,3121509),(1375,175925081907217),(1376,123709756727494),(1377,633901470742785174533660311708),(1378,108202661339699891323461673),(1379,123709756727446),(1380,98967322140813),(1381,2393604140929220610521119093817382),(1382,15200626083974682902576),(1383,1022575349041176426090307477557),(1384,9445818456958974943392),(1385,9445818456958303469725),(1387,9445746396066401747101),(1388,9187564039927511089359),(1389,963869282008637492),(1390,309521885896220996390659399721),(1391,139646433239125),(1392,1080990362929848404),(1393,1044962122310688903),(1394,17046683745),(1395,8301958157414907936913),(1396,2576175539736601708340870654853168),(1397,1148541614467629206),(1398,1080989266169765993),(1399,9372026932528314458153),(1400,8855256897381701705751),(1401,131951059410985),(1402,4612172453919945277469),(1403,1148541614467727510),(1404,11363716796102272720937),(1405,138553766912117),(1406,72846082459336082153635976),(1407,66497856797758229383905413),(1408,1720444884832100455),(1409,1116971880478548009),(1410,1711437685778710620),(1411,9298239956233342033961),(1412,8855464055267173736489),(1413,515045322442606940473976209541),(1414,1720444885033468014),(1415,77380661380303427791585442),(1416,131949516365865),(1417,1130533264211607716),(1418,1135032458745126981),(1419,1720444884832165982),(1420,1720444884831944759),(1421,9445818456959444811983),(1422,9482765964655509372982),(1423,1135032458745421929),(1424,115461677079144870290833479),(1425,1720444882952609847),(1426,6493974569610130817105),(1427,7047444454062500708488),(1428,1153045214430617760),(1429,175929444081696),(1430,4237560836368527143661732561939059442133909510),(1431,13208440776058035019846),(1432,7932901679850289528979),(1433,968373436358566035),(1434,77077913376038260135559344),(1435,1117018059497611305),(1436,463926290647785513),(1437,8117414157133615906949),(1438,9445881522749269713084),(1439,1396183512369258534),(1440,1144034165945630846),(1441,126458266828947),(1442,208924121661547),(1443,1711437685778686053),(1444,968387732626989206),(1445,1711436585662906427),(1446,14093884496544902029359),(1447,1085497268072390852),(1448,981897982156128310),(1449,1148557009375576286),(1450,93997782959226897801060393),(1451,8855473075661977755750),(1452,31434764750810444789424145),(1453,1148557009912447198),(1454,9298163434072474353694),(1455,77380587633858430155210914),(1457,107598678076773038438522948),(1458,8228216230858358964254),(1459,14020088513050675290157),(1460,108312969494662),(1461,76473265944715673285705885),(1462,9335178530961348853917),(1463,7932955736241568268447),(1464,118207567093831),(1465,1720444884563640379),(1466,1148557009375469775),(1467,1044961022799282325),(1468,2271899778577775274351287710793772),(1469,981902380337037398),(1470,3837138962656239288328),(1471,1135026966690889852),(1472,1035947774888738918),(1474,13208364209366676987945),(1475,122060219670551),(1476,9445872508951535780027),(1477,2941239),(1479,1720444884832075831),(1480,1004420922860011550),(1482,140204444623079),(1483,140204444623080),(1484,1153061708313157854),(1485,1148557009912176828),(1486,6161680921371267563528),(1487,1148557009912316094),(1488,981897982156111924),(1489,70126220933327874010955926),(1490,9297978721614351212598),(1491,1040449725516660871),(1492,108202698242201285109932073),(1493,1080983771162443888),(1495,25568870432),(1496,70126220951332925597876358),(1497,572017632325533727),(1498,31435871586983913246162952),(1499,77380661420845722727334094),(1501,170434436194342),(1502,8523395679379461947524),(1503,66498484090639526938181777),(1504,572023680915013664),(1505,1396172513025081391),(1506,7674638256168252850309),(1507,140202431144134),(1508,9408961004756541432034),(1509,981886983952621719),(1510,129661574212671980068962324),(1511,123709488251039),(1512,8892375604549394137252),(1513,77380144830940816776732848),(1514,6198808617041080418325),(1515,122060220809399),(1516,8781695141208057848015),(1517,131404995559591),(1518,4464634540572782354461),(1519,1720444884228038750),(1520,126455112474729),(1521,1720444884563509307),(1523,8892375604550803300525),(1524,756691059061342248),(1525,1044961022799061125),(1526,1121526065091354820),(1527,1121527164602982497),(1528,981897982156013608),(1529,1126026915805282482),(1530,72845344589573134576918664),(1531,8117414155483744403489),(1533,131956831363177),(1534,9408852905719624155286),(1535,4686036008453026349085),(1536,67),(1537,9445881521099398504670),(1538,4462669916623847844076646281920645),(1539,1080956277666685031),(1542,196266382622740),(1543,572024230804963360),(1544,572025878327500832),(1545,531454995955187734),(1546,1396172513025105961),(1547,140204444549345),(1548,549711269803552101045015560334),(1549,140754200355045),(1550,136905372795105),(1551,122060220809351),(1552,59243416400319521383055493),(1553,122060220784775),(1554,999917328669073543),(1555,175928370397215),(1556,75264192600716641195188359),(1557,9335137996365948010660),(1558,1153045214564941981),(1560,77380587629366377950445736),(1561,21475631133),(1562,1616862088905768998),(1563,38387896242240903784579113),(1564,1387177408398270484),(1565,138003609215111),(1566,1387172460595945492),(1567,8892344075504718553248),(1569,9445881507354093740240),(1570,77380144857966262831538351),(1571,123709488226439),(1573,8302034746649542385821),(1574,13577312605488242302993),(1575,8486502191235264528518),(1576,11437661434118532382758),(1578,122060489285782),(1579,53175367100786874325550383670960996358),(1580,10920940906132227260433),(1581,9408663734191356371094),(1582,16913186940),(1583,119860593524820),(1584,76473745654667421699965096),(1585,13134545706772720951337),(1586,9408979012007554154656),(1587,77380587552798587014054061),(1588,123705862881296),(1590,16643981409),(1591,981889732597473426),(1592,8560329705973995921606),(1593,9371648620262064889941),(1594,131956831232041),(1595,4503234731599910820776388678795406),(1596,122060220711095),(1597,15385147558008279416877),(1598,5172633491494854327299237135769750),(1599,138551150149807),(1600,77380144799411770892746909),(1601,13872514559911377379369),(1603,13577312602188096593959),(1604,139104932921569),(1605,531454996156645398),(1606,571987392802979862),(1607,11363716826888799666221),(1608,1040455223410417811),(1609,76473450434700800018735264),(1610,77380587593326032367927453),(1611,139104932995304),(1612,9150598491985956544632),(1613,1157562001754292308),(1614,1116979029250982008),(1616,252559716987521837668862312452),(1617,2031713),(1618,9150598490336890331256),(1619,9445818456959310102673),(1620,9335137992517052792977),(1621,92367097700392),(1622,262463237744553761983627837444),(1624,4612194980716792250385),(1625,136347495620693),(1626,16643711061),(1629,3023169),(1630,1044962122310926447),(1631,21103786620224270886010820349346758660),(1632,1013431426018943123),(1633,292185285143143914714203332649),(1634,98961885667380),(1635,720658413684662405),(1636,76171182117838041390874756),(1637,9445872500154972758173),(1638,633902378359604195426653110374),(1639,1148557008704381135),(1640,9335065932723052249140),(1641,940927521757234856729092988978),(1642,8782570590695868201094666157965318),(1643,2535563671855448907461402672087084),(1644,626467786025566779028117192851),(1645,9445818456959310471328),(1646,1400666216913584157),(1648,9335169517714511872120),(1650,136904633532470),(1651,9371756723147742289941),(1652,35667112162821040121487401),(1653,9187527987483609169974),(1654,67103463518288104782012566),(1655,93393799696300595745202212),(1656,4685995463959604625428),(1657,1153045214430625949),(1658,1387155418165714973),(1659,74959304481358209885454456),(1660,1396185707164639254),(1661,1387175209375014932),(1662,1711436585126035509),(1663,68010121075103512023670824),(1664,1391668913397735465),(1665,31132976049296351791751197),(1666,1148554809681158351),(1667,8486204891529061244949),(1668,8412526031313100775445),(1669,14027366532),(1670,126459139006569),(1672,1396198906136027189),(1673,1139547611097506017),(1674,8412526037910505988148),(1675,1157564208629399648),(1676,1139534415614607388),(1677,1387172460864380948),(1678,8302016732800721494100),(1679,4280153562098635743252),(1680,3099179116718851145732),(1681,72846082648514208632062006),(1682,454892702778392617),(1683,1387164214258737193),(1684,105015575683230),(1685,77380661420846272550281435),(1687,1616847795254632489),(1688,1080963974248079414),(1689,1044961022799651021),(1690,8412417925680925843484),(1691,1080949680596918300),(1692,1144040757646008425),(1693,2576165636820860997555479705477161),(1695,1013431976714698897),(1696,1026943868463816800),(1697,70126220951312032729301127),(1699,3099179117818564100100),(1700,31133566489232894025179177),(1701,85771571437601),(1702,30528955852337957577236509),(1703,454893802491346985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749243,get4 s2749243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c438c1111181 0x134442d841e94a7 0x21d256ac4971846 0x164c34089b70ca6) (w 0x21d64608cd11742 0x132408983af083d 0x2ed24dbc4971652 0x6643fe8b6180c6)) (q (w 0x22b445b8ad502ee 0x1b7256ac8bd04ea 0x12243fe82bd00c6 0x21d456a80e50226) (w 0x230413a8a53091e 0x154445e88ad069e 0x221c0ea864b0a2a 0x22dc16688a705a6))) (q (q (w 0x29621a7c6511836 0x18fc0ea85230492 0x192c4e142498b46 0x1cec3f7879d0492) (w 0x1ad4460856b0fe6 0x1ae445e86af1186 0xb344534249869e 0x21ea124c2490dbb)) (q (w 0x2aba43acbbd08f6 0x216042833d1176 0x2e84239887501b6 0x136c4608855158e) (w 0x21d60ca888704ea 0x21ee1b884731809 0xbc27688ef02ad 0x2e84526846d16d2)))) (q (q (q (w 0x3dc08780f510f6 0x2ec41a6887501fa 0x230c35c88bd1852 0xb3426d82d30d5e) (w 0xf240ca84470a8e 0xd3c35a8249116e 0x167410981fc90eb 0x2da41aa84ed0772)) (q (w 0x136c02b8059149a 0x11cc0424a4d800a 0x2e2042c4db149a 0x13b41c9887f11de) (w 0x5405d85d50e9a 0x15c0878059010a 0xb3426d82d30d72 0x22dc1e481950a8e))) (q (q (w 0x21d41a786b50492 0x136c35c8cc8810b 0x1ad412488b70a8e 0x84c43045d5869e) (w 0xe4c1aa870300b6 0x16e1b684db0a8e 0x1a5c02d859717d9 0x1abc35c85d506da)) (q (w 0x136c2a382d3069e 0x16e43a8249116e 0x16c06d8beb0239 0x136c1e48195010a) (w 0x1ad412488b70a8e 0x9d4365405b869e 0x9d436588c0810b 0x230c45e88870d6a))))) (q (q (q (q (w 0x305c33b82d30ca2 0xda2124c05b116a 0x36c08e434f8eb6 0xd561aa8bb08793) (w 0xefc2cbc25d0141 0x21ac036884f0bea 0x98413987fd07ce 0x27245c243bf8006)) (q (w 0x45c01b45d58c7e 0xe5c1cd84d3006f 0x8cc2f681cb0726 0x5f45b041178b3e) (w 0x72e1f387fd115a 0x45c1cb811b09a5 0xefc0e5859f0bda 0xb4c33783b1106e))) (q (q (w 0x111c2ea85a10a3a 0x230c32a864b1386 0x22d412488b7182e 0x175447c86b900b6) (w 0x22d432589c3088e 0x195412488b700b6 0x230208bcc171186 0xda08bc1171912)) (q (w 0xe6c1c684d30236 0x1a143408a890726 0x1ff41398574806f 0x13240bb819908f6) (w 0x194c32589c309a6 0x2e8401b86611186 0xb4c08889b7091e 0x1ad416688a700b6)))) (q (q (q (w 0x2c841b4411b9182 0x2df44d8875b039a 0x5f403187450e92 0x156457987fd137e) (w 0x46c1e283e1133a 0x270c28a88ad0f12 0x2f3c41b88af0c96 0x230c32181170c32)) (q (w 0x123c5d080370cc2 0x1ad41698111136e 0x230416688a700b6 0xd343cc88b6806f) (w 0x107c1398063068a 0x125c0cc81130ffa 0x6040318b9c8237 0x156457987fd08b6))) (q (q (w 0x2b4424483af0766 0x125c456811b09a2 0x334423a8111102e 0x229c16989c3006e) (w 0x192c46086b5059a 0x45c28a805b116a 0x26942b888d6806f 0xecc45e8af30832)) (q (w 0x2b4424483c5075e 0x145424b811b09a2 0x16c45a80370c5a 0x193c223864b1386) (w 0x1094457411b822e 0x113c08d81cb9162 0x8040ea88b68237 0x1d2445e870f0cee)))))) (q (q (q (q (q (w 0x9cc03183131962 0x22d40bb81990ffa 0x45c32589c30a2a 0x926223803700b6) (w 0x26fa1dfcbb5116d 0x22f42bac8e31976 0x18c0be83bf0a96 0xefe456851504e6)) (q (w 0x1406d887b04c9 0x22dc56288b084cb 0x1d1433b8a050eaa 0x22d44108313117a) (w 0xdc08b851500b6 0x2e822cfc81702f6 0xf9c24980b10732 0x98413a88bd10d6))) (q (q (w 0x5ec51988c30b3e 0x1ff40368265102e 0x20dc08d8249077e 0x270c223864f092a) (w 0xdc31681170c96 0x22b4227805b116a 0xae01580b08237 0x2ab2124c99f157d)) (q (w 0x99632a898f1366 0x205c23281771345 0x21445a4399832a 0x2b6a2cfc03700b6) (w 0x230c35784cd0932 0x46c45783990b3e 0x16c45a8571115a 0xb4c443459f806e)))) (q (q (q (w 0x3314457459f8b3e 0x205c0bb8bfe8beb 0x2e841f08cf309a6 0x17d445884970922) (w 0x22d401b862d115e 0x22f435c811b00b6 0x31e445847898b3e 0xefc13988a70e66)) (q (w 0x2b6443583570ffa 0xc02d88b50f12 0x45c2a5811b006e 0xec441b88f3110e) (w 0x1e262cf88bd0d72 0x179c5d086670d39 0x179e44184c907c2 0x6643fe83bf088d))) (q (q (w 0x124c5d083e109a6 0x1e2446188830bce 0x1ae41d88887106e 0x46c2cf88bd11e6) (w 0x16c45a8117006e 0x18c3cc86dc806f 0x152c45b88f1115a 0x23cc443805b116a)) (q (w 0x45e3fe8273182e 0x46e0cc899d09a5 0x230c24c8443115d 0x23043168440877f) (w 0x17d4458849719a2 0x11ec02d88b5089e 0x5ec5194441877e 0x1954446898e8887))))) (q (q (q (q (w 0xefc23d805b116a 0x664653459f888e 0x263c4ea89be8bcf 0x23cc44383bf08f6) (w 0x179c3fe83b1106e 0x11042cf88bd0d72 0x8ec043459f8dba 0x16341ce8cf30d12)) (q (w 0x125c5d0834307c2 0xdc02d8111091e 0x167c46086b50bce 0x196c51440878882) (w 0x1e3c58c8be3063e 0x1d1c2d585a91362 0x5f44df86930e8a 0x46c41b837b0ffa))) (q (q (w 0x123c24b849b1742 0x14bc45781110c66 0x190c04388bd04ea 0x1ad416688a71386) (w 0xefc220859f1182 0x192c45c88a908f6 0x106a043c05b116a 0x44443786190226)) (q (w 0x21c26484cd00b6 0x15c423282488237 0x205c13c811b1182 0x13340cc81950ffa) (w 0x22f4043805b116a 0xecc34e411b915e 0x2ba45d086531186 0xf141c5846d01f2)))) (q (q (q (w 0xe6413a84d11042 0x125441b89c30a5e 0x21c32588c10ae2 0x22d44578633117a) (w 0x8ee08d844f00b6 0x156400a83f71531 0x4441698c230ca2 0x16c08d823b19a2)) (q (w 0x52088c087006e 0x21ac08b401581ee 0x4444798887010e 0x230c3998870822f) (w 0xec441b840b022e 0x21c43587fd04e6 0x45e08888f3110e 0x1c2c20f89971775))) (q (q (w 0x7543cc8201068a 0x34540318677116e 0x9cc08b88b1115a 0x21ac44387fd088e) (w 0x16c45a811111e6 0x3fc00a4111810e 0x22dc2838b2e802b 0x5420f8bbd068a)) (q (w 0x1ad446081cb10aa 0x1ae445e86af1186 0x22d401b80870222 0x144a00ac8ad00b6) (w 0x2cfc2ea40379732 0x1e8439d81d50c86 0x754433405b970a 0x17a2043c5230c7e))))))) (q (q (q (q (q (q (w 0x40e5de81070206 0x41e39d879d0cbd 0x5651180151165 0x305a088c85b0831) (w 0xa5c25c41178aa2 0x72e2b787028237 0x1a343f981070fdd 0x2fc0fd41078c86)) (q (w 0x188c225866c817f 0xa8406041fb85ca 0x8ee2c48b4e8183 0x9265e388c506ad) (w 0x165a150c1090841 0x10c4456431f8782 0xec64d289948733 0x2eda1dfc3b3075e))) (q (q (w 0x110660d86510aa2 0x2582225c0fd18a9 0x12562d18a051362 0x189431c87931609) (w 0x165e2d284fa8a0f 0x12c2137c49904dd 0x12a45a944b186da 0x1514418459f8b76)) (q (w 0x2a603380a88b77 0x238c2b881330f71 0x2f02099c62d0a36 0x18943d845d582f6) (w 0x2d7c12d8a448bd3 0x132a2fac6610d42 0x18245654689832e 0x1b7632385a3020e)))) (q (q (q (w 0x2ac05781930115 0x1e3c4cd8a7c8117 0x1e2612d85c88e67 0x65400280db10f5) (w 0xbc1ca83408f27 0x8042d085f88f3b 0x1dea2fcc27511ee 0xd4c528476b8ed6)) (q (w 0x1e8621889148ef7 0x323d8c3f514c9 0x360e38009067a 0x1fbe0e3833d09e1) (w 0x1daa3fec431111d 0x224a06cc0d901c2 0x24ea40bc89100ca 0x2fb2410c92b00ca))) (q (q (w 0x2b3a1cac39b072a 0x1c8c3688323064a 0xe1c11585b10f5e 0xea421d82450ba6) (w 0x193458282c5168a 0x1f9c58b868d062a 0x1cc44d887470f9a 0x19bc31c872713de)) (q (w 0x290a191c6550c4a 0x9142e883a90876 0x18e418a8b170d1a 0x1f2c4d887d50e9e) (w 0xb141c3866f168a 0x266c3128b050caa 0x9cc55f42458f9a 0x2d3c1f781a4864b))))) (q (q (q (q (w 0x215c52c439b8b0e 0xfbe31c860d0bf6 0x19cc20183871481 0x195431c86250a0e) (w 0x1d3c32a86750876 0x26c43e6899b0faa 0x189431c864d0f96 0x100e0fa89470752)) (q (w 0xd6a282c5470a09 0x2b1c0d0435b832e 0xc5411586728343 0x174624884d08b63) (w 0x1c8e18a89bd1609 0x240a3d7cc0716ad 0x129422548318926 0x12960c98a8c8897))) (q (q (w 0x235241bc631124d 0x190c5b9485587ea 0xefe25483be90af 0xd8a111c75d0445) (w 0x12bc2a743638c66 0x153e31987f8895f 0x21ea3aec63115f1 0x12a41d847f9800a)) (q (w 0x1ed62b087b48763 0x158a01ec2910079 0x18f437c45638c76 0x218626d88608df3) (w 0x2a7a433c6311351 0x18fc24a48718a3a 0x21d63238cc2892b 0xbe243dc64719d1)))) (q (q (q (w 0x18b44dd42f98d6e 0x1bce28e86f2910f 0x1e23cac3b70f29 0x14ec133407982f2) (w 0x1406600850084cf 0x3c22aac6310aa9 0x149446940f18c92 0x8d40ab488d9192)) (q (w 0x2aba11acac9155e 0x7f21d1c87f0746 0x229e2f8850d049a 0x22a635886671a55) (w 0xc0a458c303161d 0x137c3e14303800e 0x29b4126850c89bf 0xf6c1e1424d8c2e))) (q (q (w 0x206c29288248787 0x20f429b88469167 0x22e6004876a916b 0x1e2a095c12b0252) (w 0x676194832b033a 0x22f632b843b0ce9 0x24cc461c0651241 0x11d4178815691ab)) (q (w 0xf741f1814491af 0x23be2368c2c828b 0x3192456c2d11159 0x126460f48f18932) (w 0x6fc68588a691f3 0x2d3c36f84db038e 0x154460e48a78a8a 0x126c4368ab69207)))))) (q (q (q (q (q (w 0x25743a8895a90db 0x2e0243ac8751612 0x194491492787c6 0x2676218890e92c3) (w 0x2b5c4cfc6b512ca 0x26a60cb8065126a 0x134a493c3dd124d 0x11d44d48927133e)) (q (w 0x125c2654927832e 0x249c491499f87ba 0x25864b08934924f 0x22dc13c863707f5) (w 0x218c1f082f112c6 0x23c45c0847b12d2 0x6542698b29099a 0x249c40484750186))) (q (q (w 0x248c4b086b5091e 0x54c05d8b42916f 0x2ee24d84c3134e 0x2ec493cc3b189d) (w 0xe341c786810c32 0xdb435a848f08ea 0x1ad423a8cf28177 0x2ec4db8b809353)) (q (w 0x1ad424784751352 0x249a05dc8b712c2 0x248a45bc61906da 0x2594493c90f0862) (w 0xb4400a40bb8176 0x48411484b89353 0x50c37a89cf057a 0x5ec16b89970dae)))) (q (q (q (w 0x6d418487270e5e 0x23fc4b98aab0a7e 0x212c31b82910576 0x256c00b882d019e) (w 0x1a84220837704b6 0x199c07280f70d3a 0x112c4778c55118a 0x113c1c583bf16fe)) (q (w 0x1abc44084cd09a2 0x25f2090c92d0932 0x9cc13c88a311e6 0x14fc4f787470626) (w 0x6540cc882d101e 0xa44496812102ee 0x8a61df84d08243 0x484220c2cd11b9))) (q (q (w 0xe2c26841219352 0xa440e846f5899a 0x13440bb882d1352 0x4f441641d191ba) (w 0x4f61488177032a 0x2462440c17b19e1 0x12543a24973884a 0x26ee1488a1c9367)) (q (w 0x2e3a302c5350c09 0x24f24e4c50d0b42 0x24b40908a2392e6 0x2adc1d78b7e8243) (w 0x63c439844b10da 0x183c5e64a4198ba 0x65425f81d0949b 0x22020e8c92d059a))))) (q (q (q (q (w 0x2dfc239882d019e 0x13442e8847b092e 0x212c090898503a2 0x24b431b8c5d1482) (w 0x1b020e8c2d11182 0x66429f880f13de 0x33cc269882d02ee 0x23741488aab03a2)) (q (w 0x24b416888c1059a 0x12fe31b813c83a3 0x1c3c2e8c60512b5 0xc6c4b387491836) (w 0x203c043817d00c6 0xf841f1897d160e 0x11ec2488b7f1232 0x2aac4db84bf099a))) (q (q (w 0xb3446e82d11182 0x29044258121130a 0x12fe0e8892d18ba 0x3944168cdd0581) (w 0x1b061488c5515ae 0x107c0be80e51109 0xf741d78b07101e 0x13143608b7f07b6)) (q (w 0x74425f84bb0716 0x190c1488c5d125a 0xb3416888dd1182 0x4844c28a411096) (w 0x276467c41219556 0x212c07288dd137e 0x203c439841f18f2 0x32320e8c3dd075e)))) (q (q (q (w 0x2fb42e844bb81ca 0x2ed43a489670e1e 0x203c031817d137e 0x10dc1f183890a76) (w 0x12ec5638b7f1232 0x744263816104ea 0x12d435789850982 0xda225dcaab0242)) (q (w 0x256c58a86050e26 0x193c40784eb00c6 0x10dc1f183890a76 0xd145bf861d1232) (w 0x3f4439844b13a2 0x2aac25a816104ea 0x48426384c1078a 0x212c25d8440897f))) (q (q (w 0x261455581d1097e 0x288c09084c10d5e 0x40451141d19352 0x12ec64688dc8977) (w 0x1abc4c280e51352 0x12d4090816104ea 0x19b45f944bb9556 0xe7416e80bd0686)) (q (w 0x1d40418ae702ae 0x281c4b380d50746 0x2dfc23d84bd010e 0x1da41fb83b70836) (w 0x2aac13a86b903e6 0x4f415d82a503a2 0x4840b086af130a 0x12ec5638637096a)))))))) (q (q (q (q (q (q (q (w 0x1c3c3de85f8897f 0x21c3a4874b12ce 0x26fc1eb861d0a76 0x203c20e891908f6) (w 0x17c0338051009a 0x13161a68966809b 0x2dfc25e8bb5083e 0x1fe44d3817d0a76)) (q (w 0x8c01d880f1232 0x12fc002806d004a 0x2aac13a805f009a 0x5843578985027a) (w 0x2b1c31b84b50242 0x2e9a026c84b0976 0x4ea25ecc290c3a 0x190c13a86dd0ade))) (q (q (w 0x4ee29185a303aa 0x305443d873912b6 0x36c3b484bd12ce 0x47401d864f01aa) (w 0x261409e84bb1556 0x12d409081610d5e 0x21d426244bd8c6e 0x1c942778c4b0256)) (q (w 0x9c29d803b0c9e 0x12fc48c806d0052 0x274424d80510c3a 0x23fc25e804d10e6) (w 0x12ec0e886b91556 0x4840b086af027a 0x110462e8637096a 0x2462026c92d1352)))) (q (q (q (w 0x4ae49681218862 0x4f639d874f12f1 0x2ec41b680031991 0x1f720b0c4db0d2e) (w 0x9cc5be41d18672 0x199c25386a08673 0x12f621489188977 0x12fe07f80f70ed1)) (q (w 0x19342ff85fd0fc5 0x13160ea863d0ea6 0x2532263c1771401 0x4ac4c0804d143e) (w 0x3dc1fb8af68ba3 0x19344fe89be8bf3 0x9e455f45fd8c7a 0xe661cc88ae8bff))) (q (q (w 0x561cc8015117d 0xa021ccc2971825 0x11943914281850e 0x193c3b746058c5e) (w 0x9ac5d78b668cdb 0x15445cb46a18c5a 0x1b760408aa28d83 0x1c3e1a6849718f1)) (q (w 0x1572389c0db198d 0x1c8e27584f10382 0x149c3a98b870579 0x1dbe3ea873b03aa) (w 0x1f8e31e817d1209 0x40c16a80710791 0x31c65643c981fa 0x15b61dd856c818f))))) (q (q (q (q (w 0xaaa416c0cf19f5 0x21d60678291139a 0x2dea1c1c38314ed 0x41a440c493093a) (w 0x2f9a1f7c1d507de 0x1c62442c4db0a8a 0x283232ec65d052e 0x3ac69048af8d6e)) (q (w 0x304c45fc01d01ce 0x47403982d49183 0x2416218890c91ff 0x4f6398813d14a9) (w 0x2b1a4bccba70ed5 0xa6408d49cd81ee 0x274625185028237 0xa441b281d110e1))) (q (q (w 0x18c432a8a2683a3 0x27f62518c5490e3 0x18ac416846513c1 0x42c082876a905b) (w 0x42e24c88b0820b 0x8b62f4822d054d 0x17a622b845f1039 0x172460e842d119d)) (q (w 0xdb40878bbd0d32 0x8e40fe84eb0682 0x2ddc01881c90426 0x21642a384db1192) (w 0x8fa1a0c8cb1836 0x8f64c884ed047a 0x233c46684231195 0x7f41718160847f)))) (q (q (q (w 0x1abc35c854709b6 0x2fc0aa44239836 0xdc41cb84370966 0x1c0c43f859d06da) (w 0x654211821318fe 0x12d435c86af0076 0x306c2a384db047e 0xa9422340bf85a6)) (q (w 0x233a05fc0bf02ab 0x136c35c85e3022a 0xa8c34a423f8a8e 0x84c10b81fd0b92) (w 0xfd411f859d02aa 0x1d34276839316a2 0x2ec41a680051836 0xb4c26d85470006))) (q (q (w 0x219c3dc4423817e 0x233c13a845702d2 0x6ac46588dd10c2 0x8fc46c853b002a) (w 0x108c0e381c50e06 0x168446488891836 0x151c0018bb117b6 0x1762259c2d309b6)) (q (w 0x1ffc13b80630a86 0x12cc128825d0156 0xb401381ab0b42 0x222446c853b0ade) (w 0x8fc2ce838d1192 0xb4c0e287031836 0x108c0e384db0a8e 0x29c45fb803a84ef)))))) (q (q (q (q (q (w 0x141432a8c7f04ea 0xe5c13b811503fa 0x15bc11f88d90b3a 0xc401680150e06) (w 0x136c21181c7038a 0xb4c4448c1b0a8e 0x26f416241c591ba 0xa940e5823f862a)) (q (w 0x1ae446c8275088e 0x141446782130caa 0x151c26d811503fa 0xb4c46e88891836) (w 0x65466083a2822b 0x1e2c109803b0e06 0xd341a982e3096a 0x151c26d81610d7a))) (q (q (w 0xd0408a81c51836 0x233a05fc2d3017e 0x151c60b8115944a 0x7140aa80be838b) (w 0x1ae408a40bf8b9a 0x2fe60d80bf11b2 0x306c0aac6b50229 0xa8c3d840bf817e)) (q (w 0x17241098702838b 0x7f61cd8c308397 0x1c0a0b5c16b0639 0xb3405f42778b3a) (w 0xd062538cec817f 0x221cbc6b5091d 0x84c17143a3867a 0x129e026894c8847)))) (q (q (q (w 0xec62df834d0761 0x11c4259c3e309a5 0x150e0cc848916a2 0x1ffc031870d0405) (w 0x4540da83970a86 0x14bc32788c914ea 0x1f6446e82751196 0x111c169888911b2)) (q (w 0x194208ac0bf11a2 0x1f6446e811502aa 0x23641698889088e 0x15a08ac0bf11a2) (w 0x125c54c841f0c3a 0x4544664155869a 0x25cc3ec8446822b 0x2344465811500ca))) (q (q (w 0xb4c44488d9017e 0x456212888e817f 0x5ec3eb42039126 0x4240d084ca8a87) (w 0x1f6441141a18936 0x1c3624d8cca8d2b 0x207a3dcc3e317e1 0x245242cc81d00ca)) (q (w 0x25e2430c9490852 0x10b44944105820a 0x245243fc94910cf 0xa4c69248b1885a) (w 0x2646216890892f3 0x11140a849e1923a 0x2fe16680be9403 0x22503c2cd119d))))) (q (q (q (q (w 0x2c12506c47308da 0x29345334a238e56 0xabc15387710e5e 0xabe23281b5019e) (w 0x2fe5038677017d 0x289e1f0847319e5 0x144205fca25017d 0x2fa288c5b7069a)) (q (w 0x289c5a040bf859a 0x152c35c815515ae 0x253c273819512fe 0xaec396842d0ee2) (w 0x23945018333017e 0xccc0da82af105e 0x18dc148891b0a6a 0x16720aac0bf03e6))) (q (q (w 0xe4c2f181610846 0xaa40d5874d09da 0x18dc14882bb1836 0x136c33780bf03e6) (w 0x5544ae85050a8e 0x240c216894e8847 0x139e0aa895d1236 0x2bbc40883d70bb5)) (q (w 0x1d340e480270156 0xe542b78393071a 0x94412e82770e06 0x584171853b0426) (w 0x1cb43de84e712fe 0x151c28285a10846 0x19bc0aa895d09b6 0xa9448d80bf0576)))) (q (q (q (w 0x140e2415583e6 0x1c0c2c9868f1682 0x136c109821d0b86 0x2ec41b688f4800b) (w 0x58626d82e30b92 0x140b086b303f9 0x2fc15d85470a0a 0x18c37e40059406)) (q (w 0x11d46798a0f1022 0x58635a83970a6a 0x10240cc8a0f1421 0x183c03187731022) (w 0x14fc1f986fd0e5e 0x1ad40b0882f19ce 0x9d4216894f072e 0x14d40da864112fe))) (q (q (w 0x2614002895d1202 0x246c50181f302aa 0x18dc05f8291054a 0x1416988a4800b) (w 0x19c19540059352 0x24ba0aac11d0e26 0x12b40814005800a 0x7344d889c882c3)) (q (w 0x195458284150fb6 0x14020fec44f038b 0x29841568251808a 0x190c39d873119f2) (w 0x9de3f986370522 0x1f9c39d825119f1 0x190c25b8041160a 0x94415f42ad8c6e))))))) (q (q (q (q (q (q (w 0x5fc128c2910582 0xb8e3a7873b062e 0x298407281cd1745 0x3fc3b5439399f2) (w 0xb0408d82bc872b 0x138208dc2bb0642 0x182432d85ab0b52 0xc8458c86911646)) (q (w 0x1e3c3a289b10576 0x32ec47143f38e8e 0x19441f44238bfe 0x211c42087d9094e) (w 0x12642508843106a 0xc38989a089c3 0x139e07e816102ea 0x2502280c17b1395))) (q (q (w 0x2e544a482751a4a 0xb4400a8291112a 0x14ec2ec459d817e 0x6ac276890b0ade) (w 0x1d2c4f787bd0552 0x129c18a86310e8e 0x151c28289c50b42 0x54148859d09b6)) (q (w 0x2e544a4827505a2 0xb4c34580bf112a 0x1b2c60d89408a0b 0x22542e682750d7a) (w 0x1414002866f05a6 0x98c69285808b3b 0x1cfc52187ab041a 0x1a3421d83870752)))) (q (q (q (w 0x2c14339820d931e 0x18c409e87e70fe6 0x13d416880150522 0x22544a282bb0642) (w 0x195405f864305a6 0x16062ce8505000a 0x16760728cf91351 0xe8c0ee859317d9)) (q (w 0x16741a68c55177a 0x2fc16880150726 0x32f434841dd8a8e 0x2984206859d839a) (w 0x2fc1688015191a 0x10362a384db000a 0x5423d859d14c1 0x103449882d103ba))) (q (q (w 0x265c00284db0a8e 0x9d418a87451362 0x2fc44a86411292 0x250469389a883bb) (w 0xc543a389ef03ba 0x19044a48275017e 0x14142c084a7112a 0x13220eec00705a6)) (q (w 0x1864004847110de 0x2ef420f841b069a 0x27bc29f8828881b 0x133439a892908ea) (w 0x1034072811319f2 0x2bcc189440d8522 0x2bca20dc1770332 0x11c42698d2507c6))))) (q (q (q (q (w 0x1606594885c8a0b 0x19449c84970819 0x16042358bab1252 0x10364ab82910a0a) (w 0x6d420681771441 0xa4444f89570c6a 0x248429f8822881b 0x224429f88148a0b)) (q (w 0x1d1c4f785051a9e 0x6640ca857b0636 0x2fc22c0c29102ee 0x5ec244883510da) (w 0x112450e83970af6 0xa4435a80cf102e 0xfcc2bd83148b3b 0x13345f8847b07c6))) (q (q (w 0x277423a8cf31652 0x205c199859d072e 0x223c44b86351122 0x1fca1f9c6b50c96) (w 0x21bc3298b19027a 0x190c26684d308f6 0x342422445c38c6e 0x170c23a8d250c6e)) (q (w 0x24822e1c2750522 0xfcc13a85c31a4a 0xb44002840d0b02 0x322428a8c1b0c82) (w 0x2fc35a89a90522 0x4c07a83f887e7 0x10362388009001e 0x216428087b31265)))) (q (q (q (w 0x664270857b102e 0x21bc24c84d319e6 0x306c320840d0bea 0x2fc35a89a90522) (w 0x13864188661199e 0x27bc26987470835 0x6d423882a910de 0x227c4ab8bab0c6a)) (q (w 0x333c330883109c2 0x306c4d4829107e6 0xfce05f86b50c82 0x2c145a2820d0589) (w 0x195409e87e70fe6 0xa4415d83210c86 0x10f438b420d8c62 0x10f61d487b51486))) (q (q (w 0xde2df83af006d 0x29fc48a854f1251 0x24e21d7c9570c06 0x138624c84a115e2) (w 0x24a449c84251229 0xdc5d58ac70a03 0x39427084d10dea 0xebc52f82c1039a)) (q (w 0x265c3b887470836 0x349c393872d13de 0xa4415d8957036a 0x8340028b950d5e) (w 0xb4c00383f3094e 0x306c0ee84f5017e 0x13d410680050d5e 0x7741f984a7017e)))))) (q (q (q (q (q (w 0x227a01bc2d3000e 0xb4c0ee80370cee 0xe561ca8bbc806f 0x224a01bc0371351) (w 0x74c59643af884a 0x263c5c78a610b52 0x2d42af899713de 0x1d143a387e70fe6)) (q (w 0x244c09e8c8d047e 0x190c15d832104ea 0x23431882910caa 0xec0ca823489c3) (w 0x136c2a38c1b09da 0x2d1c2b7844f112e 0x18c432a82c50cea 0xee25382d1002a))) (q (q (w 0x298415483350441 0x1cec39889b119f2 0x138401d87e70fb6 0xa44318808d0186) (w 0x190c32a82d1002a 0x2fc15d832109ea 0x7741f984a7006e 0x224201dc2d3000e)) (q (w 0x133426c8a0d17aa 0x12642fc83cb0912 0x3c415588930186 0x15ec13481770e62) (w 0x1f7c11f8a6f0fce 0x18c414882bb0642 0x11410c40f18ae2 0xb0415482ab04d2)))) (q (q (q (w 0x1cc418a895514be 0xaec190874f0e76 0x1ee210cc6310522 0x13342698b290926) (w 0x238c44742218332 0x33f422782210ff6 0x196410c87c10fce 0x225c2b880f10c02)) (q (w 0x5460d84f51136 0x3c605f86af05a2 0x297c16080b50971 0xaec19086010cb2) (w 0xffc06942198522 0x1c6437281f7027e 0x1b3425c86bf065a 0x297c16081d3016a))) (q (q (w 0x6cc10c82bb0642 0x1d7431882ab0552 0x34e4cb829113de 0x126426681950a09) (w 0x113c06986491266 0xaac0d982190cea 0x27bc4cd875d0552 0x1d143a38953132e)) (q (w 0x18c407889130fb2 0x306c16880150522 0xdc01d80050d5e 0x2fc27a83f3094e) (w 0xde0ee82d3000e 0xee1ca80f71779 0x20fa069c0fd1691 0x4fe41e80f1885a))))) (q (q (q (q (w 0x120eec0090d1d 0x63405441f7972a 0x27bc0d58a548153 0xc742b7874709da) (w 0x8862bd83d90bba 0xda11aca3b006d 0x2c2a11ac23513c2 0x1a641f4803b0006)) (q (w 0x306c35e8d050b82 0x210c26d854717de 0x1fdc16880150fb2 0xb4c42388351026) (w 0x8d43378007096a 0x225a11fc0370306 0x306c270832d8ae2 0x1435e864310e2))) (q (q (w 0x12d401d816108f6 0x2fc1698007006e 0x1a521cac2350cde 0x205401980310e9a) (w 0xb4c0368713023a 0xce01b818302ee 0x47401480270e99 0x352c3ec80db100e)) (q (w 0x3f41ca80330ff6 0x6140bb823505a6 0xa61688015006e 0x14168820d0029) (w 0x202c07e871302c2 0x8fc014889f1052 0x13d40bb8183030a 0x1c01b82d3017e)))) (q (q (q (w 0x832014c2350cde 0x219c01b40338cde 0x27bc2824161922a 0xc740b587470ae2) (w 0x6340c3857b07b2 0x50c595881482d7 0x1f944f786d70e8e 0x1b408e80c30556)) (q (w 0x5cc4d085e9023e 0x1a6c0b5817509ce 0x1c3278bc90b42 0xa4407e803705a6) (w 0x12b40018631017e 0x50e11a89af0c3a 0x540a1866d0ca1 0x107c4d786190006))) (q (q (w 0x50e11a80fd095a 0x1cb40c687bd0441 0xc401382a9023a 0xe8c2d0874d0356) (w 0xd340a1854717de 0x26bc256861d083e 0x3f4225803705a6 0x18c405f8291046a)) (q (w 0xcb45374031802a 0x1af432a8c1b09c2 0x18c41ca8031000a 0x12d4168801502c2) (w 0xdc33780bf05a6 0xa60148037027e 0xec5528003063d 0x1a6401f83e90442))))))))) (q (q (q (q (q (q (q (q (w 0x2fbc6828c1b0b42 0x1c25a84db0a8e 0x1431881590cde 0xc5c3a587bd0082) (w 0xdc0bf82d3002a 0xc611a80bf0052 0x33f433a82190aa9 0x7415d83210632)) (q (w 0x265c1488a1d145e 0x266c5a289ef0e8a 0x19bc31883170e8e 0xfc22f887c807f) (w 0x28bc00e80b501d6 0x5fc3188291143a 0x1f7c22b8920807f 0xfc43c86010cea))) (q (q (w 0xc5c3a3899b0062 0x5fc05f80150c62 0xa616880370052 0xdc01488b11251) (w 0xc621680368053 0x2cc40a9861f03f9 0x2b41b7816d01aa 0xf940418bbd0152)) (q (w 0x112c07e8bf10e26 0x20d43fd88150a22 0x13d425b820d039a 0x173411a866f000e) (w 0x30cc148862d0a96 0xc5c0c2817f02ee 0x5401b831504c2 0x2fc169802905a2)))) (q (q (q (w 0x2a65ca8028807f 0x6e41bd82470879 0x27bc5f8898d0d1a 0x1d1c288844b1362) (w 0x73444d88350e8a 0x10425b820d007e 0x2a400286430caa 0x13d416880150522)) (q (w 0x2fc16982bb0642 0x173411a80370cde 0x224201fc0290a96 0x225c26d81c508ae) (w 0x541488631041a 0x2fc16984f505a2 0x152c2e680370cde 0xa40fb803f0052))) (q (q (w 0x1a0423b85048053 0x1b643a3856f13de 0xfe13a86611226 0x2f1c25188c50cd9) (w 0xec401f86da8153 0xa4448683d30152 0x271433089a90a2a 0x256c4ab8897150a)) (q (w 0xa405f82d3006e 0x287a01fcb950d16 0xdc01f8547138a 0x271462e403f8052) (w 0x256a054c5470052 0xa401f80a911aa 0x2ae437d8842807f 0xafc16081cd01ca))))) (q (q (q (q (w 0x1cec4d8868d0c1a 0x23c3e087b702ee 0x190c15d853b02d2 0xdc13a8bb30772) (w 0x168405f803f000a 0x11fc0818908811f 0x1bec00181770d26 0x136c2a380571762)) (q (w 0x2ecc047890d107a 0xb4c00382bb04ea 0xdc01f8005017e 0x23e1dc83bd0b42) (w 0x15c214841f1125 0x225c44784db0a8e 0x2fc16982bb011e 0x23e1dc83bd006e))) (q (q (w 0x2ac0458237151d 0x24e2045c26115e6 0x5dc349847f01a6 0x22c5d988470df6) (w 0x15c5d8804f0006 0x255c26d85471572 0xecc047897d113e 0x16842db83c10772)) (q (w 0x2fc01482d30576 0xdb401b803f000a 0x13c5f789da809f 0xc4486404f806e) (w 0x19040e540319242 0x317c496859300af 0xfc01482d305a2 0x2fbc2a384db009e)))) (q (q (q (w 0x15a045c0370062 0x15e2a384db05a2 0xb443818c6114f5 0xfe42c98bed0722) (w 0xfc01482d318ba 0x2fbc2a384db009e 0x15a047c0370062 0x56413b40578b26)) (q (w 0x2ef423d84b10d22 0xcf427684bf0356 0x15c35e823b0bc6 0xa400384b505a6) (w 0x136c01f8005017e 0x102c01b8bef0b42 0x151c16880151836 0x15c0ee8b7e80af))) (q (q (w 0x151c045808f05a2 0xb4c027803109b6 0xdc4347404f8052 0x24f202bc54709b6) (w 0xa41688057097a 0x151c1aa8003006e 0x13c1ba803109b6 0x15e05f82bb05a6)) (q (w 0x172410e8cd90545 0xdd401f86410f62 0x2fbc26d804f06e2 0xb4c05f82bb006e) (w 0xc402b854705a2 0x13b44298bec80af 0x306c02b86bd0bc6 0xc426d854717de)))))) (q (q (q (q (q (w 0x12d401f804f06e2 0x287c01b4031806e 0x7a455d40298052 0x2e6c53182f305d6) (w 0xd4c5d3800f0c3a 0x349c518403f93fa 0x5fc18d874713de 0xb4c01b82d1002a)) (q (w 0x269a027c031017e 0x13c09f405788ee 0x9d4518404f806e 0x13e1698037009e) (w 0x22e44783331121 0x582047c6a70be9 0x13e0148641009e 0x2a6014864102c1))) (q (q (w 0x2fc055c2750df9 0xdc51680310a5a 0x29fc055413f85a6 0x17c054813f111e) (w 0x61c168811d002a 0x2fc169804f01fa 0xa4320803109ba 0x2ae216881c809f)) (q (w 0x2fc4d4829102ce 0xc402780a9006e 0x4fe01b82d3145a 0x9d40188d4d1351) (w 0x206c05482d3111e 0x13e09f8037009e 0x2fc02782911351 0x138c1e78a28809f)))) (q (q (q (w 0x15cc2fd86090bc2 0x1ef423e8b191646 0x16ac2d489b10f1e 0x1d143a3874b0ac2) (w 0xaec190831b0d26 0x206a09fc64304ea 0x4fc0c180ab8156 0xc426e8a7f006e)) (q (w 0x2fc05480290c82 0xa446a680aa827f 0x11ec01d80df002a 0x13c05f8007027e) (w 0xa43208031006e 0xe1209fc0a904ea 0x11f42408b190c12 0x1c9c39689b10ee2))) (q (q (w 0x25e4367836508f6 0xec1488635036a 0x4fc06e80db002a 0x1c15d83210c86) (w 0xdc02780c3017e 0x190401884dd14fe 0x4fe05482750052 0x35406d803f01e9)) (q (w 0x1a9c1d8810f000e 0x26a41488d4d0156 0x2fc13a813f000a 0x2a402780290062) (w 0xdc1698a31006e 0x33041944005846a 0x3c45c4029941a 0x11cc660846d0063))))) (q (q (q (q (w 0xc60098030806f 0xc201fc1970965 0x65c01f8ad70912 0x2a61f18688809f) (w 0x2e3a055c475009d 0x12a452240bf8e6e 0x16a437740f58b7e 0x1a1421f8030821f)) (q (w 0x4fe33086a71736 0x26b42fa85931101 0xc20a1c6b510d2 0x1ea0a9c46f08ee) (w 0x13d40e681df0482 0x195405f8cf880f7 0x18c46478672817f 0x59e212892882c3))) (q (q (w 0x1a741b683b31585 0xaaa0b5c503176e 0xa441258b050282 0x101c26a41418c62) (w 0x27bc4cd87330556 0x65423c416d8c62 0xdd41b684c909a2 0x266c535816c830b)) (q (w 0x135c4c9416d8ae2 0x29a428b85a30c5a 0x6e646c88d311a2 0x2b5c5f88473007d) (w 0x124c281403f8912 0x1445041c5800a 0x2ffc40a41cb9132 0x776317881502f6)))) (q (q (q (w 0x22820f4c7fd1141 0xebc44841f78862 0xfe0cb803e83fb 0x2b445f8847119b5) (w 0x86624b8ad8841b 0x1a7a110c3e1115d 0x1bb211ac5bd188a 0x8de330869f0b1e)) (q (w 0x5211fc6310da5 0x63466340dd81ba 0xdd42518248831b 0x92614e8014848f) (w 0x177a13bc2cd1111 0x347214ec5ab169a 0xbb400a42a387c6 0xae615c801485a3))) (q (q (w 0x38a070c0e10029 0x37c00a40e3854a 0xb3e167801481bf 0xbd2164c2c90029) (w 0xacc00a42eb854a 0xad615a80148567 0x5214dc29b0029 0xba400a42e785ce)) (q (w 0x6fe0df801485d3 0x520e1c1c30029 0xa9416a41c7838e 0x72615281c885ab) (w 0x52176c2a505ed 0xbc400a42b7856e 0xbd6540801485e3 0x5205ec2a50179))))))) (q (q (q (q (q (q (w 0x2ccc00a42f7949e 0xcf64f58014865b 0x31fa06bc0d70029 0x1cf400a4355854a) (w 0xe5615288ec870b 0x1dd21d7c2a507a9 0xa9437643b1854a 0xbbe17780148773)) (q (w 0x2aba1dec2a5104d 0x1fbc00a43c1854a 0x360068014879f 0x5206cc0d90029) (w 0x235c00a43d3914e 0xf2615283c887ab 0x521ecc2a511fd 0xa9411b4015910a))) (q (q (w 0xa961f280b0846f 0xf9649580051245 0x86a077c0ef10f1 0x1954346898d0752) (w 0xfa606d8c208437 0xae21f9c62b1781 0x25c2203c29b05ce 0x12b43bb443d8c02)) (q (w 0x2d8c55e867888df 0x1954370447d8c5a 0x1206361877888ff 0x7d44a384550345) (w 0x119c28341a38a0e 0x62c64041a38346 0x344c59c892088ab 0x26a449588f31122)))) (q (q (q (w 0x18445d444679256 0x1cec249ca05057e 0x1a72258c7d50f96 0x25ca259c6670946) (w 0x1e2428944b980ca 0x1424d83c8897b 0x12fe089841e8793 0x8a2270c62f13ed)) (q (w 0x191c25842298932 0x28040ab44b183aa 0x74c07582c289c7 0xdd423c8b2889cf) (w 0x3384269436d86da 0x3f45e544ed95a2 0xdba172c2e50842 0x12da210c0db01aa))) (q (q (w 0xa44681454783aa 0x153e00289350a97 0x1dc40ff801b18c5 0x349c39687dd152a) (w 0x233200dc51d03aa 0x224c076801b059a 0xb4c4998005126a 0x6e49d89a91276)) (q (w 0x41c3068c350879 0x41c3cf843c81db 0x7fe53085a30e72 0x11d448e854f103d) (w 0x148c0ff893f0286 0x224c0ea8d131272 0x30520a1c005126a 0x1449a854f8f4e))))) (q (q (q (q (w 0x26a449f81171272 0x45e16688cd1126 0x15564c389d914bd 0x291c2b9c44f0fa1) (w 0x45c32a841502de 0xa440a1893d0c62 0xb3446681d51352 0x45e4498005126a)) (q (w 0x24e2083c1d5020d 0x1ae449e893f0e02 0x224c08b86b50d5e 0x24ec00d8005126a) (w 0xaaa00dc93b05a6 0x115c14882ad1446 0x6c4c88930822f 0x1efc5314143923a))) (q (q (w 0x1984340868302a6 0x23dc2d387c082a7 0x318c00f803c855b 0x50a00fc29106ca) (w 0xa64079403d8a82 0x12c452c82bd008e 0x1ed437481d50a4e 0x3ce3ea873b0e36)) (q (w 0x178202cc0590219 0xc14424410d8b0a 0x160635886a286cb 0xaaa0e1c1c30571) (w 0x1abc45245a78c56 0x26a411182768b87 0x223c21888a104ef 0x18fc43b45c99122)))) (q (q (q (w 0x1f2c4d886908bb7 0x168c44886290bb6 0x59602481648bb7 0x178e2ed82cd1141) (w 0x26a40278cf51029 0x30f22f4c8910d6a 0x22544d4863705c6 0x173418a857b0bd2)) (q (w 0x224425c88931146 0x176c450874f0e62 0x1fcc2f188890c7e 0x2252171c5c917be) (w 0x227c2e4ca311206 0x2f844a345db85c6 0x5dc60745e39142 0x8c42478653041a))) (q (q (w 0x161c65588950d6e 0x178c25c88a31126 0x13d444885db1142 0xb8e171889f0c7e) (w 0x176e35584990be9 0x2fc22f1c851102e 0x13241df8bb7116e 0x17a624c890313a2)) (q (w 0x7a2301c7fd1121 0x183e44884f50bd2 0x664123899f17e1 0x1fec0cc83790c3f) (w 0x190624c88150bfe 0x34cc30e88f90221 0x12640ca84cb0aba 0x19343ea874f0c82)))))) (q (q (q (q (q (w 0x18ec44888a30c5e 0x2284358889f0f5e 0x22542f1860f0d5e 0x13d417188a51462) (w 0x269c01787228223 0x34c5f484d90c3a 0xfac2418c23132a 0xf142f0856f048e)) (q (w 0x65430f84cb0af6 0x1ef432081110bf2 0x19343ea87d30e9e 0x228444f87af0c76) (w 0x13d430786af0d62 0x22442f188a30c5e 0x225417188a50932 0x1094448402f9462))) (q (q (w 0x224401782028223 0x226400281e8805f 0x2952017c891005e 0xa3c52c41e9844e) (w 0xb8e30188a0844f 0x7dc44844d9800a 0x2b0442a83568af7 0x1fec0c883788bc3)) (q (w 0x2fc424a87b7189a 0xe9424588350bc2 0x168c290847b073e 0x267c3dc43799132) (w 0x12340c884390996 0x2254205847b106a 0xe5c67f84c88323 0x1bdc451837b0d6a)))) (q (q (q (w 0x1e0c0c884870dde 0x175c3fd822b0da2 0x222c44d8c4d0bbe 0x13320c8c89508f6) (w 0x15ac45186b50d8e 0x1edc4d887c10e9e 0x1fec1e28d3e8457 0xde41158c4d0322)) (q (w 0x11ec51688950af6 0x22642d18521005e 0x1b1c265419189b2 0xf742f08bf086f3) (w 0x31343fd837907c6 0x1fcc3f8874f0f7a 0x168c290863f16e6 0x10b444a43799132))) (q (q (w 0x11ec4488379074b 0x12541a2877686f3 0x148413481690f6e 0x321c21e41698b46) (w 0x5a441a429d853a 0x5a644c847b090a 0x28142d1863f0539 0x1f4c3de87cb1362)) (q (w 0xf5c69f87fa853b 0x5a444a847b078a 0xbc26c83790322 0x8ac13485de8873) (w 0x225421c84311142 0x168c1bc819102d2 0xbc23d88910a42 0x120a017c4d91132))))) (q (q (q (q (w 0x186420c84c9116e 0x1b241d48b7282d3 0x17240fb419196f2 0xbe448802f113e) (w 0x8ae243848b06d5 0x17a2017c02f111d 0xbc45284d90d5e 0x223c0fb8a31112a)) (q (w 0x80c448402f9122 0x2242017c02f0407 0x15b460c4115822a 0x2f3c07e887307ee) (w 0x223c08888930896 0x18dc2ce4379800a 0x22240ee88a31352 0x20d440a8891059a))) (q (q (w 0x8a444941dd86f2 0x1bd4281811117e2 0x227c0ee88a50d5e 0x776002888f1206) (w 0xde600283750bc1 0x10340bd8c111145 0x126424b8835114a 0x240c44f81fd0936)) (q (w 0xbc2278891087e 0x33c4dd41fd902a 0x224416689a91112 0xea431b89c28753) (w 0x5dc32588151122 0x7dc44781fd03ba 0x22420eec88f1122 0x9dc44f41f78862)))) (q (q (q (w 0x228400289031132 0x11d4451888f03ee 0x15ea0fbc1dd005e 0x11b45f882290d5e) (w 0x22940ca802f08e6 0x774088889303ee 0x11424f402f911e 0xbc1d2411194be)) (q (w 0x72a017c891111e 0xbc44b8aed0a2e 0x9dc2e141cb913e 0x228c09987fb007e) (w 0x225c045888f1912 0x173400285591132 0xe9430188a1005e 0x83201fc88f1122))) (q (q (w 0x2b4c5f84133891e 0xfc44f86b915a2 0x654518889506f2 0x28c444a84311142) (w 0xfe1018891111e 0x22440eec0cf1351 0x11f20fbc03f102a 0x322445184650ae2)) (q (w 0x15640fb842d112a 0x227c0e5888f0116 0x2054448802f112e 0x72e0028899007e) (w 0x182c29f872b09c1 0x1f943b984090c26 0x18cc45189a903ef 0x22c01f88151122)))))))) (q (q (q (q (q (q (w 0xea2045c02f112e 0x18cc045813302ee 0x225c01f88151122 0x1ae408a8893005e) (w 0x26ec444408b8396 0x225c31982cd1352 0x4cc0bb8891005e 0x45444981cb0d72)) (q (w 0x224404584651146 0x22440ee803f102a 0x223c1d2803f102a 0xf8c69f402f9122) (w 0xbe01782e2807f 0x1ec2045c47113e1 0x2e0205eca0b017a 0x1f2208ac7c9000a))) (q (q (w 0xecc5ec41338922 0xa4405a82c08397 0x10c40a140b58c7a 0x20820eec91d00ca) (w 0x7760ee842b05a6 0xf944108d491351 0xbc00d80651186 0x315a00dc54103ba)) (q (w 0xaec19082910c56 0x19240bd80ee83bb 0x171c1d7868481df 0x166c34241fd8cc2) (w 0x1a447e42038d06 0x9d4053802f00de 0x3f4410420d84c2 0xdd41b883ea84ef)))) (q (q (q (w 0x26c421e8b0085c7 0x19ea1bac5a3140a 0x12427d43a58cae 0x1c6c304843d0c2a) (w 0x266c5a58675047e 0xea631289aa8093 0xd8a19cc0630671 0x2e9446543638a36)) (q (w 0x24bc032893e881b 0x241d18bd08833 0x11b62ff88028873 0xbaa23ec64b0285) (w 0x87409f80311552 0x75c5cf84bb0426 0x1a9c330800509d2 0x75e06781f6827f))) (q (q (w 0x233400dc01b1211 0x144c12e809e83ef 0xba02ec05d06a2 0x34d440d409f837e) (w 0x8765c58ba8837f 0x3fe07b80ff11f9 0x1eda12ec56f0739 0x168c0ea88f706ea)) (q (w 0x15e45a580c685d7 0xb3449540c78c5e 0x1ae035802e86a3 0x32821cec6090b2d) (w 0x746a342438486 0x148429b8964890b 0x20405c84e2891b 0x36205cc21705a2))))) (q (q (q (q (w 0x20f206cc15706b6 0xd6e41f82178862 0x2cf2045c6b70115 0x12a401844d98cc2) (w 0x2c4c34344a98946 0x13a60c9871289c7 0x310a02bc37100ad 0x1c19343718d62)) (q (w 0x1d942188766864f 0x2d543238c5089f7 0x10740ea87430522 0xb4c01783bd033a) (w 0xcac1948327034e 0x1f243b581150ece 0x1da41bb83f909f6 0x26a4003837306de))) (q (q (w 0x71635781c48653 0x33921b7c4ab1849 0x18f424f4373800a 0xa60d4802886ef) (w 0xfa2054c4730151 0x18bc1d241a980da 0xef60028bb6874b 0xea085c6b10215)) (q (w 0x18f4088403b800e 0xfa62af86c88223 0x2de20ecc5af03b1 0x5ec1f943f98abe) (w 0x43e2d5810e87e7 0x5521f7c52707dd 0x18c415741558326 0x54e0038152855f)))) (q (q (q (w 0xba11bc6a9046d 0x155c01742d385a6 0xa0e141802e883b 0xba142c285005d) (w 0x1524017449f8aa6 0x145e2a6802e8a07 0xba144c289005d 0x9f4017427f84fe)) (q (w 0x816102802e84fb 0xba039c073005d 0x1bc017407180e2 0x1a6034802e80df) (w 0xba165c2cb005d 0x7840174207840e 0x7960f2802e83c3 0xba0e0c1c1005d))) (q (q (w 0xb3c01742098412 0xbe105802e859f 0x7b20f8c1f303e1 0x7cc0f741ed83e6) (w 0x7260f981c883df 0xa32105c1f30515 0x7cc2ae428b83e6 0x146e0f98558851b)) (q (w 0xb5203ac1f300e9 0x18fc23f41f383e6 0x13ec19488fc85ab 0x27e04f84ee8653) (w 0x13ac27782390391 0x11fe4d482d30473 0x27a129c25303d9 0xb4c47e409f893e)))))) (q (q (q (q (q (w 0x8e41af454989f6 0xc9c16689a90f16 0x23f400287a5034e 0x23f20d3c54909f6) (w 0x1e1211cc4fb1352 0x1e9410a819d0de2 0x18b43b28005000e 0x1dac0d385510e86)) (q (w 0x23f42a482390652 0x65c57e419d89f6 0x1c120d3c07f0512 0x42462d8305095e) (w 0x1a942848c788473 0xa9614482a4864f 0x9fe142827f0449 0x1fc0d48057067d))) (q (q (w 0x64c13b80ff01ee 0x191c12882aa84ef 0x18dc398873b0522 0x18642b682e4850b) (w 0x31f40ba81730c2e 0x61c07e84ad0682 0x30544ec8c2682e7 0x125c099418784ea)) (q (w 0xb9632182c08267 0x4c00780090339 0x2e0424b89608013 0x12d400284a708e2) (w 0x14dc4844013887e 0x24604881ee8653 0x12e058804b0159 0x2072016c02d0391)))) (q (q (q (w 0x132a1a0c81b0862 0x4b4060435f98e2 0x8e625682388183 0x10fe4858431123d) (w 0x26a4002854f1285 0x13ee16982cd119e 0x1e3c54a879f003d 0x142639a873913de)) (q (w 0x250c3288b390839 0x1b044a08a07000a 0x13ec4a489a90d5a 0x194428d82d2883b) (w 0x1e9c52f44fb800a 0x10fc20e894a8a37 0xb0c2078ba8883b 0x7543228997140a))) (q (q (w 0x1d8c0748c8a8587 0x19d426a86570aee 0x1e9c54b40e98c62 0xb0c393440f83aa) (w 0x147426b82911a4e 0x1476033819c8587 0x124a157c333055d 0x124e0ea8647132e)) (q (w 0x152623783450e12 0x153620f856d02e9 0x231a10ec21d1829 0x155e315855382ee) (w 0x26c45ef8b710929 0x4740f980de8ab3 0x250c29482d28abb 0x10fc4a5890b000a))))) (q (q (w 0x305428489408abf 0x233c64b89a90aa2 0x15ae0028943059a 0xdd41b3870b0401) (w 0x281c13a81d505d6 0x253c4a1890b1292 0x157c4a6856b083a 0x285421f894b000a)) (w 0x10fc50a42eb887e 0x6cf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509978373944357034608642608848748548),(2,2040039),(3,163),(4,14631420108),(6,76473007717344430653481012),(7,119860593524871),(8,1148557009375502524),(9,9187491981233893638246),(10,1085494519158644788),(12,10920940888539839766533),(13,9335079445721493717047),(15,7261984144513478249273217291558953),(16,126033025614159698469126149),(20,8302030241950000717958),(21,62870636594532526574338181),(22,774709855079800873),(23,8560081975006121230376),(24,131956026753228),(25,38388006963242140734758953),(27,1080987620459790493),(29,1080990919061856388),(30,1753174),(31,1013431976714674321),(32,69825498357791),(33,15435874401),(36,2556470460987716264446707545583881933803583113531004141612),(37,7674638256168252833927),(38,138555177050236),(39,77380107905922524633079953),(43,626459623230327427493937692812),(44,896320791733747847),(45,4685968447312864141353),(46,4685796227189245961423899331723399),(50,16979255381),(52,79723788034088),(53,9195020328),(55,79723788017704),(56,9195003944),(57,9731907624),(58,648593671881523241),(60,47189744013587044282319945255830585361),(61,345766766337638051008532878608395730739206),(66,572025879736918057),(67,4685981958111276490793),(68,1153060607929073883),(69,1139543211977056444),(70,4686036006801745813524),(71,9408979025201693687970),(72,69519654846967387146805289),(78,4503205020737253030085446568378502),(79,8892362092100639424552),(82,97019248719316160239206408),(84,1013431975707648145),(85,77380587588825184271048849),(90,11437526291494960537619),(91,126450683093065),(92,428375616455404435738861903924),(93,1139537164662710374),(94,76472897032376939128995893),(95,4686036005152478371862),(96,7748474770410060284051),(99,4237311747681774469810101278292298413587349508),(105,118211393142943),(107,118207835955252),(108,347125403299978365944941107727243114758196),(110,10537312308),(111,10000310324),(112,86321663090740),(113,702643465285042229),(116,34712057843815907153570502702141484092432425811972),(118,4685968447862754172966),(119,391843407708020765),(120,86867928752158),(121,282116494062754068381933173276087810645080288526671902),(122,9445881522747994726607),(124,2535603292889062655211326757535792),(125,39461904714024042221186353470050882394204309463046),(127,1117010915222388856),(129,8523395679379462021252),(130,72544072541029185182908548),(131,38387896273771601955577897),(133,77077913344504263832076450),(134,4103505915361082502196378114310708401317216300),(135,314474553079813667132507963450),(136,1396182408629755911),(138,981897982155620454),(139,314474553190431068535262732341),(141,767558491579571867796048625668),(144,138546787590229),(146,125351037247573),(147,51177630844841241789245522049671249926),(149,16912449657),(151,75566055071188231870718099),(153,9150598493086072537208),(157,1052319159539291687197358874665),(158,15975411856363867250729),(159,631425893781194104018612510773),(160,940927521831035338323241902109),(161,14362280022),(162,1013429776952729672),(163,614073270296354555387726503958),(166,1135028614817218715),(167,66800826099900788803485832),(169,77380661434356522011582621),(170,63776814436899185663033489),(175,968378385771675814),(176,114859316620756203868667949),(178,262464748901864310168371920935),(179,131948912238665),(180,633901168695811224612172939479),(181,5192928284126414261219557172297884),(182,126035128889807458127224885),(183,571987392601571360),(185,77077876473534115019481245),(194,9445867996555345789135),(195,34155954870271862334890015),(198,716154814057291909),(200,34894767849227302456351526789156392205895061585964),(205,9445881507354093740192),(206,9798992004),(207,1945624866401976412),(208,557139516531424126707732455557),(209,172884214037704915515960816128941518733341),(210,1139543212379906212),(211,72846082373759442292351016),(212,882795697455374469),(220,4868347826209959081576364662882358),(222,10773348923201055662084),(223,1026906485068472348),(224,125905155432488),(225,8449455560357066211380),(226,1148554810285105371),(227,125905155432500),(228,774709854475821097),(229,1044962122311278799),(232,31133566480215799031472148),(235,37783211921960161851645981),(236,38387896246749454301323311),(238,6491133680806429969796851965247494),(239,262474118076930293647676858374),(240,100617059360808),(241,1062975421309026341),(242,127004801294376),(243,8523220018653901873302),(244,11363716797201985708077),(246,819750800901324841),(247,1035923583015108649),(248,1035927981061619753),(249,136351656091689),(250,572025880273862760),(251,9335079445721494503510),(253,9372081020809457844379),(254,5192928284428276736200244093747253),(255,38387564205356124442370086),(257,77380587633869427754631340),(258,11879637032),(259,15637733416),(260,11074084904),(261,797232803100098601),(262,5030433766649328198130347639971889),(264,262470492295739760873408970758),(266,4280108551391263760425),(267,86869539463198),(268,9187564039927376830671),(269,519972560685220444057325300852182309421086),(270,31435871780650792790695977),(271,454903698095996969),(272,1139543211977195725),(273,4686036006804967055413),(274,102266259734690),(275,1396214299298816038),(276,9445881507353758130336),(277,123315119551120690450546719),(278,940927521831035346569444827156),(280,9335178533710866424028),(281,9445818464106941382829),(282,77380661420846272885686447),(283,631425893486037180095065718837),(284,77076953924640904077107344),(285,1085494519158907076),(286,574473397570296917097165570196),(287,1878069770264682516),(289,252559717098202302111119622148),(290,113945944534690002662604853),(291,140203169374423),(292,12013690932),(293,38388006936194704312893469),(294,631425288912419899384035377314),(295,628940642055373859503874424974),(296,767558490841837218884607000597),(297,860287595594170409),(300,549707643026093256057979797638),(302,8117504253867792105581),(306,38388006967745193223880759),(307,539068416266718458408634578121970246172713),(310,9335079443514820132892),(311,77078356133924276428005582),(315,42041865968845313823024933213117227128),(317,980482362844958496335333695519),(318,97318524297256),(319,1085469776657268776),(320,1085469776657268881),(321,97318390079528),(322,130870020389919093219041310),(324,132503030603816),(325,1080961229026328617),(326,1117024664621465641),(330,3991994021428548795075370103158827757202644996),(333,12550823988),(334,113945944480637461352546351),(336,8191322758108935544991),(337,1013429776952729684),(338,72845344517507293060857896),(339,169328347742228),(342,4169459613797343109152),(343,37782658488106155097006109),(344,38387564232378274579873840),(345,12685041716),(346,12013838388),(347,12684927028),(348,846774597487591476),(350,170427993604118),(353,3800484190578979282985),(354,1711436586065690677),(356,1499188),(357,1499176),(359,426024),(360,103915459944500),(361,2039848),(362,7748194943147648823083879702560799),(364,1950125712820551706),(369,131956093886608),(370,1396185707164614678),(371,103916399468596),(372,139100906020916),(373,15033401440),(374,1135011022429847605),(375,77380587593326032367927348),(376,139100905775156),(378,851275997957562420),(379,1139514621251829812),(380,76473450434700799683182664),(381,549700692145365843807275499662),(383,1148522919883980959),(385,140200551833772),(389,628940642055360348704992313486),(390,139650796011678),(391,139650795937950),(392,9445872513900143747292),(396,4612208498112744235040),(399,131402243891334),(400,1491011),(401,11400659863432776695861),(402,175924612145169),(403,631424986422665533903313756327),(404,963836848294928470),(405,950348591616016516),(406,968361341596360756),(410,14093884496544902553647),(411,31133566426180849974550569),(412,3837251552646923550737),(413,1148557009174143191),(414,9445872513899069415476),(415,15302492357),(416,10469974044),(417,15302434948),(419,32702415033070910310111986987623380248706257633324),(421,12027736550504854511622),(423,127243279797535159286792200),(424,12281905236),(426,138551150108725),(427,126457663250566),(429,10604191774),(430,4686022490505305563183),(431,4706091024657948227022560811335840),(432,122060220588179),(433,13134568225872584286281),(434,9408956475315101564958),(435,15033172008),(437,15053020595190753755202),(438,9445867996554338762908),(439,118211392823431),(440,9408924968811891450064),(441,16710942774),(442,15237582624166152822822),(443,1396182408629755926),(444,136904298946775),(446,1153060608667254963),(447,61147003104702867452716371966354128924),(448,139653412757623),(449,14020088513050675093573),(450,9335137994716411568180),(457,6288121451133903653367543031586869),(458,85771907293237),(459,1139547610023682263),(460,531457195313987606),(461,1139543212379906269),(462,3992000829069911751694300647170392525063536684),(464,13577312602189103489072),(465,1031444175261311109),(466,208915598630997),(468,4612231018860465348637),(469,116010960257179),(470,1076430136238538784),(471,103915594154037),(472,702608275946250261),(474,7637744768020833730696),(475,118211594543254),(476,860291444220592181),(478,77380661420850671200747726),(479,1153061706769506511),(480,623988277066311086771828523061),(481,72846562295392469364818062),(484,4685793756447692437855779306053685),(485,999917325514866823),(487,8707894651364148551732),(488,67103316016394208050987140),(489,72846562344937014544482356),(490,76472859846120726573711412),(492,74960116151608252793233461),(498,8053899348),(500,33853944789819433645621292),(503,4686017990757190131753),(505,4686017987455299608605),(508,277331515718263861816842534956),(509,4685995463959604756500),(513,314474553374966074263160537154),(514,6715317451105015078933),(515,842263300809064500),(518,1135007168165814326),(519,4169428079252424957983),(520,113945944440104513876451369),(521,1878069769794920477),(522,38388006981251041686077478),(523,14966907031),(524,139654957023358),(525,1441283837254705193),(526,17114595424),(528,923326994590113926),(529,4612194980715517157393),(539,1067476821644779680),(540,72846340952475784269037701),(542,13208422760010325221414),(543,15033376864),(544,138555176222774),(545,4686036008453496102941),(546,995397782834733202),(547,16710549556),(548,522447796901904404),(549,14698602655),(550,9408852908469007302810),(554,77380144799411770892738717),(557,8781690632659889864870),(558,4353679326864830865430),(563,76473450434644717072973879),(564,2515281263158786803703400460992540),(566,1441231053179748381),(567,140202162569375),(574,16711860310),(575,9187523509730156249220),(576,1553778156534546436),(577,1035947775090065607),(578,3099219652964123844614),(580,9445746393866841620625),(582,1117019159009239113),(583,1153060607929049303),(585,15237479035874883067945),(586,15237582624166152822854),(591,132506789388328),(594,990895282651799685),(595,138555176222816),(596,1148549861341847756),(599,77076954032733892203765910),(600,13909313462567795351593),(601,1153061708313092311),(603,4686035998005652791334),(604,8322211925),(605,1153061707037786271),(606,628946084029563746231822835878),(607,122060220711073),(610,38387859353261304801845289),(611,5940396592168358969392),(618,208915598770268),(620,1153061709319610556),(623,8376937259345317314067443151683621),(624,1711436586065502237),(625,76473265985273360310304932),(626,107598235323386772274356229),(627,93696104699460626541699079),(628,86321730297989),(630,5192923331156999191128259740041336),(637,140754200428772),(638,9408884439714182652111),(640,16107880560),(641,128108608659496),(642,11364221255888742555698),(643,572025880273813596),(644,11474338740137988890665),(648,8892375605649576943782),(651,132506789404712),(653,4353940538393473916966),(654,80274080735364),(671,1387155418031472669),(672,1753209),(673,4612068853535994011677),(675,38388006922706995309355049),(676,631414405664921805895741399081),(677,3800412115392620994589),(678,69521425950588288814538902),(679,508963386433118249),(681,725146068379926632),(682,4353679328514568085533),(683,725146068379828277),(684,124829523650771928073699431),(685,1117020816129425449),(686,74960116151608251987828777),(687,15033245792),(689,4464634542225271103526),(691,21475172369),(692,572025879736934448),(694,15436669071),(697,1153045206041075745),(698,37783101282021517358784529),(700,1711436585461579821),(704,1148550411231813822),(705,886396201694690895436865437737),(706,307042076661112988414421516332),(711,77380587593335930254500013),(719,1148557009375387855),(722,279808000370424893023302664236),(723,1387175209240772628),(728,14020966716627682754605),(729,2555860942180513008015369606545454),(733,1085494519158989007),(741,1144045712428351662),(743,1148557008301646014),(744,2064508),(746,4686017994055791927325),(749,9408979012007419895970),(754,122060220711091),(755,1153054010859290769),(759,9445818464106941358256),(762,9445881522747390787746),(764,140202833797267),(766,36574286156372233718849553),(770,572025877857435677),(781,1130507972356915350),(814,1878070867561734170),(815,886458764233279465124794916902),(821,1017933926738911410),(830,9482765988851342614706),(841,572017632124207136),(843,76775645027646455489872070),(848,4612235513110284541984),(864,140204444623077),(866,1787965337157812228),(867,2621601),(869,572025879736918064),(874,16710795316),(875,3514653),(878,72845455256526777952116878),(879,1085497268072390820),(881,3481873),(883,139102583701558),(885,15975402840918275301417),(889,287234733911821991750637264932),(890,1153045214564819104),(891,262470492037476332793191841836),(892,1445722007819182102),(894,31435797800010367656861704),(895,3252517),(896,572025879736934441),(899,38387859407305048609513501),(900,27649777705),(902,9445872500154502996125),(903,1040455223410811063),(904,15033098325),(906,3547433),(909,1783483730447679532),(910,2531376),(911,1819512527466643500),(912,1842030525603495980),(914,549710363109187388973622886534),(916,2211017883516157902312198535028742),(920,3547445),(921,15385147566807795408964),(925,3547447),(927,14942340130748496445506),(928,1148541614467629239),(935,3547457),(936,314474552710761668426156384304),(937,113945944440104512735600681),(938,1148550411231879313),(939,1144032512986611838),(940,3318087),(941,3449161),(943,107598198429891477224464425),(944,1693419988264484965),(945,14610298737421724516418),(949,131951194325124),(950,3416405),(951,933473892936837314568285249577),(953,3514709),(957,8560329705974398378119),(958,38387859416312250951458854),(959,67402300461510731793621030),(960,14905446623357811671084),(963,3837251552646789333009),(966,3984960646211910934569),(967,3416421),(968,3449189),(969,1013422626704695429),(970,8486470663285737963668),(972,31133566412661804285370376),(974,1613965),(975,3481959),(976,131949516423253),(977,2621617),(980,29059063849),(982,93095996004977809996292116),(990,3481969),(993,124826092412252981700476978),(994,125352446599209),(995,51177630859696522260652070950018383878),(996,1117012568181407864),(999,126451958226985),(1000,1153045214429700129),(1003,4612068853535994019869),(1004,563012082606710825),(1007,1711436586065731685),(1009,36574286196931569339588625),(1012,3137845),(1013,77380144857964065217847501),(1020,68009641239055924328562821),(1026,16710795318),(1046,37783433413493434687594525),(1049,531454996156563488),(1051,1711436585125765173),(1053,16912425077),(1063,8892344050210917433480),(1065,13691822245),(1066,123709756727431),(1067,1720444884026351671),(1069,126457864577158),(1071,9335137996365679403184),(1072,131956428636247),(1073,9445872500153832145056),(1077,1153054010859307153),(1078,9445746393866707402911),(1081,123709488152735),(1082,35061984963043896475254813),(1084,531454996156514326),(1085,3800484189479467655209),(1087,131956428636233),(1089,1148550411231920335),(1091,15385147562958699012137),(1094,1035927977974374454),(1102,119988322814690197361541124),(1108,1148550411634614491),(1109,544992733207896084),(1110,16710697012),(1112,131948912320597),(1113,1035913684323213340),(1114,1080950780108546078),(1117,567044850418962585529831628948),(1118,1711436585662931035),(1119,25389471520405551241682965),(1120,2393532323782071914671261291347989),(1123,545000433883349024),(1130,139103523487844),(1137,13577366650332836864017),(1138,1387164214124494889),(1139,991319),(1140,15301812341),(1143,1153045214564933789),(1144,9408979012007419895968),(1147,13577312605488242360361),(1148,1148541614467727495),(1153,136905372770529),(1154,125352446558293),(1161,21475762217),(1171,15436030054),(1179,594279229125681128751108456592),(1187,572025880273813598),(1194,21475762221),(1200,139103657705574),(1206,545000433883349040),(1210,1144046255204147305),(1219,21475090461),(1220,991329),(1221,16710697014),(1222,1720444885033467998),(1223,1720444885033271351),(1227,3383607),(1228,9408960997608909955229),(1229,3416445),(1230,126451958202453),(1231,8302025743298712567953),(1233,4612194984565083021344),(1234,1153061708313116883),(1235,544759509646406076895413289100),(1236,2039860),(1238,1148557009912430812),(1239,140202162667679),(1240,3383679),(1241,11843381714603595325510),(1242,136895707914294),(1243,1153045214430683343),(1244,1067421288924741716),(1245,522447796901773332),(1246,3121473),(1247,175924612161553),(1248,1148557009912299708),(1251,247724370334842902),(1254,123709756727443),(1255,238717170945884180),(1257,1153061709319864508),(1258,3137857),(1259,102763159193687218027266068),(1261,15301640289),(1263,1139531116677685405),(1265,9445872508951536042172),(1266,1144039658134380649),(1267,1026907584580100126),(1268,125352446664809),(1270,81919253839900),(1271,3416373),(1273,9445872508949925167261),(1274,8053653544),(1276,25703088160),(1277,3449209),(1278,140202431144086),(1279,1026920778719633462),(1282,3383655),(1283,136904230830134),(1284,876598),(1285,1139534415481462938),(1286,1013431426018943109),(1289,1153061707440586911),(1291,37783433390979284707082260),(1292,4169419053360532946964),(1293,3407904),(1294,522446697188818964),(1295,16912449633),(1296,522446697188851744),(1297,1391682112235405404),(1298,12214607926),(1301,120410952949910),(1303,562979093835186208),(1305,572025879938170912),(1306,115460976102887664131235934),(1307,113260906135695),(1308,1657456612388724777),(1310,37783433390979284707196964),(1311,4685909874126006566941),(1315,4686022485557503213606),(1316,139650191532151),(1317,131956697145449),(1322,1387172460595945508),(1323,114861087508177387602190381),(1324,1396185707164614694),(1325,9335097462319832735908),(1326,9408965504507206557855),(1327,1396180759362314278),(1328,1396185707164639270),(1329,1139514621251829917),(1335,563017031416119328),(1337,1387137825308483604),(1338,1026920776303419446),(1340,4807223265279966923562076994928678),(1345,139652339056761),(1347,131406069620886),(1349,1391682107537244198),(1352,9150242665829321703544),(1353,1720444884227964975),(1354,3481897),(1356,1040455223410835663),(1357,208915598762037),(1358,62870636653085369849487502),(1360,1139532208202645532),(1362,936835043887792261),(1363,125352446599252),(1364,9445872513899338244253),(1368,113260906021007),(1369,67101286662874168734933134),(1370,8302025743298712887456),(1371,9445746393866908729503),(1374,3121509),(1379,123709756727446),(1382,15200626083974682902576),(1384,9445818456958974943392),(1387,9445746396066401747101),(1388,9187564039927511089359),(1390,309521885896220996390659399721),(1391,139646433239125),(1392,1080990362929848404),(1393,1044962122310688903),(1394,17046683745),(1397,1148541614467629206),(1401,131951059410985),(1402,4612172453919945277469),(1403,1148541614467727510),(1405,138553766912117),(1407,66497856797758229383905413),(1408,1720444884832100455),(1409,1116971880478548009),(1410,1711437685778710620),(1414,1720444885033468014),(1416,131949516365865),(1417,1130533264211607716),(1420,1720444884831944759),(1421,9445818456959444811983),(1422,9482765964655509372982),(1423,1135032458745421929),(1426,6493974569610130817105),(1427,7047444454062500708488),(1428,1153045214430617760),(1429,175929444081696),(1434,77077913376038260135559344),(1435,1117018059497611305),(1437,8117414157133615906949),(1443,1711437685778686053),(1445,1711436585662906427),(1447,1085497268072390852),(1452,31434764750810444789424145),(1453,1148557009912447198),(1454,9298163434072474353694),(1458,8228216230858358964254),(1461,76473265944715673285705885),(1462,9335178530961348853917),(1463,7932955736241568268447),(1465,1720444884563640379),(1466,1148557009375469775),(1474,13208364209366676987945),(1476,9445872508951535780027),(1479,1720444884832075831),(1480,1004420922860011550),(1491,1040449725516660871),(1492,108202698242201285109932073),(1501,170434436194342),(1502,8523395679379461947524),(1503,66498484090639526938181777),(1504,572023680915013664),(1505,1396172513025081391),(1506,7674638256168252850309),(1511,123709488251039),(1512,8892375604549394137252),(1513,77380144830940816776732848),(1515,122060220809399),(1518,4464634540572782354461),(1519,1720444884228038750),(1521,1720444884563509307),(1530,72845344589573134576918664),(1533,131956831363177),(1534,9408852905719624155286),(1536,67),(1537,9445881521099398504670),(1542,196266382622740),(1543,572024230804963360),(1546,1396172513025105961),(1550,136905372795105),(1553,122060220784775),(1557,9335137996365948010660),(1561,21475631133),(1563,38387896242240903784579113),(1564,1387177408398270484),(1565,138003609215111),(1567,8892344075504718553248),(1571,123709488226439),(1573,8302034746649542385821),(1574,13577312605488242302993),(1575,8486502191235264528518),(1578,122060489285782),(1580,10920940906132227260433),(1582,16913186940),(1587,77380587552798587014054061),(1588,123705862881296),(1590,16643981409),(1591,981889732597473426),(1593,9371648620262064889941),(1594,131956831232041),(1595,4503234731599910820776388678795406),(1596,122060220711095),(1597,15385147558008279416877),(1598,5172633491494854327299237135769750),(1601,13872514559911377379369),(1604,139104932921569),(1606,571987392802979862),(1608,1040455223410417811),(1609,76473450434700800018735264),(1610,77380587593326032367927453),(1611,139104932995304),(1612,9150598491985956544632),(1613,1157562001754292308),(1614,1116979029250982008),(1617,2031713),(1618,9150598490336890331256),(1620,9335137992517052792977),(1625,136347495620693),(1626,16643711061),(1631,21103786620224270886010820349346758660),(1638,633902378359604195426653110374),(1639,1148557008704381135),(1641,940927521757234856729092988978),(1642,8782570590695868201094666157965318),(1643,2535563671855448907461402672087084),(1648,9335169517714511872120),(1653,9187527987483609169974),(1655,93393799696300595745202212),(1656,4685995463959604625428),(1657,1153045214430625949),(1658,1387155418165714973),(1659,74959304481358209885454456),(1660,1396185707164639254),(1662,1711436585126035509),(1664,1391668913397735465),(1667,8486204891529061244949),(1670,126459139006569),(1672,1396198906136027189),(1675,1157564208629399648),(1676,1139534415614607388),(1677,1387172460864380948),(1679,4280153562098635743252),(1681,72846082648514208632062006),(1683,1387164214258737193),(1684,105015575683230),(1687,1616847795254632489),(1688,1080963974248079414),(1689,1044961022799651021),(1691,1080949680596918300),(1692,1144040757646008425),(1693,2576165636820860997555479705477161),(1695,1013431976714698897),(1696,1026943868463816800),(1697,70126220951312032729301127),(1700,31133566489232894025179177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ae0da8c0d0ebd 0x15ee21f82cd1295 0x165e21f89a91295 0xb142d883870321) (w 0x1f9c3f988bd0e8a 0x4f45238415132e 0x18c41488c15042a 0x41c2d785a30b2e)) (q (w 0xd9c2bd88cf03aa 0x23ac2af82eb0caa 0x144a1863f128a 0x10744a7843f1296) (w 0x7340d5802e8323 0xbae4fc868c805f 0x16121b3c5590e89 0x574463443f879a))) (q (q (w 0x15ee2d78b0c8abf 0x7fe29181d503fd 0x1a0417b838b0469 0x8d6330858d09b2) (w 0xc2469482db0405 0x1cec0ea865e8407 0xb6e3e58a050faa 0xc26238846b0011)) (q (w 0x13ac615885f10a5 0xc4416f861704fe 0x127c2c3800713c6 0xb7e24b8b1a84ff) (w 0x21cc22d82550135 0xd341e1886b1846 0x82c2f9409b892e 0x17d2235c5cb0b1e)))) (q (q (q (w 0x1c07a85858612 0xd40e440f58932 0xf4a2c7cc67006b 0x6122cbc5870592) (w 0x23e4627418587b6 0x15143f5459b8932 0x2cd4119824c8b3b 0x26945fe42338b6a)) (q (w 0xaf41a285a101ca 0x12640ea84b105b6 0x22126c7d50e76 0x16442f944b187b6) (w 0x2b44004459187c2 0x24604a80908b57 0x25603580710339 0x31f22e1c9890839))) (q (q (w 0x7722e3c4ad060a 0x77631d8a5f03b6 0x1714114818f0405 0x198413785cf0676) (w 0x11d41d984ce8407 0x1264355826f0676 0x171605d8824899f 0x1aac13785570451)) (q (w 0x2fec21389091232 0x16922abc90f0c76 0x33f463d80490aee 0x30e45e184011696) (w 0xe9416588c90522 0x1cc44cd8a050aae 0x1f543e687cb0e76 0x243c48a863b0c9a))))) (q (q (q (q (w 0x2fec21888e11222 0xc2024c6290b86 0x12c05780830126 0xf8c1ee80308127) (w 0x12416740318126 0x9bc36382288093 0x3941bb40938d56 0x2bc2a9811c815f)) (q (w 0xb2c46588ab0186 0x1f5439d85f9012a 0x2fec057c62b0c9a 0x12416789230c76) (w 0x22024c5410b86 0x2dd418445578442 0x163400445a58bea 0x24645ba82f88b93))) (q (q (w 0x1242efc4990862 0x178e2a085e18b86 0x6140ca86f50011 0x17a624c86b1048e) (w 0xec42fac1811439 0x1d542f488011036 0x23221d8c6290522 0x12421883b10596)) (q (w 0x15042f1866f0b86 0x160425d80088763 0x10c446444bb8d62 0x160431e88c68b03) (w 0x5dc1c8809f1a1a 0x18741f086f506e2 0xb2c0c2859b0012 0x18a402486b1048e)))) (q (q (q (w 0x19bc2e184990762 0x169204fc5410bc2 0x231a1d8c4990d62 0x20ec2f4881d0302) (w 0x126443588030762 0x21942e180490d62 0x248c31d89070a4a 0x1072024c541013e)) (q (w 0x198419e409f885e 0x143c1a9831e867b 0x13ba18fca370a1a 0x3d21d8c9fd0746) (w 0x98405340f58d56 0x1d14400831500fe 0xd044cb817702fa 0xc7c22e837710f2))) (q (q (w 0xec407280fd107a 0x136c28181c109fa 0x18f42fc80950092 0x1f321bbc8c90522) (w 0x292c486864d02da 0x232448c863d06ee 0x10c401d80f5122a 0x170c24c86290092)) (q (w 0x221bbc2cb0a82 0x8cc27e83b187c2 0x1ac424c8c030c2e 0x143e2a084ef9152) (w 0xddc28b809f000e 0x12cc00443778092 0x8d62cf86a9046a 0x12ce24c86ab0b09)))))) (q (q (q (q (q (w 0x12643558ccf0b09 0x10c416488c88b0b 0xdde1bb82ce8b4b 0x247a287c5170a1d) (w 0x178e1bb85e19312 0xddc4838537015d 0x232c31e89290bc6 0x143c2a083770596)) (q (w 0x12602480070bc6 0x17642eb82611649 0x12602482ce815f 0x2ac21bbc75f11a1) (w 0x12bc0ba861b0122 0x124a048c1090b8e 0x242257c41f068a 0x95c0f74091860a))) (q (q (w 0x16602c86a5058e 0x7ba048c18b0121 0x8a413741ef84aa 0x244c02442578d56) (w 0x18ec32687d50e9e 0x243c02485390c52 0x9be21889150862 0xa7c15580c300ad)) (q (w 0x64c5df428f851e 0xa7e31e813c8327 0xd02193c32702bd 0x27f400487930a86) (w 0x10c4464870f0202 0x124090815904ea 0xa7e14f87d48a1f 0x484287863d1906)))) (q (q (q (w 0x85a090c0490c52 0x18643108327060a 0x4840f9849917ae 0x9bc32580f50076) (w 0x486024809f0932 0x1e8210bcb110091 0x2d92090c5410242 0x2bfc15c426f82fe)) (q (w 0x26414540e181c2 0xa2e09085a48133 0x16fc33482e10d49 0x3640a88a0d088a) (w 0x36603f80030932 0x18643338a990011 0x170459386a482a3 0x1b403f80d905ea))) (q (q (w 0x54406f85f90932 0x2eec25740d98f26 0x28e44aa811a85c3 0x1f52222c0e50c7a) (w 0x150e326850f8f52 0x12429c828b0c7a 0x297417a428b8c52 0x8c01b82b9134e)) (q (w 0x1864310834d004e 0x2bdc4fe841f023a 0x126406e83cb0ed6 0xb440e145c18bf2) (w 0xb461a6841e8387 0xcf214dc29b0cd5 0x17f4405433d8d56 0x24624c80908b8f))))) (q (q (q (q (w 0xb822ebc1210591 0x1f2c39d81d50932 0x258c293864d0faa 0x171a170c63d0c52) (w 0x170407e884701b2 0x85c3148007032a 0x236417084990076 0x484145809f0bae)) (q (w 0x3f40c640d98092 0x171c5ee88468b8f 0x36441483251016 0x1d3c24c803b01be) (w 0xb8410b864d0faa 0x175c46c863d0242 0x18a4024809f0516 0xfc43e140d98a82))) (q (q (w 0x3642f041218532 0xcec54384b2842f 0xb8648989288517 0x1c3c5de83a309e1) (w 0xaa4491856f0356 0x180431d86731242 0x24b464187d90c0e 0xa2c4f7899b13f6)) (q (w 0x27f430e87470e92 0x4045eb82e10c56 0x232c49480070592 0x85c24c804901b2) (w 0x18ac14f864c87e3 0x12406c89290a72 0x274a14fc3f10c7a 0xbdc0ea864d14f2)))) (q (q (q (w 0x168412d892305b6 0xcec2e7858504ea 0x14e4003892d0d56 0xfc431e80d91252) (w 0x96e14f82170092 0x37c2e3846d1039 0x12bc491803b0b82 0x24a4003818f01fa)) (q (w 0x111427442db8932 0x27b41e5819d002e 0x200c1d48199103a 0x17e416d883f0bfa) (w 0xa7c10b84990a72 0x1cec3a787cb0c4a 0x320c3e987bd0faa 0x24a41f8863d04b6))) (q (q (w 0x247210bc04901b2 0x36606c821711ce 0xfa2029c05303dd 0x7be33a867308c2) (w 0x12400384ef0f9d 0x14f4484851501b2 0x30c1e042178092 0x2dd4044855684b7)) (q (w 0x362044c4990d62 0x109c01e809f0bbe 0x181c3008cd2853f 0x27bc4cd89fb0c9a) (w 0x18a418a87470e92 0xa7e14f85a505b7 0xfa624c86f502a1 0x18a414f863d12d9))))))) (q (q (q (q (q (q (w 0xa7c2138216853f 0x16f417b4217813e 0x2002008c011046a 0x9cc21880d90eaa) (w 0x150404f82170092 0x170c0448540813f 0x1d5406c421781b2 0x170c4df88030a82)) (q (w 0x20ec32687d50e9e 0x248c31d8049042e 0xf845094217813e 0x85c41f83050976) (w 0x3642e186b1013e 0x12644d28bd6842f 0x150406c85b50d62 0x193210bc5c3042e))) (q (q (w 0x124044883b049a 0x150431e80d90d62 0x27c10b88cb0b86 0x20ec2a983e8846b) (w 0x1ac424c80891806 0x85c465863d0b86 0x36404f82351246 0x167400442178a82)) (q (w 0x8d62da86b11152 0x85c126c53d120d 0x1daa024c09f0092 0x12ca034c06900de) (w 0xa0c053406f800e 0x29e04182a4813f 0x83e10783f9106d 0x85e003851709dd)))) (q (q (q (w 0x24ba14fc49f17a5 0x35406042a598e6 0x2822060c3f701ee 0xbde2b28561171e) (w 0x25720e0c1c109e5 0xc1648d89690ebe 0x25c36e84ab05f5 0x1c0c4810907be)) (q (w 0x22ec01684e28213 0x1a1c0ab86170f3a 0x15b42f282c6805b 0x404180817504aa) (w 0xbee1498a1c8313 0xb4c495842d13e9 0xf7e35384fa8603 0xfa600384ad011d))) (q (q (w 0x26b404784a30b91 0xee21f8c0070b3e 0x1a9c25481fd0b32 0x144d6808f1382) (w 0x28ba0fec3f1000e 0xa444dd86471182 0x172c2f744458c62 0xb1c0f08207040a)) (q (w 0x5fe0bf844483c3 0x24843a286c105c1 0x241c2948337095e 0x2e4407e846f068a) (w 0x151c497817f107e 0x24ac1f28351081a 0xc04337845708be 0x1ef4539810c82ff))))) (q (q (q (q (w 0x9d43a3874b13de 0x81617981c8821b 0x12a20b9c30702e5 0x198404786a71552) (w 0x10b41f242e1800e 0xc1e6368005121e 0xcde49782e107bd 0xcdc1efc1ff1009)) (q (w 0xd4446543379252 0xcdc0fe82a503fe 0xc04227892d1252 0xa961838c6d02fe) (w 0x110219bc3df1251 0x28621efc40103a2 0xb3446f808f04de 0x100422781d107be))) (q (q (w 0x12bc384408f800e 0x61c4258b5d01fa 0x74629182cd081a 0x61c4ae83e91085) (w 0xb8456f426f91a2 0x23c0e882cd04de 0x33bc153408f889e 0xb842b78957036a)) (q (w 0x23c4be897f135a 0x23e2008637089e 0x22c404781ff1369 0x23c216881a811f) (w 0x5fc18082a508b2 0x2012047c30718da 0x13aa0e8c635042a 0xc4430b8c2b006a)))) (q (q (q (w 0x74449089b90aa2 0x24b464d8c950426 0x23c00385cd089e 0xc040bf8c6d060e) (w 0xa440ea8a3e806b 0x1544675882312ba 0x17340fe8c97059a 0x113c01a81d1125a)) (q (w 0xc1c636817f0602 0x21ec5124035811e 0x325c1668551024a 0xc1c0478035143e) (w 0xd6180817f18da 0x232a047c0bb1285 0x23c166891f08ce 0x23c44974125800a))) (q (q (w 0x247c465819503fe 0x1404782cd1252 0xd4227812505a6 0x5fe1bc83b0824b) (w 0x74610c86b919e6 0x18c41fd426f923e 0xefc0b483bc854b 0x1abc0e284990992)) (q (w 0x66e357819a82d3 0x232c0ca8223125e 0xb341f28929123e 0x113c09284a704de) (w 0xf846794125806a 0x64410c83970012 0x34442ac426f8d66 0xe1c23442e1932e)))))) (q (q (q (q (q (w 0xc1e01a81908603 0x13240bb83c50559 0x81458942ad899a 0x164c554838910c6) (w 0x26dc00484fb0f26 0x1c341cb819519e6 0x9bc18382d30d6a 0x22102c035089e)) (q (w 0x5a2137c3dd07c6 0x29d40dc4169800a 0x193c061847f0892 0xc1e5838915e6) (w 0xd5c24183c504de 0x1334265861d156a 0x126c5e788730896 0x6541668637000a))) (q (q (w 0xa4461b41b983a2 0x21ec107431191b2 0x122c13587e70dee 0xc443a8835d027a) (w 0x1c044b588d9108e 0x83e32a86370c7e 0x11240e983ff01f5 0xa44321851b027a)) (q (w 0x258c46987d904ea 0x1432a81b9041e 0x300423084510c6e 0x3ee22781d1059a) (w 0x25a44bf854f11bd 0xb340e880fb0336 0x494002844f032a 0xc1c01a8205094e)))) (q (q (q (w 0xa042c840fb85a6 0x11ac33282250b96 0xf840458231075e 0x1410c80090b1a) (w 0x1c1cb86b503fa 0x132456c817e824b 0x5a6357849902d2 0x5fe41481ff1031)) (q (w 0x201449481ff07c9 0x18fc491419b824a 0x134c23d8177181e 0xde400483e10992) (w 0xcdc00282190d72 0x66c25389230caa 0x5a44978191000a 0x303a0cdc2d30322))) (q (q (w 0x209423d81770c7e 0x119432a84c909a6 0x49400484a707c2 0x113c10c86b906f2) (w 0xfea0dcc191000a 0x168c15681d388f6 0x33c2a588d904ea 0x3224166851502fe)) (q (w 0x20a20bfc6370d6a 0x5fc25384650e02 0x5fe0dc8191089e 0x341c13a844906e5) (w 0x140dc817f12c6 0x152c46f417f8c6e 0x5fc4178969059a 0x113c0c88169000a))))) (q (q (q (q (w 0x113c07d819b05a6 0x324c00440fb806a 0x1adc24d818b08aa 0x148c1bf8bde82ff) (w 0x1fc0ce419b84ea 0xc60cb83b50062 0x20c00441b980d2 0x65c65281b90162)) (q (w 0x26c4586406980d2 0x298c0f381888373 0x188411c86bb0d0e 0x1c07e8bd70c32) (w 0x260438e8c388313 0x5c4061814b16da 0x216c2b683cb1876 0x9e40c483c911b6))) (q (q (w 0x20341f0843712f6 0x2ad45638ca50012 0x21cc07e84cd0996 0x52e00381950936) (w 0x13b426683e10265 0x84c1e041fd8d6e 0x12c05681190142 0xa92102c08317ea)) (q (w 0x814130828704b6 0x1d2102c9810106 0x25642a284db15c6 0x27bc08e88e512ca) (w 0x1d1c06186070c7e 0x5f44df8cf1181e 0x195407f8205101a 0x4cc4c1879307c2)))) (q (q (q (w 0x212423d84970932 0x260449586370296 0xca102c19503fa 0x1d1446d8997182a) (w 0x20341fa89bf17ae 0xf841f389830f92 0x133426586b107b6 0x17340a58849040a)) (q (w 0x8160ca81fd1302 0x236a053c073014d 0x303c321820f8596 0x1954053880d02fa) (w 0x11ec24c81331306 0x1ca210cc849032a 0x29bc60780450916 0x190c4dd816f10f2))) (q (q (w 0x5f45eb88db0522 0x1f24406865507ea 0xf6c1f083e71306 0x86426684cb0d62) (w 0x18dc0fe8981040a 0x21240ca88fb1256 0x113c01a894b0296 0x10041fd421981f6)) (q (w 0x24ac31b898308f6 0x9d401a894b0932 0x8c607d821912f6 0x2c4061826107f5) (w 0x18dc1188073023a 0x65465280831256 0x12644c1849108f6 0x52c099879301fe)))))))) (q (q (q (q (q (q (q (w 0x3ec01a894b089e 0x196c4c784688473 0x1d142d489b11632 0xb2c46d831b0d26) (w 0x20340be82790462 0x4cc4c1837b0472 0x23ec4b7847b0932 0x252c0a588490272)) (q (w 0x8644bd844f006a 0x2f5c0f9423181f6 0xfaa11ccca507ea 0xec3c981f30e1e) (w 0x26c43de819b12ca 0x20344df87450e96 0x1a2c35d866f0472 0x52c424813911f6))) (q (q (w 0x1334265821912f6 0x3ec4a581950462 0x132a0cdc44f006a 0xa3211cc1950472) (w 0xfac69987930076 0x1d045eb8ab50c3a 0x8e40f981950996 0x23c44c087d912b2)) (q (w 0x25ec0a5819b1306 0x252c0ca82310432 0x66e227803501f6 0xb840a4820d1599) (w 0x107c1ec80550b46 0x3fc0ce8965091a 0x15646d897b0076 0x1bfc13b84dd0379)))) (q (q (q (w 0x197452a871b0356 0x90439a827113de 0x3945318cf9191a 0x5c06d84e9094a) (w 0x4bc08f88db00aa 0x245c3318a0b0596 0x25bc4cf8ca507c6 0x18dc26583c512f6)) (q (w 0x133434586bb1256 0xc0202ac007032a 0x2f7c2ee843b0916 0x1e4c1f5411f8b46) (w 0x2ad408f89650076 0x1ef467c80e5083e 0x1d143a589971362 0x20340be82790636))) (q (q (w 0x1a2c35d866f00aa 0x212409c88fb12de 0x133410c897b0296 0x113c11884cb078a) (w 0x6540cd82cb11b6 0x47e07d80351296 0xd5417680a1013d 0x4c401d84a500fe)) (q (w 0xfd4226824710aa 0x23c4265899f194a 0x27e2fc8095032a 0x140c26d84fd07d5) (w 0x191c3ef896512b2 0x3943c988790c02 0x266c1e5811d033a 0xc6c4dd87470186))))) (q (q (q (q (w 0x27c406817d04f2 0x23c404a89810c62 0x236c08f89830bf2 0x8c4265819b0596) (w 0x52c424821912f6 0x3ec4a5844f032a 0xc3c1dc411f806a 0x123c16f8008825f)) (q (w 0x2562098c6b70442 0x273c0d581b5034a 0x526406827308d6 0x236c2f9826110e9) (w 0x66e31b81e10b96 0x17dc1308875041d 0x16341be819b0a2e 0x4040a3419b8c6e))) (q (q (w 0x33c0a4414781ca 0x4bc49581470336 0x130c2c6808b075e 0x126c09981770332) (w 0x4c40fe86b7092e 0x33c2045c68b1056 0x5ec23d892b0c6e 0x24aa097c49b1092)) (q (w 0x16a46264149819e 0x14ec3a5810d0f7a 0x20341658b2b1432 0x132c1e28ca5122e) (w 0xb2a086c8fb031e 0xcd4153871f035a 0x122c4d889ef0e7e 0x1d143a386070c1a)))) (q (q (q (w 0x261c50e8cf105f6 0x23ec4b7810d1092 0x25ec56389bb11b6 0x20345638ca4821b) (w 0x4340bb81810996 0x18dc2298463028e 0x22c0a4812f1256 0x47c415844f0cde)) (q (w 0x43601a80fb1296 0x5264c084651255 0x3ec08f882b021a 0x244548246821b) (w 0x66e1b8888307c2 0x260c0a480070bb5 0x252c08f882b021a 0xd6227803501f6))) (q (q (w 0x28ca07dc29f12b1 0x14c163410d8c62 0x14e2b682a10c42 0xbd208fc0070449) (w 0x1c1954149800e 0x7860038bbc837b 0xf42106c00716d5 0x1c1774219800e)) (q (w 0x40e0038102844b 0xa02118c00705fd 0x1c0aa425b800e 0x42e003810a82ab) (w 0xf22135c0070841 0x1c1194271800e 0x9de00384ee8467 0x42140c0070515)))))) (q (q (q (q (q (w 0x1adc13f4007800e 0x104c50d401188ea 0x14c0ba42879302 0xa2e636894a80a7) (w 0xb843938cf51255 0xe7214fc97b1056 0x2d2c1d283450662 0x21cc0eb857909c2)) (q (w 0x261c04988491302 0x1cc450287470fce 0x18dc67a872713de 0x123447d80351256) (w 0x2594323897b122e 0x20ac145829f1306 0x25ec48b848d12ca 0xac01d4093841e))) (q (q (w 0x4bc03983d9194a 0x5dc0c08261101a 0x51c4dd8449158e 0x236c4958637019e) (w 0x256428181c08057 0x2bd419783330ade 0x2604318892b03ae 0x260c24c80f50076)) (q (w 0xa4448b80350056 0xa2c04982cb11b6 0x24e0f9802b9056 0x2b1c0c78c7700a5) (w 0x31e42b683610202 0x5ec4d9831c80a7 0x31e41a280531092 0x245c29d82751056)))) (q (q (q (w 0x18dc06781d312ca 0xa2c01582751256 0x51e049897b1056 0x2124140817b050d) (w 0x20ac24c80531256 0x24c080828b0056 0x7040a389828383 0x164c1d187ac828f)) (q (w 0x28643a3895913de 0x18744068181063a 0x33845eb803b007e 0x244bd8275025e) (w 0x33c0808ac70e1e 0x21b4424403f9256 0x1aec143817702f6 0x24345892b007e))) (q (q (w 0xfe0808ac70e1e 0x1f5c193817b06c9 0x260449586190c42 0x260c24c80f515ee) (w 0x24c0808147007e 0x25ec415802b04ea 0x32c000402b8516 0x30e4000c291018a)) (q (w 0x1f9c0ed873b0e62 0x92c582841502f6 0xfe31886470522 0x63c40680791091) (w 0xe7c24b8ad110d6 0x2244c1808b19c2 0x23ec4b780350d6e 0x3ea03cc82b0056))))) (q (q (q (q (w 0x21d420482610666 0x166c0c083e107da 0x66c0c2880d08f2 0x12643588755048e) (w 0x1e44c0803f1306 0x265c36b87731786 0x33c67a87270e5e 0xd4205892b0c6e)) (q (w 0xac41588fb12de 0x31b44a58291122e 0x152c495403f92ca 0xfe4b2882b007e) (w 0x33840454079841e 0x2c140e689810a22 0x1cc44cb87e714b2 0x24ac67a86370e4e))) (q (q (w 0x85c46d89830522 0xd403c82cb0a2e 0x1e6145882b0056 0x1a0c11783af0415) (w 0xedc43585f30c32 0x33840998a8707b6 0x161c4c1808b08e2 0xa2c01586b70112)) (q (w 0x33c2b589590202 0x236c49580791056 0x24e4b28917007e 0x28141ac82950a7d) (w 0x75c0d681b30e62 0x2c1450b87e70fb6 0x33c294863f0caa 0x78c3c340c58c6e)))) (q (q (q (w 0x11e442481790722 0x18742c58053101a 0x42c24c87550336 0x2604062898315ee) (w 0x33c2b589590126 0x236c0808ac71256 0xd44b2803f0a52 0x245c015896f11f6)) (q (w 0xfe03c828b1056 0x3384049c5b70135 0x1adc04489830116 0x22e01f828b0056) (w 0xcbc0d5854517a1 0xabc0eb8a1712b2 0x2b1c49587c9019e 0x195446d81010e1e))) (q (q (w 0xac2e680350066 0x1e4145882b122e 0x2604318803f09ea 0x1bf446d408b8116) (w 0x2f5c031827312b2 0x269440685150a8a 0x1ac424c875504ee 0xfc04589830b6a)) (q (w 0xac48b828b00f2 0x1e541fb81548057 0x3ac07386c4807f 0x9f42b7820c80f3) (w 0x20c05880af0506 0x15402781330982 0x11d4626880d00e6 0x88c17089810f6e))))))) (q (q (q (q (q (q (w 0x65416588db0b46 0x25ec290802b0516 0x3272045c91712ca 0x3f464c811d06de) (w 0x26e01581950296 0x3c0be80a91019 0x30c64e89bb1846 0x3e01582cb11b6)) (q (w 0x20343a287a30061 0x1e4c0be89970f92 0x39407f88790582 0x26c424800f023a) (w 0x133c04a89810c62 0x260c12385f90932 0x236c32382910116 0xac14581950596))) (q (q (w 0x2acc04a400f92ca 0x126c439809b0ada 0xa2c015819501fa 0x26045118c388117) (w 0x18dc6238c9903fa 0x47449580c3193a 0x26e0158195006a 0x26a057c47503f9)) (q (w 0x203403981a701fe 0x236c01a810d02fa 0x65405789810596 0x17a44c1409b8056) (w 0x22c42480af0136 0xac1458195001e 0x4042ac8708801f 0x14a44c181ff11b6)))) (q (q (q (w 0x3c4bd891712ca 0x22c04881f28117 0x246007802b0516 0x1d1c11e80c3047d) (w 0xbf41818913026e 0x1864310861d00b2 0x40424c8af715d6 0x2564048854f11b6)) (q (w 0x17e426789810fb2 0x25ec146808b048e 0xa2c0ca8965006a 0x2c0a02cc00f0056) (w 0x32640f983150212 0xd458287e70e9e 0x3c10285e91306 0x16405789810c62))) (q (q (w 0x22e015828b032a 0x203446d8101007d 0x22c42489bf182a 0x2c143f3874f0e76) (w 0x308c3188983193a 0x32644c085e9092e 0x3c02c8205015e 0xa2c0ca8965006a)) (q (w 0x26c4c1400f8056 0x1661a68c98807f 0x22e1a6849706bd 0x296c07f820919ed) (w 0x1a5c3e483530f26 0x136c28180bd0116 0x11d40ca82cb12b2 0x24600780f50056))))) (q (q (q (q (w 0x1cec66a80eb0581 0xa443218b050fce 0x27e04f89368137 0x13f401d8c990f26) (w 0x140c04d89830932 0x23ec01a895909b6 0x212446d892b0c6e 0x65400782cb04e2)) (q (w 0x7ca057c28b0056 0x16443940c58576 0x166007802b0296 0x32e58289bd1225) (w 0x22c1d9820708b5 0xd3424b861d0996 0x17207dc1951532 0x794130861d00d2))) (q (q (w 0x4642248ba706a6 0x16406180d5193a 0x3c56382cb11b6 0x3ac65f405d8056) (w 0x3234158816f01a2 0x9e41eb817d0892 0xf6404a880d0166 0x13d447d805d023a)) (q (w 0x236c148892b0c6e 0x260c42481950596 0x245c048852d01ea 0x1e4c0f0847b12f6) (w 0x11d407d8ac70f92 0x3c145802b00b2 0x1a617184ca80bb 0x1e4c09987c900aa)))) (q (q (q (w 0x260c07d805d01fe 0x654007847501ea 0x15614580590056 0x1cec132815d19f1) (w 0x2c1406487e7015e 0x25ec01a808d021a 0xb2c46d892b0c6e 0x260414580591092)) (q (w 0x81c289405580aa 0x16fc1a6861d0a16 0x326404f405d9532 0x126401d879300ba) (w 0x65400780551306 0x15614580590056 0x176007870f03e5 0x57a048c0c500a9))) (q (q (w 0x7ac310861d097a 0x35464e810506a6 0x134c1fb867c813f 0x1e741c4828f00ae) (w 0x7243a384f113de 0x164c01682f31226 0x25ec0ca895909b6 0x1e4c04f892b0c6e)) (q (w 0x236c0808ac70f92 0x15423a805d0122 0x3c14580f500b2 0x9d448b821f0056) (w 0x116a016c97b00aa 0x16fc1a686a504a6 0x1a202bc4990e1e 0x15c64c87c90472)))))) (q (q (q (q (q (w 0xec001879302a2 0x260406589830932 0x16431b8055005a 0x3c01a897b1256) (w 0xb6015828b032a 0x21240078217007d 0xfe145802d00b2 0xf0c22d825503d9)) (q (w 0xd3424b8c2300ab 0x81464c870f0b6e 0xac145802d007e 0x1654118400f801e) (w 0xb600280b68057 0x201201fc42d125d 0xb4c0074059885a 0xb40ff803e80bb))) (q (q (w 0x7fc503402d80b2 0x140168943129e 0x126c0c7854c805b 0x21b4241403f81fa) (w 0x67a034c873156e 0x1122048c643027a 0x2444b380bb1a0e 0x144b489230c6e)) (q (w 0x63c034409f84ea 0x1742a7809e80d3 0xc6a04fc035001e 0x2be0bb811306ce) (w 0x1ffc40c84050be9 0x1344266826f08ea 0x2c045ef860d08f6 0x1ad405787091362)))) (q (q (q (w 0x18dc13a8379059a 0x2bc2b4804c815f 0x9d40028c75100a 0x2ee16688de815f) (w 0xb404f8373015e 0x202a016c00f00ba 0x152c4df88290156 0x1ad40348929108e)) (q (w 0x29644cb874506f2 0xa44002896303aa 0x2ae3188090813f 0x17401a809f009a) (w 0x236204fc00f12fe 0xb443f809f059a 0x2dc4a1402d801e 0x3c463a8548813f))) (q (q (w 0x1404f8191030e 0x27c5038059013f 0x95c089828080b3 0xef40ca8228813f) (w 0x266c33a865302d6 0x13431889130e8e 0x16424c86af013e 0x2be43f8059800a)) (q (w 0x106c4148229006d 0x265c4f7874519ea 0x1abc52f89290e6a 0x75432380af02d2) (w 0x1644b182cd11b2 0x3c0028035005a 0x153c464402d80ba 0xb44878915059a))))) (q (q (q (q (w 0xb6007800500ba 0x160a02cc2cd11a1 0x28f42bf879b0cb2 0x1824523405d910e) (w 0x7c4ed40af843a 0x27bc3c78a950f3e 0x10c60a87350e72 0xb4c2a88005144a)) (q (w 0x3160198966816f 0x28940628547143d 0x1405b8c9715ca 0x2de16682d30b9a) (w 0x112c00286b900d1 0x2022065c0b70322 0x5ec009878710d6 0x25444128125036a))) (q (q (w 0x243c4a1808f108a 0x1454359866f000a 0x742009cc970aa2 0x7c4a0850508ea) (w 0x27bc3c78a950f3e 0xa4460a87350e72 0xc2200fcc970aa2 0x1ffc2f381990912)) (q (w 0x1d7c3cb871518b2 0x232446588d1036a 0x1544009801f119e 0x1acc64b82cd0a2a) (w 0x232448183768027 0x20141b982cd119e 0x2c143f080910f22 0x32c00984a70c62)))) (q (q (q (w 0x2ea009c2d3016e 0xc144ae87970dd6 0x24bc4a786371206 0x1405b82d30026) (w 0x256c2848a5e8027 0x10a00fc64703aa 0x34bc5c24043800a 0x136411b85a113b6)) (q (w 0xfc4004838b08ee 0x91c36086ad0b3e 0x17400f4091800a 0x276c31a81b50f1a) (w 0xb4c36082910122 0x7e51280430026 0x17a425382af1049 0x250c49189510112))) (q (q (w 0xb4c00286c1121e 0x176044841c8087 0x208c0c0827310e9 0x1643aa85e9100e) (w 0x1b0416989211282 0x1742538631000a 0xabc2f4881880b3 0x85440288cf1192)) (q (w 0x174253863100b2 0xb4c166801f0086 0x3c01680050026 0x1b40de400f806a) (w 0x754057401380ce 0x7e14883490a52 0x24aa016c06d1521 0x24ec48b8035884a))))))))) (q (q (q (q (q (q (q (q (w 0x12c0504043801e 0xd541178081153a 0x2c32025c1570782 0x92a02cc31513aa) (w 0x10a40a1405d8302 0x1b64838067801e 0x3c4848711120d 0x2582033c19100ce)) (q (w 0x206021800f000a 0x284c5ad83b30779 0x20fc20c86610942 0x20437380ef03fe) (w 0x129c25c86b505a6 0x3c0a184b50086 0x88c21288ca8103 0x1bd415183ea8123))) (q (q (w 0x7142508a1306da 0x20fc497818f0d5e 0x24446580ef084a 0x20433784251246) (w 0x50c0338043000a 0x12e44834081801e 0x5141b683ea8123 0x1284509818f0dea)) (q (w 0x246c41e86af038a 0x244337822301de 0x14040890f1192 0x3c0a180670086) (w 0x20416680428103 0x2040b389148103 0x2072040c00f0286 0x20440f881b084a)))) (q (q (q (w 0xb4c0214081801e 0x2354015813e8123 0x20fc35381531a4e 0x7fc0c38d010832) (w 0x258448f88050122 0x12e40408005125a 0x2184007804308fa 0xae007804308fa)) (q (w 0x19840048aa909f5 0xb4c0ff8419038a 0x24a440281951652 0x13423a808f0d6a) (w 0x11f425c802b096a 0x2040218005001e 0x248c212890e8057 0x3c0a18043000a))) (q (q (w 0x9d40158569009b 0x4f43f340a18122 0xdc057c39f01d2 0x29544cc801d089e) (w 0x103c680883f1872 0x18c4492892f100a 0x2de3228c0104ea 0x113c01b80d1015d)) (q (w 0x20f468089991872 0x103c21289111236 0x191460082750c62 0x50c050804d016e) (w 0xac0338091001e 0x262a057c0430102 0x2dc05780bb884a 0x3c0a180a1009a))))) (q (q (q (q (w 0x24403380810086 0x2a2c61c402b8056 0x1402026c29103aa 0x243a015c02b001e) (w 0x30744854067800a 0x25a2040c90d0aa2 0x17340218005018a 0x1f4441940a18056)) (q (w 0x18c420a801f089e 0xaa00fc1d50522 0x24ba057c0430102 0x352400f89210d82) (w 0x248c32288050d72 0xb4c0078143000a 0x248a00fc02b0086 0x1425386e708ce))) (q (q (w 0x3c0368191059a 0x7c05bc0430056 0x2ba062c06d0322 0x2440a180a10586) (w 0x19bc062800f00da 0x1b60218805016e 0x12e405584010099 0x50c03680650142)) (q (w 0x109448d8091001e 0x136007814300da 0x3c0a180bb00d9 0x2432026c04d0086) (w 0xb4c36088c90586 0x50c2148067059a 0x10c015804d001e 0x7c2338c5c809b)))) (q (q (q (w 0x142128923100a 0x6440a1802b0086 0x232200fc00f009a 0x20416680670586) (w 0x3c02682d30286 0x3e00f80430056 0x3a00fc11103bd 0x72c004402b9312)) (q (w 0x136c28180bd1a66 0x28245c789768087 0xb62026c5650ac2 0x1f541498be302b6) (w 0x3c31c87cb1362 0x277c0bf40658caa 0x1b602488de80cf 0x9fa040c04912d1))) (q (q (w 0x22048c6b70736 0x1244c240a18922 0x2be024884c8157 0x12c2025c0830095) (w 0x18ac68d40b787c2 0x157c12840bb801e 0x1f5439d8cf91632 0x18ac32687cb1362)) (q (w 0xc52062c00f0c72 0x32e007862b03d2 0x295408880c50909 0x18ac67c81411872) (w 0x163a062c655001e 0x6942c38b4f0612 0x1adc2dd84db0a8a 0x259c047882481d3)))))) (q (q (q (q (q (w 0x3c00f8a60811f 0x3ae024895c803f 0x28d2077c04912fd 0x29841c981cd08f6) (w 0x1f2c4d887d50e76 0x2434008891481e3 0x12448d40119036 0x416024882e81f7)) (q (w 0xfe2084c049125d 0x122c4f7899b045a 0x1d1c1c384510802 0xc5c5378a33181e) (w 0x3c32a86390c56 0x242429889328217 0x44e4f4800e821b 0x49a08cc289109d))) (q (q (w 0x1cc44cd811102c2 0x26343f987ed0e76 0x2cc07b821908f6 0x3004315809500e2) (w 0x1954007863d0522 0x26c26f87da80e3 0xff420080c90cea 0x279c1918c390552)) (q (w 0x20b40df819504e2 0xa44600862b0caa 0x1244f289ff0c7a 0x5f41d640b3801e) (w 0x11ec40085ed04c2 0x179c1f0858d10be 0x123c184800905f2 0x5dc1d641258d6e)))) (q (q (q (w 0x11ec26985ed04c2 0x4c41f0858d10be 0x123c04983090012 0x2a9c0598b1f0d6e) (w 0x27941658a4b0a2a 0x3504007810d0092 0x2ce0078d0d001e 0x3a086c2331805)) (q (w 0x49e46588c90862 0x63c64880950239 0x1ac038412f81fa 0x5f445f887880d7) (w 0x249441f880300ba 0x32404d883c80bb 0x46402e84310802 0x30c097831f00d6))) (q (q (w 0x18ac19182ab14aa 0x292400782911802 0x335202ec00f0092 0x10c4497406b8222) (w 0x49c02e807181f6 0x136c26e85150b76 0x24a202ec00f0092 0x17408cc9150862)) (q (w 0xf40598191001e 0x244095405d8596 0x168442b4091801e 0x4440e6807b0a1a) (w 0x46203dc0cb14c2 0x644048c00f0122 0x3c49380b300ba 0x174c42b801e80bb))))) (q (q (q (q (w 0x11244cb89b104d2 0x33d406787271a3e 0x3a059c00f0c56 0x26a093c05d0652) (w 0x18ac04684010192 0x472046c00f1802 0x105c52d826b0412 0x22c34b800906a6)) (q (w 0x2f40218aa10996 0x9c445a808d1232 0x14540598d37032a 0x1244ba84db0a56) (w 0x242c4838d311222 0x49c00785370b9a 0x10e02e82cb0226 0x3c02e85cd17f5))) (q (q (w 0x12449f40438086 0x232421888ca80bb 0x3c60082448117 0x3c165808a811b) (w 0xfcc00085a68137 0x44414887311802 0x18ac32687d50e76 0x1e8c42f40b3801e)) (q (w 0xd3456380090256 0x26c67c80f101ca 0x1cec3a78517011a 0x2924315864d0faa) (w 0x2f600780490596 0x297c08882430629 0x30e452a80b50376 0x1245248c010c56)))) (q (q (q (w 0x98426340b5801e 0xc241f0885f09a6 0x345c24780930012 0x3ac03680b50156) (w 0x1d3c39d8731017a 0x10c315864d0faa 0x1241658a490a2e 0x46400740ab801e)) (q (w 0x23a055c03d0156 0xb2c46980c50166 0x1f3439d87311336 0x10c315864d0faa) (w 0x1241c0808112be 0x64405580b5801e 0x24f416581f68157 0x19343e6899b168e))) (q (q (w 0x3c0c8862b0c72 0x10c007805d1266 0x2cc1a040bd8156 0x3ae021800f0c72) (w 0x7a078c35b001d 0x30c23d80bb1526 0x192c27483d90076 0x33e4072800f0b9a)) (q (w 0x20042188802803f 0x9c407887e3003e 0x26c06580eb032a 0x1cc44d882f70596) (w 0x1f543e5874f0e76 0x10c31580b50c9a 0x3c31c80bd0156 0x2ae0248070803f))))))) (q (q (q (q (q (q (w 0x64400f80bb801e 0xf6c24e810c803f 0x18ac046864c817b 0x10c048800f0c72) (w 0x324035408d803e 0x1f5439d87311872 0x244148864d125e 0xb2c0468a4900da)) (q (w 0x3c3158049016a 0x7c26e80431802 0x2362a0800e80d7 0x26c417b807b0135) (w 0x1f2c3a7873b0e62 0x124315864d0faa 0x136c281800f0c72 0x1ac2e6801f0086))) (q (q (w 0x3c0248071016a 0x2f411a401f8322 0x239c00740438d62 0x1214155406b803e) (w 0x1ee007862b0552 0x1d1402289970001 0x30cc43c816f1376 0x300431581830082)) (q (w 0x6007863d0522 0x3c27a898900d5 0x1ae2178190808b 0x18ac51e802f0829) (w 0xbe148800f0caa 0x8ac03285b10e41 0x1954600862b1782 0x266c3ea874f001e)))) (q (q (q (w 0x19d41c389470f9a 0x3c32a82c50c56 0x134a032c7cd1336 0x1adc568848f0762) (w 0x11d403d8431122a 0xb841a081950256 0x7c39887cb0322 0x102c05982910056)) (q (w 0x1f5439d811119f2 0x1241c0862b0c9a 0x2460078045011a 0x123c26982df1a45) (w 0x26e46788d9163a 0x59426583c50539 0xdd44aa8b7308f6 0x26c2d18bdf092a))) (q (q (w 0xfcc40c8475032a 0xbdc00f87d50e9e 0x18ac32687cb1362 0x102c02280490702) (w 0x26e04688cf001e 0x2c74059c48f00d1 0x26c41c80fd0ab2 0x1f2c04888dd119e)) (q (w 0x1241c0862b0c9a 0xac00f800f008a 0x3ea048c08d0816 0x244055409b8862) (w 0xe1c10d4091801e 0x232c28383a500ca 0x3004062857b058a 0x266c3ea87310e76))))) (q (q (q (q (w 0x19343e589b10f9a 0x11402483810c56 0x234205801f001e 0x24454d802b0caa) (w 0x18ac32687cd1336 0x3c02280490702 0x295c03c827a8157 0xb0418b82db02da)) (q (w 0x1e3c3a78c0103ba 0xa445e187cd1336 0x30e406880c90e76 0x18ac32687d50e62) (w 0x3c02280490702 0x24bc0368c3904a2 0xac00f80910156 0x19343ea873b0e62))) (q (q (w 0x1241c0840b0c56 0x1b60078045011a 0x146448c80111215 0xac00f851f0a4a) (w 0x3c036808d0816 0x7424084348023 0x76c07389bb019e 0x155422e817b1442)) (q (w 0xe04600862b0022 0x149414880450092 0x234205802b003e 0x2ca008c00f00da) (w 0x2fec485883d0d6e 0x7c29280111232 0x102c022800f0056 0x3c446806d011a)))) (q (q (q (w 0x1ea008c06d008a 0x13dc05f8b0d0fd2 0x243a00ec29103b6 0x12dc000801d0866) (w 0xe04205862b022e 0x3c022808d0092 0x34fa000c01100da 0xbc227899f0142)) (q (w 0x200403983e7014e 0x1d44130810b02fa 0x2fec4858195120e 0x14540228c011166) (w 0x7c292851f0a32 0x76046840b001e 0x15543a284f70371 0x1241c0801d130e))) (q (q (w 0x102c00f800f008a 0x114410d401d811a 0xa1401787f308c2 0x30040948907012a) (w 0x7c00780490702 0x15b40b889110816 0x126c0c7804510e6 0x23441e80fd1216)) (q (w 0x22cc4168906805f 0x126c2b6824f005e 0x20f443980fd031e 0x7c292801d1216) (w 0x12420580450002 0x1b428a800f011a 0x11444680110caa 0x1b469c806d001e)))))) (q (q (q (q (q (w 0x60078049008a 0x2008c3f3001d 0xac0c840018596 0x4940858918803b) (w 0xc5200fcc0102f6 0x1f1c017c00104c6 0x29cc0078c010c56 0x192c0f940458002)) (q (w 0x2452036c00f0002 0x24a2039c8011952 0x1cc21888031952 0x194489812b08ea) (w 0x6541ad802f137e 0x1f543a782bb1412 0x431586390c9a 0xbe00e806d001e))) (q (q (w 0x132c00483e10d75 0x1243258ab5099a 0x19624d8873001e 0x113c5828567101d) (w 0x3c000862b00ca 0x1ce0808ac7032a 0x1c3459d867f0311 0x554039847500ce)) (q (w 0x2f3c0288361033a 0x266c01788730936 0x19343ea87cd0e9e 0x3c315864b0c72) (w 0x6540368101023a 0x112017c0bb003a 0x1d3c39889b105ee 0x18e432687d50f96)))) (q (q (q (w 0xe4061800f0c56 0xbc06a80db033a 0x24bc04d800e805f 0xbe0078049005e) (w 0xbc0088341001d 0x4605d800f06b6 0x1942278b050255 0x440c780fd158e)) (q (w 0x19343e6899b003a 0xe6007862b0c72 0x31bc38781e70139 0xf2c009872500a6) (w 0xd840c78001023a 0x2f5c31080fd158e 0xeec55840138936 0x1c94637817516de))) (q (q (w 0x25c184404586c2 0x1140d0826f029e 0x4c1ca80e3004a 0xd845eb8ac70c42) (w 0x21cc017803900da 0x4424d818f01fa 0x3c0248071003a 0x47403a80008023)) (q (w 0x262448540138202 0x76000800f0a7a 0x232407480331231 0x2c443e787c501f6) (w 0x149c29c853d003a 0x760088001001e 0x96007804101f5 0x11cc135804b0025))))) (q (q (q (q (w 0x7c40d81950f26 0x3a4004890707c2 0x20f4012890b158e 0x3ec08085330a72) (w 0x1dec58885bb0a7a 0x1f3c28a87c509b6 0x740088001001e 0x7841d1823a8027)) (q (w 0x24015890b0936 0x1f142dd80131456 0x4429e8b110f9e 0x74080800f0002) (w 0x3e1a680d28003 0x1dba000c0010119 0x44d4401188f6 0x76000829a8027))) (q (q (w 0x2e2200fc25b0be1 0x41a012c00105d2 0x73c3c0402b8b46 0x243a017c2bd0582) (w 0x2ea2019c0fb0276 0x44564039868a 0x193400889468083 0x1dfc3b740118a4e)) (q (w 0xca022c52703aa 0x148c0154033851a 0x12e0098ca28057 0x2472028c1d506e9) (w 0x149c32684110022 0xe1416785d11076 0x14e00081090c8e 0x68a032c001059d)))) (q (q (q (w 0x191c31283a91a76 0x1be44df40678a4e 0x21ac1ad80e51006 0x10ac01e8873083e) (w 0x19c2e886b7120e 0x1df4262847b068a 0x207403281d50a4e 0x2494190810900a6)) (q (w 0x14e323804b123e 0x165a033c0010da9 0x1adc012811f0b72 0x1b600080150ba2) (w 0x194036824d0805 0x24ac08480531246 0x2494494891f00ce 0xae2029c04b0642))) (q (q (w 0x406f40678002 0x1ce000824880e3 0xad203dc0010565 0x4173408d8002) (w 0x25600082e88123 0xada04bc001038d 0x4178409d8002 0x2ae00089ec814f)) (q (w 0x522059c001088d 0x419640b58002 0x2f600080d68177 0xb2205fc0010709) (w 0x411240c38002 0x32600083ce818b 0xf4a006c0010019 0x41ea40cb8002)))))))) (q (q (q (q (q (w 0x560008014819f 0x101a068c00101b9 0x405c40d38002 0x1e00080068173) (w 0x38206ac0010385 0x419e40d78002 0x36e3d0897a8003 0x174402580bf0321)) (q (w 0x149c022864c817f 0x13b206ec6470c52 0x1adc009819907ce 0x37c19c880c81bf) (w 0x245c424852902f6 0x123c03480dd1056 0x75427a81910d6e 0x12e401e8013017e))) (q (q (w 0x1942e8804b00a6 0x386009897a817f 0x19405f893901ba 0x260a05fc0530972) (w 0x4c00380e38136 0x14c2e884b9007a 0x3bc0704007817e 0x642003c0bf000e)) (q (w 0x13a428e40bf8096 0x21ca074c0d1023a 0x37404d40398072 0x3ae0be83388137) (w 0x1fc069825b0161 0xb407480ff012e 0x16c40f7407f81a2 0x1fb414b874f1336)))) (q (q (q (w 0x11ec4c78a470fe6 0x96c12f856d083e 0x7c406a812d023e 0x2c03980bd01ee) (w 0x3ac40683e700fe 0x18bc26e8159061a 0x4c32a868b122e 0x89a005c0d1032a)) (q (w 0x5343858067132e 0x25c13984cb0402 0x1d4406885b0426 0xf2c185817100be) (w 0x2ec2b6811d01d2 0x212443980fd0936 0x19bc0ca80d10016 0xe2005c68b0026))) (q (q (w 0x18443ed8849140a 0x28cc20a8b0502f6 0x16bc005882b08ca 0x13d432a81070b42) (w 0x245c29481d50c5e 0x2d62005c0130136 0x17a4406882b04e6 0x14a400589830eaa)) (q (w 0x13d4009809b122e 0x275a005c1d50cde 0xb5436283830032 0x11c0798cd70e36) (w 0x16c40908613052e 0x26c427c8a59057a 0x1cec38a876d1336 0x1d4c2d785ad0e9e))))) (q (w 0xfbc3ea87cd0f96 0x109c541864d0caa 0x191c02485270ac6 0x32ca00cc1d50c5e) (w 0x6401cc1431206 0x19405f800b0642 0x5c053000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140204712927389),(2,2040039),(3,8449428509068394029111),(4,14631420108),(5,8892362067905746886711),(6,9335083949871146320005),(7,127008023109791),(8,4361032539338484134250017441898537),(9,249),(10,132506655170733),(12,4340745176765417393725975323664425),(13,9335079445721493717047),(14,124259512541371),(15,72846562344937562891042961),(16,126033025614159698469126149),(18,1153060609002873019),(20,8302030241950000717958),(21,4686022496006084943913),(22,1116972981668618360),(23,1000349247847516409075010445334),(24,4868335443788174236634706569470088),(25,70620267907936101903044045565963198505),(26,136347495620681),(27,1080987620459790493),(28,8892362091552092127317),(29,1080990919061856388),(30,1753174),(31,1035951623783301279),(32,2039880),(33,9408924972660920459489),(34,933471774069999008747316764713),(36,2089081),(37,97),(38,25637666923),(39,77380107905922524633079953),(40,124826276857169123924697129),(41,1031424377742852151),(42,328071750930453038590442319797388584206377),(43,631424986422679044703336316969),(44,572025880072536112),(45,4685968447312864141353),(46,117656200880214),(50,40),(51,103366039732372),(52,9445768917363275260063),(53,15033376853),(54,1085494519159070844),(55,1148557008301646030),(56,1220741),(57,1466515),(60,14647012062339440762884),(61,1548467),(64,126452293902438),(66,572025879736918057),(67,4685981958111276490793),(68,1148557009375469783),(69,12214804534),(70,1466533),(71,1035896090862026780),(72,12685107357),(73,9445818460258180980943),(74,16980091067),(75,15369281669),(76,72543186926155968013262889),(78,1548453),(79,9408979020254428274903),(80,1013432526134952140),(82,97019248719316160239206408),(83,16980091037),(84,1013431975707648145),(85,9999908892),(87,86869875302430),(89,2039862),(90,12685000861),(91,132506252427473),(92,52291945368091361784529041),(93,118208171581587),(94,14429667475),(95,224),(96,118210050629779),(97,183),(98,1153060609002799278),(99,4237311747681774469810101278292298413587349508),(100,1062975421309100165),(101,8892402629997194158262),(103,9335065899184659005580),(104,1286293),(107,8117414167029421940869),(108,17114726521),(109,136355548889173),(110,64984448822273225831931945),(111,9335137992516717125752),(112,16107110512),(113,139654620758101),(116,720662262109585553),(117,3837251552646923542545),(118,4685968447862754172966),(122,1148557008704381143),(124,2535603292889062655211326757535792),(125,8456708168),(127,1117010915222388856),(129,1040453574142976132),(130,85770363674652),(132,8456708180),(135,314474553079813667132507963450),(138,981897982155620454),(141,767558491579571867796048625668),(143,12483674284),(152,9335137992517187502295),(153,9150598493086072537208),(161,14362280022),(168,9408970008107035582668),(185,77077876473534114012848285),(198,716154814057291909),(200,1835104),(201,8117490733720443977873),(206,9798992004),(212,882795697455374469),(236,38387896246749454301323311),(240,1040453574142902404),(250,572025880273862760),(253,9372081020809457844379),(257,5192928284428276736204644489552054),(264,262470492295739760873408970758),(268,8191322755906690662532),(272,1139543211977195725),(285,1085494519158907076),(291,140203169374423),(300,549707643026093256057979797638),(301,132503634845841),(302,8117504253867792105581),(307,539068416266718458408634578121970246172713),(310,9335079443514820132892),(325,16644833400),(350,170427993604118),(360,1040453574143369366),(361,2039848),(362,7748194943147648823083879702560799),(370,1396185707164614678),(373,4686022498755333718048),(379,25636626539),(388,139103322218702),(396,4612208498112744235040),(399,70126220951342273057243279),(400,1491011),(402,175924612145169),(410,14093884496544902553647),(413,1148557009174143191),(415,15302492357),(416,10469974044),(417,15302434948),(419,32702415033070910310111986987623380248706257633324),(421,12027736550504854511622),(423,127243279797535159286792200),(424,12281905236),(429,10604191774),(433,13134568225872584286281),(437,15053020595190753755202),(460,531457195313987606),(464,13577312602189103489072),(466,208915598630997),(468,4612231018860465348637),(469,116010960257179),(485,999917325514866823),(498,8053899348),(503,4686017990757190131753),(513,314474553374966074263160537154),(529,4612194980715517157393),(540,72846340952475784269037701),(542,13208422760010325221414),(543,20605326116852563699248948854506668076),(545,4686036008453496102941),(567,140202162569375),(574,16711860310),(580,9445746393866841620625),(583,1153060607929049303),(585,15237479035874883067945),(594,990895282651799685),(595,138555176222816),(604,8322211925),(607,122060220711073),(618,208915598770268),(624,1711436586065502237),(626,107598235323386772274356229),(627,93696104699460626541699079),(643,572025880273813596),(647,25300967465),(672,1753209),(673,4464643554372999774249),(681,725146068379926632),(685,1117020816129425449),(686,74960116151608251987828777),(694,15436669071),(697,1153045206041075745),(698,37783101282021517358784529),(704,100063678996534),(725,77380144799409572540940448),(729,2555860942180513008015369606545454),(733,1085494519158989007),(738,1139537164662259740),(739,968361340992364677),(744,2064508),(746,4686017994055791927325),(752,15033376852),(755,1153054010859290769),(764,140202833797267),(766,36574286156372233718849553),(770,572025877857435677),(814,1878070867561734170),(848,4612235513110284541984),(869,572025879736918064),(879,1085497268072390820),(881,3481873),(889,287234733911821991750637264932),(892,1445722007819182102),(899,38387859407305048609513501),(909,1783483730447679532),(911,1819512527466643500),(912,1842030525603495980),(914,549710363109187388973622886534),(921,15385147566807795408964),(925,3547447),(927,14942340130748496445506),(935,3547457),(938,1148550411231879313),(939,1144032512986611838),(940,3318087),(941,3449161),(944,1693419988264484965),(945,14610298737421724516418),(950,3416405),(963,3837251552646789333009),(967,3416421),(969,1013422626704695429),(972,31133566412661804285370376),(990,3481969),(999,126451958226985),(1020,68009641239055924328562821),(1063,8892344050210917433480),(1081,123709488152735),(1102,119988322814690197361541124),(1123,545000433883349024),(1137,13577366650332836864017),(1139,991319),(1140,15301812341),(1143,1153045214564933789),(1147,13577312605488242360361),(1153,136905372770529),(1154,125352446558293),(1187,572025880273813598),(1194,21475762221),(1200,139103657705574),(1219,21475090461),(1223,1720444885033271351),(1227,3383607),(1229,3416445),(1230,126451958202453),(1231,8302025743298712567953),(1233,4612194984565083021344),(1239,140202162667679),(1240,3383679),(1247,175924612161553),(1251,247724370334842902),(1254,123709756727443),(1268,125352446664809),(1273,9445872508949925167261),(1277,3449209),(1282,3383655),(1301,120410952949910),(1305,572025879938170912),(1316,139650191532151),(1324,1396185707164614694),(1362,936835043887792261),(1370,8302025743298712887456),(1374,3121509),(1379,123709756727446),(1387,9445746396066401747101),(1390,309521885896220996390659399721),(1392,1080990362929848404),(1393,1044962122310688903),(1405,138553766912117),(1410,1711437685778710620),(1414,1720444885033468014),(1420,1720444884831944759),(1435,1117018059497611305),(1437,8117414157133615906949),(1445,1711436585662906427),(1505,1396172513025081391),(1506,7674638256168252850309),(1511,123709488251039),(1518,4464634540572782354461),(1536,67),(1543,572024230804963360),(1567,8892344075504718553248),(1571,123709488226439),(1573,8302034746649542385821),(1578,122060489285782),(1582,16913186940),(1588,123705862881296),(1595,4503234731599910820776388678795406),(1601,13872514559911377379369),(1608,1040455223410417811),(1612,9150598491985956544632),(1626,16643711061),(1638,633902378359604195426653110374),(1676,1139534415614607388),(1695,1013431976714698897),(1697,70126220951312032729301127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2c02982d301b5 0x6406e897e808f 0x2c02380e10092 0x1e0298321000e) (w 0x1f3c0348bdd1089 0x1adc247806d011e 0x16e408f400b8ba2 0x2a00ac0150196)) (q (w 0x240c00a89650c52 0x19435b803d004a 0x12c2e884b90b0e 0x7d40fc80588017) (w 0x136c0e6850d0b42 0x158420140158a8a 0x2200cc32103ea 0x2b8c041819d139a))) (q (q (w 0x65442780ad178a 0x171c081402587ce 0x2004012831f0936 0x11e068826104e6) (w 0x2b1c06585890011 0x271c17580e50b42 0x1662dd80491492 0x2411d83910325)) (q (w 0x9412d801d0122 0xc7c41e817d1002 0x3442dd854509b6 0x40c04b8438803b) (w 0x151407e849b1456 0x7402c406d8b76 0x16ec2a284db008e 0x1194221401d80da)))) (q (q (q (w 0x20f400e881b008f 0x5400c853d00da 0x29243178655133a 0x2fc005804900ca) (w 0x3a200ac053000e 0x2a9412d87570182 0x204463483e7004a 0x14f41d485fd020a)) (q (w 0x1b407d80af063e 0x20426d85450b76 0x2c3178065002a 0x14c0248a49000e) (w 0x14c213803d017e 0x663178046802b 0x760ce80ff1a85 0x4cc56b85eb0995))) (q (q (w 0x25c3c986df0872 0x32640ca806d0a8a 0x7ea012c9030b76 0x7403980bd07ee) (w 0x20ac0ca80d1004a 0x10c42489830032 0x259426d854500da 0x2c01c866f1206)) (q (w 0x5405f800700a6 0x64c050803a8017 0xea00ac0d1094a 0x65407e849b1676) (w 0x564cf8014803b 0x7442389bf1016 0x7623a8195014e 0x5c012c0790235))))) (q (q (q (q (w 0x1406d40398076 0x14c003800b12c6 0x13fc1d385b2800f 0x236a005c609087a) (w 0x236448180438116 0x1e003804b119e 0x196c4aa83a1087d 0x1d143db88f70bb2)) (q (w 0x1442d180870056 0xfba023c53b04ea 0xca028c92315c2 0x18a432687d30862) (w 0x192c32185cd00a2 0xce03280070a72 0x2592020c041122d 0x11c02040518026))) (q (q (w 0x194003832109ba 0x2602019c03300a2 0x28ac0064053894e 0x3f424d800f0206) (w 0x18a42a1405989b6 0x14e4321890700db 0x292039c065000e 0x18c1eb89bf02fa)) (q (w 0x54401407584ea 0x29c0ab807700ea 0x2ac1a08d19032a 0x3203fc4310b9a) (w 0x2b1c23d803b05a2 0x1be44d880e51632 0x1c1c18d85fb0e8a 0x173426d807f02f6)))) (q (q (q (w 0x1c05f853904ea 0xcc2e8807300ca 0xcc02c835a801b 0x362e8800d017e) (w 0x1dc03a80151019 0x34423a80a7019e 0x1d600285cd032a 0xda203bc1230cb9)) (q (w 0xd2c1e6833100c2 0xb94273836b00f2 0x14ec321860d0cb6 0x2c6423d803880ff) (w 0x1c8438d875900fe 0x102c32185cd0e3e 0x1f4010403989ea 0x84406681af00c2))) (q (q (w 0x139c13380e700f2 0x190c306865b05ca 0x1ef43a289970e8e 0x9d40bd831b0e96) (w 0xaf414c889c8043 0x99c00b807905ca 0x2c6423d84870076 0x265c2e680390042)) (q (w 0x1d243ad87451362 0x5ec18d874b0f7a 0x16a447b402184ea 0x296201cc53b078e) (w 0x190c0e783350c1a 0x82030c9b1132e 0x1ef401c806100ee 0xc6c3a287470e96)))))) (q (q (q (q (q (w 0x212403a882b02f6 0x24ac4b7891700b2 0x1419085d1001a 0x1c13a80bf0066) (w 0x143c641400d80ca 0x1c00680650c86 0x1954015890e8067 0x1660328007001a)) (q (w 0xcc02c8005122d 0x194015805080b3 0xcc003800d0caa 0xf1422780f880a3) (w 0x121c26884cd021e 0x190c586898f08f6 0x326402740798caa 0xe62027c1950912))) (q (q (w 0x263c03c80a302c6 0x1d143a589b10dc6 0x18c1eb89bf02fa 0x190c0ca804f101a) (w 0x1a2c35d853b0c5e 0x1814415866f0b9a 0xf2c014404f84ea 0x344439800f099a)) (q (w 0x13c424818b0936 0x14400286bb1056 0xcc1f2860500b2 0x173419082750056) (w 0x19bc05f80650d16 0x36003800d0caa 0x1502014c0730081 0x3401e8035001a)))) (q (q (q (w 0xd616980338052 0x137462e804712c1 0xd401980050642 0x11e003800d0052) (w 0xae325802b07c9 0x34014842508f9 0xd401986550056 0x24aa006c047000e)) (q (w 0x3ec48b40298212 0x17449d402b801a 0xa4218802a8067 0x2f0c1a34035801a) (w 0xe9430686090aee 0x266c27084d51696 0x1d1c18c8997140a 0x18bc4c3817b0e8a))) (q (q (w 0x31da023c64708ca 0xfc07e818f0ada 0x91c023884908de 0x17e424c896f12ca) (w 0x1094015403f9056 0x560cc8014808f 0x40c027c0710b8d 0xc405c809880a3)) (q (w 0xf7401680e9154a 0x1fe40758009101a 0xb60ca80d102b2 0x5cc31080b500cd) (w 0x25c0168849135e 0x3440ca83cb033a 0x91c0ea85f90932 0xfc2e8402d89ea))))) (q (q (q (q (w 0xc8427a802d013e 0x12c0c880290b9a 0x260c03280070a76 0x1ec00a402d801a) (w 0xfd4265862307d6 0x54402b8115006e 0x65424c803b0006 0x3241c68c4a8063)) (q (w 0xec26d80310f26 0x73c06340318932 0xcbc27382bf0812 0x13c430686010c16) (w 0x1db44cd856f09c2 0x1d143a389a3132e 0x1c190898702f6 0x166232862f00ca))) (q (q (w 0x1c9403382dd0755 0x3f40c785c70c42 0x20ac02c8849135e 0x5c03880970062) (w 0x3d401d85d10006 0x1264016896509b6 0xac01a896f1306 0x64401480070b9a)) (q (w 0xcc032804b001a 0x340148047001a 0x160446d40038026 0x3600188cb05a6) (w 0x2cc46d8a4900d9 0xb6027803a8057 0x14ec015c02b1195 0x3400380031192)))) (q (q (q (w 0x36400988da801b 0xc00385cd001a 0x178449540038186 0x18e432188da800f) (w 0xa2c0358006801b 0x168c0ea80ec800f 0xc48289208063 0xd40098958806b)) (q (w 0x123c2d540358006 0x6544f9803b8d6e 0x1712023c6b7014e 0x2f743fa404b97ba) (w 0x12c04983090bce 0x12e02386b7137e 0x134a02cc0691089 0xc2400483e10aa6))) (q (q (w 0x123c02580590126 0x19343ea874f0d6e 0x166012871a8097 0x2f74423849b0059) (w 0x7441483251016 0x2fc022804b12c6 0x14cc32687d50e9e 0x19431c80350c4e)) (q (w 0x206200ec03d0ba2 0x2fc02380c30baa 0x63c110803a805b 0xb441c80458936) (w 0x2362016c0bf0186 0x14cc313802d0186 0xf400e8065006a 0x44201401d8ba2))))))) (q (q (q (q (q (q (w 0x26c417b801d1802 0x189c299864d0f96 0x22a008c639006a 0x150403280110186) (w 0x1e641a284be8023 0xc2401d809312ca 0x4c35b81310442 0x265c03b8058803b)) (q (w 0x6c40db87450e8e 0x31412087870626 0x18c00e84970612 0x20ac0be8273122e) (w 0x37c023896f101a 0x190c05f86b70026 0xb629a8040803b 0x30c42488db003a))) (q (q (w 0x194009897b008a 0x300401a80bf0ba2 0x19c455e8362803b 0xd3402a403b8c5a) (w 0x5c10c403d8b6e 0xbc01283db01ca 0x1d8c4cb83cb0996 0x1d1423d848b0e7e)) (q (w 0x303c227845108c2 0x19543508a33062e 0x25bc32180350c5a 0x64415819501a2) (w 0x5e05f80131256 0x1fb41a1825d0e65 0x4cc4c787930106 0xccc1f38d3f08f6)))) (q (q (q (w 0x4c4958159122e 0x92017c003017e 0x1fb439d878f09ca 0x1c6c2be82d50fe6) (w 0x195426b81d90076 0xb5c00f40258c86 0xec01285a10ade 0xf44b2855b00b6)) (q (w 0x326456e8133188e 0xccc017844f08e6 0x5f440683e7122e 0xaec32a8035002e) (w 0x24ac00c882b12de 0x5e00180bf0026 0x3c64c8c3f0011 0x2034139879912ca))) (q (q (w 0x2ec08e80e900be 0x126c00980d1158e 0x21cc1a280fd031e 0x124c02889648013) (w 0x9cc582880d0fb6 0x20ac495860508ca 0x126c43983450012 0x4c01680171092)) (q (w 0x7431680bf1802 0x260708065006a 0x2400980c311b5 0x782004c0110286) (w 0x239c004401181fe 0x24ac65a8008802f 0xc4004c013002e 0xc474864c802f))))) (q (q (q (q (w 0x29c00a88068033 0x9b441188e90bfa 0x2fc25a893312b2 0xc0048b370b9a) (w 0x242878760802b 0x10403a8142803b 0x23c00a801d1056 0x174405f84b5002e)) (q (w 0xac0018009166e 0x34004868b166e 0x6a00ac0650006 0xe4010401b8006) (w 0x641f289650082 0x1ef43a489fb1802 0x18459b80170e96 0xc6c3a380770e8a))) (q (q (w 0xc0bd800904ea 0x236a00ec0bf0036 0x13400e88d10ec2 0x1d143a489b113f6) (w 0x19459b82750636 0x24345801502f6 0x5600185d1001a 0x5600a835b1091)) (q (w 0x33c03380950755 0x9643108023004e 0x2f3c03885c70aba 0x23c007810306a6) (w 0x3f44398b37002e 0x2425a818f00ca 0x6c00180bf0936 0x7600a85d1017e)))) (q (q (q (w 0x2ad4067838f07d5 0x34405d84cb01d2 0x63c07e887308ea 0x7446688190936) (w 0x174400485cd017e 0x143c00c401d802a 0x4d200cc0650012 0x188412c8067012a)) (q (w 0x2f3c62a818d004e 0x32441a980710aba 0x644b28011001e 0x3f44398b37002e) (w 0x34004818f00ca 0x2fc00d849b0272 0x7400a85d10006 0x15cc463400f8086))) (q (q (w 0x27a405f89470a0e 0xc337800915f6 0x25640428064802b 0x173433786bb002a) (w 0x34001868b0012 0x2542006c0c3001e 0x3e00188d1002e 0xf92006c0130019)) (q (w 0x3200ac8cb002e 0x148c007401791ce 0x256400289510012 0x12e2002c003002e) (w 0x1429780150d96 0x34004806504ea 0x5c0204005802e 0x5c0068351084a)))))) (q (q (q (q (w 0x2f0c0054005800a 0x194002860d03aa 0x1400980288013 0x2c00280e28017) (w 0x340248916801b 0x1bc2df8202801f 0x1244c086ab0676 0x56001800d000e)) (q (w 0x65447780b709a1 0x3400386b10932 0x1240448980802f 0x18040048ccc8033) (w 0xe9433a857d0ca6 0x265c502899b0e66 0x23ec4b787450e8e 0x173402489590c66))) (q (q (w 0x2032004c0030016 0x119400483250eaa 0xccc46d80171056 0x1244ac800f0a6a) (w 0x1c00c86b10932 0xc0058065001a 0x54402b40098186 0x1bcc06b8965006e)) (q (w 0x6a40d5808d013a 0x3a41e5833f01fe 0x18cc2fc80d10152 0x402985710932) (w 0x1244ac897b096a 0x2c0018065032e 0x25642ba880d002f 0x4029897b04ea)))) (q (q (q (w 0xc0328049096a 0xf5c1a787ba8033 0x20341a2806311c6 0x14d4199801708de) (w 0x14c4bd827512b2 0x19402484b50002 0x64424800b0006 0x24003800f11b6)) (q (w 0x6061800d0092 0x212200ac0090029 0xfc0bd8011009e 0x15c4232880d1346) (w 0x256446d80150846 0x1c24c800f11f6 0x4415800912f6 0x194005800d0092))) (q (w 0xca000c0c30006 0x2c0078001084a 0x13000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s2749243 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3906 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1014 u28 28),(R u44 Z2130 44),(R u57 Z2919 57)⟩,⟨⟨Z287,Z4014,Z287,Z287⟩,Z1218,Z2390,(R Z3205 u122 122)⟩,⟨⟨(R u76 Z548 76),Z4100,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1596,Z2619,Z3493⟩,⟨⟨(R u32 Z791 32),Z4165,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u37 Z1908 37),Z2776,Z3746⟩⟩,⟨⟨⟨Z61,Z3952,Z61,Z61⟩,(R u85 Z1069 85),(R Z2222 u123 123),(R u121 Z2944 121)⟩,⟨⟨(R Z352 u69 69),Z4031,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1280 121),Z2418,(R Z3260 u123 123)⟩,⟨⟨Z619,(R Z4116 u106 106),Z619,Z619⟩,(R u37 (R u1 Z1672 1) 37),Z2653,Z3525⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1960 37),Z2806,Z3792⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3971,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,(R u101 Z2307 101),(R u57 Z3011 57)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,(R (R Z1364 u28 28) u31 31),Z2469,Z3318⟩,⟨⟨Z684,Z4133,Z684,Z684⟩,(R (R Z1760 u100 100) u106 106),Z2672,Z3596⟩,⟨Z925,(R u101 Z2000 101),Z2850,Z3832⟩⟩,⟨⟨⟨Z157,(R Z3994 u100 100),Z157,Z157⟩,Z1182,Z2346,(R u121 Z3132 121)⟩,⟨⟨Z502,(R Z4079 u100 100),Z502,Z502⟩,(R u85 Z1487 85),Z2562,Z3385⟩,⟨⟨Z737,Z4149,Z737,Z737⟩,(R u44 Z1829 44),(R u37 (R u21 Z2716 21) 37),Z3663⟩,⟨Z967,Z2051,(R Z2885 u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1029 92),Z2142,(R u57 Z2923 57)⟩,⟨⟨(R Z297 u69 69),Z4018,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1227,Z2401,(R Z3210 u122 122)⟩,⟨⟨Z557,(R Z4104 u100 100),Z557,Z557⟩,(R Z1600 u96 96),Z2639,Z3505⟩,⟨Z805,(R u101 Z1932 101),Z2791,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1079 21),(R u44 Z2228 44),(R u57 Z2949 57)⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,(R (R Z1310 u28 28) u30 30),Z2425,Z3292⟩,⟨⟨Z645,(R Z4120 u106 106),Z645,Z645⟩,(R u101 (R u65 Z1698 65) 101),Z2657,Z3564⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),Z2814,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1145 21),(R u101 Z2320 101),(R u57 Z3015 57)⟩,⟨⟨Z469,(R Z4053 u100 100),Z469,Z469⟩,(R u92 (R u76 Z1423 76) 92),(R Z2482 u108 108),Z3323⟩,⟨⟨Z702,Z4137,Z702,Z702⟩,Z1773,Z2677,Z3616⟩,⟨Z930,Z2019,Z2856,Z3854⟩⟩,⟨⟨⟨Z173,Z3998,Z173,Z173⟩,(R u32 Z1191 32),Z2353,(R u121 Z3144 121)⟩,⟨⟨Z528,Z4084,Z528,Z528⟩,Z1533,Z2568,Z3425⟩,⟨⟨(R Z749 u31 31),Z4153,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1841,(R u101 (R u85 Z2742 85) 101),Z3670⟩,⟨Z981,(R Z2058 u100 100),Z2897,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2188,(R u57 Z2927 57)⟩,⟨⟨Z331,(R Z4023 u106 106),Z331,Z331⟩,(R u57 Z1239 57),Z2409,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u76 Z596 76),(R Z4108 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1604 u96 96),(R Z2645 u123 123),Z3512⟩,⟨Z812,(R u101 Z1936 101),Z2795,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3961,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),(R u44 Z2237 44),(R u57 Z2953 57)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,(R (R Z1314 u28 28) u30 30),Z2432,Z3298⟩,⟨⟨Z654,Z4124,Z654,Z654⟩,Z1723,Z2661,Z3570⟩,⟨Z896,(R u101 Z1986 101),Z2829,Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),Z2335,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z479,Z4057,Z479,Z479⟩,(R u92 (R u76 Z1436 76) 92),(R Z2486 u108 108),Z3330⟩,⟨⟨Z718,Z4141,Z718,Z718⟩,Z1810,Z2684,Z3620⟩,⟨Z943,Z2026,Z2863,Z3861⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4002,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 Z1197 32),Z2369,(R Z3179 u64 64)⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,Z1545,(R Z2592 u122 122),Z3446⟩,⟨⟨Z772,Z4157,Z772,Z772⟩,(R u101 Z1891 101),Z2764,Z3712⟩,⟨Z986,(R u57 Z2074 57),Z2908,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R (R Z2217 u108 108) u123 123),(R u121 Z2940 121)⟩,⟨⟨Z336,Z4027,Z336,Z336⟩,(R u57 Z1251 57),Z2414,Z3245⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4112 u100 100),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2649,Z3519⟩,⟨(R u76 Z821 76),(R u101 Z1940 101),Z2799,Z3784⟩⟩,⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u85 Z1109 85),Z2276,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z434 65),Z4044,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1339 u122 122),(R Z2459 u64 64),Z3307⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,Z1732,Z2665,Z3577⟩,⟨Z901,(R u101 Z1996 101),Z2839,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),Z2342,(R u57 Z3112 57)⟩,⟨⟨Z491,Z4061,Z491,Z491⟩,(R (R Z1470 u30 30) u31 31),Z2511,Z3339⟩,⟨⟨Z724,Z4145,Z724,Z724⟩,(R u44 Z1820 44),(R Z2696 u100 100),Z3649⟩,⟨Z954,Z2031,(R Z2881 u64 64),Z3868⟩⟩,⟨⟨⟨Z261,Z4010,Z261,Z261⟩,(R u32 Z1202 32),(R Z2380 u106 106),(R Z3183 u30 30)⟩,⟨⟨(R u76 Z543 76),Z4096,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1550 u96 96),Z2606,Z3460⟩,⟨⟨Z779,Z4161,Z779,Z779⟩,(R u101 (R Z1904 u69 69) 101),Z2768,Z3726⟩,⟨Z996,(R u121 Z2109 121),(R u57 Z2914 57),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3907 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1015 u28 28),(R u44 Z2132 44),(R u57 Z2920 57)⟩,⟨⟨Z288,Z4015,Z288,Z288⟩,Z1220,Z2391,(R Z3206 u122 122)⟩,⟨⟨Z551,Z4101,Z551,Z551⟩,Z1597,Z2626,Z3495⟩,⟨⟨(R u32 Z793 32),Z4166,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u37 Z1910 37),Z2777,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u44 Z2224 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z378,Z4032,Z378,Z378⟩,Z1282,Z2420,(R Z3262 u123 123)⟩,⟨⟨Z621,(R Z4117 u106 106),Z621,Z621⟩,(R u37 (R u1 Z1677 1) 37),Z2654,Z3540⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),Z2811,Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3973,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1130 21),(R u101 Z2310 101),(R u57 Z3012 57)⟩,⟨⟨Z459,Z4049,Z459,Z459⟩,(R Z1365 u28 28),Z2470,Z3319⟩,⟨⟨(R Z694 u30 30),Z4134,(R Z694 u30 30),(R Z694 u30 30)⟩,(R (R Z1762 u100 100) u106 106),Z2673,Z3613⟩,⟨Z927,Z2009,Z2851,Z3833⟩⟩,⟨⟨⟨Z160,(R Z3995 u106 106),Z160,Z160⟩,(R u32 Z1187 32),Z2347,(R u121 Z3137 121)⟩,⟨⟨(R Z510 u106 106),(R Z4080 u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1490 85),Z2563,Z3395⟩,⟨⟨Z742,Z4150,Z742,Z742⟩,(R u44 Z1833 44),(R u37 (R u21 Z2719 21) 37),Z3665⟩,⟨Z971,Z2052,Z2887,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2170,(R u57 Z2924 57)⟩,⟨⟨(R Z298 u69 69),Z4020,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1229 u96 96),Z2402,Z3211⟩,⟨⟨Z558,(R Z4105 u100 100),Z558,Z558⟩,(R Z1601 u96 96),(R Z2641 u123 123),Z3508⟩,⟨Z807,(R u101 Z1933 101),Z2792,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3958,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u44 Z2231 44),(R u57 Z2950 57)⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,(R (R Z1311 u28 28) u30 30),Z2426,Z3293⟩,⟨⟨Z648,(R Z4121 u106 106),Z648,Z648⟩,(R u101 (R u65 Z1703 65) 101),Z2658,Z3566⟩,⟨Z883,(R u37 Z1974 37),Z2815,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1154 u31 31),(R u101 Z2322 101),Z3052⟩,⟨⟨Z476,(R Z4054 u106 106),Z476,Z476⟩,(R u92 (R u76 Z1428 76) 92),(R Z2483 u108 108),Z3325⟩,⟨⟨Z703,Z4138,Z703,Z703⟩,Z1791,Z2678,Z3617⟩,⟨Z931,Z2022,Z2858,Z3858⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3999,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1193 32),Z2358,(R u121 Z3150 121)⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,Z1536,(R Z2588 u122 122),Z3427⟩,⟨⟨Z751,Z4154,Z751,Z751⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3680⟩,⟨Z982,(R Z2060 u100 100),Z2899,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z2196,(R u57 Z2928 57)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,(R u57 Z1242 57),Z2411,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R Z4109 u100 100),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R Z2646 u123 123),Z3514⟩,⟨(R u76 Z814 76),(R u101 Z1937 101),Z2796,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3962,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u44 Z2240 44),(R u57 Z2954 57)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R u92 Z1315 92),Z2434,Z3301⟩,⟨⟨(R Z665 u69 69),Z4125,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1726,Z2662,Z3572⟩,⟨Z897,(R u101 Z1987 101),Z2830,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),Z2336,Z3105⟩,⟨⟨(R Z481 u12 12),Z4058,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 (R u76 Z1440 76) 92),(R Z2487 u108 108),Z3331⟩,⟨⟨Z719,Z4142,Z719,Z719⟩,Z1811,Z2686,Z3632⟩,⟨Z944,Z2028,Z2866,Z3862⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4004,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1199 32),Z2370,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z534 u12 12),Z4089,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1546,(R Z2593 u122 122),Z3449⟩,⟨⟨Z773,Z4158,Z773,Z773⟩,(R u101 Z1894 101),Z2765,Z3713⟩,⟨Z989,(R u57 Z2083 57),Z2909,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3949 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),(R (R Z2219 u108 108) u123 123),(R u121 Z2941 121)⟩,⟨⟨(R Z347 u69 69),Z4028,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 Z1268 121),Z2415,Z3246⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4113 u100 100),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2650,Z3521⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),Z2802,Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3968,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1110 85),(R u37 Z2278 37),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z443 65),Z4045,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2463,(R Z3312 u96 96)⟩,⟨⟨Z672,Z4130,Z672,Z672⟩,Z1734,Z2666,Z3579⟩,⟨Z903,(R u101 Z1997 101),Z2840,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z2343,(R u57 Z3117 57)⟩,⟨⟨(R u76 Z496 76),Z4062,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1475 85),(R u121 Z2516 121),Z3341⟩,⟨⟨Z728,Z4146,Z728,Z728⟩,Z1822,(R Z2697 u100 100),Z3654⟩,⟨Z956,Z2045,Z2882,Z3873⟩⟩,⟨⟨⟨Z262,Z4011,Z262,Z262⟩,Z1205,Z2382,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u76 Z544 76),Z4097,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1591,Z2615,Z3488⟩,⟨⟨(R u32 Z780 32),Z4162,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1905,Z2769,Z3727⟩,⟨(R Z1010 u28 28),(R Z2112 u106 106),(R u57 Z2915 57),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1020 92),(R u44 Z2133 44),(R u57 Z2921 57)⟩,⟨⟨Z291,Z4016,Z291,Z291⟩,Z1221,Z2392,(R Z3207 u122 122)⟩,⟨⟨Z554,Z4102,Z554,Z554⟩,Z1598,Z2630,Z3500⟩,⟨⟨(R u32 Z797 32),Z4167,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u37 Z1911 37),Z2778,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u44 Z2225 44),(R u57 Z2947 57)⟩,⟨⟨Z379,Z4033,Z379,Z379⟩,Z1288,Z2421,(R Z3263 u123 123)⟩,⟨⟨Z622,(R Z4118 u106 106),Z622,Z622⟩,(R u37 (R u1 Z1678 1) 37),Z2655,Z3547⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),Z2812,Z3797⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3974,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),(R u101 Z2311 101),(R u57 Z3013 57)⟩,⟨⟨Z465,Z4051,Z465,Z465⟩,(R (R Z1366 u28 28) u31 31),Z2476,Z3321⟩,⟨⟨(R Z697 u30 30),Z4135,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1765,Z2674,Z3614⟩,⟨Z928,Z2011,Z2852,Z3835⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3996 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1188,Z2348,(R u121 Z3138 121)⟩,⟨⟨Z512,(R Z4081 u106 106),Z512,Z512⟩,(R u85 Z1493 85),Z2565,Z3412⟩,⟨⟨(R Z747 u31 31),Z4151,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u44 Z1835 44),(R u37 (R u21 Z2720 21) 37),Z3666⟩,⟨Z972,Z2053,Z2888,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u44 Z2177 44),(R u57 Z2925 57)⟩,⟨⟨Z320,Z4021,Z320,Z320⟩,(R Z1230 u96 96),Z2404,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u76 Z592 76),(R Z4106 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1602 u96 96),(R Z2642 u123 123),Z3509⟩,⟨(R u76 Z808 76),(R u101 Z1934 101),Z2793,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u44 Z2234 44),(R u57 Z2951 57)⟩,⟨⟨Z403,(R Z4038 u100 100),Z403,Z403⟩,(R Z1312 u28 28),Z2427,Z3295⟩,⟨⟨Z650,(R Z4122 u106 106),Z650,Z650⟩,(R u101 (R u65 Z1704 65) 101),Z2659,Z3568⟩,⟨Z894,Z1983,Z2823,Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),Z2325,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z477,Z4055,Z477,Z477⟩,(R u92 (R u76 Z1430 76) 92),(R Z2484 u108 108),Z3327⟩,⟨⟨Z707,Z4139,Z707,Z707⟩,Z1808,Z2680,Z3618⟩,⟨Z936,Z2023,Z2859,Z3859⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4000,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1194,Z2359,Z3155⟩,⟨⟨Z530,Z4086,Z530,Z530⟩,Z1543,(R Z2589 u122 122),Z3441⟩,⟨⟨Z765,Z4155,Z765,Z765⟩,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3708⟩,⟨Z983,Z2064,Z2906,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),Z2207,(R u57 Z2929 57)⟩,⟨⟨Z334,Z4025,Z334,Z334⟩,(R u57 Z1245 57),Z2412,Z3239⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4110 u100 100),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z2647,Z3515⟩,⟨(R u76 Z816 76),(R u101 Z1938 101),Z2797,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u44 (R Z2245 u12 12) 44),(R u57 Z2955 57)⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1316 92),Z2435,Z3302⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1727,Z2663,Z3574⟩,⟨Z898,(R u101 Z1988 101),Z2837,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),Z2339,(R u57 Z3106 57)⟩,⟨⟨(R u76 Z486 76),Z4059,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R u92 Z1442 92) u96 96),Z2488,Z3335⟩,⟨⟨Z721,Z4143,Z721,Z721⟩,(R Z1813 u100 100),Z2688,Z3635⟩,⟨Z945,Z2029,Z2871,Z3864⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4008,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1200 32),Z2371,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u76 Z539 76),Z4090,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1547 u96 96),Z2594,Z3454⟩,⟨⟨Z775,Z4159,Z775,Z775⟩,(R u101 Z1895 101),Z2766,Z3716⟩,⟨Z990,(R u121 Z2102 121),Z2910,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3950 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R (R Z2220 u108 108) u123 123),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4029,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),Z2416,(R Z3258 u123 123)⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4114 u106 106),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2651,Z3522⟩,⟨(R u21 (R u1 Z842 1) 21),Z1957,Z2803,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3969 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u37 Z2291 37),(R u57 Z3003 57)⟩,⟨⟨(R u65 Z449 65),Z4046,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1362 u28 28) u31 31),Z2464,(R Z3314 u96 96)⟩,⟨⟨Z675,Z4131,Z675,Z675⟩,Z1757,Z2667,Z3589⟩,⟨Z906,(R u101 Z1998 101),Z2841,Z3829⟩⟩,⟨⟨⟨Z139,Z3992,Z139,Z139⟩,(R u85 Z1171 85),Z2344,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z497 76),Z4063,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1481 85),Z2541,Z3351⟩,⟨⟨Z731,Z4147,Z731,Z731⟩,(R u44 Z1823 44),(R Z2698 u100 100),Z3658⟩,⟨Z957,Z2046,(R Z2883 u64 64),Z3874⟩⟩,⟨⟨⟨Z264,Z4012,Z264,Z264⟩,Z1214,Z2385,Z3188⟩,⟨⟨(R u76 Z545 76),Z4098,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1592,Z2616,Z3489⟩,⟨⟨(R u32 Z785 32),Z4163,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u37 Z1906 37),Z2770,Z3729⟩,⟨(R Z1011 u28 28),(R u44 Z2121 44),(R u57 Z2916 57),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1024 92),Z2135,(R u57 Z2922 57)⟩,⟨⟨(R Z294 u69 69),Z4017,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1224,Z2398,(R Z3209 u122 122)⟩,⟨⟨Z556,(R (R Z4103 u100 100) u106 106),Z556,Z556⟩,Z1599,Z2636,Z3501⟩,⟨(R u76 Z804 76),(R u37 Z1913 37),Z2790,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u44 Z2226 44),(R u57 Z2948 57)⟩,⟨⟨Z400,Z4034,Z400,Z400⟩,(R (R Z1309 u28 28) u30 30),Z2424,Z3291⟩,⟨⟨(R Z643 u5 5),(R Z4119 u106 106),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2656,Z3563⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1970 37),Z2813,Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3977,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u101 Z2316 101),(R u57 Z3014 57)⟩,⟨⟨Z466,Z4052,Z466,Z466⟩,(R Z1393 u123 123),Z2481,Z3322⟩,⟨⟨Z700,Z4136,Z700,Z700⟩,Z1771,Z2675,Z3615⟩,⟨Z929,Z2017,Z2855,Z3841⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3997,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1189,Z2349,(R u121 Z3143 121)⟩,⟨⟨Z524,(R Z4082 u106 106),Z524,Z524⟩,Z1532,Z2567,Z3424⟩,⟨⟨(R Z748 u31 31),Z4152,(R Z748 u31 31),(R Z748 u31 31)⟩,(R u44 Z1836 44),(R u101 (R u85 Z2736 85) 101),Z3668⟩,⟨Z980,Z2057,Z2891,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3916,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),(R u44 Z2179 44),(R u57 Z2926 57)⟩,⟨⟨(R Z323 u5 5),(R Z4022 u100 100),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1235,Z2405,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4107 u100 100),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R Z1603 u96 96),(R Z2644 u123 123),Z3510⟩,⟨(R u76 Z810 76),(R u101 Z1935 101),Z2794,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3960,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u44 Z2235 44),(R u57 Z2952 57)⟩,⟨⟨Z404,(R Z4039 u106 106),Z404,Z404⟩,(R Z1313 u30 30),Z2428,Z3296⟩,⟨⟨Z651,(R Z4123 u106 106),Z651,Z651⟩,Z1712,Z2660,Z3569⟩,⟨Z895,(R u101 Z1985 101),Z2824,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),Z2329,(R u92 Z3096 92)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,(R u92 (R u76 Z1434 76) 92),Z2485,Z3328⟩,⟨⟨Z715,Z4140,Z715,Z715⟩,Z1809,Z2682,Z3619⟩,⟨Z941,Z2025,Z2860,Z3860⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,Z1195,Z2365,Z3158⟩,⟨⟨Z531,Z4087,Z531,Z531⟩,Z1544,(R Z2591 u122 122),Z3445⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,(R u101 Z1890 101),Z2753,Z3710⟩,⟨Z985,(R u57 Z2070 57),Z2907,Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,(R u85 Z1062 85),Z2214,(R u121 Z2939 121)⟩,⟨⟨Z335,Z4026,Z335,Z335⟩,(R u57 Z1248 57),Z2413,Z3240⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4111 u100 100),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z2648,Z3517⟩,⟨Z818,(R u101 Z1939 101),Z2798,Z3783⟩⟩,⟨⟨⟨Z87,Z3964,Z87,Z87⟩,(R u85 Z1108 85),(R u44 (R Z2247 u12 12) 44),(R u57 Z2956 57)⟩,⟨⟨(R u1 Z411 1),Z4043,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1325 92),(R u44 Z2448 44),Z3304⟩,⟨⟨(R Z670 u69 69),Z4128,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1728,Z2664,Z3575⟩,⟨Z899,(R u101 Z1995 101),Z2838,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),Z2341,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z488 76),Z4060,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1447,(R u57 Z2490 57),Z3337⟩,⟨⟨Z723,Z4144,Z723,Z723⟩,(R Z1814 u100 100),Z2691,Z3639⟩,⟨Z946,Z2030,(R Z2880 u64 64),Z3866⟩⟩,⟨⟨⟨Z247,Z4009,Z247,Z247⟩,Z1201,Z2375,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4095,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1548 u96 96),Z2601,Z3456⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,(R u101 Z1898 101),Z2767,Z3725⟩,⟨Z995,(R u121 Z2106 121),Z2911,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3951,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R (R Z2221 u108 108) u123 123),(R u121 Z2943 121)⟩,⟨⟨(R Z350 u69 69),Z4030,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u121 Z1277 121),Z2417,(R Z3259 u123 123)⟩,⟨⟨Z618,(R Z4115 u106 106),Z618,Z618⟩,(R u37 (R u1 Z1666 1) 37),Z2652,Z3524⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,Z2804,Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3970 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1112 85),(R u101 Z2304 101),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z450 65),Z4047,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u28 28) u31 31),Z2465,Z3317⟩,⟨⟨Z678,Z4132,Z678,Z678⟩,(R (R Z1759 u100 100) u106 106),Z2668,Z3591⟩,⟨Z924,(R u101 Z1999 101),Z2849,Z3830⟩⟩,⟨⟨⟨Z141,(R Z3993 u100 100),Z141,Z141⟩,Z1180,Z2345,(R u57 Z3124 57)⟩,⟨⟨(R u76 Z499 76),Z4064,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1482 85),Z2545,Z3352⟩,⟨⟨Z735,Z4148,Z735,Z735⟩,Z1825,(R u37 (R u21 Z2710 21) 37),Z3661⟩,⟨Z959,Z2047,(R Z2884 u64 64),Z3875⟩⟩,⟨⟨⟨Z284,Z4013,Z284,Z284⟩,Z1215,Z2388,Z3199⟩,⟨⟨(R u76 Z547 76),Z4099,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1595,Z2618,Z3491⟩,⟨⟨(R u32 Z787 32),Z4164,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u37 Z1907 37),Z2771,Z3732⟩,⟨(R Z1013 u28 28),Z2124,(R u57 Z2918 57),Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
