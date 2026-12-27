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
private def s2750126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925192) (lf 57349) (lf 57349)) (lf 16040468655) (lf 123710025162911) (lf 3227943)) (node (lf 783713206245908614) (lf 16711622825) (lf 62129454227497) (lf 3342701)) (node (lf 981871590655615122) (lf 1695949) (lf 111225344864161882050265136) (lf 131951865233436)) (node (lf 99517413499013) (lf 51132995510293) (lf 8255135803) (lf 126455112319016))) (node (node (node (lf 4630585349) (lf 125358687682646) (lf 4630585349) (lf 4630585349)) (lf 132503030833297) (lf 141302345474257) (lf 3506485)) (node (lf 29139004465171) (lf 1135011022429847708) (lf 136905372803241) (lf 3473785)) (node (lf 8117414157133615939724) (lf 15906480325) (lf 1007735) (lf 126454441230366)) (node (lf 127005875314855) (lf 8120885321) (lf 1153060609606910140) (lf 12080472116))) (node (node (node (lf 4764803079) (lf 126459138850916) (lf 4764803079) (lf 4764803079)) (lf 1482805) (lf 107598678076773038304034852) (lf 3162439)) (node (lf 10671546515) (lf 1614019) (lf 110016824868412175078228012) (lf 85771570872336)) (node (lf 10805829789) (lf 14966972615) (lf 137454121795762) (lf 589859)) (node (lf 128104447385737) (lf 68725987057755) (lf 141304359002337) (lf 131953610063926))) (node (node (node (lf 9731907719) (lf 17047576702) (lf 9731907719) (lf 9731907719)) (lf 3691405351) (lf 1071984270166999238) (lf 3211615)) (node (lf 12416458903) (lf 56629748359175) (lf 110621361578709332567638062) (lf 139647641436176)) (node (lf 1368227) (lf 123709085573265) (lf 7986798679) (lf 16107462768)) (node (lf 3288703013) (lf 139103053652125) (lf 3350935) (lf 1925187)))) (node (node (node (node (lf 1335429) (lf 17046683720) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 140202699612375) (lf 3457321)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 66528037642313) (lf 3441009)) (node (lf 1286173) (lf 1695939) (lf 132507192107241) (lf 10603487262)) (node (lf 8412526040113757855906) (lf 5839052823) (lf 17114816731) (lf 136350717116456))) (node (node (node (lf 9463472261) (lf 131955757547606) (lf 9463472261) (lf 9463472261)) (lf 1466419) (lf 1013431976714698912) (lf 3473719)) (node (lf 46732801122309) (lf 450607) (lf 909419) (lf 3375485)) (node (lf 122606218076311) (lf 15906480269) (lf 1007699) (lf 136350046027806)) (node (lf 127005875298439) (lf 8120967241) (lf 2089087) (lf 138550545711156))) (node (node (node (lf 10134560903) (lf 138553766936676) (lf 10134560903) (lf 10134560903)) (lf 11363716796102272647188) (lf 1044961022799544484) (lf 3408201)) (node (lf 12282224791) (lf 46734412161093) (lf 139104396091565) (lf 92368640737296)) (node (lf 123705863954577) (lf 16040714383) (lf 8389566565) (lf 14362001443)) (node (lf 8560118009301034123400) (lf 53332555767837) (lf 141304224751857) (lf 589891))) (node (node (node (lf 11342585993) (lf 138555109113976) (lf 11342585993) (lf 11342585993)) (lf 101167352135830) (lf 1908841) (lf 3375461)) (node (lf 87970997764232) (lf 118211393151111) (lf 140203907735727) (lf 92369446043676)) (node (lf 29140078370853) (lf 1080987069898670284) (lf 1693419988264583272) (lf 16912769148)) (node (lf 7315234853) (lf 53332690001951) (lf 3383707) (lf 16643981379)))) (node (node (node (node (lf 1597575) (lf 15435874388) (lf 1597575) (lf 1597575)) (lf 3288670225) (lf 122609976598687) (lf 3244331)) (node (lf 1543675923) (lf 139100906021045) (lf 132506789404901) (lf 3359091)) (node (lf 10478164982626875818004) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 100066161770526)) (node (lf 56628003282983) (lf 118211594469526) (lf 14020088513050675347548) (lf 12080144436))) (node (node (node (lf 10000375941) (lf 125359358771296) (lf 10000375941) (lf 10000375941)) (lf 3959873587) (lf 1153045214430625952) (lf 3440961)) (node (lf 10537312389) (lf 1040415) (lf 2056427) (lf 3473789)) (node (lf 1318945) (lf 7449747535) (lf 679987) (lf 11275624488)) (node (lf 1384489) (lf 14967087323) (lf 141304358887647) (lf 12214403126))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 101716973740197) (lf 108203214782563847118798918) (lf 3195211)) (node (lf 14429905047) (lf 55531042021381) (lf 8855504637150434525356) (lf 13087408144)) (node (lf 15100813457) (lf 62128917192783) (lf 7852564533) (lf 15301640227)) (node (lf 1417379) (lf 51132995575837) (lf 1157564759124410608) (lf 14362001475))) (node (node (lf 86321394720901) (lf 12416639157) (lf 66528037642343) (lf 3506533)) (node (lf 101165808386184) (lf 44535120453701) (lf 8855513644349823500462) (lf 13087506460)) (node (lf 55528894341157) (lf 5839151123) (lf 17181909176) (lf 100066832859176)) (node (lf 15906250925) (lf 69825364353055) (lf 3490067) (lf 17046683715)))) (node (node (node (node (lf 1089541) (lf 16643981396) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 9371950412022486253726) (lf 3375413)) (node (lf 10403111059) (lf 139100905971869) (lf 132506789404841) (lf 3252619)) (node (lf 103914386186389) (lf 14027432133) (lf 974965) (lf 10603888670)) (node (lf 56628540203047) (lf 5839167561) (lf 14020088513050675347548) (lf 117659824472116))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 12148170899) (lf 55531981545509) (lf 3547567)) (node (lf 810733704834072708) (lf 565315) (lf 68727060930605) (lf 3383707)) (node (lf 2214830097) (lf 14027448519) (lf 2056371) (lf 12215148598)) (node (lf 10920940888539839889416) (lf 14967070875) (lf 140754603065566) (lf 125356540198966))) (node (node (node (lf 1122313) (lf 16643981419) (lf 1122313) (lf 1122313)) (lf 828761849185206420) (lf 131407277777095) (lf 3178833)) (node (lf 118209782210711) (lf 112163408068740) (lf 69826572574823) (lf 123154966773776)) (node (lf 319523) (lf 62127843385361) (lf 8121147447) (lf 876579)) (node (lf 1532079) (lf 139103053766813) (lf 3187075) (lf 15301640259))) (node (node (lf 918828892453707908) (lf 16711622839) (lf 66527500754985) (lf 3457383)) (node (lf 10404369013426501148690) (lf 4899528713) (lf 62129856946225) (lf 123155772080156)) (node (lf 88255274414894044026257412) (lf 981902380672499858) (lf 8523849851) (lf 11274977320)) (node (lf 15906218125) (lf 140202833862875) (lf 3522845) (lf 15033172040))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419407) (lf 140202833862863) (lf 3375401)) (node (lf 927837190414786694) (lf 1116994424628740264) (lf 66527500738633) (lf 3211631)) (node (lf 981886983952629915) (lf 1679555) (lf 13577312605488510795824) (lf 136349911810076)) (node (lf 125905692565637) (lf 102762974726246480931749908) (lf 17114833147) (lf 11275165736))) (node (node (node (lf 4630618117) (lf 126458199326806) (lf 4630618117) (lf 4630618117)) (lf 797232803100295312) (lf 141302345474209) (lf 3522869)) (node (lf 46732801122323) (lf 483383) (lf 1080992019110461608) (lf 3539321)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 974947) (lf 10604077086)) (node (lf 100617059360903) (lf 6510256201) (lf 1153060609606779068) (lf 15772057652))) (node (node (node (lf 2617434119) (lf 15772450916) (lf 2617434119) (lf 2617434119)) (lf 1387137825643986964) (lf 130307766132901) (lf 3227975)) (node (lf 12282159251) (lf 1630403) (lf 139104396091621) (lf 86871082516496)) (node (lf 123705863954589) (lf 16040714439) (lf 8389599349) (lf 1335368)) (node (lf 6789194545579406164104) (lf 68725718605909) (lf 141304358969585) (lf 136351656640566))) (node (node (node (lf 11342520455) (lf 136355548954736) (lf 11342520455) (lf 11342520455)) (lf 11437512780695877238806) (lf 1071984270166999206) (lf 3318163)) (node (lf 12416376969) (lf 56630687883271) (lf 140203907735783) (lf 86871887822876)) (node (lf 1466531) (lf 132506252353741) (lf 7986798647) (lf 16643981347)) (node (lf 3288702989) (lf 1135028616763637916) (lf 3416479) (lf 1925315)))) (node (node (node (node (lf 1597573) (lf 14362001492) (lf 1597573) (lf 1597573)) (lf 7583703087) (lf 122610245099679) (lf 3522857)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 66528037642281) (lf 3457393)) (node (lf 51129505521691) (lf 1794255) (lf 141303419363565) (lf 10940039198)) (node (lf 8412490009117514285188) (lf 122609976631495) (lf 17114816699) (lf 138549740404776))) (node (node (node (lf 10000343173) (lf 136353804124246) (lf 10000343173) (lf 10000343173)) (lf 3691421747) (lf 1153045214564941984) (lf 3522871)) (node (lf 10537312403) (lf 450591) (lf 1941739) (lf 3391869)) (node (lf 720663361889681550) (lf 1695823) (lf 1007667) (lf 138549069316126)) (node (lf 6715398561535624495238) (lf 1794139) (lf 14093884496544902529118) (lf 139650057355316))) (node (node (node (lf 11208302727) (lf 139653278580836) (lf 11208302727) (lf 11208302727)) (lf 11363716796102272647188) (lf 1062975421309026468) (lf 3424585)) (node (lf 14429708439) (lf 55530505183301) (lf 132507057627309) (lf 98965710602256)) (node (lf 10805813393) (lf 8781650092566125265038) (lf 8389566549) (lf 14362632278)) (node (lf 8560118009301034107016) (lf 68725987057741) (lf 141304224751841) (lf 1597512))) (node (node (node (lf 756683911430455428) (lf 139654620758136) (lf 756683911430455428) (lf 756683911430455428)) (lf 828762948696850582) (lf 62129454243941) (lf 3391845)) (node (lf 101165808402580) (lf 127008023044231) (lf 140203773452495) (lf 98966515908636)) (node (lf 29139809902597) (lf 1080978823360118928) (lf 141303956185273) (lf 17046683683)) (node (lf 11068532859376786243596) (lf 53332689936415) (lf 3178765) (lf 16644595832)))) (node (node (node (node (lf 1335443) (lf 876628) (lf 1335443) (lf 1335443)) (lf 7583703081) (lf 140202699579551) (lf 3309867)) (node (lf 82814444134824463330082835) (lf 139100906021021) (lf 136904835916005) (lf 3391859)) (node (lf 10478164980977407000588) (lf 1679437) (lf 8892402629997261095088) (lf 10603749406)) (node (lf 30239321546759) (lf 122060220711062) (lf 1711436586065756268) (lf 13087703092))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 3691405331) (lf 6913040483) (lf 3473729)) (node (lf 12147990677) (lf 8523276319) (lf 1941613) (lf 3506557)) (node (lf 2214846493) (lf 6375989319) (lf 111830139851395718072385586) (lf 12080021539)) (node (lf 10920688686960707141640) (lf 16846135515) (lf 1153061709118554334) (lf 12214501430))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 103916265447589) (lf 108203214782563847118798886) (lf 3244363)) (node (lf 118208171532435) (lf 97926090784102505085681668) (lf 9298240007368015970476) (lf 9664266256)) (node (lf 1008894837821505680) (lf 62127843418185) (lf 7852433461) (lf 15302156388)) (node (lf 1532077) (lf 68725718556701) (lf 1157564759124345056) (lf 14362894422))) (node (node (lf 112709673787525) (lf 136901614297269) (lf 62129454243913) (lf 3539301)) (node (lf 1269787) (lf 4899528773) (lf 9372026984762365821102) (lf 10469572636)) (node (lf 55528894275589) (lf 6107586579) (lf 16712007864) (lf 11274838056)) (node (lf 12684992677) (lf 105784551419033653416149022) (lf 3293467) (lf 17047249022)))) (node (node (node (node (lf 872488965) (lf 16912449620) (lf 872488965) (lf 872488965)) (lf 132503030849681) (lf 1843297) (lf 3391797)) (node (lf 12013756563) (lf 139100905906333) (lf 136904835915945) (lf 3375481)) (node (lf 103914654638221) (lf 14832771277) (lf 1007733) (lf 117658348077086)) (node (lf 88858040197222780681601030) (lf 8120885333) (lf 1711436585663037532) (lf 123157382692916))) (node (node (node (lf 13221798021) (lf 136354475212896) (lf 13221798021) (lf 13221798021)) (lf 12550856883) (lf 107598678076773038304280644) (lf 3178821)) (node (lf 1237015) (lf 581699) (lf 68726792429645) (lf 3408255)) (node (lf 6509830173) (lf 14966989007) (lf 1859795) (lf 548899)) (node (lf 10920940892388331929608) (lf 14698569883) (lf 140204511707358) (lf 126456051843126))) (node (node (node (lf 40134925950983) (lf 16644923512) (lf 40134925950983) (lf 40134925950983)) (lf 846776247694688404) (lf 128108608413863) (lf 3424597)) (node (lf 118209782145159) (lf 1630279) (lf 62129856897103) (lf 125353990062096)) (node (lf 417827) (lf 62128917192721) (lf 8523800679) (lf 1335403)) (node (lf 1925295) (lf 139103322218701) (lf 3227907) (lf 15302418532))) (node (node (lf 87420906365063) (lf 12416622761) (lf 57731273269289) (lf 3539303)) (node (lf 87421711769747) (lf 5436416009) (lf 62129722499121) (lf 125354795368476)) (node (lf 99517145063557) (lf 5704933445) (lf 8389615707) (lf 117659019165736)) (node (lf 385063) (lf 123710025195679) (lf 3293473) (lf 15301640264))))) (node (node (node (node (node (lf 1106053) (lf 16643981384) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 123710025097375) (lf 3408169)) (node (lf 927837191354310790) (lf 483355) (lf 66527500738601) (lf 3375473)) (node (lf 981886983818403986) (lf 1794253) (lf 13577312605488242360368) (lf 138548935098396)) (node (lf 125906229436549) (lf 1761367) (lf 16980599003) (lf 15771959336))) (node (node (node (lf 2483200005) (lf 14362173526) (lf 2483200005) (lf 2483200005)) (lf 1080961229026328744) (lf 141302345375905) (lf 3359031)) (node (lf 29139004465157) (lf 483359) (lf 1117024664621465768) (lf 3187075)) (node (lf 1302559) (lf 15906611405) (lf 974899) (lf 15771877406)) (node (lf 127005875364007) (lf 8120967253) (lf 1139548160517701820) (lf 131953475846196))) (node (node (node (lf 4764917767) (lf 131956697071716) (lf 4764917767) (lf 4764917767)) (lf 1387172460461703204) (lf 1062977070778040516) (lf 3293511)) (node (lf 14429642899) (lf 1728707) (lf 132507057823949) (lf 9663963152)) (node (lf 10805829777) (lf 13893165199) (lf 8121131093) (lf 688163)) (node (lf 8560118009301034123428) (lf 51133398294557) (lf 141304358969569) (lf 138550679928886))) (node (node (node (lf 9731907717) (lf 138554572243056) (lf 9731907717) (lf 9731907717)) (lf 100617327796375) (lf 1044962122311188646) (lf 3490145)) (node (lf 12416458901) (lf 98530627489893313900199942) (lf 132507192058063) (lf 10469269532)) (node (lf 1859747) (lf 123709085556881) (lf 7986667575) (lf 16644333688)) (node (lf 7315267629) (lf 1826911) (lf 3514795) (lf 16107044931)))) (node (node (node (node (lf 1204359) (lf 15033172052) (lf 1204359) (lf 1204359)) (lf 3288703017) (lf 140202699612319) (lf 3162411)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 62129453998121) (lf 3482023)) (node (lf 51129505521685) (lf 1925327) (lf 141303419347177) (lf 92369580261406)) (node (lf 1368103) (lf 122060220809414) (lf 9372081034554964132026) (lf 139649252048936))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 3959857203) (lf 9445746397716005126304) (lf 3375425)) (node (lf 12147925139) (lf 1040439) (lf 1958123) (lf 3416479)) (node (lf 999887088878043286) (lf 5436465223) (lf 811091) (lf 139648580960286)) (node (lf 8486285992611741450374) (lf 6376087579) (lf 141304358985967) (lf 12214362166))) (node (node (node (lf 13355786375) (lf 15772467302) (lf 13355786375) (lf 13355786375)) (lf 1387172460461588500) (lf 1062977070777794724) (lf 3539273)) (node (lf 12282159239) (lf 55531042054213) (lf 139104127590605) (lf 100065222246416)) (node (lf 15100813469) (lf 1712209) (lf 8389566517) (lf 15033172003)) (node (lf 10994736881380318609442) (lf 68725987057693) (lf 141304224686305) (lf 688195))) (node (node (node (lf 24740957888517) (lf 139654889193596) (lf 24740957888517) (lf 24740957888517)) (lf 101167352037526) (lf 57731273498697) (lf 3424613)) (node (lf 101165137297544) (lf 963883583311200390) (lf 140203773452463) (lf 100066027552796)) (node (lf 55528894308389) (lf 6107603027) (lf 17181909224) (lf 17046986878)) (node (lf 12685025453) (lf 69825364451415) (lf 3244301) (lf 16912449603)))) (node (node (node (node (lf 1597587) (lf 1925204) (lf 1597587) (lf 1597587)) (lf 62125695639569) (lf 140202699514015) (lf 3326251)) (node (lf 10134659219) (lf 103915996946589) (lf 128108608659625) (lf 3473779)) (node (lf 10478164982626875768844) (lf 7315497029) (lf 9445818464107209818288) (lf 13087522846)) (node (lf 56628540153895) (lf 999917328870719638) (lf 1711436586065756252) (lf 12080185396))) (node (node (node (lf 13221601413) (lf 15033262176) (lf 13221601413) (lf 13221601413)) (lf 12282405043) (lf 15504023779) (lf 3506497)) (node (lf 12147925125) (lf 21475229728) (lf 68727060930661) (lf 3539325)) (node (lf 2214846481) (lf 7449731143) (lf 2056419) (lf 12080930868)) (node (lf 10920940892388331929636) (lf 14832853147) (lf 140754603163886) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 139653412798566) (lf 13355901063) (lf 13355901063)) (lf 846777897163571364) (lf 108203214755541699262988326) (lf 3293515)) (node (lf 118209782145171) (lf 125907840311429) (lf 9298226494919463764140) (lf 9664364560)) (node (lf 1335331) (lf 62128917192781) (lf 8523817079) (lf 15435874339)) (node (lf 1925293) (lf 139103322218715) (lf 1157563659344281824) (lf 15033172035))) (node (node (lf 112710479126669) (lf 12416639145) (lf 62129454243881) (lf 3359079)) (node (lf 32437673631771) (lf 40136939708425) (lf 9372022478413690945710) (lf 10469670940)) (node (lf 88253503491431971867082756) (lf 14698602707) (lf 140754200363192) (lf 13087604776)) (node (lf 15906218149) (lf 105785658223678075989245982) (lf 3440925) (lf 688200)))) (node (node (node (node (lf 1409359877) (lf 17046683732) (lf 1409359877) (lf 1409359877)) (lf 97318390276241) (lf 12986944728738600452128) (lf 3424565)) (node (lf 14161240211) (lf 851282596235411612) (lf 136905372803301) (lf 3408249)) (node (lf 121506572181645) (lf 15906513101) (lf 958563) (lf 123155906297886)) (node (lf 100617059377319) (lf 6510272585) (lf 141304224653501) (lf 125356405981236))) (node (node (node (lf 7231862348606289805445) (lf 138553498501216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282388627) (lf 107598678076773038304280612) (lf 3227973)) (node (lf 47832446984211) (lf 680003) (lf 68726792429613) (lf 3473791)) (node (lf 6509830161) (lf 16040730831) (lf 1859763) (lf 1597475)) (node (lf 10920940892388331913224) (lf 9224371956933029675162) (lf 141304359002361) (lf 12214689846))) (node (node (node (lf 40134925950981) (lf 16913358972) (lf 40134925950981) (lf 40134925950981)) (lf 846777897163456660) (lf 127008828350631) (lf 3473749)) (node (lf 7896026205551422750854) (lf 56630151028807) (lf 62129856897071) (lf 131951059927056)) (node (lf 811043) (lf 101553310987325458780586000) (lf 8523800663) (lf 1925283)) (node (lf 1532067) (lf 123709890863261) (lf 3252619) (lf 15435874371))) (node (node (lf 96217938927759) (lf 136901614280873) (lf 66528037642341) (lf 3178861)) (node (lf 120407194837147) (lf 99135754491495030974873608) (lf 13577312605488510992464) (lf 126454307012636)) (node (lf 125906229469349) (lf 6241820693) (lf 8389615675) (lf 123156577386536)) (node (lf 909359) (lf 123710025162959) (lf 3178789) (lf 15435874376))))) (node (node (node (node (node (lf 1204357) (lf 16912449608) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 140202833862815) (lf 3424553)) (node (lf 7674566190327676371080) (lf 8254873627) (lf 57731139051561) (lf 3408241)) (node (lf 981886983952621714) (lf 1925325) (lf 13577312604388730732592) (lf 139648446742556)) (node (lf 6641602578041397330052) (lf 6376054855) (lf 16980598971) (lf 131952670539816))) (node (node (node (lf 4630683653) (lf 15772336214) (lf 4630683653) (lf 4630683653)) (lf 1080961229026328720) (lf 1153045214564942032) (lf 3408183)) (node (lf 46732801187861) (lf 1040443) (lf 893035) (lf 3219847)) (node (lf 88521357615255) (lf 14832738445) (lf 1007715) (lf 131951999451166)) (node (lf 127005338427527) (lf 8120868937) (lf 1153060608667254972) (lf 136351522422836))) (node (node (node (lf 4765048839) (lf 136354743648356) (lf 4765048839) (lf 4765048839)) (lf 1387172460461703188) (lf 1062977070778040484) (lf 3375433)) (node (lf 10671546503) (lf 1613893) (lf 139104396091597) (lf 10939924496)) (node (lf 15100813471) (lf 16040845519) (lf 8121131061) (lf 1335380)) (node (lf 8560118005452542083208) (lf 68725987057749) (lf 141304358904033) (lf 139650191573046))) (node (node (node (lf 11342520453) (lf 139654083887216) (lf 11342520453) (lf 11342520453)) (lf 101167352135846) (lf 1071983720075411622) (lf 3514795)) (node (lf 12416458889) (lf 127008023109831) (lf 140203907735759) (lf 10940022812)) (node (lf 1351717) (lf 132506252353681) (lf 2039929) (lf 16912449571)) (node (lf 3020201997) (lf 69825498701911) (lf 3547567) (lf 16107724912)))) (node (node (node (node (lf 1335431) (lf 15301640276) (lf 1335431) (lf 1335431)) (lf 7583703085) (lf 140202699579599) (lf 3195179)) (node (lf 1204243) (lf 103916399665309) (lf 66527500509225) (lf 3539313)) (node (lf 51129505521677) (lf 1794243) (lf 132507057856721) (lf 98966650126366)) (node (lf 30239724216359) (lf 122060220809366) (lf 2072701) (lf 100067638165556))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 3557187603) (lf 1153045214564843680) (lf 3408193)) (node (lf 99516339626131) (lf 1040431) (lf 1925347) (lf 3441021)) (node (lf 999887088878010510) (lf 6376005711) (lf 811059) (lf 11274616867)) (node (lf 8486322024707295297670) (lf 8255135771) (lf 141304358985951) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 103916265447603) (lf 1892455) (lf 3162443)) (node (lf 14429642887) (lf 55531042086981) (lf 139104127590573) (lf 9664225296)) (node (lf 123705863938193) (lf 62127843434569) (lf 7852564565) (lf 15033720928)) (node (lf 1433773) (lf 68725718556749) (lf 141303956250849) (lf 1597524))) (node (node (lf 9887797121270329483268) (lf 100617260679318) (lf 57731273498665) (lf 3457381)) (node (lf 101165808402568) (lf 1035941177349128326) (lf 131407143362735) (lf 10469531676)) (node (lf 55528088969221) (lf 5704933395) (lf 140754200363192) (lf 98967321215016)) (node (lf 11879686285) (lf 69825364451359) (lf 3293453) (lf 16913031292)))) (node (node (node (node (lf 873787397950718084) (lf 16107044948) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703057) (lf 9371954918371161129118) (lf 3457325)) (node (lf 10403094675) (lf 139100905971885) (lf 136905372803303) (lf 3539315)) (node (lf 103914654638235) (lf 5167947789) (lf 9445818464106941382832) (lf 10603790366)) (node (lf 56627600613383) (lf 6510272597) (lf 1711436586065690716) (lf 12080283700))) (node (node (node (lf 11074183301) (lf 15772418144) (lf 11074183301) (lf 11074183301)) (lf 12550840499) (lf 1876069) (lf 3522881)) (node (lf 99516339626117) (lf 1597507) (lf 68727060930637) (lf 3359103)) (node (lf 6509830175) (lf 7449862223) (lf 2056403) (lf 12214255651)) (node (lf 89464347790445215167578120) (lf 16846151899) (lf 140754603163870) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 16108052592) (lf 13356032135) (lf 13356032135)) (lf 846777897163571348) (lf 108203214782563847118569510) (lf 3342667)) (node (lf 118208171532423) (lf 125358017388738) (lf 1957999) (lf 117657408552976)) (node (lf 303139) (lf 62128917192777) (lf 8121147495) (lf 15436374118)) (node (lf 1433763) (lf 123709890977949) (lf 3162371) (lf 15033983072))) (node (node (lf 112710479093893) (lf 136901614297257) (lf 66527500755017) (lf 3408231)) (node (lf 50029859676187) (lf 5436416071) (lf 1974385) (lf 117658213859356)) (node (lf 88255274378863047984037892) (lf 14430134419) (lf 2056315) (lf 11274879016)) (node (lf 15906349229) (lf 123710025195735) (lf 3490077) (lf 14362001480)))) (node (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (lf 132503030833321) (lf 141302345490641) (lf 3473717)) (node (lf 1220629) (lf 1135011022429913260) (lf 136904835899561) (lf 3449251)) (node (lf 8117288054694580748428) (lf 14832738501) (lf 958515) (lf 125354929586206)) (node (lf 100616656707719) (lf 8120967255) (lf 1153060609606910172) (lf 126455917625396))) (node (node (node (lf 1105927) (lf 139653010145376) (lf 1105927) (lf 1105927)) (lf 6863008549520194945170) (lf 107598678058756990325784612) (lf 3293509)) (node (lf 47832446984199) (lf 811075) (lf 110016824881924623630434348) (lf 3539327)) (node (lf 10625756950164884652048) (lf 14027448463) (lf 1728691) (lf 1335363)) (node (lf 128104447402121) (lf 1810525) (lf 141304359002353) (lf 15772074038))) (node (node (node (lf 40134926016521) (lf 17046683755) (lf 40134926016521) (lf 40134926016521)) (lf 1499191) (lf 131407143297191) (lf 3490133)) (node (lf 12416376981) (lf 56630687899719) (lf 69826572574799) (lf 136349106503696)) (node (lf 1351843) (lf 132506252353743) (lf 8523800631) (lf 16107044899)) (node (lf 1053944579064430754) (lf 139103322218653) (lf 3293443) (lf 15436636262))) (node (node (lf 113810124972175) (lf 16711622837) (lf 62129454227529) (lf 3309933)) (node (lf 837756402579759250) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 10469859356)) (node (lf 125905424130181) (lf 5704818709) (lf 8523833435) (lf 125355600674856)) (node (lf 11879702695) (lf 140202833862871) (lf 3227941) (lf 876616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21be1d483a50fe9 0xe7e405839f1019 0xe7c1d2839b103d 0x60414a825c873f) (w 0x8d41344181816e 0x19ae356866a90e3 0x103c1c648738d0e 0x189635c862490eb)) (q (w 0x20a43bc6ad0d55 0x14dc2d94879840e 0x48c144810690f7 0xfec188487d823e) (w 0x160c2cf487f880a 0x220e065838e9103 0x5a442c6b90d6d 0x1a1a443c0c1018e))) (q (q (w 0x13f42c8888990ee 0x22062de88809117 0x22363d387a90f56 0x1142447c14701dd) (w 0x1a7c2fa48918866 0x1ab431745f58c3a 0x194635386509127 0x14ca44ac5830b45)) (q (w 0x15d22f4c5e90d22 0x9fc3c446918b7a 0x51c074489784f6 0x226e2de856c9133) (w 0x199230ec69f0c39 0x224c30d46658cce 0xebc14380f8913b 0xa1e34f865a81f3)))) (q (q (q (w 0x1e9a1d7c401071d 0x196e44b876f0502 0x18b244bc5830b41 0x1ae4354489f8d72) (w 0x93428f82429143 0x93635c86848487 0x130c2d3451f8cea 0x17962f285f69147)) (q (w 0xbfc30986630ca9 0x8e412b45f7839a 0x7342f08614914b 0x186c356869c8bc3) (w 0x67e0cf826c8c2b 0x168a453c52f087d 0x104c44148a98532 0x1bd405987969107))) (q (q (w 0x22b6356861a9157 0x1fae3b287eb002d 0x1882457c4c70b4d 0x1ada458c65f0cce) (w 0x227415a489f913e 0x92c29883829167 0x197e333865e916b 0x22de0a681410e39)) (q (w 0x19d245cc4010725 0x22f633488bb8d72 0x115245fc53f04d5 0x16141de48bd917a) (w 0x230e1ed84269183 0x10c2309c6130399 0x101c21748c5877e 0xa0441d48c7828e))))) (q (q (q (q (w 0x93435b48c98efa 0x1ade1ef88a8849b 0x1c563858715002d 0x22a606580cf018a) (w 0x1d2c3e988870e35 0xf3408a48879152 0x58c13587389153 0x187435748cb82c2)) (q (w 0x233634f86ae8c3b 0x90c467c61d0b29 0x84c459824291a3 0xf342ca48d382da) (w 0x20a42e1882e91ab 0x235e15a8213055a 0x16f446cc2ad105d 0x12d4343850691b7))) (q (q (w 0x20a42f183570426 0x135412285130c36 0x154421b88270b1e 0x4ba26ac16d090e) (w 0x1b5c38d808b01c6 0x38e098813d026e 0x164c2e18579105d 0x59c22384b309a6)) (q (w 0x178c30d86ab048a 0x135446b88210c5e 0x38c46d882d0a9a 0x1e6411581cf03fe) (w 0x9fc3bd87b50356 0x15cc2b6828104f2 0xc041a283390682 0xb0c3fb882705da)))) (q (q (q (w 0x203a071c05702c2 0x144e3fd84d58746 0x235e40383a31035 0x236e3ca83a30f2d) (w 0x7641db85af0b19 0xaac38c41db83b6 0x16be1558716876f 0xe8c46ec2ad1011)) (q (w 0x2386156881c91bf 0x14dc2dd48df91be 0x2384471c4131106 0x238c2d748e5876e) (w 0x23941d182ad1012 0x239613f87968b5f 0x239e13c827f0f1d 0x1ec2474c2790f65))) (q (q (w 0x16bc47483a304f2 0x1ec41d187b28b5f 0x15ca46fc8df11d7 0x117c22e80e30b5e) (w 0xe8c3bc40e388b6 0x1aaa476c7770b5f 0x1ab430248939126 0x9140da88ef8c36)) (q (w 0x23c60b682130902 0x18c6303869f0c61 0x23ce1ce83970fe9 0x233c12240e381c6) (w 0x23d62a683cd119f 0x1a0e17f86510d05 0x16ca325c69f0c95 0x1a642ed48f78b06)))))) (q (q (q (q (q (w 0x23ee001861111f3 0x111422481f509a5 0xa5e14b81de91fb 0x181e344869f0c0d) (w 0x194a148c291052d 0xa5e17f800311f2 0x10f247cc22b0489 0x8d412c48ff8a4e)) (q (w 0x3f41ec83bc9203 0xa4c14d81de87b3 0x17ac352864e9207 0x14b421d45eb85fe) (w 0x2be05788a4920b 0x1204452c16d0369 0x24262c28540920f 0x242e0b68487087d))) (q (q (w 0x24363dc84b50f81 0x243e28b81f10a21 0x164a2c5c58b03bd 0x24462a682b51126) (w 0x164a489c2130375 0xa1c35749158972 0x17742ed8002922f 0x1fec25a88028bb7)) (q (w 0x246601d81868bbb 0x246e3ca82cd0f39 0x24763dc82cd0f61 0x182a48fc23504a9) (w 0x179c315460b8bce 0x179e2f386228c57 0x2402311c8fb0399 0x18440e648fb84e6)))) (q (q (q (w 0x2406293843a8c23 0xbfa490c4871089 0xa3c0ef46538ca6 0x224c2cd428f852a) (w 0x1a2e346868a852b 0x248e42485bd1095 0x62612981f30311 0x1812483c213120d)) (q (w 0x7cc12b49258cd6 0x24a604d823e924f 0x24ae1ab835b0da5 0x247a496c0710245) (w 0x9cc438491f84e6 0x17642eb8002925f 0x176631782b48baf 0x162a498c68d0c11))) (q (q (w 0x3f4188458b8962 0x24d62c185b49267 0x98a49bc3c90dd9 0x15342c949398456) (w 0x5b424381b89277 0x24fe16182ec927b 0x91c4a0c52b0b29 0x178c30d86ab1287)) (q (w 0x8a611482688bc7 0x153435986211285 0x251603280868d57 0x15d235cc6b90c05) (w 0x4c407549478502 0x252e25a85909293 0x15024a6c2810ae5 0x1502146c28d0516))))) (q (q (q (q (w 0x4bc494838b03b6 0x76e0ec80cb0256 0xe2e17f86510cc1 0x1c44a243f587ea) (w 0x2516144829e8ca3 0xad24a7c2030105 0x1a3435849518422 0x241c29586090b26)) (q (w 0x182625a854d11e2 0x13fa478c27f0ae5 0x15b2483c5ab049a 0x9cc2b7495388b6) (w 0x4b41a2893292ab 0x24ce161887f025e 0xaac09881db0e59 0x111a0edc7c7056a))) (q (q (w 0x9140b384490642 0x76c31786ad0c36 0x904161830105da 0x8ac2e5886d0a9a) (w 0x1e3410982790f8e 0x173c43385730502 0x23f448c844683b7 0x212c0ed861b89a6)) (q (w 0x1e340e782030c12 0x15cc13c82810356 0x218402b8161031a 0x173c43385cb10da) (w 0x20fc22e845b0482 0x10a20edc95301c6 0x23c43d549198672 0x15ca0edc45b03b6)))) (q (q (q (w 0x256622d895784f2 0xbb447182ab0e39 0x1824418861b0602 0xb0c0b0818d0f36) (w 0x6c441e883700ae 0x182c0da42ed9072 0x73c47882ec8c13 0x5844ac87b70356)) (q (w 0x117c22e845b00ae 0x38c2e181b10b7a 0xbb64a981db0b8a 0x159c22ec8c90ae5) (w 0x76c2e280e308b6 0x1fe20edc2ed12a6 0x32413442ed8732 0x10f2471c2790c37))) (q (q (w 0x13642d549538a5e 0x3d407b85f692b3 0x16ac126850481eb 0x25762e7856e92b7) (w 0x257e249843508c9 0x19b24b0c4ed03bd 0x11042c988cd919a 0x25961fe838c92c7)) (q (w 0x259e1ba83f70719 0x19d24b4c4070b6d 0x12d422985931142 0x13ca450c5490866) (w 0x14fc134496b8686 0x25be02580ee92db 0x22862bc84d91141 0x2d4078802d04b1))))))) (q (q (q (q (q (q (w 0x29c1e988b492e3 0x25ce2938450916b 0x245e1c189170b31 0x256a336c69f0cd9) (w 0x21fc387469f8af2 0x19e243fc7930f46 0x100421746798d1a 0x25d606888ca92b7)) (q (w 0x25de1af83fd085d 0x25e61b183dd0861 0xfdc4bdc3d70855 0x19d635c867492fb) (w 0x1e6235cc4b50b25 0x12d44b1497f8732 0x23342cc4963859a 0x197430f88b49303))) (q (q (w 0x22c645883828cbb 0x22d61c8845b04d5 0x3aa337c68d0cdd 0x15ca4c1c0ef0056) (w 0x2cc12e49858926 0x123c23c87fc930f 0x150c2a2881a9313 0x205c26c88109317)) (q (w 0x16444448506931b 0x264629a85b4931f 0x10c24c9c53d04a9 0x15e44c74995863a) (w 0x265e1ff8392931f 0x266624584851089 0x1b824cdc1a904d5 0x16524cec867042a)))) (q (q (q (w 0x764150499f87a6 0x268e0c282589343 0x160c2da820504cd 0x269e2198452934b) (w 0xe3a493c92704b1 0x1406e49a987fe 0x63413649ab800e 0x26be26c84fe935b)) (q (w 0x141a31bc6390c6d 0xcc09149b186b2 0xb7c21984549367 0x15e42ca49b58ac2) (w 0x8d44d28290936f 0x269602982668523 0x25d24b1c54b12c5 0xb1c01e497584be))) (q (q (w 0x26ee21a84609373 0x1b0a4b1c57912c5 0x13a42c5495192a2 0x200a274c5b90b6e) (w 0x186a4dec48f0916 0x14d4225461b846a 0x16da4e0c59f137f 0x8e406e49c38b16)) (q (w 0xd2443c40dd846a 0x253e027894e90f3 0x163211fc163047d 0x12b427a458d8962) (w 0x13c625684f089eb 0xb5a177c2c305dd 0xb141bc42d78582 0xb6616082d886f3))))) (q (q (q (q (w 0x6ba0d5c1610355 0x5840d641af82c2 0x13ce25684f2835b 0x134a268c4ab09a1) (w 0x57c0c544d38956 0x61e0af81868317 0x24a20c4c15f0311 0x9c430d428b8516)) (q (w 0x24a6256896a8c37 0x12fa260c4a70981 0x5640cd44bf894e 0xb9615d82e48337) (w 0x13820bac15702e9 0xae416944e18952 0x5de0ab817685a7 0x19420bcc15702f1))) (q (q (w 0x11b44da46518296 0x242e2a8890a92d7 0x24ca32ec54b0cb9 0x11ac45049338286) (w 0x258e23f89629143 0x24a001c5df0005 0x18340e640938be2 0x73630781cc8bbf)) (q (w 0xbfa0f5c61703d5 0x195417f45f18c9e 0xbfe32b82fe8c1b 0x14ca307c6930a65) (w 0x1a5429946178d2e 0x183e356860e8a67 0x24a0f5c68d03d5 0x18e42fc40938cce)))) (q (q (q (w 0x18e635286408bf3 0x17c22efc6a50bbd 0x1a9c0e645f18d4a 0x17fe34c85fe839b) (w 0x18f2300c6990c01 0x1a64321463d8d32 0x17be33185ee8c83 0x17ea2f9c6630be5)) (q (w 0x198c31f45fb8cc6 0x190e33186448c7f 0x1832001c6630005 0x1f8c00b460d8cc6) (w 0xc2618480168c8b 0x5a162c2c5002d 0x1cf400b42c18582 0xade15b80168c9f))) (q (q (w 0x5a161c2c3002d 0xc3c00b43038606 0x19563ba8016861f 0x5a32bc7db002d) (w 0x1f3c00b46638f96 0x1a363f780168ccf 0x5a349c7f3002d 0x1f4c00b46958fce)) (q (w 0x1a663d780168d2f 0x5a352c7df002d 0x1e4c00b46a78fae 0x1b4636880168d5b) (w 0xc4200bc6f1002d 0x2c1884015802a 0x4600883108017 0xa2a188c75d0c89)))))) (q (q (q (q (q (w 0x554327428b82c6 0xade39f82b682ab 0x195a322c7310ca9 0x1d0c331464f8ea6) (w 0x195e3a386668cab 0x1a4a331c7690d19 0x1d8434a46678eda 0x1a4e3a586968d1b)) (q (w 0x1a9234ac7390d31 0x1d3c35346978eae 0x1a9639a86ac8d33 0x5a353c6c70da1) (w 0x156c45040178dce 0x5b445382448d5b 0x123c24287fa8d8f 0x8bc1168622890b))) (q (q (w 0x1b46121824702d6 0x964493802d0315 0x22b433586c68dcf 0x543f546c78aa2) (w 0x1bc642d800b0022 0xf4c15a85e30c5d 0x91239ec0a70aa6 0x1abc2f3866d12a6)) (q (w 0x120425a85930d6a 0x1ae23aec54d02da 0xd8c28846b98a92 0x100c0084511898a) (w 0x7dc2d1477587f2 0x21dc35c479389a2 0x15a430a82468f5f 0x12d44d847cb8456)))) (q (q (q (w 0xe843fa47cf842e 0xc542fb47d38736 0x10f421f84a703ca 0x1e5416f879e8faf) (w 0x1f7e2c185b68fb7 0x1f8e42582cd1011 0xac43f3c2ab0f8d 0x11f424487fa8fdf)) (q (w 0x1e4e3c9859e8fe7 0x1ec2450c35f084d 0x10f2453c7170556 0x914293861f0cde) (w 0x5b42a884810eba 0x1d763ae852b096a 0x5bc31dc63b05a5 0xd4421e843b0be2))) (q (q (w 0x15ec1e383cb06ae 0x1ae42cd85070a4e 0x18cc33588770d16 0x152424082b50c5e) (w 0x16420b7c213096a 0x19ac43b843d0a4e 0xdb414b43cb8a92 0x65c311429786de)) (q (w 0xd5417f41978322 0x6544d342ff86a2 0x254e10982b48b23 0x26c60ac81570369) (w 0x1614205837507b1 0x183433f84c087b3 0x26d620987de8cff 0x13644d349c58e3e))))) (q (q (q (q (w 0x27260ca8454938f 0x98a4e5c3250b45 0x4433349cd8326 0x11424e7c8610016) (w 0x2324e8c43309b2 0x10f43a8407380e6 0x10ea4e9c15702ba 0x1f643f689d5896a)) (q (w 0x1ae24ebc2b9057e 0xf1c1e549d98af2 0x55c3a88767096a 0x276e20883928797) (w 0x12fa4eec57d0b29 0x17c625385f10cfa 0x23da25fc1e5097d 0x11422a49df8b7e))) (q (q (w 0x104c39540438086 0x138c28b404590da 0x2786219843a8a2f 0x1c424f1c52f0875) (w 0x24042c949e58826 0x27964f287c69203 0x6e2160c03b0581 0x443274025804a)) (q (w 0xb024f3c00b002a 0x36413742c182be 0x27ae29f838e93d3 0x23da4f6c5770b75) (w 0x4434949ef89ce 0x27c641380150016 0x1ca2318c6310375 0x158c2c849f381b2)))) (q (q (q (w 0x27de33a81ba93eb 0x65421f89250371 0x233421d49f98866 0x164419a845493f7) (w 0x6542b1843308de 0x27f616d83928b23 0x19ea4ffc5c30ae1 0x544e74a018c56)) (q (w 0x104c38c49cf90c2 0x104c38b4a03903a 0x125c2b64a059012 0x15b2504c5c3140f) (w 0x104c3894a0b8b86 0x27dc22a4a0d8fe2 0x11bc2198563032a 0x225e2de889693ef))) (q (q (w 0x1f7a490c48d1241 0xd0c2dd4a0f8b7a 0x284e1e387c49423 0x272250ac2eb0721) (w 0x443464a178ac6 0xad250cc857002a 0xad214ac4b9052a 0x8140d54a1b9126)) (q (w 0x225a50ec46508c2 0xddc16249cb9396 0x1d603a8122943f 0x152416584bb0875) (w 0x288602382e48597 0xcc6198832d08a1 0x118a511c4090719 0x16a423081db83b6)))))))) (q (q (q (q (q (q (q (w 0x289e1a182ee944b 0x2640834a2988b2 0x13642bc888a9457 0x13642bc8906945b) (w 0x172c2b849078ab6 0x28c62e28570945f 0xc4193811d00f1 0x1e6043808b03de)) (q (w 0x167a043c5cd0b3d 0x1b9c078408b8986 0x19b44828382823b 0x7be2cd86af050e) (w 0xc9e293852d122d 0x1ac41c185290b31 0x10ec338866f0cbe 0x245e32f8382920b))) (q (q (w 0x166421d85290ce2 0x16ca2ccc549064e 0x13417746719452 0x28ce1c7839107fa) (w 0x11321d7c0cb075d 0x27ec2cd4a35898a 0xe3a4fdc551096a 0x11f43c34a3781a2)) (q (w 0x117c0d6447d8efe 0x3c251cc057040a 0x17242b84a3b80ca 0x34445f8390947b) (w 0x29062e18574947f 0x1ba521c35b0a0d 0xd0417745eb8bd6 0xddc522c391071e)))) (q (q (q (w 0x51406380ee948f 0xb742284a4980c2 0x17fc2f642dd89b6 0x292e466859a8bdb) (w 0x2936075804901e1 0x62e12c89270315 0x115a041c083025d 0x2c4322451f8a3e)) (q (w 0x38c23149278156 0x10d42234a4f88c2 0x294e24e856e94a3 0x10d42224a558b86) (w 0x26944974a578926 0x172452949a5846a 0x124c21a8a4e94b3 0x25662ad895894b7))) (q (q (w 0x2756219854913a9 0x13644ac824d09f9 0x10cc235843c849b 0x297e1d187cc94bb) (w 0xab43f84a618f92 0x2996155871294c7 0x299e3ea83a30f91 0x1eb41c780cb14c9)) (q (w 0x298a534c3b90776 0x29b62158a6b8b8a 0x1f44537c39d0f91 0x51c5324a7194d2) (w 0xee453887d50856 0x1f521dac7ad076a 0xed453583b9872e 0x1eb453487cd0fa2))))) (q (q (q (q (w 0x29a60a3842a876b 0x81c0974a718b96 0xe9c3e64a738b72 0x29de1d387c894eb) (w 0x29ee3f48a798f9a 0x138c2d943b5876a 0x24661fe891894fb 0x40203bc07710f9)) (q (w 0x16e253fc14d028e 0x2a0e2738a818806 0x2a1600a800b056d 0xcfc0974a8786be) (w 0x91a544c42f067f 0xaec4e44a8b814e 0xd8c54349c9857e 0x2a3620385b8950f))) (q (q (w 0x270c4e584150015 0x4040e981d90512 0x16f43f0873f020a 0xa0407641018b06) (w 0x182630486729387 0x160c2f4855f0fe1 0x2a3e15f82bd0aee 0x2c4091802901d1)) (q (w 0x101418e800a8053 0x172c5388a918862 0xbf423f87d89527 0x191c3f289c10f92) (w 0xd8c18c8059005a 0xd3400580e9151e 0x10c420281290b3e 0x8ac2a98a711526)))) (q (q (q (w 0xf7c14c81190f22 0xa2408381050286 0x172c15c87e10576 0x50c548842a8233) (w 0x169c2d18587020e 0x4642e587e107be 0x41c0808a62820f 0x1eb43e68a610faa)) (q (w 0xadc53c87e9076a 0x41e13f85708203 0x19ca08cc361085d 0xd041c841298bce) (w 0x1f8400a82b7871e 0x1f32538c099013a 0x2a4e2e58a9194ce 0x225c5314a958b46))) (q (q (w 0x29c65388a95064a 0x1f3254ac1310245 0x168c2e583b98772 0x2a5c1ed83b8952f) (w 0x2a6e13f82569533 0x1c4c36784050231 0x2a7609881330272 0x29c12385f50221)) (q (w 0x2a6c3c8822b0aa6 0xf7c37787cd153a 0xefc53787d50b96 0x2a5c04b809b01e6) (w 0x29c43e88a99002a 0x1864123409b8fc2 0x8ac2a980a70bd2 0x298a2fac2bf057a)))))) (q (q (q (q (q (w 0xee204dc09b0b06 0x26404b80eb028e 0x197c1df83828773 0x15dc2e586210b3e) (w 0x29c2fa87d5048e 0xaf43e683970aa6 0x1e4411585650572 0x22c412345f584fe)) (q (w 0xae415e8553014e 0xa740fb85f49163 0x3ec37783b904fe 0x6f21dcca650512) (w 0x1b1c0b682130c0a 0x124c24b87d90fca 0x16415c8469148e 0x172c2de84168beb))) (q (q (w 0xa043b985f50ada 0x45c3c880eb01d2 0xd0404b80fb0532 0x26404e838f0722) (w 0x4941568a0c812f 0x26404e838f0206 0xa241dc87d1012e 0xed43d681010136)) (q (w 0x272204bca790fd2 0x1e4204dc56308f6 0x50413f86ef014e 0x3ee04f80e901da) (w 0x13a2080c7e1150d 0x231c0a6810303a6 0x40e39f8101085e 0x29921dcc5c50ad9)))) (q (q (q (w 0x16da20bca63080e 0x158c33b860f0aee 0x124c3e487dd0136 0x1f943ae87d90ada) (w 0xab43f885c50206 0x1e44115854d082e 0xaf4140827f0ee6 0x2a443f68a31057e)) (q (w 0xed453c87e9012e 0x25e3d68a630f5a 0x40e3ec854913ad 0x15c21dac3990f91) (w 0x124c2b644e98b9e 0x183e23485728beb 0xe3a4e4c5cf0ad9 0x10aa506c38d00aa))) (q (q (w 0x9fc2b580b907ba 0x1f5453f80ef01d2 0xba43e480110746 0x28341c98375009a) (w 0x33c002800d0fc2 0x105c5334a658f9a 0x1c4a20bca650f9a 0x1004532c7f10566)) (q (w 0x1f241d187d507fe 0x105c3d64a678f9a 0x179c1224417812e 0x29c6174839294df) (w 0x2a4c2b64a7f81ae 0x91c07d8712950f 0x26c33d85e70556 0x1dcc026822b0f92))))) (q (q (q (q (w 0x23c414083930f22 0x1fb42a58573019e 0x1eb453387cd150e 0x13ca07dc417012e) (w 0x119423081a7068e 0x14ec067839094cf 0x27245334a8785d6 0x119402989970726)) (q (w 0x297c3ea4a6785d6 0x1f7454387c914ce 0x25e04b841701f6 0x10aa07dc0530721) (w 0x21cc27e4417829a 0x10aa52fc43b10e7 0xe643e64a678286 0x275e33789d6950f))) (q (q (w 0x15c2549c253088d 0x12842b64a978502 0x1f2454387d09533 0x15341234097812e) (w 0x14dc5064a878456 0x169e4ca85a69537 0x40204bc09714f5 0x4454241018022)) (q (w 0xd7c3f08100932b 0x1f863f089948203 0x134a4cac0cf14e1 0xfdc4604a7183f2) (w 0xfe42c483bc9183 0xcec19e85b8950b 0x151c2ac87ca953b 0x22c611588b08f97)))) (q (q (q (w 0x1e4254fc3990fa1 0x1bbe37788b1020e 0x22c61ee81430851 0x1eb415588c70e25) (w 0x1c4e3d682ad0fe2 0x2a8610b83590a09 0xfee1fc83fb14c9 0x1c4a532c1f709a5)) (q (w 0x29e43f487ad14d6 0x29ae1ba8a0c8e27 0xefc1eb84210ddd 0x1eb45428a628ddf) (w 0xdd454f4a85812e 0x1f243e686ef150a 0x1c4c53c87e90f5a 0x63423387dc950b))) (q (q (w 0x182c45d81bb0136 0x17c17e864d0c8e 0x1f24367848d042a 0xd8419e83390fca) (w 0xaec54287e10202 0x1c4c1a687ad0572 0x1f744af8102950b 0x22ec0dd809b031a)) (q (w 0x1924323860b0cd6 0x85402f82fd0c9a 0x1f943e486cf091a 0x1f8408083610672) (w 0x163c1a682b90576 0xef437787cc9547 0x25c54285350a76 0x29e43f487131546))))))) (q (q (q (q (q (q (w 0xe3454f40978f5a 0x6343ee84670a76 0x182c45d81bb0136 0x17c17e864d0c8e) (w 0x1f943e486cf042a 0x4041b0833d0672 0xaec1ea87cd0fc2 0x15b4234834d0572)) (q (w 0x14d43c943bd8b96 0x6343ee895f08ce 0x182c45d81bb0136 0x17c17e864d0c8e) (w 0x1f943e486cf042a 0x4041b0833d0672 0xd3415c82bb0fc2 0x5441b541018b96))) (q (q (w 0xc2c2c2859f0a1e 0x11a41de842b0202 0x172c38987ad0ada 0x29e43f480970fda) (w 0xcec1fd87e0812f 0x25e38987ad012e 0x1fa4080c5cf1531 0x16dc53143bd94f2)) (q (w 0x16144eb85328ddf 0x158c2a886ef0aee 0x126c24f87dd0fb2 0x1e44115856d08d2) (w 0x1f9415f82bd04fa 0x29e43f483fb077a 0x15c404b87730f5a 0x15ca15eca790fd2)))) (q (q (q (w 0x109453642bf8936 0xfec15e83bd8842 0x1c4c53c87e90f5a 0xcec1de8a96857b) (w 0x1fa43d682bd0fc2 0x25c3b9871314f2 0x29e454b87e8812f 0x153c1308a8e857b)) (q (w 0x27042cf87d90f9a 0x98618e83190636 0x984081c1030fd9 0x26c0b387dd14ae) (w 0x19ac45d81bd0376 0x193432486470c16 0x123402f821505fa 0xae415d82bd0ee6))) (q (q (w 0xd3453c87e90f5a 0x1f943e4831d0632 0x25c1b286cf06c6 0x107c536409b8e26) (w 0x25c18d809b084a 0x29e43f487ad0e26 0x154412240979522 0x84c282409b82da)) (q (w 0xae624f894c84c3 0xaee25a85491495 0xe3a15ec2ef0719 0x29d43f443bd86ea) (w 0x107e0a680ea87f7 0x1086177805704d9 0x3441c8838f0682 0x1f44068896d012e))))) (q (q (q (q (w 0x25c4c287cd076a 0x1fa21dac7c907f6 0x1f3404b827914ee 0xd3421643b5876a) (w 0x10962de857087f7 0x40c33786b10d71 0x11a43f887e50af2 0x15c42b98a310b9e)) (q (w 0x28bc3f683b50fb2 0x25c13c8a610faa 0xed610881bc8207 0x9aa081c10314f5) (w 0x13451f45338342 0x4c407746478096 0x193620189ee8c93 0x201c41683991035))) (q (q (w 0x2c00a86568d9f 0x195a377c8150022 0x287a389c0ad016a 0x1eb61c9838f05d6) (w 0x1f4605580b10cad 0x98c15180910c45 0x12744ab46238552 0x1f6601d81868fab)) (q (w 0x14d4223844503e6 0x172426188a30b3e 0xb7623982dc83e7 0x1f7609e81370d85) (w 0x1f861ea83751181 0x1f9623b8489109d 0x1fb642b800b1431 0x23523f8c3751445)))) (q (q (q (w 0x3441c948c18af2 0x2fc4e6817691ab 0x184c30880030bfe 0x27060f4859a82ef) (w 0x275e103834909e1 0x21dc45689c10489 0x73c0ec829e9383 0x55c0ad8244853f)) (q (w 0x1ccc47a86e493df 0x9e407588710282 0x1cda47ac15702b6 0x15e447a8a19855a) (w 0x286247ac2b10e12 0x18dc15a4a1f84f2 0x29861ce87409447 0x84c36280690e5d))) (q (q (w 0x291c0aa4a63842e 0x29b624d806300ce 0x29d649886330569 0x29b6536872f0366) (w 0x4c40ab81590ae6 0x3b4531805901d6 0x1d2253bc09f143e 0x1d7c53b8a7994c2)) (q (w 0x27c47a87670b92 0x22ce45989ee91eb 0x15cc5308a6d0e91 0x55c0ac80eb0262) (w 0x29b65318059013e 0x15340d988ef13dd 0x9fc14087330e5e 0x298c536815702b2)))))) (q (q (q (q (q (w 0x1d9c2e1875f00b2 0x29b647a876b0b7a 0x9fc399854d1165 0x22ce07480ed0262) (w 0x22cc10989c30e5d 0x16f43af876714da 0x27c47a876b0b86 0x23d615887089167)) (q (w 0x1dac50f80eb028e 0x27c459874d0b8a 0x270e156876a9167 0x32447a4a1f8b8a) (w 0x17143b58a1f0e6e 0x1c240648a1891eb 0x1cbc49881b29433 0x159413180670c52))) (q (q (w 0x30439b874902aa 0x56c0ac80c90196 0x12402c80bb02ae 0x287e15587368367) (w 0x1d34530874901a2 0x6ce0d9870911ea 0x170c3b582b11431 0x6ce0d98a630ebe)) (q (w 0x1cca47ac54d13dd 0x1d9c07888f504fe 0x29843a685cb028e 0x15941318627115a) (w 0x32406587370e92 0x6cc05d815b02b2 0x287e13c8a1e9433 0x16f4531c2b10ed5)))) (q (q (q (w 0x166c27d841c94db 0x1b140a586e5079a 0x1d343af83e9042e 0xad43b585c50b86) (w 0x199431786b50562 0x153431088ad0bce 0x1d24536876711ea 0x4c4155873701a2)) (q (w 0x1c2450f81b301e2 0x29b438443e99432 0x5bc39744fb9432 0x5540c2817b0ea2) (w 0x1cdc06680c311f6 0x4c43ac873b0556 0x1d7c2e18a6282ab 0x1ccc50c870902aa))) (q (q (w 0x55627d876707d2 0x5543a685c514c5 0x9fc0788a190e12 0x22cc0d983e90e66) (w 0xe8c3a24155813e 0x15c20b7c74d0e82 0x34449741b384e6 0x1d3227dca7907d3)) (q (w 0x13ee13984fb1462 0x1b1615888e30e11 0x12d44d8892513a5 0x1cbc3a882130a92) (w 0x1b96234849b0926 0x13ec3b582350d89 0x1b16139857289f7 0x1d4425a898113a5))))) (q (q (q (q (w 0x1d661d387408e77 0xffc46a48b38e8a 0x55c166843e91eb 0x22cc3b1492582ba) (w 0x1d8a27dc4fb1167 0x1d663a28759145e 0x1d663ac827f1165 0x183a3b1ca610e99)) (q (w 0x1d640b7460f84fe 0x1cec1e3874482df 0x9fc2b9898508d2 0x17142e1874d0ebe) (w 0x148428c816f0ece 0x158c3aa855f0ed6 0x1d7a28cc4fb0e6e 0x14642b684970dca))) (q (q (w 0x13ec39b85630eaa 0x1d0228cc16f0ece 0x182c347850506ae 0x29543af82131362) (w 0x84c30289b08abf 0x170c3a2875f0796 0x9fc0b7855f0ae2 0x10f41ab88728797)) (q (w 0x1d442a484b50e82 0x5bc3b3815d02ae 0x1b9624f85728abf 0x29022afc27f0abe) (w 0x157c3af873b8942 0xf2e13f83cb0e5e 0xf2a2afc32105b1 0x14dc1ca43cb8c1e)))) (q (q (q (w 0x104c4f647558b76 0x1ac415587090b26 0x152425a843d0cde 0x5740ab849f0ea2) (w 0x5bc3b384fb0e6e 0x23c41e584d70c1e 0x5be29b838e82bb 0x2ec38484130b76)) (q (w 0x180c31282630556 0x57439782131362 0x56c0ac83cb09ae 0x183c28c84fb0e6e) (w 0x5644ff875e82b3 0x9fc518874d04fe 0x56627d87371386 0x270a0aec8bb08a5))) (q (q (w 0x9fc27d87371462 0x22cc0ac87490ec6 0xf2e34184e082b3 0x13862318343127d) (w 0x289227dc48b0ad1 0x9e42b8451989c6 0x1a0e13b85728c1f 0x1c263a089250ea1)) (q (w 0x55c0ad81550491 0x5560ac87330aa6 0x27ba39bc279145d 0x172c2b647498aa6) (w 0xcee19d84308ea3 0x15be2e184970add 0x1c2228cc4970a31 0x19bc2b68469093a))))))))) (q (q (q (q (q (q (q (q (w 0x56439985530c3e 0x154c0ab815b048a 0x16520abc1590e66 0x179c1e385790d6a) (w 0x5543b3874d0ed6 0x55c2e485cf0b86 0x1d140ac87330aa6 0x26c4246874082ab)) (q (w 0x24c40aa875f0426 0x253439741558c3e 0x127c384415782aa 0x1ccc3a2855308d2) (w 0x554397815702b2 0x27aa0aac61f0cde 0x1d243a2415787ca 0x5560aa81590e66))) (q (q (w 0xb620acc3ff0855 0xf6c2d3403b8076 0x5441b3842e82b7 0x1c2623885688b4f) (w 0x15020aac1551165 0xa3414580fd0b1a 0x1cbe1948a708b1b 0x2742399c2731349)) (q (w 0x11fc3e7474188d6 0x1d260068a468e8b 0x23023a6c5831395 0x129c33f47598a9a) (w 0xc9e28e83268cff 0x27e228ec5491201 0x83c14a475f88de 0x1d8e23789f4852b)))) (q (q (q (w 0x1d323a0c55b0e81 0x12740f9474d8b7a 0x5b42a8843e83e7 0x8ac53747678866) (w 0x7f60fe87628ed7 0x9c02180910005 0x1894124843f04c6 0x181430188ad0cd6)) (q (w 0x97c04b822b0aa2 0x11bc0b685630866 0x185a013c155032a 0xc169857b06de) (w 0xbd418a84f9097e 0x10fc21e87d70042 0x6d4020876b0ce6 0x18fc33e80270372))) (q (q (w 0x25c2a886130bbe 0x11bc22a859104be 0x7f42198563032a 0x1d8c254816d0456) (w 0xdcc30b402782aa 0xa5c30b40438b02 0x17c431e857d05a6 0x2460aa83150ca6)) (q (w 0x185c2eb836d0c75 0x9c04885810086 0xbd418a84f903ca 0x1dac339843f087a) (w 0x164412f80970aa2 0x1040da87630952 0x65423784550372 0x1060aa84330ac6))))) (q (q (q (q (w 0xea021c5c111ed 0x4a421f403b863e 0x1142048c5510492 0x279a0fec43305be) (w 0xffc2d342979086 0x33c062866685a7 0x3400280b885eb 0x25ac5008262801b)) (q (w 0x8cc13143158aca 0x17f40bc431f817a 0xdbe05a8a3a86db 0xdce06280ad01d5) (w 0x1fcc42284831005 0x120e2d68540887f 0x1ae225fc4ed0b75 0x292c52e44f991fe))) (q (q (w 0x119c25689608b03 0xcee19d842a8b23 0x10b22ebc5bd11ed 0xe4a2f8c36307ba) (w 0x1eb230bc049009a 0x4c003840101a6 0x15fc1f685aa8c77 0xd941b0800a87db)) (q (w 0x16ae2e4856c8aff 0x1b4207ac15501e9 0x5540cb463d82aa 0x176e0aa85da832f) (w 0x184a001c1550005 0x5542f0461382aa 0x18460aa86108bc3 0x7322efc1550bbd)))) (q (q (q (w 0x5542fb41cd82aa 0x188e0aa86228bef 0x1a0a0aac15502ed 0xe8c4024177893e) (w 0x172440b463f9032 0x2c43f5467d9036 0x21bc31f46d18156 0x1f5e00186128f9f)) (q (w 0x25323f9c49b0d05 0xe8c3fe48738936 0x2042460c8111167 0x5b43bd48f78746) (w 0xe8c3fd48ff9042 0x249603481c29203 0x3ba497c18d138d 0x18040cd494d80d2))) (q (q (w 0xd5c282419b8c22 0x2c00886988c03 0xe3a4b0c837002a 0x9224c0c37701aa) (w 0x155c42a424982da 0x7dc09149a58aaa 0x9c443841f983f2 0x2741dd81049363)) (q (w 0x33c30b80e8820b 0x1eb417783929387 0x73c0ec829c938f 0xf4c05389429397) (w 0x10a24a1c877115a 0x2a2a4e8c325063a 0xe9c40549d38aa6 0x3c24f3c7d30fee)))))) (q (q (q (q (q (w 0x27b616c802f0072 0x9aa303c6070379 0x25407849ef81a2 0x12d4482409581de) (w 0x112a482c55307a6 0xc1c0da816713da 0x215c23a84af0956 0x27f422b43078f0a)) (q (w 0x27e625c85f693eb 0x23e24fec16d0485 0x28060b68605115a 0x6d2304c6090879) (w 0x23bc1224a199402 0x15440b6822b037a 0x111c3ec844491df 0x12bc25581d50fb3))) (q (q (w 0x20041d3881483ab 0x25be029896e8957 0x3ba255c4ab10b5 0x22fc1c7485b81a2) (w 0x291e064888e943f 0x292e13a80c904d9 0xa82530c0d904d9 0x95612a82590166)) (q (w 0x6540b685511431 0x8bc0cb4a1988de 0xb343b34a63845a 0x17fe2ff861094db) (w 0x1efa537c3991029 0xac4156872514c2 0x298606583928e4b 0xbba07dc05701f5)))) (q (q (q (w 0x13742fb4a7180ae 0x229433a89a694ef 0x7543ae8842914b 0x210a53cc7850f46) (w 0x7543d182131432 0xa0413f87bf0f0a 0x172442b857304f2 0x172c41b8a4f109a)) (q (w 0x75625784ad0ada 0x215c15685c310c1 0xa0413f87bf14f2 0x21742b6857304f2) (w 0xab43df41d583aa 0x28665388a1e895f 0x19da53cc96d071d 0x20523d7c5790f5e))) (q (q (w 0x29ee41b88158746 0x2a162b888010b8a 0x15c440085cb14f5 0x209c0c68724951f) (w 0x21743d781fd134e 0x21842ad84d9151e 0x210c4008857150a 0x126c24f84a1109a)) (q (w 0x1c960ea84690f0a 0x20042b885cf14f5 0x2054400478590ae 0xad444f8958902b) (w 0x2184517885d0af2 0x20dc3c282131462 0x215e4268725102a 0x210c3ae83e90f45))))) (q (q (q (q (w 0x1eb23d1c7250f0a 0x210e0a380cb1306 0x2a1443087a3095d 0x209e53788268f47) (w 0x28bc42e87a31002 0xc1a3d1c815106e 0xc42183c1b1032a 0x1d2407789830c8e)) (q (w 0x182c18387bf01a2 0x215c4ac81310d7e 0x1c943c2821309ee 0x1e8c0ea8493109a) (w 0x20dc517885d0af2 0xc1e5428861102a 0x1efc0688a1911a9 0xc3418383e5055a))) (q (q (w 0x1e8c2498a8510c2 0xc1e400882703aa 0x12b425885b510c1 0x7560ea83070ad6) (w 0x12ba186c05105dd 0x75618381d504f2 0x1152183c1670895 0x64c2ed4197832e)) (q (w 0x84c28341938c22 0x12b62bc89588623 0x12be15782a70c25 0x12aa258c94f025d) (w 0x63422b41d583aa 0x1afe29384528957 0x1daa392c4d912b2 0x2a42ed476b82da)))) (q (q (q (w 0xcdc19785048bb7 0xcde2e087de865f 0x1e163db861b0e39 0x1b0a012c01d0049) (w 0x90a3d1c14702a2 0xf0c32947bf82d2 0x51c3714653879e 0x58c0b082669003)) (q (w 0x24e05e8092902b 0x1112413c19508ad 0x133c0c348378922 0x20de21a8836899f) (w 0x240a0efc1d503bd 0x754147484d83aa 0x215e0ea88fc851f 0xa4242ec1d51265))) (q (q (w 0x754005429183aa 0x460ea80108017 0x1dd200ac1d50029 0x7542bf477583aa) (w 0x8c611885e883ab 0x8c20bcc1e902f1 0x1e143cd42318afa 0x1e1600586a48aff)) (q (w 0x1a52430c2a90c25 0x198a44fc00b002a 0x4434b48fd802a 0x1e12481c00b002a) (w 0x1912499c0150022 0x10f250cc00b002a 0x1c401e4a6f8866 0x29ee295824480e3))))))) (q (q (q (q (q (q (w 0x23f6005801111f9 0x16e253dca7b0b29 0x200437c4a8589ae 0x1a40784801916e) (w 0x110625a8440951f 0x22562e0884d1129 0x67a548c5c10855 0x5c4122419f819a)) (q (w 0xf7c53988949533 0x5340a886c0912b 0x1704203889494e7 0x28660088a18912b) (w 0x1c1a44fc011113d 0x7a41224a9f8792 0x17341af842c9547 0x3240a380ea885b))) (q (q (w 0x126c2708464954b 0x2a9e158872889c3 0x1bc2554c8890d71 0xd943784aab87ae) (w 0xd9c2184aad86c2 0x2ac62e6808a955f 0x261a4b9c4d912e5 0xe6440249878532)) (q (w 0x134a55ac39b1567 0x2ade22484470642 0x2ae6059828f04b9 0x2a8255dc6370d1d) (w 0xe42af4abd8d0a 0x114a2afc449088e 0x27e20ccc4dd0332 0xf7400a49f9896e)))) (q (q (q (w 0xe643ca4abf87ae 0x215e16c88569583 0x299a561c58312d1 0x29f44284ac587be) (w 0x2aae1ee8aaa958f 0x2b2641c8a3110cd 0x2b2e1ea83db1265 0x16ea566c2df0e81)) (q (w 0x6ba4ebc12f13ae 0x72c0e38acf83fe 0x274c30e859a95a3 0x299a569c55307a6) (w 0xd6c2824a67880e 0x2b5609e82b486b7 0x2b5e1ea83db0de1 0x1f5e15182a90fad))) (q (q (w 0x2182521c2171485 0x1cdc41948618546 0xa045184ad98f76 0x2b76053870695b7) (w 0x19a430588bb0081 0x10cc0b6843d0ce6 0xd1c3ef4adf8456 0x9b22dac5830b6a)) (q (w 0x1efc31e47df840a 0x1114267844895c3 0x2b8e0298464899f 0x213a23ec99908f9) (w 0x1c924ccc7810916 0x1952572c8bb110a 0x2b9e00a800b0022 0x1ec2544c4051511))))) (q (q (q (q (w 0x11bc5374ae9855a 0x1152575c66f14df 0x142449a42e385c6 0x8bc11681968a13) (w 0x238c38f422f8a5e 0x29462488a5095db 0x2ba2577c4f11269 0x3240774af18e6e)) (q (w 0xf842cf4af384f2 0x25a438743e1899a 0xc743c94af58556 0x2bde0a684308f27) (w 0x167a577c5b515dd 0x69413747938f26 0x133e16c84ce95f3 0x8ac4e94afb800a))) (q (q (w 0x29de26d8a7695fb 0x912511c2131445 0x2c44964aff82d2 0x2741dd8378925b) (w 0xde602d81ba813b 0x19320cfc275033d 0x11bc3b343bb8b82 0xfb62ae83ec8c9b)) (q (w 0xc7a169c5c705a5 0x150c27d431f8aca 0x7f62b081fc89f7 0x29b22a1c471135d) (w 0x158c413455d890e 0x24e11980928ecf 0x1102119c5511531 0x15342cd44418a92)))) (q (q (q (w 0x252e2a4894a904f 0x14220ccc5630331 0x15344e045098a1a 0x250e2a689428a1b) (w 0x2252421c4011085 0x129c4fc48958286 0x27e62ad8ae49383 0x2412254c4a914ed)) (q (w 0x11bc4524905814e 0x1c962ad8724914b 0x102536c46f15bd 0x158c311404182da) (w 0x5562b281548c47 0x24a0fec46d03f9 0x1544500409386e2 0x28062a88a6c86e3))) (q (q (w 0x213a536c14b01e1 0x286253bc48d08f6 0x2bac30f4a9986c2 0x2b9639b87b095bf) (w 0xcf41ea83db15cd 0x231c20385d70856 0x20241558717028e 0xe643fc85cb15ca)) (q (w 0xe5c1764ae5872e 0xbb41cc8af085db 0x24c40204ae595ca 0x14e413740419176) (w 0x2bc623a81b495d7 0x2aca07ec0fd0259 0x1b1c3024ae595ca 0x2c0e03280e89603)))))) (q (q (q (q (q (w 0x10d424984eb1449 0x1e3c05386ec960b 0x2c2656e87aa960f 0x281a585c6e701d9) (w 0x543c24b0d8b92 0x1e1a3bac3f90eea 0x2b923c2c47108f2 0x11c43fe4ae58736)) (q (w 0x17bc3094b0f9006 0x2c4e11482469623 0x1bba116c22d048d 0x15441244b1586c2) (w 0x5b40b481548493 0x200c24087fa962f 0x8ac58b49219242 0xc4258bc25f012e))) (q (q (w 0x85c3644b19869a 0x2fc4e64b1b8426 0x2736115809a817f 0x132626481ed0a29) (w 0x182c2f380250491 0x5b45008a6f0ce6 0x654115855108de 0x28062f3809a804b)) (q (w 0x19d64b586751279 0x14660b285190ead 0x29f2094c1290485 0xe84404493d87f2) (w 0x25ae0ca896a94df 0x2a4a3f2c7e5161d 0x296445181f30a6a 0x22e24e84c30116)))) (q (q (q (w 0x1ff20f9c49d0ea1 0x228e53b880308ea 0x1e1c3bb84730f01 0x179c4e64a599146) (w 0x19ea549c67b14ef 0x17c1da4a019402 0x4ae144812a876b 0xad210dc21b03bd)) (q (w 0x2494353420d841a 0x24007815f02c2 0xc6422249258026 0xda61b48b0f863a) (w 0x2c7642a84771011 0x150a58fc1510851 0x25aa2a1c20f1546 0x4f43604aa39526))) (q (q (w 0x227404d4b218276 0x1c7244ec13b056a 0x1dc2591c26d0192 0x2c9e3c68b25855a) (w 0x234a2ecc6c70bb1 0xd0c27846c78262 0x2ca6068887089e3 0x2cae40983a70ffd)) (q (w 0x110c0fa850909a1 0xa4448f88970e9a 0x116c177429192aa 0xe3c1c880fb0682) (w 0x344134853f12ae 0x34413c826d04f2 0x3ec595885881f7 0xddc51944438f7a))))) (q (q (q (q (w 0x134627289ba88b7 0x2092284c2cd1209 0xac438844438886 0xfae1f5841c904b) (w 0x225e13f854b0f2d 0x1074197848d0f29 0x40c2f089c105fe 0x27742bd82a90f42)) (q (w 0x1a2c33285950b36 0x18bc319863510ee 0x1e941098295056a 0x225c15687ab0b86) (w 0x1dbc473813b079a 0x1eaa17fc27f0502 0x18d62e2832f855a 0x1ea447382ff0f36))) (q (q (w 0x64a17fc27f0dd6 0x1714383418f831e 0xee43be41938df2 0x2c5c12247a1964e) (w 0x225e115862b0bce 0x12e4106810d0b35 0xc45688610c5e 0x8ac58b80bf048a)) (q (w 0x29444b86b50aca 0xaa4151854d0142 0x436053880c814b 0x111c224832112c1) (w 0xe4c097853b068a 0x104c0658883077a 0x59c0b48155103e 0x20c441a822b0206)))) (q (q (q (w 0x2584032807282ab 0x1a640e9822506d2 0x41403e8051068a 0x4b4097853b06ee) (w 0x32c44183bd0726 0x166a028c3b90826 0x218425c81eb021e 0xaa408181550006)) (q (w 0xaac38e88350546 0x1864312861f0eba 0xad409885e70d6a 0x43412388ad0c5e) (w 0x1ce109854d0456 0x1b625c806d03d5 0x1fe2087c3d31019 0x44c00d81bd091a))) (q (q (w 0x17cc087859501f2 0x1cc0b5806d10c2 0x187c49882ab106a 0x179c35a86210bca) (w 0x1534115810d048e 0x4b2036c3b90426 0x111c2d882c1018e 0x12cc21a8a57144a)) (q (w 0x42c0ca859b1066 0x23c049831f01e6 0x207c2b280bf00da 0x4c409c86d900a2) (w 0x189431786b5056a 0x186431088ad0bce 0x1d74418810d048e 0x1c7441c854d0426)))))))) (q (q (q (q (q (q (q (w 0x8ac2e183b9107a 0xab40c982ab05fe 0xa042b582790f42 0x197c1c1881c80a3) (w 0xb1c2a680a10d56 0x6f4246880880db 0x44c037816b0036 0x1aac30f85e51262)) (q (w 0x207200dc54d048e 0x1b407c801b014e 0x57430c401b8a52 0x9140ca84750952) (w 0x113452b816710aa 0x1cf440e406d8456 0x15ec036801b0272 0x40c2ca85210a4e))) (q (q (w 0x212c109854d0456 0x12dc25c84b30eba 0xf4c40e401b90ce 0x20bc29d83ae80db) (w 0x91c0b380a5088e 0x1ad431585e7048a 0x17bc2f9806d0036 0x40c25984b910c2)) (q (w 0x1cb442f82a30456 0x1d74425854d0556 0x207200dc2ad10ce 0xab411585e713a6) (w 0x1ad4036859a80e7 0x173c2a6801b00e6 0x1e84028883f10da 0x15ac14082ad0326)))) (q (q (q (w 0x10a200dc2ff04f2 0xb8a028c405067e 0x1eec3da8a6308ea 0x112429d8435075e) (w 0x59c0b58383058e 0x1efc292852f0a62 0xabc4e9824315c2 0x1aac35a865f0bce)) (q (w 0x250c58389b70cee 0x1bb43de810307a6 0x1ecc3ae87b90a9a 0x1b63b887c50f82) (w 0x1c44099873d0f65 0x1f1c3e0821300da 0x1f143db85c50b9e 0xa0400d87710dda))) (q (q (w 0xbfc13f82790ad6 0x1b624686008037 0x9ba039c2131139 0x22ec55e409381a2) (w 0x203c0a289a70daa 0x127c4c18817131a 0x195c3fa84690942 0x67c0c6823d0d06)) (q (w 0x156c13b8a4b04d2 0x29606487f31022 0x220c07cc39d1015 0x2034134853f0217) (w 0x1fd40648277111e 0x1a0a052c0a5103a 0x8f4086c26b037e 0x29403380630cae))))) (q (q (q (q (w 0x432052c2770192 0x18c32b823d0186 0x9a2086c27700ce 0x34420e815704ee) (w 0x1acc40c880b0cca 0xf342cd83a9073a 0xd5c25a85490276 0x67c3e8410f8fea)) (q (w 0x2032089c27501da 0x1f44078814d073a 0x44c06880cd1016 0x13fa086c275021a) (w 0x6aa089c4b50902 0x556231846100ae 0x264144811701fd 0x2aec2814099824e))) (q (q (w 0x45e1ea8a6881ff 0x344093c3a7114d 0x55e4f38117077a 0x2661de80990b45) (w 0x942ba827f0f31 0x1dec41184b30a1e 0x404586859f0f6a 0x2ac441588210c1e)) (q (w 0x64e15687c282bb 0xdac0ae80990fc1 0xc2c572815702a2 0x109c2158585060a) (w 0xac440e409987aa 0x161438c85b702af 0x1ba04cc099022e 0x15c13741179622)))) (q (q (q (w 0x1e5c572879880af 0x67e33589e082bb 0x1bba0dfc2cd13c1 0x119a0f5c9f115ca) (w 0xbba106c38d0a76 0x462112c3390022 0xfdc04c411987fa 0x165c28d859a8583)) (q (w 0x13ac173846085c7 0xcde1ff833685ff 0xcfe21a849308c1 0xe321d4c53f0719) (w 0x281a202c2c3058a 0xcdc33344678b9e 0x19143ae8663055a 0x1a3413c82810d2a))) (q (q (w 0x28a41c6450f8c9e 0x16dc2dc85370ada 0xab433383ff0b8a 0x1ed457287b28a37) (w 0x178434084c08a4b 0x16162e781b28983 0x2074158861b0e31 0x202a2cbc2791462)) (q (w 0xe743fa43e987d2 0x165c2f0c80d0b37 0x1d7440b43e987d2 0x1e5c212856f1036) (w 0x9e44c2880f07d2 0x1de4471871902ae 0x205a299c2790a66 0x1de424b813111a6)))))) (q (q (q (q (q (w 0xafc4ab8983101e 0xfa43cb8279130a 0x15be2498448857f 0xfa408482bf0171) (w 0xafe299823d013e 0x202a2cbc0590c91 0x1cdc406839d142a 0x1bd43e885330a7e)) (q (w 0x206a15fc7f5057e 0x1de415f85338eba 0x1e5c24b849b102e 0xafe13c857307d2) (w 0x9e415f8985101d 0x20742128532857f 0x261440783e90f2e 0x1de424b881704f2))) (q (q (w 0x32438c82b10936 0xafe13c8573057e 0x1640988a750379 0xafc13c80ed01d6) (w 0x203c109816d08d2 0x1e5c24d87790926 0xafe24b881707d2 0x203415f80d101f1)) (q (w 0x1fd43ae881b0e6e 0x124c40b8779101e 0xfa43cb84970936 0xac438c40f992ae) (w 0x20742e1860e857f 0x14ce06487190562 0x17be13c8a3d1035 0x17842f9c5cf0c1d)))) (q (q (q (w 0x3bc32386568c93 0x286c3ac46819306 0x50436a86f50422 0x1c643408131028a) (w 0x170c40e87490562 0x1e5c13c87790ae2 0x14cc2f9880d0bde 0x192440583e901f2)) (q (w 0x29415f881c8a67 0x14ce13c85330e76 0x1fd4086810f0de9 0x205c4ab849f101e) (w 0x10940ab410d8a66 0x43613c810d1036 0x43e1588a311039 0x43613c810d101a))) (q (q (w 0x17be2be857b1381 0x16541e082a51381 0x141c26d84dd0bde 0x18cc43b868b04c2) (w 0xd5c09b82b50c5e 0x153451887f5101a 0x1f34212881b0426 0x11d41f4879704f2)) (q (w 0x14cc40b810d0ef2 0x202a086c0f91022 0x4340ab42a594f2 0x5a41aa84c0821b) (w 0x1a140da826109fe 0x6344fc88a50c06 0x204c15382af04da 0x55e109855b08ea))))) (q (q (q (q (w 0x55c1f283e70549 0x1094406881d131a 0x1e5c13c881b0e6e 0x205c07c881107d2) (w 0x1c6405287790a66 0x174c30740a5821a 0x55e2c7853301f3 0x9b411e896f0cad)) (q (w 0x223c0a3802b04d2 0x9e42d48157154a 0x296052810d0e32 0x55e23a851f00d9) (w 0x28c429f810b1019 0x1fd4052881d11c6 0x29613c810d0e32 0x294068859b1015))) (q (q (w 0x1c6413c810e8217 0x42c40680a50192 0x42e572880c814b 0x952086c3070485) (w 0x7740af816303a2 0x193c5008762821f 0x2b44034822683bb 0x57c00781d1038a)) (q (w 0x2b520e2c1d702c2 0x146c347874f0c6e 0x2400982171542 0x3ba113c47f001e) (w 0xad41558131110e 0x82427f868f0c6e 0x89c353892500d2 0x1a541c2847f096a)))) (q (q (q (w 0x4c007800912ea 0x89c3728752844f 0x91c00e8622844f 0x179c17081bb15fe) (w 0x1a3c0ab862b0c16 0x1a5c03681950ac6 0x1d4c51889850e9e 0x19143ae848d0426)) (q (w 0x8ac3ad873f044e 0x3c00489750d2a 0x10943b4854d0026 0x14640ee864480db) (w 0x1b4346873b14aa 0x244ba86950456 0x165a036c013001e 0xaac0dd82b5110e))) (q (q (w 0x187c45689310c5e 0x3b4155888682af 0x25220eec00900b2 0x18cc15582b5110e) (w 0x27c0ee81bb1262 0x1a5c0ca8157048e 0x12341098753130a 0x3c00480130eba)) (q (w 0x1d1a0abc54d0456 0x141c343866b037e 0x4c28d874f06ae 0x11cc2a6800f0012) (w 0x85c49241dd896a 0x127c3a942278412 0x89c22781dd038a 0x1d841c281570e62))))))) (q (q (q (q (q (q (w 0x25d434a876913fe 0x1954212810f0d4a 0x77600780090026 0x7743ab849b08c5) (w 0x27fc3b081570e62 0x1da4352806d09ae 0x25d4212810f0d2a 0x19541c2816502c2)) (q (w 0x1b6009800f0012 0x1d743a98493156d 0x5940af81d10b1e 0xe8c3a741578ec2) (w 0x226c249850f0e8e 0x1d5c28c81570ed2 0x1a9414086450caa 0x24007806d04fe))) (q (q (w 0x28a41c941d18026 0x104c06585d703bb 0xaac38a42559136 0x9e434a8255054b) (w 0x4c007800900da 0x14dc0ee85b284ab 0x1c2c44388830826 0x1a541c2856b0556)) (q (w 0x4c007800904f2 0xb64224875283bb 0xbbc3b083010eba 0x104c06583931416) (w 0x5940af800f0012 0x9543b481dd054a 0x1a9434a81d1089e 0xa0413f82790c8a)))) (q (q (q (w 0x3c004801300da 0x1a5413c88ca80db 0x34400780090026 0x3c00480130d2a) (w 0x1b6036876d055a 0x20520e8c39d0e9d 0x24009869504f2 0x2b9438941dd801e)) (q (w 0x58c13f8259021e 0x1b43a5815f001e 0x57e15681dc821f 0x17444b41638eda) (w 0xaa4151867b017a 0x19544b583150cea 0x191434a822b032a 0x58c4ff828104f2))) (q (q (w 0x1544036874b0eb6 0x24007810f0d4a 0x139449f405d8026 0x1d5c24b846508c6) (w 0x1b40b2816100ba 0x74202ec00f0eca 0x4c32a856d0b9e 0x1d4c24e800f0012)) (q (w 0x1d94036874b00ba 0x2f60af876480bb 0x4fa0afc5bd15dd 0x17ec00180a1073a) (w 0x5ac02f805b10c2 0x6d40dd8aff048e 0x1d6c39f86030c32 0x153415581950456))))) (q (q (q (q (w 0x16e420381d080b7 0x158445d845709ae 0x16c15a40a185be 0x17140e8405b8c5a) (w 0x1da432a805b0142 0x84c155870b02be 0x1d840eb819508ea 0x1b43a5844f00ba)) (q (w 0x43c35280bd0cce 0x3c00480130eca 0x1d3c2e28a8c80b7 0x22ec0fe84d7073a) (w 0x13fc2bd84a88143 0x1a142c982330596 0x28435486190cd2 0x57c3858769096a))) (q (q (w 0x1cfc0eb82a30556 0x1544115844f0ec2 0x127c32a864f0866 0xa0411381c508d2) (w 0x1d2c12f805b0e62 0x1d8408786a500da 0x2f4333844f00ba 0x1d94004800f0026)) (q (w 0x1d3c1ce874280b7 0x16c34a860f0b8a 0x1b43a580bd0cce 0x4c004800f0eca) (w 0x58400784e080b7 0x2b9432b40a182ca 0x28432281570ed2 0x1a9402e805b0eae)))) (q (q (q (w 0x1d94036874b021e 0x16e00780090026 0xfca02ec4c314a1 0xffc021406d8716) (w 0x2861b284288087 0x3c00480130cad 0x4c1d38654817b 0x16c05e800f0012)) (q (w 0xd141a487548013 0x28c2ed400f825e 0x16e19c82ee8027 0x2f62298a2108a1) (w 0x8ac30c80410c3d 0x118c1dc89288083 0x10aa087c49312be 0x222408941578636))) (q (q (w 0x16da089c2130d72 0x2aa427f41618b12 0x12d423584d90af2 0x59606588b882c7) (w 0x16520dac3ff0809 0x240da41c58786 0x195c1d18ae6836b 0xc3c18481b512c2)) (q (w 0x10120dac0090606 0xbc421d41d18826 0xac4443839083af 0xb1416181b50cce) (w 0x13ca0dac3850012 0x7762328461040a 0x6d44f883990cad 0x2418783030612)))))) (q (q (q (q (q (w 0xfdc50642278caa 0x2b405a86928467 0x30c066869284ab 0x1940308692854b) (w 0xb862e28a668587 0x18bc178c87705c5 0xb8c44989528607 0xc3e43b8a7a860f)) (q (w 0x22b443b89410135 0xc3e456830e862b 0xd2610881350569 0x20bc1aac3991011) (w 0xd841b289ce8717 0xf9e17384d08783 0xfa60ca84330c11 0x2bc2230c1951271))) (q (q (w 0x102c1de44658426 0x136e29586b889a3 0xe4a26eca6f105d 0x28721a1c343068e) (w 0xb9c4b2434795c6 0x143e219809089c3 0x48a28cc4b905c5 0xad208fc11f128a)) (q (w 0x173c52941238272 0x143e0b6850e8a37 0x109a28fc3f70779 0x15ba299c35f0b9e) (w 0xe8c404456f886a 0x22f22cbc81d0b27 0x11bc219864d032a 0x10d40ed833e8b37)))) (q (q (q (w 0xcfe20089c683b7 0x16ce2128a311079 0x145a042c0850ca1 0xd8c43f45178b8e) (w 0x1eaa2ebc42b0862 0x15c447382ad15ea 0xd8c1af89330766 0xece09281470bae)) (q (w 0x1e622ebc2ad11cd 0xecc4ad85db9582 0x1a1a1d9c1470f2e 0xd3418882f185e2) (w 0x120415687ab118e 0x196c473879d096a 0x15c41d987a50ace 0xd941b089328bdf))) (q (q (w 0x1c3c26b8a8c8c13 0x18cc347834904c2 0x17c0dd89310c16 0xfe44bd46238426) (w 0x1e5431186cb0c12 0x6541a682ad0f56 0x18262fa879f08ea 0x10bc1ee82ab10fd)) (q (w 0x183c3c7860915ee 0x127c4a34609829a 0x183c155878e8c47 0x18240b083e28c93) (w 0x101c463842b0636 0x1dbc324870f028e 0x163c24e87a50c46 0x1826307878f065e))))) (q (q (q (q (w 0x188e304815d0f51 0x24cc26682ad1119 0xe4a324c7a91596 0xcec21380e10672) (w 0x10c197465187fa 0xaac38746578686 0x192432b80cb0ccf 0x18243d486230582)) (q (w 0x15b4307878f0ace 0x1c3a311c6350c13 0x634158826d0192 0xabc15389c08c93) (w 0x98427f83ed069e 0x22ec33c86850d7a 0x1e443ed864908ae 0x1e5426c855b089e))) (q (q (w 0x14fc1d7434f8426 0xac4134870f07db 0x1dbc1a7879901a2 0x239c4ab8469093e) (w 0x173c3d286230f1e 0x172c3d485c50f56 0xf7403b434f8c12 0x18d44734077860a)) (q (w 0x18241a7879f130a 0xee4197878e869f 0x544078460992ae 0xbf632582fc8c47) (w 0x287231ac0b101d1 0x39401e4649927e 0xca418e843101ce 0x168c2cf81890642)))) (q (q (q (w 0xf42c1832e807b 0x57432882c11266 0xd3c2e585710502 0xf63d487370f1e) (w 0xb6c17389f70f3d 0x1b2c1c9821100be 0x6261fe815101c2 0x59402187ef0e1d)) (q (w 0x6242178339067a 0x2b2c0ae83fd0f2a 0x15c43c7865b007a 0x159c3d485cb0e6e) (w 0x1e5a01ec34f0f3a 0x199a0c4c7990732 0x1824473856b0bde 0xcbe1df834f007a))) (q (q (w 0xc607880310119 0x1b2c0a8806506ce 0x824080876f0422 0x1abc33681be811b) (w 0x126c3cf82e30f2e 0x1e9425a82130ede 0x15243048469011a 0x2361a7879d007a)) (q (w 0x27c3cb891b03dd 0x1eaa0f7c79d0a92 0xd644c783679462 0x152407880650d96) (w 0x7bc3ca832f011a 0xf41df879d096a 0x2361a7860908d2 0x54436582f10e89)))))))))) (w 0xd3c3ce84b5011a 0x2363ca83bf007a 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(4,163),(5,119860593524869),(6,98966516703367),(7,77077212323189067005288598),(8,119860593524871),(9,14647097636781151133702),(10,119860593524883),(11,702641815212294172),(13,9482761497894420971616),(18,3984960646211910934569),(19,886396201694690895436865437737),(20,8117414157133615906949),(24,62870931814501347279044741),(29,14832672933),(30,9187491957588488060980),(32,93393320049403090404974596),(33,1148557009174143191),(34,9298163434072474353694),(40,8302025738897511932054),(43,896316943107276935),(45,126457864577158),(46,1139543212379906212),(54,2150173131189928875084353894891550),(56,59243416400319521383055493),(57,34155881083294467783729181),(58,66498484090639526938181777),(59,557134981030346132099586736261),(60,66800826099900788803485832),(65,549707643542606596470253682822),(66,515045322442606940473976209541),(67,9335178533710866424028),(69,77380587629366377950445736),(70,75263934301238318045470772),(72,257522057164172478927826354196),(73,118209782366374),(74,101165808377992),(75,1491011),(76,1153060607929073883),(77,1387164214124494889),(78,14363025563),(80,8302034753246612160657),(82,16711606356),(87,846777897163399315),(94,59489565169092874325779411905010057288),(95,93696104843578564000686087),(110,7896021713497137275014),(113,1121523314164293729),(122,2150128559605231334346751075393563),(124,9372081033455855206583),(125,16711868599),(126,8191340745017036873878),(127,11843318662559812943920),(128,136905372737705),(129,67),(130,116010960257179),(131,17181909173),(133,139103254085719),(134,93095996004977809996292116),(135,616566683636723465278641782950),(137,4612235519711716876329),(139,262466260059102798556430442500),(140,9445746393866841620625),(142,68915560935102388437778580),(143,623988277361513036796581281932),(145,175925081907217),(147,100066162319445),(148,196266382622740),(149,6973711520964130553998),(170,71939646596776408078729384),(171,9445746397715266904224),(172,9445881507354093740192),(173,9445872500153832145056),(174,139102583685172),(175,9408979025202901729454),(176,140754602934491),(177,4686036006804967432240),(178,123709488152735),(183,138003609215126),(186,10773132750418941878276),(187,136904567087273),(188,10773389486384832880644),(192,828761848849604741),(195,810742502202318980),(196,117659824365620),(197,68915560935102388437680260),(199,2150098843603716459575852614696964),(201,136351656697976),(203,32702415023542671729326757736682564768141433520132),(204,108203030288100962167349295),(205,262460819745340580137078677510),(207,126034796825896133352792132),(213,819750800968704134),(214,1035923583082487942),(215,1035927981531652230),(217,140754199961781),(218,118207298977924),(223,881448370804924730888380129353),(226,14020088513050675208277),(230,1769972931565568044),(232,77076953830054865602134148),(234,1013429776952729733),(235,7220825053633943386428761229041735),(237,9187550532977523728510),(238,76775645027646455489872070),(239,102266259734690),(245,1139530566855147724),(249,1139547611097506017),(252,8744747577974843482260),(254,13208364209366677250121),(262,8781690632659889864870),(269,8892168410377017901201),(274,1035947775090065607),(275,9798992004),(276,101167351906355),(278,1387172460864380948),(279,3991994021428548795075370103158827757202644996),(280,1022576255735541137062188507191),(281,1013430327111729287),(287,837769598330101906),(289,169328347742228),(292,11363649242107862130708),(294,314473646385435442613838397520),(298,963869836059918422),(304,13577312605488242360361),(323,3449173),(325,100067639189659),(326,124258908332187),(327,851279847053607069),(328,633902378470289132129839653026),(330,4612208498112744235040),(331,1026940575633997924),(335,138551150149807),(338,963870935705747542),(347,118211594543254),(348,16711983273),(349,1607853794032132188),(350,8486502191235264528518),(351,10604240980),(352,1153060607929049303),(353,963850594338021462),(354,950348591616016516),(357,107599010100150317097787465),(361,1148550411231879313),(363,15302492357),(364,13691822212),(366,108203214796074095909396553),(368,9408960997608909955229),(369,208915598770268),(370,12027664488512367419398),(374,15033098325),(375,126457663250566),(378,1144032512986611838),(382,127243279797535159286792200),(383,9408884439714182652111),(385,176480005750876),(387,4612194984565083021344),(388,932334193106534532),(390,126457663250575),(391,15385147571205036220452),(392,13577312604388730732585),(394,126035128903316607137652777),(399,1396163716931960851),(403,37782916805584029322084372),(407,75263934301241069978820660),(408,108203214755541699263078479),(411,140204712927447),(413,1153045214430617760),(415,557138005042013638951957479556),(417,131406069620886),(419,70126220951332925597876375),(420,175924612161553),(423,1121522216397602868),(426,139646433157205),(429,111225344864159682556985361),(435,9187491959790665449524),(436,72544109497576526230200526),(438,14315123789751604518916),(439,828761847977091205),(440,1337624618357661737),(441,968375087102427283),(444,89464347903039054343880711),(453,139652339056725),(463,15034138745),(468,122060220711091),(471,123709488251039),(473,77380440019376191873212468),(474,10920940906132227260433),(475,10603888695),(476,140204444549345),(477,1148557009375469775),(478,122060489285782),(480,9371959419221404950654),(485,2555860942180513008015369606545454),(492,1139531116677685405),(496,9445872513899338244253),(499,8892375605650516533455),(500,2353026940507951205470604225749028),(501,106389051208812818512216095),(502,123709487997087),(506,2555846082063747991168796903096350),(509,9445746397716004733009),(514,8191322731717166416004),(523,1153045214564941981),(527,1013411081765437588),(528,8486430124843388559510),(530,140204713124024),(534,76473450434700800018735264),(543,131956697145449),(544,107599010140684363212816420),(545,7181353014),(557,8486515702030119624841),(558,9187523506974262820904),(560,93696104915636158239940630),(562,10920981455021548027940),(563,136905372786913),(574,1080989266169765993),(577,9482775003198496850098),(578,125352446599209),(596,279808000370424893023302664236),(597,108205022599515166275854406),(598,14093884498193834369118),(599,222109872504876),(600,67102983799359396904091792),(607,1148555359436914863),(608,307042076882518952194490089516),(612,77380587593335930254500013),(615,626467786025566779028117192836),(616,120410952949910),(617,1135039063399170220),(618,125351037247561),(621,1711436585461653555),(622,139652339056761),(624,1040455223410835663),(628,136905372737720),(632,1080995317645107374),(633,1144046262788145326),(634,1144045712428351662),(636,7708197100478817968404084491591716),(637,13872514559911377379369),(644,2535581006341135292618279110483997),(646,15385147558008279416877),(647,257522661737762750684671057940),(648,77380144857964065217847501),(649,15301640289),(651,77077913376038260135559344),(652,1711436585461579821),(653,1121528813736173752),(654,114861087508179586827198532),(655,123709756727446),(658,139102583701558),(665,9187564039927511089359),(673,61150735102737399132749221370119209005),(686,107598198429891477224464425),(687,1044961022799282325),(695,1121523316177797284),(703,1008859096713429022),(704,309520072839564499020589793316),(706,1121528813467394229),(709,1148555905367113890),(710,5152356029419381379832756267360411),(712,631419243840446821342454792354),(713,139646433239125),(715,17046683745),(716,7707625167042290613445145177653268),(717,292184982837762413827774128169),(723,1153054010859307153),(725,139104932995304),(727,92365486891048),(729,1148554806526181472),(730,140754603188431),(747,136901613838388),(748,31435797858557162812678176),(749,117659824463924),(750,1080989263283986504),(751,1751958533056086060),(752,15033098324),(753,15385147571205036220436),(754,3514653),(755,3547445),(756,124826092412252981700476978),(757,2150158270771006118234128973406212),(758,2400525),(759,5192913421591465311509780840022068),(760,77380144799411770892746909),(761,136905372737719),(762,140754200355045),(763,262470492037476332793191841836),(764,3547421),(765,3318049),(767,1319612968828518444),(768,111225344864159682557190192),(771,13614165527149926449160),(772,1121523865665044532),(773,3547433),(774,14942340130748496445506),(775,17181909175),(776,1783483730447679532),(777,1819512527466643500),(778,3088693),(779,122060220211335),(781,12282405023),(782,3121461),(785,1013411081161416840),(786,3383607),(789,3547447),(792,11843278096073809510408),(794,720662262109503621),(795,3547457),(796,3187015),(797,1040455223410417811),(798,51177630859696522260652070950018383878),(799,16643981409),(800,3252551),(801,3318087),(802,756685010740740136),(803,968375087236456583),(804,574474002033391397286920388742),(806,13134545706772720951337),(807,1026900988382969956),(808,9445746396616157946041),(809,119688268305299409180672066),(810,80273342496840),(813,101712879058984),(814,128150748948012475185659933),(815,3514709),(817,1134987379439861884),(818,3514721),(821,3416421),(822,3449189),(823,3481957),(824,77380661420841873899577478),(830,1157562001754292308),(831,307042076661112988414421516332),(837,3481969),(840,1148557009912398008),(841,963850593599782998),(842,819735405523927094),(844,1008886589873487968),(847,2576175540341064627155384631164976),(850,810728206269186100),(853,1927609366165757972),(854,4686036006804967432230),(859,9445872513899069612189),(863,108203399286036679835312166),(866,136904768413877),(867,5940360554021262794772),(871,16913186940),(872,1116979029250982008),(882,136904567095465),(883,68915560935102388437680265),(888,1117012568181407864),(900,13872496543863466238055),(905,99515802632276),(906,711649014467035166),(914,945894393560867997995703713830),(919,138554573168781),(921,136901480063111),(923,139104932864183),(926,4612068853535994019869),(928,13208440776058035019846),(930,13577366650332836864017),(932,126458266828947),(934,1148557009912176828),(936,139104932921569),(942,563012082606710825),(943,287233222680611878381157646344),(945,13208364209366676987945),(947,108202919607636518030991401),(949,15975402840918275301417),(954,77077323039681759478710324),(962,1080956277666685031),(969,77380587633869427754893521),(977,123705862897680),(982,8523395679379461947524),(983,1616862093603905637),(991,1387137825308483604),(997,544992733207896084),(999,2031713),(1001,991319),(1002,136905372770487),(1003,32038969437727572759724036),(1004,71335183677961894102401192),(1006,86871083065377),(1007,1076461478293659798),(1009,1144039658134085701),(1010,131956831363177),(1011,139650191573023),(1013,1116972980930379896),(1014,1080983771162443888),(1015,17047142431),(1016,140202431144134),(1024,88517128732700),(1042,100066162368566),(1043,1711436585126035509),(1051,1085497268072390852),(1057,8523409190179820552351),(1062,1139514621251829917),(1067,76171182117838041390874756),(1069,968375087236645000),(1070,8301953676905360367766),(1072,222108462800940),(1079,991329),(1080,101167352160406),(1081,16711999657),(1082,1148536116574019782),(1083,3416445),(1084,131401304367238),(1085,1153061708313116883),(1086,544759509646406076895413289100),(1088,1148557009912430812),(1089,140202162667679),(1090,3383679),(1091,83021986971678),(1093,2535603292889062664220725840937040),(1095,1013411081899655304),(1096,108203214782563847118823494),(1098,77078356066332894192443542),(1100,1013397337400311944),(1101,140204713124072),(1102,30528955852337957577236509),(1103,981897982156128310),(1104,9445818456959444811983),(1105,131956831232041),(1107,12215107656),(1108,85838345315523856779345932),(1109,81919253839900),(1110,3416373),(1111,9445872508950931939516),(1112,8302034746649542385821),(1113,126450683093077),(1114,576949881706115761722038304918),(1115,88521222914078),(1117,3383655),(1119,950360688727212182),(1120,15435874401),(1121,9445872500154973159629),(1122,1153045213624926301),(1123,1153061707440586911),(1124,1008908029410410536),(1126,3121509),(1127,37783433390979284707196964),(1128,37783433390979284707082260),(1129,4169419053360532946964),(1130,122060220711095),(1131,16912449633),(1132,139652338729015),(1133,12080390196),(1134,17046241335),(1135,17047142497),(1136,17046339639),(1137,136901480038559),(1138,136901613486132),(1139,136901613240372),(1140,136901613486134),(1141,12214607926),(1142,11275083816),(1143,31435797800010367656861704),(1144,16712007861),(1145,794711),(1146,1148541614467629239),(1147,126450683093065),(1148,1387172460595945508),(1149,1121496924677243028),(1150,1135026966690889852),(1151,8412679160296561352741),(1152,125351037247573),(1153,1035947774888738918),(1155,314474553079800153585719427120),(1156,1139534965237235890),(1157,107598124629397786098835497),(1158,8855464076159572877366),(1159,9445818464106941382829),(1160,4612235516959112167456),(1161,10920981455571303841800),(1162,14020088513050675388461),(1163,129661574212671980068962324),(1164,8302025743298712887456),(1165,1026919676791791668),(1166,1026920776303419446),(1167,1121499673590669476),(1168,131956697014313),(1169,9482747975546707083364),(1171,756691059061342248),(1172,1144046262788087982),(1173,79172421296209),(1174,8117414157133615865989),(1175,886415545467305669203459891301),(1176,3481897),(1178,140754603188462),(1179,6715317457704702353462),(1181,1711436586065690677),(1182,77380661420846272550281435),(1183,117661570228358),(1185,1878069769794920477),(1188,101165137297441),(1189,14020088513050473963612),(1190,828755250907365521),(1191,113260906021007),(1192,11806627855082826498078),(1193,175929444081696),(1195,16712007863),(1196,14093884496544566927454),(1197,9445746393866908729503),(1198,1121528813937500344),(1201,38388006967745192619745316),(1203,123709756727494),(1204,1153061709118447775),(1206,116010826260630),(1207,101166278246535),(1208,828761849185173637),(1209,886403456061535570322036416582),(1211,9445818456958974943392),(1212,9445818456958303469725),(1214,9445746396066401747101),(1215,963869282008637492),(1216,122060220588179),(1217,101165808402565),(1218,136904701681848),(1219,1139511872942538909),(1220,126451958226985),(1221,16912425077),(1223,2576175539736601708340870654853168),(1224,140754603065571),(1225,1022420481855627428),(1226,122060220784775),(1227,1148541614467629206),(1228,8855473075661977755750),(1229,8523224525002509566087),(1230,9372026932528314458153),(1231,14020088513050675159069),(1232,1135011021691650204),(1233,8449437547608159715461),(1234,139653412757623),(1235,108203214782563847118823462),(1236,1148541614467727510),(1237,963870386419851397),(1238,101167351906343),(1239,111225861386506744800010288),(1240,12282405014),(1241,66497856797758229383905413),(1242,1153061709319692447),(1243,1711437685778710620),(1244,6051198665896525602885),(1246,131949516365865),(1247,1130533264211607716),(1248,309519165997544756919495245870),(1249,999917325514866823),(1250,77380661434349923532046366),(1252,136905372795105),(1253,103915929854108),(1254,1387164214258737193),(1255,1144034165945630846),(1256,1067476821644779680),(1257,1387155418031472669),(1258,107599010140684363347304516),(1259,631424986754742959873381884054),(1260,1711437685778686053),(1261,968387732626989206),(1262,1711436585662906427),(1263,1148557009375576286),(1264,107598678076773038438522948),(1265,107598678076773038304034867),(1266,8228216230858358964254),(1267,1753209),(1268,968374537145335967),(1269,122060220555414),(1270,112163407986848),(1271,968375087236792486),(1272,981902380337037398),(1273,9150553435095270621214),(1274,7261652348470038079608838326902822),(1276,124826276857169123925016614),(1277,309519165813126866775161995317),(1278,1387164214124421140),(1281,1004420922860011550),(1282,1004420922859913246),(1284,140204444623079),(1285,140204444623080),(1286,122060220809351),(1287,140204713124062),(1288,1148555358832812231),(1289,9297978721614351212598),(1290,1040449725516660871),(1291,108202698242201285109932073),(1292,981897982156013608),(1294,70126220951332925597876358),(1295,8191322743814277611670),(1297,238051851051040),(1298,9408961004756541432034),(1299,131407076188294),(1301,981886983952621719),(1302,2576175539736601708340871393149008),(1303,139104932864184),(1304,140204444491960),(1306,8892375604549394137252),(1307,122060220809399),(1308,131404995559591),(1309,828750302299693189),(1310,139104932995256),(1311,968382783885336742),(1312,1148554810352271544),(1313,13577312604388730871825),(1314,1035946125889290374),(1315,1013411083510341768),(1316,101165741252743),(1318,101165808386183),(1319,9187550532977523703905),(1323,1121526065091354820),(1324,131956831748201),(1325,1121527164602982497),(1326,107598678099293235598630948),(1327,2353039321721917269672125079879748),(1328,122060220711071),(1330,1135039063399170237),(1331,9445881507354093281437),(1333,122060489285767),(1334,828748653032251528),(1336,126457663250599),(1337,123705862881296),(1339,1950114167680049193),(1340,999917327125766294),(1342,9445881521099398504670),(1343,999917328669073543),(1344,1153061708313141455),(1345,1153061708514468047),(1346,140754602934383),(1347,1387177408398270484),(1348,9445746389465640984726),(1349,11363716813694660132893),(1351,828755250907349137),(1352,9408979012007554154656),(1353,1616847795254632489),(1354,8117414155483744403489),(1355,17181909161),(1356,68010121075103512023670824),(1357,138003609215111),(1358,140754602827983),(1359,9371648620262064889941),(1360,13577312605488242302993),(1361,31133566489232894025179177),(1362,1013411083510341780),(1363,136350046085240),(1364,1661896990164656229),(1365,9150598491985956544632),(1366,9150598490336890331256),(1367,9445818456959310102673),(1369,136347495620693),(1370,16643711061),(1372,6789217066326187851933),(1373,3023169),(1375,1013431426018943123),(1377,1153061709319774367),(1378,9445872500154972758173),(1379,633902378359604195426653110374),(1380,9187559513781452013664),(1381,9335065932723052249140),(1382,108203546837467422882717769),(1383,1035927981732978822),(1385,4612172453919945277469),(1387,9335169517714511872120),(1388,9335174024054931456054),(1389,140204444491945),(1390,9371648620261259255829),(1391,93393799696300595745202212),(1394,16979255381),(1395,119860593524808),(1396,12214853704),(1397,138000991568022),(1398,9187505470039657316382),(1399,9445881522748598829230),(1401,1121496923267915912),(1403,1153045214430625949),(1404,1040432131183337622),(1405,626467786025566779028117192839),(1406,1387155418165714973),(1407,11363716796102272720937),(1408,10957834409674621231145),(1409,720658413684662405),(1410,1148554809681158351),(1412,9371756723147742289941),(1413,68915560935102388437696660),(1414,139104932995303),(1415,1044961022799651021),(1417,93094077336386774533316628),(1418,8302016732800721494100),(1419,421967749017621098016838501415330152333316),(1420,13577744952702006001705),(1421,92368641335345),(1422,1144040757646008425),(1423,1013431976714698897),(1424,85771571437601),(1425,8264970107969770094622),(1426,100066833457192),(1427,139650191917096),(1428,118209849516213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750126,get4 s2750126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3a0f7c3030245 0x173c1d982f18562 0xcbc04687a506ce 0xf4c0988306811b) (w 0x141a181c14d0dd6 0x1b2c10a83591552 0xcbe2bc84b500ca 0x1e7419785d701e1)) (q (w 0xf43048469069e 0xcbe058814d0f2a 0x10ac19d80770ee9 0xcbc3d585c514ce) (w 0x234003814d0162 0x11a458c8428865f 0x12d4181808d0c12 0x15e44a586b10d16))) (q (q (w 0x1e5c1e9834f0f3a 0xd9e19786eb007a 0x3ac15980d10f1d 0xd9c20085d70e1e) (w 0xe0c04f83990f32 0xa1c336843b0a5a 0x11a42bc894b0d5e 0x246c3ca85490c12)) (q (w 0xd3c3ce84b50606 0x1bac01e879707a6 0xffc4bf4287865e 0xa1c3d585c50856) (w 0x1e5404687970606 0xf41a7879d096a 0x2354156878e811b 0x1d0456682db0f32)))) (q (q (q (w 0xd3c3ce87950f5e 0x182424d879f007a 0x2343b78adb0f56 0x1b2c0a88030850f) (w 0x241c1a683590412 0x15e414383e5049a 0x19c3cf8adb0f56 0x2343b7865b0936)) (q (w 0xd3c3ce8567096a 0x1e5401e860908d2 0xaac47385708063 0x173c01ec3b30e1e) (w 0x1e5a018c0310f4a 0x1eac1ff808d8bb6 0x82420082f08413 0x544557408d811a))) (q (q (w 0x14dc070838e8413 0xd3c0ae87930ae2 0xa1e04684270856 0x1ea425a83d303dd) (w 0x1b2c3758217050e 0x1e742158151029a 0x1e5c3d2808d069e 0x1bac10b81ee850f)) (q (w 0x12d40a8814d0d96 0x1dba0f7c34f0f3a 0x28b43cf849b0426 0xd3451887ab131e) (w 0x15d423481ef085e 0xefc3cb854f011a 0x1e743d484b5050e 0x239a0f7c7a5069e))))) (q (q (q (q (w 0x17bc38781ef0556 0xa1c1df834f0f52 0x1a941bb84e083df 0x2a5c4ca856d0946) (w 0xa1c0f78acb02ba 0x5760468031069e 0x5720f7c0c50d49 0x33c0f7403d807a)) (q (w 0x7be3d7874082bb 0xe4c3d682db0f3e 0x1ea40c4873502ba 0x1e942e287ab0b96) (w 0xc4046803d0b9e 0x107a018c34f0f3a 0xc43ca403d8156 0x35c06984048063))) (q (q (w 0xc43cd408d8f5a 0x16c1c6403191b6 0x34e24e83b880b7 0x224206bc3bf07f5) (w 0x1abc45d866d03ae 0x293a0aec4330d52 0x2742c641899322 0xa1e262883683af)) (q (w 0xbc63f88a6b05dd 0x1e52181c0d90729 0x21ec43a432f874e 0xcf619e8339069f) (w 0x25321b3c0cb0779 0x12a422843b382a2 0x14fc132839487f7 0x139c20789de880b)))) (q (q (q (w 0xf9e24883e68877 0x126e11e80d504d5 0x1d1425a819f0d0d 0x22420cfc54908da) (w 0x13162ad87af08d6 0x10a2273c9ad0e49 0x21dc28e458d829e 0x2c403b451d8cd6)) (q (w 0x1bca03bc14d000e 0x19622ebc7950166 0x85c1ae82e50c72 0x9344838047065a) (w 0x11ac3d78453098a 0x15e4219855b09b2 0x14ac57f424d896a 0x1a8c2f3854d122a))) (q (q (w 0x27a2172c69d10ee 0xe4c29f82db0956 0x2842196c0d9071e 0x200a1a0c93f0682) (w 0xdd4484435d874e 0x61416a844a88a7 0x13164f388188957 0x176e3bd89131051)) (q (w 0x1dda2f7c0cd1335 0x2b943bd4609874e 0x4d438e46398ef2 0x2b94415464b8db2) (w 0xc8c52b46579032 0x17140d943238652 0xca610881228367 0x130c41b803b00b9)))))) (q (q (q (q (q (w 0x17624981da8077 0x2bca0eac51f03a9 0x1e144cc41db828e 0xa9606882a48cb3) (w 0x24b21b3c40b06cd 0xdd4119440b8296 0xcf6207833c8467 0x6fa05fc565017d)) (q (w 0x16f414841bf8a9e 0x3e20a800e8523 0x2bfa20ac4a70981 0x158c2cd44c18a9a) (w 0xd3e207834e8acb 0xc3a087c435021d 0x11bc287430f8a9a 0xc562a483148a1f))) (q (q (w 0x5721f4c46f07d1 0x7e408f415d88da 0x162449e411f8e5e 0x7fc23141f98b8e) (w 0xd2a2c5c5350b16 0x2c113434b86be 0x196e0e789a08b37 0x2084333cae5101d)) (q (w 0x19d62bc894a8cd3 0x2b9a33cc3a70ff1 0x105a33dc36106ca 0x74048441787ae) (w 0x23e40dc80410042 0x10cc115819506e2 0x21dc4ec401d82da 0x186c38b43718d76)))) (q (q (q (w 0x202415687b10562 0x186e3ca827f1462 0x2832340c3ff1521 0x12744e4468387fe) (w 0x10040ab895a8d1b 0x3bc026833e82af 0x32c0b281471306 0x1a5e5728810867f)) (q (w 0x1a961b083fd0851 0x1c8234bc6971045 0x1ae642a86a78562 0x53421586810802) (w 0x1b2e34b85cb07be 0xc0415eca9b0579 0xe9c40846eb8a6e 0x1b2e36588510ffa))) (q (q (w 0x23f2377c1070061 0x10bc18d833d02c2 0x1c2e1ff85c50856 0x51c387c2ab0e55) (w 0xcf4217470b8e16 0xaf629b82bc8e4b 0x1f14398c2791461 0xc6c217470b8e16)) (q (w 0xe64403431b8856 0x1c2c156886c8e6b 0x544547473b8d9e 0x1d0615687c48e7f) (w 0x1c2c3a1c7351059 0xce447e470b9036 0x5941b3815712b6 0x245a19cc6cf028e))))) (q (q (q (q (w 0xacc3e247478a5a 0xce4395857104f2 0x1d0a159c70b10da 0x1714436874101a2) (w 0x25bc33143398566 0x1cac11e81471306 0x9e4158826904da 0x1714436873b0f8a)) (q (w 0xace40d83390566 0x201a19cc475135d 0x1c2e40d8663874e 0x238a1a0c3410b21) (w 0x1442b473b847a 0x10d40ee8a1d0602 0x1d06168804083bb 0x6262e184e30311))) (q (q (w 0x1d0e2c4840d0b6d 0x21a415988d71079 0xddc4d447538e16 0x59c2c04755818a) (w 0x48a2c0c4b504b2 0xcbc3cb4123842e 0xcbc01887a6865f 0x86e110821a8063)) (q (w 0x282a110c56b0ce1 0xa2c2a0432f893a 0xff446a409d813a 0x2c4581428b85ce) (w 0x112c0bf84a48ce3 0xaa42ef444b888a 0xa0c03386348eaf 0x18d642180cb011a)))) (q (q (q (w 0x206a186c3450619 0x173446147598792 0x1d861d387fa8eb7 0x25623b2ca15044d) (w 0x304113476992e6 0x62c05682268183 0x1dbe20481608317 0x8ac12487410a1d)) (q (w 0xef620483bc8493 0x36e06d80d5044d 0x126025804904d9 0xf361e383cd0de9) (w 0x13cc4e483a30f6d 0xc0406f87ad0b62 0x7d40aa844505b2 0x157c01b8187039e))) (q (q (w 0x1ce424984350f62 0x261216cc7b30bea 0xe5c3d9450f8502 0x77239cc7b70f6a) (w 0x124c21a81551252 0x1d062fa85c50b9e 0x274420c81d70241 0x134c1808305064a)) (q (w 0x73c14f87d90e5e 0x171400d814d0e82 0x10d439c841b0b9e 0x143c4c285f50926) (w 0x75e12088e68243 0x2612090c9850242 0x293c3db441983ae 0x124c21a85cf0a16))))))) (q (q (q (q (q (q (w 0x13cc11f84828e5f 0x10640e781d302aa 0x227c1ba872f09a6 0x17d42b784470642) (w 0x1450e82e7000e 0x48428784350926 0x1804187868683a7 0x43c3db8213078e)) (q (w 0xc40b387b30f8a 0x1f6439787c1091a 0x17d40e981850306 0x28e426b87b10ee2) (w 0x10d42498005143a 0x181c27f410f8a1e 0x224366821500be 0x135c0878201040e))) (q (q (w 0x12cc019802d02ce 0x1ec43b887c1091a 0x17d439784d3063a 0x124c28781830fb2) (w 0x43e0e98185086a 0x84c4888a950035 0x55402e8579053e 0x134c192810f149e)) (q (w 0x1f64259872f0f82 0x60c01b80330062 0x124c21a81d3030a 0x143c3b889850bea) (w 0x1fbc38840338f8a 0x1edc0d386950c76 0x293c0aa8463144a 0x143c0908493086a)))) (q (q (q (w 0x2afc08f410f8066 0x73c00d87d9029a 0xbac494841b0d2a 0x10d40ee85d305ce) (w 0x43c01985f50926 0x2614287812105b2 0x43e47587b68067 0xca08fc4930772)) (q (w 0x13dc4c2811f03ae 0x1f042e7810e8067 0x43a019c5f50066 0xcc2fa811f8b96) (w 0x48611f84528067 0x4ba01dc03b0115 0x3fc15a408b80aa 0x556249895681ff))) (q (q (w 0xca0c1c4d30fb1 0x103407e403382aa 0x5562e582c081fb 0x24a20e9c2d50015) (w 0x14ac49d41d7839e 0x8fe159883c842b 0x207a14fc3f902c1 0x258c40542d595ca)) (q (w 0xb664108829105e 0xc3e27582e7069d 0xf6c192c3650861 0xd3e0a88119113e) (w 0x1b3402f8b010379 0x43c0b68155069e 0x12042b587b1123a 0x1d743e282130f66))))) (q (q (q (q (w 0x239c43987710f82 0x15b21a7c0330f72 0x1d743e2834f023e 0x1f04439877111ce) (w 0xd1a08fc0330f72 0xff427083930a76 0x47c3da434785ce 0x1cd43ae88e6823f)) (q (w 0x1ee43d9811f15ca 0x21cc3b887c10066 0xd3e3ae8030823f 0x1fba1fcc3990f61) (w 0x2442187111462 0x43c08f83f90f6a 0x278c123410f8f66 0x1ad435785e70cda))) (q (q (w 0x1e343bb89d9059a 0x12d44ab8a3108d2 0x1dda08fc2790a92 0x10663bd840d8732) (w 0x43c3ae8873023d 0x107c0688418823f 0x47c04f80a70dd2 0x294439875d04f2)) (q (w 0xe6430d411f821e 0x59c30d80d105b2 0x6cc052887111f6 0x17bc11342d98062) (w 0x8d416c80b5015a 0xcc08f803111ce 0x4cc39e411f821e 0x3bc323864e85b3)))) (q (q (q (w 0x1bec0a6803d00ee 0x1c7c28f829705b2 0x9e4145884301a2 0x20841cc87fa807b) (w 0xf60048213007a 0x4760a680b30239 0x18dc4a9813315d9 0x1bec1e989b70d6a)) (q (w 0x8d40d9884b023a 0x2942a5803d0062 0xcc08f877f04f2 0x91a01ec873021e) (w 0x754214411d842a 0x1bea08fc40101b2 0x100456241d58eba 0x107e1b28a18842b))) (q (q (w 0x43c01e87370565 0x28c41588866807b 0x24421872704f2 0xe64414445384f2) (w 0xf440b880308a6 0xe74401403d821e 0x36c3b244539072 0x120e1d1881688c7)) (q (w 0x200c01e850f9072 0x181e1d188028c03 0x36c231823d1169 0x18ee13c810e81b7) (w 0x22fa327c3a30eed 0x6a623182270352 0x9b4071896d0721 0x43c068863b021e)))))) (q (q (q (q (q (w 0x118e1d1871681c7 0x36e0d4837701b5 0x20b20d4c13112a5 0x19411343778eba) (w 0x3ac0788a4d0186 0x1a561d187f68c77 0xbb4052472f9016 0xf408780e30e5e)) (q (w 0x19ac43b84f881c7 0xc4227cc4b50a92 0x181434381b705f6 0x99c0b3818d09f2) (w 0x17bc0c580b511f6 0x8d441884b50902 0x6de3fc877d0426 0x207c0db810b1079))) (q (q (w 0x20c41a7810b9652 0x4c42ec41b78efa 0x255c06d82131306 0x207c3fc82cd01a2) (w 0x12040db883d15ca 0x42c018877d1062 0x21cc0878601101a 0x9e4071803d0066)) (q (w 0x125c4ab4033821e 0x125c4ab87b6807b 0xf401940db8066 0x38e3628030807b) (w 0x42e1ee83d70015 0x19bc31087471215 0x5b4053865d0486 0x1524407410f87a6)))) (q (q (q (w 0x119c01941b78a96 0xf7457b403381b6 0x23ac01940db86c6 0xc4647880308067) (w 0x273a019c03d0065 0x173c1a3897d01b6 0x11040a68867092e 0x187c1d1866f107e)) (q (w 0xe2c166803304be 0x5b408787070136 0x8ac4048487059a 0xf601981b10aa6) (w 0x142c0ee81d709a5 0x59c2b784470642 0x8ac12f85f5048a 0x163c01981b10aa6))) (q (q (w 0x212c02e8493086a 0xe8c41f40db807a 0x212c404868d03af 0xd642804347807a) (w 0xb4044899d0dc2 0xc8418e856f030e 0x60c3ec83230966 0x12340e78201040e)) (q (w 0xd1c43381dd1252 0x135c06d861f0d16 0x212c21a849300ba 0xcc12f858f007a) (w 0xf60d882411012 0x133c4e780070241 0x76427787d9099a 0x2bea044c435039e))))) (q (q (q (q (w 0x24a42798a1d0602 0x172401d40db886a 0x124c02e808901b6 0xee1c5803304be) (w 0xf04370805f11dd 0x55424383df15ee 0xf0446240898b96 0x197c370838302a2)) (q (w 0x23bc310852d00be 0x1c1c58489d30122 0x20fc0aa85cb0112 0x2c3443382130746) (w 0x212c3f1848702da 0x6c401e886d0076 0x8ac12088090716 0x1e3201dc5530066))) (q (q (w 0x1cb201dc03b10e6 0x9fc421803d8556 0xc41c5876d0066 0xee40481d70076) (w 0x3a433880610589 0x24613f80308113 0x20fa01dc03b1039 0x30407540db8b2e)) (q (w 0x486209808c8183 0x17a41258439064d 0x165435a86a90bce 0x60e2a583d3014e) (w 0x20320ebc0cf044d 0x15dc08941dd85aa 0x44e2dc85b709ae 0xcc100c2ad0075)))) (q (q (q (w 0x92e2758a80840f 0xb560918abb0e89 0x1d7411f8ae50e31 0x1c7c38687270e36) (w 0x1c9a191c3ff080e 0x44e38f870d0226 0x1fb450c875d052d 0x8fc08981470636)) (q (w 0x41c0188323141e 0x28242fa824b0556 0x44e01985c5053e 0x1d7411f89b503b9) (w 0x41c41c88310062 0x1c743be8a090bea 0x81c08980330556 0x274096424b90e6))) (q (q (w 0x21e204ec649018e 0x48409780050ce2 0x22dc04e80c78196 0x17400d85b10b5a) (w 0x10d42498985160a 0x97c120875d1062 0x1c74019877d0b52 0x170c41c85bd047e)) (q (w 0x1a6411c818a80bb 0x51416a86d8813b 0xd020c5c71d1002 0x60429c853d046e) (w 0x27406586e7031a 0x293407580f10376 0x1be434780b30c16 0x84c02f82d50e8a)))))))) (q (q (q (q (q (q (q (w 0x1fe4418877d1072 0xdbc524809c8303 0x1fe40c581810db2 0x23c44c284691062) (w 0x20e402e803104fe 0x92c2de85c3047e 0x81c08982ab0e3a 0x17600488730066)) (q (w 0x27625a82cd0a39 0x14fc3d680b51615 0x203c4e986fa8227 0x540da81ea8303) (w 0x62e1ed800b0022 0x205c41483991005 0x75e0eb87ac83d7 0x1eb2125c3990ef5))) (q (q (w 0x276a0ebc1d7018a 0xe8c38c42978196 0x260a1a0c7170647 0x2fc3eb43478196) (w 0x8ac12f80970c56 0x22b40b388f8817f 0xad4259862f088e 0xd3e58d892b0a06)) (q (w 0xea1c5c8f300b9 0x17401982ad0312 0x1cbc02e4189892e 0x29241b780c08783) (w 0xe2c1e040c1828a 0xdbc52681b48717 0xf0613f83730166 0xda40eb80050109)))) (q (q (q (w 0x174c58284ed0b62 0x10d42498a5b0bea 0xf04018875d0e3e 0x1c9c38686e30fba) (w 0x163c004841b10e6 0x17409d81310716 0xda60908200810b 0x10e61c580330012)) (q (w 0xe401b856f03a9 0x19433880e90dd2 0x17409d813110e6 0xbc016856e8073) (w 0x1d7405886db01d2 0x10e401c86c91642 0x4c41c588730196 0xbe018805d027a))) (q (q (w 0x41c4c181210ba5 0x106c01780cb04fe 0xe2c2c7800900ba 0x19c41b4402f8262) (w 0xbc38086dd0196 0x4c409d813d010a 0xe2c004805d0066 0x200c241805c805f)) (q (w 0x220c20981128073 0x9fc08389850ba6 0x2402e841b10e6 0x2161c580cb0b1e) (w 0x14dc2b984590b75 0x32c20983931106 0x22b40c041138716 0xad407f862f096a))))) (q (q (q (q (w 0x5140a08b1b1256 0x4444a986e881ff 0x1aac45685e50c5e 0x194074809f048e) (w 0x4b443c83cd01e6 0x135c07f812f018e 0x21cc004856b144a 0xcc11580cb00ba)) (q (w 0x14ec20980050a9a 0x15b2063c38b1106 0xc408980c70442 0xe4c4418537000a) (w 0x31e1c580cb0826 0x187c0a2868b069d 0xdc016824501d2 0x74c26b856f02ce))) (q (q (w 0xb9c063849314b6 0x220c209853b0726 0x32c1b3805d10e6 0x1534019822b0716) (w 0xe421c82010062 0x1741a08033010a 0xaac019402f805e 0x205a017c02f006f)) (q (w 0x62401740858c0e 0x248c15589c4805f 0x16a401780331092 0x124c44d88d6818f) (w 0x31e017805d018e 0x124c017889b0d9d 0x3fc334884881ff 0xca063c02f018e)))) (q (q (q (w 0x31c10340ff855a 0xbc46b805c818f 0x14fc50a806a805f 0x3b412b814b005a) (w 0x9fc14c898701d6 0xa4c0d385908227 0x14ec3a6884d0536 0xef41758a150022)) (q (w 0x17401b83408243 0x1ddc1668778806f 0x52c1e080308303 0xbc58680388313) (w 0x69e10988ee8073 0x16bc063847f0066 0x69a0eac87300ba 0xe40ea87771242))) (q (q (w 0x44c074803100b2 0x21cc01b80cb0282 0x2c3406384370066 0x16f41004037805e) (w 0x69e01981138dde 0x1cc0eac3a30de9 0xbc01981a70456 0x31c01b803900ba)) (q (w 0x1ce02e88730b5e 0x31c019889d0225 0x21cc3bb8213005e 0x17401b86f30072) (w 0x8ac089403780e6 0xde0178033006e 0x6d2039c1d50de5 0x2405580b10242)))))) (q (q (q (q (q (w 0x16f4187842501be 0x1bbc115889d00e6 0x84c07f803b0b7a 0xdc01780c70066) (w 0x21cc476805d0072 0x166a017c38b00ba 0x2afc1eb80118022 0x54008403387ba)) (q (w 0x560a783248023 0x1bd201bc3650b19 0xec4008403985aa 0x160c2de874d0b46) (w 0x1761cc88168077 0x12b2039c27d0061 0xe0417140c786e2 0x22b443b851d048e))) (q (q (w 0x78425740df8a9a 0x2f452e84ff0c86 0x1ac4198866d0d16 0x156c33a888b0d5e) (w 0x12d426c87af0866 0x194a07fc57908d6 0x93419980bd0c82 0x136423580ff079e)) (q (w 0x200c15987af03de 0x1f2420d85cf0b96 0x10cc2a7855b0ffe 0x2f62b8802f0ffa) (w 0x109c217814d07c5 0x31a089c30b0602 0xacc05e81ef070e 0xa040808a2f1006)))) (q (q (q (w 0x2b6c404802f0ffa 0x5dc57440bd8fea 0x2b6c40480bd0ff6 0x10cc23589fa817b) (w 0x21dc26d80de8243 0x10cc52f40df896a 0x243423584d90a92 0x69e3e087bb0f72)) (q (w 0x1d5a0dac19508c9 0x35c28241d58546 0x15dc26b8a590b2a 0x101c2e289690b72) (w 0xf7400a40d789ee 0x5608c897d1432 0x27520f0c3a50ef9 0xcb4386420188d6))) (q (q (w 0x1e040178788840f 0x91630487888443 0x1e22126c5c5020d 0x92c3bc4257874e) (w 0x560a7801484fb 0x1d6a13fc3fd0a65 0x10ec50c829386c6 0x34453c429987fe)) (q (w 0xc3e2c0803085d7 0xc2192c54d0bc5 0x51458140b38166 0xc2c20482f08663) (w 0xc42e1810685e3 0x8e611c8030820f 0xab43b8827905d5 0x156c26c869f07ca))))) (q (q (q (q (w 0x2c52199c02f0f02 0x964018434186ca 0xd3e438803084b3 0xc2139c2730061) (w 0x974018425b84b6 0x2de05b803084bb 0xc205cc2410171 0x2d401840ad815a)) (q (w 0x9ee13d8030816b 0xc20bdc17b0061 0x8d4018427184e2 0xa76120829c846b) (w 0xc2127c24f0061 0x8dc018425184a2 0x5f60be8030846f 0xa0a0c2c1850061))) (q (q (w 0x9040c342838482 0x94e1298030830f 0xc21b4c91f0061 0x23ec018428f851e) (w 0xe064b8803086e3 0xc21c3c9a30061 0x374018438b9326 0xec635b803081bb)) (q (w 0xc21e0c7330061 0xdcc01844398e26 0xdbe1b7803086e7 0xc2006c2410019) (w 0x9044e544419362 0x2be057803088b3 0xc2232cab90061 0xa440184467930e)))) (q (q (q (w 0x12062c280308523 0xc20d9c1b30061 0x95401844938956 0x906120863484ab) (w 0xc2060c0c10061 0xbc4084031849a 0x8ac545424d9032 0x360068a4c892f)) (q (w 0x1a4a038c0b100e1 0xc9431744ab92de 0x148435f44cf92a6 0x13b62098a6089b7) (w 0xe0c783790005 0x12d425c85ff02f1 0x2784466859882f3 0x21dc08e418f8a92))) (q (q (w 0x17c208ec54d115a 0x11bc00e43798286 0x7cc4078551003b 0x1bbc40c81010ef2) (w 0x3aa0f9c5cd1032 0x2b9439a44ef8872 0x13e61f689e889e7 0x90601784010481)) (q (w 0x110227fc5cf0ddd 0x5441b7450181a2 0x142e2a5899e8a07 0x1d9a299c3ff0e49) (w 0x14f634d88bb150a 0x9940d181a51489 0xf8c19d41a38a7e 0x10c20d2c3010616))))))) (q (q (q (q (q (q (w 0x28aa132c97715ae 0xa3614683950196 0x172c2e783771051 0x1c6c05d8894872b) (w 0xaac13186f7105e 0x1bbc1158afd055a 0x181430188ad0c4a 0x1ed40ca85630376)) (q (w 0x1d2c2e587371016 0x1c6a2b7c02f1046 0x39c41482ab01ae 0x28c406988770d1e) (w 0x6ec41786050c16 0xbc4118195055a 0x35e2a6877b00b2 0x28c438d82b1105d))) (q (q (w 0x160613c8aa501cf 0xab441780d70061 0x15bc41685810f6a 0x11ec3bd80590422) (w 0xb0c3bd87f70dae 0x208c40f802b00ce 0x372003c007005e 0x16607880ed028e)) (q (w 0x1b5c0cf82cd1015 0x10cc28440dd8e7e 0x23643da42c388e6 0xb0c4168737084a) (w 0x1bdc40586e51042 0xa0400280b104aa 0x208c05e81011052 0xb544104509805e)))) (q (q (q (w 0x1bdc39b8177105a 0x51c0a686d71356 0x142407880ed0e7e 0x2f408082811052) (w 0xac40d9882e82ef 0x17cc41441b386ee 0x1c6c4d587370366 0x1dec07880ed028e)) (q (w 0x1044e641b382ee 0x6cc13c80910f6a 0x1dec00c802f1046 0x2b0c38d41b382ee) (w 0x172c15682ab105e 0x142639b87b506ef 0xaac05d88990e35 0x202a2b7c22b04c6))) (q (q (w 0x15bc31388ad092e 0x1dec0ca85630a9a 0x20b4017882302ee 0x1641c344978a12) (w 0x236202cc0050122 0x17c36b43878b8a 0x42c1b087f70bb6 0x34c53388c708d2)) (q (w 0xe1c156882f0772 0x24c40a680e91356 0x15bc24b86290dee 0x208c3da8563032a) (w 0x1640bb877b005e 0x39a02cc1b31042 0x16602c827903b6 0x20b415687370f69))))) (q (q (q (q (w 0x28c4108882f0e7a 0x4c40a880e50dae 0x20b416c871a81cb 0xab43da873703b6) (w 0x28c4414882f0426 0xc6c4f840e78a36 0x20bc38d829f080e 0x6c0d282ad0556)) (q (w 0x39c13c87b506ee 0x202c37b841b01ca 0x19bc2ae87f681cb 0x39441089fd0c3e) (w 0x27c05882551016 0x208c0bb877b00b2 0x183a02cc005005e 0xac1b880e7872a))) (q (q (w 0x106c0038821005a 0x42e02c80670ef6 0x1ed40bbca3111b1 0x23e2085c10b0367) (w 0x1ed447f85510082 0x208408582790122 0x16403380070ef6 0x106c01788230032)) (q (w 0x6e4010864c800f 0x187c02089310cde 0x862378195139a 0x23fc01080e70f69) (w 0x208401788230ef6 0x1d141d986d68043 0x37404f811d0d0e 0x1cdc152882d096a)))) (q (q (q (w 0x2f4003802f1046 0x10608088290502 0x1ed41568adb105d 0x20ac41080210082) (w 0x10604881768043 0x11a441487af125d 0x38c240882d04d6 0x1ed439b82a5046a)) (q (w 0x28c4417855b0082 0xbc41180210122 0x86410882b000e 0x15ba020c60f0365) (w 0x4244a180e50c4e 0xbc41181950ac6 0xcc53340599016 0xaac38d88871512))) (q (q (w 0x35c02c86f7029a 0x84c1dc8469000e 0x20b441780d31052 0x1dec020809106ee) (w 0x1ed4156860f0f6a 0x51c25540418c1e 0x9a4136871b047a 0x1ed415282790562)) (q (w 0x1042e2882f055a 0xae44158021000e 0x207a003c82b0042 0x8640580070d2a) (w 0x1061308a230d1d 0x8202cc49d0621 0x15402b40d393ce 0x15e33f850680ab)))))) (q (q (q (q (q (w 0x2a0a06bc2730521 0x151c12340dd8b8e 0x3962e2878c81c7 0x18ec0778647124d) (w 0xab43b880d104f2 0x1e24364814f01cf 0xe641d38aa10ef6 0x13dc227877714b2)) (q (w 0x1df435e868b09b2 0x26dc1e986e9078e 0x152c25686bb10ee 0x156c38441018ef2) (w 0x66c2a182348213 0x2c9c156804713d2 0x6340fd870d0a56 0xa9c15889590ed2))) (q (q (w 0x22ec44289f90d16 0x1a8c34d86a10bce 0x1e0c2a284710212 0x4262ad85a90ef2) (w 0x1df2085c0470335 0x1e243c587370c9e 0x1de4279877b0212 0x1df2080cb250202)) (q (w 0x1e1c084c8ed0d1a 0x14453841018202 0x1c340a3816509f2 0x1dec59382b101a2) (w 0x1e242d487790736 0x1463bc878903c2 0x14208ec2b10e19 0x18e2028c44f0202)))) (q (q (q (w 0x1bac50c4101866e 0x1dbc213833d0b6e 0x18243bc417787fe 0x6ce22781768337) (w 0x54417886a51431 0x1b240a880a10373 0x7861ff86e90246 0x2c3c29d868300b5)) (q (w 0xffc0a68429094a 0x15a4351863703c2 0x155c3bc878b0a96 0x1e242e387870cb2) (w 0x1df408081b30b8a 0x113c028878d11da 0x21f401a844a80b7 0xa5c49386450a76))) (q (q (w 0xdac112899510ea 0xd3428384b305e2 0x5340dc84291636 0x1a2c0f0805b0eaa) (w 0x15a435186a10c6e 0x1e243c386590aae 0x113c0d985c50b8e 0x1de4080878b0a96)) (q (w 0x1df4028878d07fe 0xe643bc403591da 0x1de401a841880a3 0x1e040178244806b) (w 0x1e2201ac779006a 0x406017805b8336 0xbba0d9c2570ef1 0x2c9a0dcc9670466))))) (q (q (q (q (w 0x156c2d488bb065a 0x52405041e189b2 0x7843428aa10d92 0xfc438681b91432) (w 0x136423983e50656 0x1a9420f40a18f02 0xfcc0a483ab0852 0x1df41c283e50e1a)) (q (w 0x55454c84268293 0x17dc3c583130b96 0x19840a483ef1382 0x13f436481e5039a) (w 0x1dcc3c18aa10a0a 0x2c9a0a4c77d07ca 0x1a1445d82b1040e 0x73626c855b0b52))) (q (q (w 0x524364834d163d 0x6cc05081cd1542 0xd41f285af0efa 0x4043c084d908e6) (w 0x2861d1877c806b 0xd615382af0069 0xe3421386eb0449 0x42412b41498a6e)) (q (w 0x1ddc3bc80350f0e 0x4042e28176806b 0x23b43be80350f1a 0xd63bc877704ae) (w 0xd4080c4190ef1 0x4262068778806b 0x5940bbc30d025d 0x1ddc028877b0196)))) (q (q (q (w 0x1dea08ec11d005e 0x5840288a190a66 0x4743c685c50636 0xc2c0dc411d8eee) (w 0xac43c64161805e 0x9f420083ff0e1a 0x73601782bc8373 0x1aa438688bb0659)) (q (w 0xab44db82b10ee2 0x16dc3c6855b09b2 0x152c1f18301039a 0x1e041df87790b1e) (w 0x5840178a590f0e 0x7863078b24839b 0x1e3402180e10685 0x7343c5818b03c2))) (q (q (w 0x92c21181610ae2 0x47434687770ef2 0x95c3bb80350372 0x1de2021c7770ef2) (w 0xd6419940e1874e 0x1e1c07386c91636 0x1e24017868d14b2 0xf7c3c5877701c2)) (q (w 0x386021814d006a 0x286429985c50365 0x53401a83dd07ae 0x1443bd80e10f1a) (w 0x1ddc05087770086 0x11ac11040358ef2 0x1e1c01a877f08fa 0x5407380e48087))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c0cf86c9029a 0x1dfc0c087770ea2 0x13dc01784a30f02 0x2840cd8789006a) (w 0x286200ac7770ef2 0x1e1c2e7897712f2 0x23b43be8161002a 0x1df41d38789029a)) (q (w 0x4043bc877711da 0x1de40538310802b 0x63a028c0150dd2 0x1d443c583d3096a) (w 0x128c02883a30efa 0x1e1c02187770302 0x1ba43bc80350efe 0x10e0178781002a))) (q (q (w 0x14a44e9861d0a15 0x1aac32f83830a62 0x153c3c584ff00a3 0x60400a86e90ef2) (w 0xd602180350efe 0xd414c81e10f19 0x173c084877b02c2 0x1cdc59240358086)) (q (w 0xf4c3c582990f1a 0x543748779006a 0x4243bd81610086 0xd405386ee806b) (w 0x5437487790b9e 0x1de43bb80a10086 0xd61b28b1e802b 0x22ba00ac01500b5)))) (q (q (q (w 0xbc481404387b6 0x7cc126405b8de2 0xfdc37840a195ca 0x25c001861281c3) (w 0xe9c010400384be 0x39e40580e595ca 0xa04080ca3111c1 0x39c1d080e50cae)) (q (w 0x244348881c81cb 0x113c55182ad0946 0x284333824d0cae 0x39400a800715ca) (w 0x11642d1400793ce 0xdaa050c58315de 0x712072c30b060a 0x11c22840e78af6))) (q (q (w 0x184429384db0026 0x21dc4ee8595064a 0x11e23681be8027 0x1c12084ca130f65) (w 0x1eca08ec3cd0eb2 0x2b944174181926e 0x74c51a418b903a 0x48c36a400b8016)) (q (w 0x6ce2b380208337 0xec00883e10539 0x283c3a181cf03b2 0x160c017815f0b6a) (w 0x29c028403b8b7a 0x57e0e5801480a3 0x9620bec17d0029 0x1bca0dcc0ad0472))))) (q (q (q (q (w 0x1faa0dfc7f50792 0x89a0e2c0c5019e 0x72e52680f1005a 0x520e6c0a51031) (w 0x3143a4406380c6 0x1d7400a40c5805e 0x149c1fd40bd817a 0x71e0e38014839f)) (q (w 0x766239848910a1 0x78609d81370dc5 0x1c640f2c3a70e2d 0x5c099871483e7) (w 0x1b0a0fdc0b5015a 0x1b8c38a813900ca 0x5c03286c0840f 0x30c1038133026a))) (q (q (w 0x4c40758a4d01e2 0x3344b7826a802f 0x4c411a801703f6 0x12c135401784e2) (w 0x9c400b80c9046a 0x324138813101de 0x2b4113404b802e 0x5c0258aa5016a)) (q (w 0x9c44a4401784e2 0x89a00bc0170166 0x30c13882350702 0x5e0988017019a) (w 0x12e34c81370e29 0xdbc056c7dd0c95 0x32406680c30096 0x110400b82710262)))) (q (q (q (w 0x12e1cc80a4802f 0x42021c5cd0085 0x19c2061c409081e 0x171414f41358296) (w 0x81e2088a7e83f7 0xda110c02f15b1 0x194038403787ba 0x39e2a580e680e3)) (q (w 0x2720ebc00903ad 0x129c0bc409d88fe 0x2260a5808882f3 0x2c5a087c54d021d) (w 0x16fc49a423982d6 0x91e2a4830e848b 0x15d4125c2810029 0x95e250801484ab))) (q (q (w 0x5210ec21d0029 0x127c00a421f843e 0x9ae24a801484c3 0x52139c4990029) (w 0x86400a427784ee 0x1a603480148433 0x52033c0670029 0x9d400a417b82f6)) (q (w 0x6760ce801484eb 0x520d0c1a10029 0x70400a417f82fe 0x9ee13d80148383) (w 0x52039c0730029 0x72400a41c38386 0x6ae0d881aa802b 0x61a0d6c1b10359)))))) (q (q (q (q (q (w 0x6c411141878362 0x88e0d884a48393 0x1aa13ec1b10945 0x6c4141406b8362) (w 0x11240fa81868363 0x92c2b94281888a 0xa4618882810507 0xa5e125825712b9)) (q (w 0x12c214cc27513dd 0xa7606c826f001e 0x235214fc9eb04dd 0x5bc152c5bb08be) (w 0x8640ef416f853e 0xc341464219843e 0x4bc09685350a6e 0x32c20980fd13ae))) (q (q (w 0xd441f540fd8282 0xf4c166818e843f 0x3861fe80e0851b 0x89a03dc07b0359) (w 0x25604a80ef019a 0x12604a8049044d 0x89a04ac063044d 0xe9c37a40cd8156)) (q (w 0x1a4077429f8de6 0x3ac32380cc8573 0x260c066c0d101de 0xa76209829c857b) (w 0xc063fc83a71019 0x1eda182c9b9033d 0x103c51b830b8556 0xe42187c8830e3a)))) (q (q (q (w 0xbc06882790842 0x220c38e830f0616 0x159417c875e861f 0x183c12b87b702da) (w 0x20cc08385c31416 0x9f412542f9805e 0xc4e01785710ada 0x179c090837d150d)) (q (w 0x1eda192c2010ce6 0xc94125806910b6 0x1b640a581890eba 0xc4c2de883d033e) (w 0x153c16682f91072 0x1fe401788331062 0xbe6180883b101a 0xc96068827904d1))) (q (q (w 0xcbc15580fd0e39 0xc3c29f83250f6e 0xa0a07ec83b005e 0x3f417c430f84c2) (w 0xe2450b40fd8602 0x158431288bb04c6 0x18344304263832a 0x1654171857b096e)) (q (w 0xa8c11c42f98a9a 0x207c176880c8473 0x186207ec0fd065b 0x10cc11589cd04c6) (w 0x184113426388de 0xaa411c81b48667 0x187c3128931063e 0x20ea11cc1950c32))))) (q (q (q (q (w 0x2034017831f8cf2 0x43e166810e867b 0x3438e834703a1 0x20e426781310266) (w 0xf4c0878831065e 0x29c3a78425107a 0x16da0e8c6f9101a 0x104c01d85370036)) (q (w 0xcbc155871d1106 0x9e43db82491062 0xbb440f80c503a2 0x3f437c80a70ff2) (w 0x20ec19e8833101a 0x135c2dd401b8602 0x5e20e8c8bb0ece 0x6d40dd82a9003e))) (q (q (w 0x1aa430182e313ba 0x65429b82db03a2 0x15fc441841309da 0xc920bcc2130e3a) (w 0xaac3db8325846a 0x20cc176881f02f2 0x11a40838839067a 0x16cc1e9854b0622)) (q (w 0xc0441d801b0122 0x6e40680fd0df2 0x3d609980f50221 0x220c20985370b6d) (w 0x5e641d85d5073e 0x1abc33680470ff1 0xc3c41884b505c6 0x163c00d84f702f2)))) (q (q (q (w 0x11e07e86f907a6 0xc7c0bcc5c304a9 0x95c18f43478036 0x20e21a3c01b068e) (w 0xc7a023c347008e 0x20f40ee8413141e 0x11e38e880d008e 0x11e023833d1065)) (q (w 0x5e2185c2750615 0xb0c41c817984ae 0x20cc418883d0ff2 0x6c017830f084a) (w 0xc7c40680fd0df2 0x11c00d830b101a 0x2034083831e808f 0xf4c15d82008587))) (q (q (w 0x20cc418883d059a 0x20ec017830f084a 0xb0c41c87f9074e 0x3f437c804704f6) (w 0x27d200dc80d0036 0x139c13683e5031a 0x11e26c88bb110a 0x86207ec1770725)) (q (w 0x9d414c80150476 0x80615687b6802b 0xc0441d846912ae 0x80210cc01b107e) (w 0x6c41f85c90c1e 0x3bc31681a88477 0x9e42ad80d1008e 0x20cc41c82ad0f6e))))))) (q (q (q (q (q (q (w 0x20f411d801b107e 0xc0441d802f0432 0x64415384148353 0xbec0de81bb03d2) (w 0x1a14282833906a6 0x20cc10984d90c06 0x64600d883f005e 0x115c158818d1645)) (q (w 0x207c16f81911176 0x255c13e84370352 0x136415687b704f2 0x156c3fc823b1072) (w 0x6c41f802f1066 0xc0441d883d0432 0x1edc13089568323 0x13640fe82ad1062))) (q (q (w 0xbc419801b107e 0x28fc10041a99176 0x22444d382db031a 0x6a440f830f1062) (w 0x20fc26c855b1176 0x63601788330036 0x6a600d82ad107d 0x3bc0a282b10e39)) (q (w 0x1b640d487b701a2 0x23240c686851542 0x6c41f84d90322 0xc0441d802f1066) (w 0x63641e81dd0432 0x6f62e4825704a9 0x6f441c818d0ff1 0xc0441d883d0322)))) (q (q (q (w 0xbcc17b8a5e831b 0x10cc2a481ef096a 0x95413087f91062 0x20cc27b84d90ba6) (w 0x6c41f858f005e 0x20e412b845c8323 0xc0441d82190322 0x255c41d4191831a)) (q (w 0x4a42ae41dd8602 0x127407c412982da 0x27c094880c81f3 0x20ec017883301da) (w 0x20320c8c1910602 0x644068881f0732 0x77407c883104f2 0xc0441d818d0b1e))) (q (q (w 0x207a07cc7f90036 0x1fe44068399064a 0x804180883b01f2 0x97207cc01b107e) (w 0x191a0c6c0b502f6 0x20ec0d487b704f2 0x203407c87f9074e 0x9b40d181ac8323)) (q (w 0xbc068827904d2 0x31411380670402 0x20fc3fc83a71076 0x64440680f90036) (w 0x8f406a826881f3 0x64607c832c81ab 0x71a0d1c06701e1 0x89a0d4c15f159e))))) (q (q (q (q (w 0x18c03381c10372 0x5ec1e082268383 0x7a612b8a4083bb 0x153425e81710879) (w 0xf6c1ea801082e3 0x8061fe88a083fb 0x59410682030101 0xb9c1a585a7132a)) (q (w 0x72428a408187fa 0x44a10cc4f50992 0x1244288411386be 0x145c487858a8477) (w 0xd7c008423d89c6 0xd8c26585148533 0x1ee03e807a8577 0x1f60318067044d))) (q (q (w 0x7c60f881f502bd 0xd3a0fac86f0035 0x104c4eb42c384f6 0xb0e06882c285bf) (w 0xe320e1c21d0385 0x16e429b8a9b144e 0x9d442d421d8b6e 0x1fdc19b880685ef)) (q (w 0x12dc25442fb8736 0x2774413850d0026 0x8ac54382a906fa 0x53403e82f70f62) (w 0x250c37980e70eaa 0x179c43b88bb05f6 0x15a4351869d0d36 0x1ff440187f70aae)))) (q (q (q (w 0x1f941d387c90ffe 0x4e2a281f50736 0xcfc4c189950ca9 0xaac38b81470196) (w 0x1d5413d82c30f62 0x4c3fb83ff0012 0x4e1d381f50736 0xeda175c27505d5)) (q (w 0x51c1db42fb8196 0x1f2c04f82fb01d2 0x1d5403e82eb0f66 0xbee3f282eb87fe) (w 0x32c19f82e909dd 0xaac38c8165028e 0x2413d82c30f66 0x279c0fa801305f6))) (q (q (w 0xb0e14980108027 0x42174c4c70021 0xbc4089814d0636 0x87217dc3ff0b8e) (w 0xc2e1ff83018b8e 0x4e4f381f50026 0x171c06e87430021 0xc7e1ff821c81bb)) (q (w 0xd6a192c5370719 0xe9400d432d842e 0xd1e2c183b0867b 0x684068827504d9) (w 0xef40e9844886a3 0xd6e155872686a7 0xbfc1a980cb114d 0x4c21a826b02fe)))))) (q (q (q (q (q (w 0x15a406f869c86a7 0x15641a9843f0ff6 0xcdc40187b1100e 0x151400983a703ae) (w 0x37e4f381f507fe 0xffc0688275143d 0xdc600981a106a7 0x37e4f381f501be)) (q (w 0xbfc1bbc3630021 0xffc53e8535047a 0x279c17fc1f90b8e 0x9cc19e80090703) (w 0x97206fc01301be 0x11242af832114ca 0x10d4135817d088e 0xe9c28087b08707))) (q (q (w 0x9721c4c0df070f 0xc8426981f704f6 0x5f422384490abe 0x7de009843504d6) (w 0xe9c13d8843114d 0x4c004838904be 0x37e4f3833d01be 0x2032190c2730701)) (q (w 0xe2606f838190de 0x37c3fa848905d5 0xdc44f342eb8712 0x37c175881686e3) (w 0x241c4832113ce 0xdc41c442eb8026 0x9ec28181d68643 0x1a8434587450daa)))) (q (q (q (w 0x12240fb8569101e 0xcdc3fa898b1036 0x205c175801307fe 0xc843d985590712) (w 0xe020fbc9e701be 0x9cc06f800905fe 0x4e4f3801303ee 0x101206fc7df0b75)) (q (w 0x9b413485bb09e2 0x15743dc40df81be 0x37e29c80de83ef 0x4bc575807b129d) (w 0x3e06c82df001e 0xe4c29b82db03a1 0x8140d6407b871e 0x15602a85bb04de))) (q (q (w 0x1ea007c143001d 0x15205dc4610176 0x28dc06885370a7e 0x7461ff80d991ea) (w 0xaac07580cb0e41 0x1b2c4298a87013e 0x6c457e86fd029a 0x8162b381d10f76)) (q (w 0x1ec20d6c2030359 0xe9c00983ff01b2 0x2ec10240d9867a 0x1a8c34d862b0bce) (w 0x122c06c85590ad2 0xcf41ff80130a8a 0x3664f383a71006 0x24a03ac14b00e9))))) (q (q (q (q (w 0xb6414f4093854a 0x3441de801100ee 0x84c1d387b10516 0xaac0098663024a) (w 0x32c0b781b0824b 0x5be1ff872b1086 0x8160d888430e21 0x9b629b853f0125)) (q (w 0x229a152c3ff146e 0x28c15182a90006 0x1a8c17287cb0c16 0x156439184fb0426) (w 0xa940d882051086 0x75c00c812502de 0x3640048567066e 0x4c245833d07fe))) (q (q (w 0x664de80128007 0xe4f3800306b9 0x3664a9813113ad 0x96a092c13713c9) (w 0xe1a05bc0b71366 0x1384008416f8006 0xa3a102c5370b12 0xaac0b742a3897e)) (q (w 0x1ff4065807a854b 0x1a6c1ff83a70e2e 0x122c0b785590ad2 0xa942a28013067a) (w 0xb4151825a85b3 0x26a407485370a7e 0xffc05989c3044e 0x32c0f2402d8eaa)))) (q (q (q (w 0x2415282d9005a 0x3620f2c33d0006 0x1ec4d487210a6e 0x32c09342a387fe) (w 0x1a8c31b869b0546 0x151424585590ad2 0x32c19886d2824f 0xe9c14f87170652)) (q (w 0x15642b486a30c6e 0x75c05a85450916 0x5bc15281e5024e 0xcf41ff80130a02) (w 0x51c4a841278006 0xa94093813102a2 0x15642b486a30c6e 0xcf4245854502de))) (q (q (w 0xe2c2af41278026 0x7962e0834682df 0x26a44cb853700a9 0xffc007405587fe) (w 0xa7e0018500801f 0x1ec151c0cb06b5 0x11e42b4869b07fe 0xa962ac8545109e)) (q (w 0x240a682a30059 0xcf414f87c1054a 0xa8e0098003024e 0xd6c16cc0cb0661) (w 0xa8c38083290dba 0x18dc1ff81d7016a 0xa9400c85690d46 0xa7c3e085590006)))))))) (q (q (q (q (q (q (q (w 0x1514009833d024e 0x661c0800393ce 0x14dc29f809300a9 0x1ecc1ff80d1146e) (w 0x15600c80130006 0x20440d88843076d 0x97c00485670176 0x18ac34d801907fe)) (q (w 0x122c2a385690d46 0x15640098003102e 0xcdc40d409380aa 0x1bd205dc0190006) (w 0xb405a82d90336 0x32c03d881103ae 0xffc40b8009028e 0x24c00c848b076e))) (q (q (w 0x13ec35186370d36 0x205c02a85590176 0x12200cc0130006 0x1f4c405402d9306) (w 0x6b2001c0030032 0x7541b64019809e 0x138c10e401f803e 0xcf42e383ff0b72)) (q (w 0x1302024c9e70006 0x26416140558456 0x24e1ff85c70776 0x26600181f513ce) (w 0x1b544f382d30005 0x1a8c31b81f50692 0x4c04c898b0ad2 0x26602488110aae)))) (q (q (q (w 0x1c6406e8363118d 0x7d42e380490132 0x21ec51b40998006 0xc27185c707fe) (w 0x2660fa809913ce 0x14f416d83250b6d 0xffc049898b0ad2 0x156400185c70026)) (q (w 0x2643d981f513ce 0xffc2dc40998092 0x204427181f50b8e 0x279c00180490132) (w 0x7e411d80108133 0x1fd205dc4e30b8e 0x1240098099091e 0xc3404582ee8027))) (q (q (w 0x22e06f82688093 0x266004827305fd 0x1f206eca9f1039 0x9cc0d080150936) (w 0x37e1568442802b 0x4c58e83510f8d 0x1c441a88720824f 0x11320cdc71708ee)) (q (w 0x1574425417f82fe 0x9ba0d6c80910aa 0x4bc101830d0752 0x1f457941d581a2) (w 0x10920fac0c50282 0xe8c402880904ee 0x8ee158871683f3 0xe8c0fc880503ea))))) (q (q (q (q (w 0x7e606580ee83eb 0x7e2139c24b0849 0x31403e81f98282 0x9cc40442778496) (w 0x7d457483a3100a 0x2400a41f58746 0x9ce18787fa802b 0x6f414fc1f51031)) (q (w 0xa962de83128547 0x220450780c3099a 0x9dc15f42c3903a 0xefc14f82a30586) (w 0xf2440c41f583ea 0x283a14fc1f50e06 0x102417442a38826 0xafe21d8881141e))) (q (q (w 0x2820dfc3a3037d 0x602050c02f0b7a 0x37606e81cd055a 0x6fc1df81bd0142) (w 0x2820c0c1f5053e 0xf1c40c40a1857e 0x4220dec18110d2 0x6fe1e381cd0556)) (q (w 0xf1c0df82770e31 0x235c0c081bd023a 0x95c14141818302 0x13b40178176837b) (w 0x1c6450181410196 0x424156881d0556 0xf1c40c811d039a 0x1efc02b41778b1e)))) (q (q (q (w 0x18bc31988ad0d16 0xa6c0c340578426 0x16f41f080c2830f 0xaf2061c583141e) (w 0xe8c12641bf84f2 0x18fc01787fd03eb 0x207406182a484ef 0xa6e05287b28507)) (q (w 0xa0e141829f855a 0x206c14180a101b9 0x37631f8177077e 0x1c5a141c0d1037d) (w 0xa0a152c2830282 0x9243e282bd8d8e 0x49446942c386fa 0xb0c15e87c7141e))) (q (q (w 0x362092c37d0492 0x36603d85370c5a 0x11415ec8830196 0x3ec08482ab0e56) (w 0x11623a802f10da 0x42642582a30e3d 0x9e4151c4250b25 0x1ee415581088587)) (q (w 0x42406185928213 0x11609280450586 0x21140b68adf0485 0x219c44080c30966) (w 0x154c1df804510ca 0xa943d8404586fa 0x11415682b10746 0x1141d186f2808b)))))) (q (q (q (q (q (w 0x5dc0c080dd0792 0x2072022c2770c7e 0x23a2061c81b057e 0x19f40618571055a) (w 0x18fc02283bf09ee 0xab447540c382ee 0x1f1c53b867281bb 0x127448080dd035a)) (q (w 0x172415f85ab0c1e 0x30c46b802f077e 0x6040bb863f008a 0x2bdc0b08376808b) (w 0x16da061c27f0b9e 0x17140fd83ff0292 0x4962e281588213 0x1ecc0a682ad103a))) (q (q (w 0x1141df80a5101a 0x441b18af68293 0x172407c827f02aa 0x5de02280f882b3) (w 0x109c098834d0081 0x61c4df40418856 0x13341f0831902b6 0x1944008831300ee)) (q (w 0x554517814d15ee 0x28bc12585cb042a 0x1141df815902ee 0xd841b2801082b3) (w 0x426017810882b7 0xa44156891d034d 0xcfc00283190ad6 0x24641778225069a)))) (q (q (q (w 0xd9c21584290a76 0xbc20083af02ca 0x24061814d0506 0x61e15688248303) (w 0xefc0a682830302 0x212c2b582908303 0x1d7418c833f000a 0x14ec48c82ef044a)) (q (w 0xd9c433842b0852 0xb8420083af02ca 0x24061814d005e 0x4943f3872c800b) (w 0x5341418181000a 0x56411f8149077e 0x89a002c177008a 0x3bc07880cf0162))) (q (q (w 0x53412580c500fa 0xaea002c177000a 0x161c0ef84f50436 0x10c04384590432) (w 0x9fc00884c706c6 0x5542e580a1005e 0xab437640438012 0x42414f881c810f)) (q (w 0xac440040a18322 0x8fc1b183d30862 0x173c0b080430022 0x10e07c83bf04fe) (w 0x136402084011049 0x1cdc23482ad0f82 0xb2020c5cb0ea2 0x9e415880d51002))))) (q (q (q (q (w 0x8fc1e9808701a2 0x10c07c83bf0082 0xab4110823e8083 0xbc02086fd07a6) (w 0x14dc1d7872c8083 0x212c266859f0556 0x194400887c70492 0x28bc2e581550e6e)) (q (w 0x2b7442a83d3047e 0x42401780410e0e 0x1b2020c3bf01f2 0x1ebc06382dd0562) (w 0x1bec2ad80bd0866 0x1bf437f87070e02 0x8fc1e983c3079e 0xa5c125830f145e))) (q (q (w 0x28407c81090082 0xe1401780050206 0x42002c045077e 0x10040a18379085a) (w 0x2be40ea40418b9a 0xa742e885a5109a 0x32c51b85370a7e 0x90402440438012)) (q (w 0x441b189d10086 0x10a448c851f155a 0x10040b280cb0856 0x382024c009029a) (w 0x1734132842b06c6 0x286158886a80db 0x30e024872907fe 0x30c21585c70141)))) (q (q (q (w 0x2860a680490e52 0x141df80451076 0x33613a80cc818f 0xefc02280c31075) (w 0x12455340c3800a 0xefc02280051076 0x1b440d88a3a81ab 0xbc41198a3703ae)) (q (w 0x5342148aad06ea 0x1dc0eb822281f3 0x246429d836b161e 0x53421488f5146e) (w 0x49615587c28213 0x1d7442380f90212 0x354435868110d2 0x31c43180490e52))) (q (q (w 0x1441d814d0186 0x332061c3bf008a 0x31e13a80d11306 0x12439480c3024a) (w 0x1441d83bf029a 0x80400840c3808a 0x3362e682930582 0x2a9a06ac0d10325)) (q (w 0x33606681098802 0x2062092c1510571 0x137c5504149814e 0x123431980570d16) (w 0x1b7c13a895311a6 0xd345568805067e 0x1fa40a384291232 0xab43e18aa70012))))))) (w 0x15e1c988630a3e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17114726521),(2,1121514512769065013),(3,9335079445721493610551),(4,163),(5,72846340952475784269037701),(6,828750302836482101),(7,5172608729671569571687383371587625),(8,14631420108),(9,2089081),(10,8892371093251775979560),(11,12281348129),(12,126455045546025),(13,17114595424),(14,4280108551391263760425),(15,32040223816328984800829449),(16,14362280022),(18,3984960646211910934569),(19,886396201694690895436865437737),(20,8117414157133615906949),(22,828762947488759954),(23,2040039),(24,140204444491828),(25,123709890871453),(26,1013431976714674321),(27,1013431975707648145),(28,47152719159951254069256209),(29,77078356174462170900455477),(30,139648580960311),(32,626470505961059945455249776797),(33,2865983358000797716568909742691995185635893392),(34,968339897092644917),(35,68625756456078315395662742737931534439),(36,614086269680437693014841688117),(37,136901479293001),(40,37783211921960161851645981),(42,11363757329598632009769),(43,1520415186414999426009137241621861572519264995795030769684),(44,136905372770356),(45,981897982155620454),(46,131948912238665),(49,9195020328),(51,9195003944),(52,9731907624),(53,648593671881523241),(54,626472622171562600512659652728),(56,882795697455374469),(57,136901613223976),(58,8117490733720443977873),(59,1013422626704695429),(60,66800826099900788803485832),(61,8377266582831491193191153260748841),(62,9799016488),(64,77380144857963515193516239),(65,549707643542606596470253682822),(66,16107044961),(67,100066028150812),(68,63776814436899185663033489),(69,631421964071223009182555234454),(70,8523395679379462021252),(72,16711622708),(73,1148557009375469783),(74,80273543823400),(75,1491011),(76,9408924972110761877544),(77,1387164214124494889),(78,15385147569556373020745),(80,614091105568206141053098459189),(82,16711606356),(86,123155906691105),(87,846777895552704564),(89,10537312308),(90,10000310324),(91,66497856856305024539598900),(92,702643465285042229),(93,9408924972111030395086),(94,75263933868855918030553141),(95,8782545827965667751368703279775748),(96,828749752543879220),(97,968360239601262645),(98,16711868563),(99,968374535937302568),(102,626472622171562600512659382392),(105,1753174),(106,1117010915222347896),(107,9408979025199075967028),(108,23295358747481756939035152651409631404525103800361),(109,17047486590),(110,12214853729),(111,8523702358),(112,9150598493086072537208),(113,1387175209240772628),(114,131956093886608),(115,208915598630997),(122,386578382959305069783817477897526960168980),(124,347129224891318437822623557730622876590121),(125,16711868599),(126,8486502191231908700310),(127,21104030021522241120936937458699518024),(128,1121520014622097463),(129,67),(130,116010960257179),(131,140204444622900),(132,9150598493086071906424),(133,262464748901864310168371920935),(134,93095996004977809996292116),(135,37782658488106155097006109),(137,9445868005351640252623),(139,262466260059102798556430442500),(140,9445746393866841620625),(142,138548934877277),(143,557139516531424126707732455557),(144,37783101291044113199169589),(145,175929443983377),(146,1013411081295634472),(147,7932667471775656230952),(148,31133566480225694636122132),(149,6973711520964130553998),(154,86321730297989),(164,1116958681842556949),(171,9445746393866707402911),(173,123709689569425),(174,7727890247903465320234632484626505),(175,8560118009300698333224),(176,136904298946775),(177,4686036006804967432240),(178,123709488152735),(183,70126146993212147130081332),(184,107599010100150317097590829),(186,10773132750418941878276),(188,140204444622888),(189,90718635196456),(190,125905154768936),(191,8707908163811694125096),(193,20771662180297450013018200686637498397),(194,125905155432500),(195,12215107711),(196,1121514515252518964),(197,139654957023358),(198,846777893941313576),(199,2535568626940816239306472935686164),(200,1835104),(201,136351656697976),(203,32702415023542671729326757736682564768141433520132),(204,108203030288100962167349295),(205,64985592520406893255262238),(206,100617059360808),(207,37783101291044111924101137),(208,127005875298344),(209,828750302299594792),(210,9445867996554338762908),(212,574473698252265853157117050920),(213,819750800901324841),(214,881490083247265448577141743657),(215,1035927981531652230),(216,1116994424627699753),(217,16711860310),(218,10920981455022487576612),(219,15301845109),(220,101166076813364),(222,16712081448),(223,9187446923243294007446),(224,1049439877441421352),(225,55616971023410153370222632),(226,1117010915222388856),(227,8560118003803140194344),(228,797232803100098601),(229,828753051884093586),(230,12281905236),(231,3992000829069911751694300647170392525063536684),(232,9408875429215654567977),(233,1031444175261311109),(235,127008492937348),(236,1117019159009239113),(237,1121520014555603080),(238,9187302798158673117224),(239,102266259734690),(240,86871888371745),(242,1148557008301170740),(244,1148554810351878184),(245,16107880560),(247,4686036006804967432262),(248,8744801627218558124072),(249,10604191774),(250,65977543565385),(251,7221102374567834008921491200450601),(252,968375085626007688),(253,140204444491995),(254,139103322218702),(258,9408970008107035582668),(259,118211392823431),(260,1153054010859290769),(262,8781690632659889864870),(266,9445872500154502996125),(270,1153061707776245975),(271,106389641527147772424486943),(273,1117024664621465641),(274,1035947775090065607),(275,9798992004),(276,101167351906355),(278,1387172460864380948),(279,3991994021428548795075370103158827757202644996),(280,1022576255735541137062188507191),(282,12282388532),(283,12550823988),(284,765081100343942785382335553577),(285,10604240968),(286,5192928283823850728894325843427490),(287,138555176222816),(290,140204713058542),(291,3732404118460760474107254697328692),(293,16711622696),(294,8053899348),(295,103916265431092),(296,101716839407668),(297,103916265316404),(298,140754200363048),(299,136905372803112),(300,828760198978109492),(301,846774597487591476),(302,846777896022474804),(304,136904835899432),(305,3800484190578979282985),(309,128108608659496),(310,9408879931166014726327),(312,12416639028),(313,136895909134376),(314,12416639016),(317,12415565864),(318,1080992019110461481),(320,70126147164355527891656745),(323,1085494519158907076),(325,1040455223410811063),(326,2535568626940816239302623839363092),(327,851275997957562420),(330,4612208498112744235040),(331,136905372737576),(332,1085491219885859020),(333,16710795318),(337,9335173998767774638165),(345,138555177050236),(347,118211594543254),(350,347127895764734699411785498007832181006377),(354,950348591616016516),(357,107599010100150317097787465),(361,1148550411231879313),(362,4612194980715517157393),(363,15302492357),(364,968361340992364677),(366,108203214796074095909396553),(368,9408960997608909955229),(369,208915598770268),(374,15033098325),(378,1144032512986611838),(379,968374535937130536),(380,63140865380790449229001785191126442028),(381,77078319244939728636272797),(382,127243279797535159286792200),(383,77077913376038260135616674),(384,9408924971561006121175),(385,8191322758108935544991),(386,223249826257931757378937642861479842095121),(387,4612194984565083021344),(388,932334193106534532),(389,1148550411567505623),(390,15436669071),(391,16711983144),(392,16712007732),(393,140754200428772),(394,15385147562958699012137),(397,1153045214564819104),(399,1153061707776270551),(401,86867928752158),(403,37782916805584029322084372),(404,175924612145169),(406,13577312605488242499601),(407,140204444623077),(409,80274080735364),(411,140204712927447),(412,111225861386506744732450857),(413,1153045214430617760),(415,8302003220351229903007),(416,1013429776952729684),(417,131406069620886),(421,72846562295392469364818062),(423,101167351906356),(424,127008022913064),(425,9408852905717811953704),(426,139646433157205),(430,131949516423253),(435,14698602655),(436,1121499673590530100),(439,828750302098268212),(441,968375085693034548),(448,15033376852),(449,76171182113334438943686696),(453,1022420481855488052),(463,15034138745),(471,123709488251039),(474,10920940906132227260433),(475,10603888695),(485,2555860942180513008015369606545454),(486,85770296369245),(492,1139531116677685405),(496,9445872513899338244253),(499,1085494519158989007),(500,287234733911821991750637264932),(502,123709487997087),(506,2555846082063747991168796903096350),(508,100061397295158),(517,990895282651799685),(523,1153045214564933789),(530,140204713124024),(540,81922609545268),(545,7181353014),(553,131956428636247),(556,103915594154037),(557,8486515702030119624841),(561,86867928850462),(562,6789185535631103860788),(563,1139511871801630772),(577,131948912320585),(578,125352446599209),(585,8707894651364148551732),(599,222109872504876),(610,16644751444),(615,37783101241478125596180500),(616,120410952949910),(618,125351037247561),(621,13208422760010325221414),(622,139652339056761),(628,136905372737720),(630,140202162569375),(633,8322211925),(639,136905372737588),(640,14429904948),(645,1711436586065502237),(647,131956428636233),(649,15301640289),(652,1711436585461579821),(653,1121528813736173752),(654,15385147566807795408964),(655,123709756727446),(658,139102583701558),(686,107598198429891477224464425),(715,17046683745),(723,1153054010859307153),(725,139104932995304),(747,81918448533532),(750,1080989263283986504),(751,1751958533056086060),(752,15033098324),(754,3514653),(755,3547445),(757,2150158270771006118234128973406212),(758,2400525),(764,3547421),(765,3318049),(773,3547433),(775,17181909175),(778,3088693),(779,122060220211335),(781,136904297742388),(785,1013411081161416840),(792,11843278096073809510408),(795,3547457),(798,51177630859696522260652070950018383878),(799,16643981409),(810,80273342496840),(811,139104865665144),(813,138551150108828),(818,3514721),(820,139103523487844),(822,3449189),(826,14020097521898996146268),(829,1013429776952729672),(837,3481969),(838,136905372770529),(843,139103657705574),(850,8302025743298712567953),(851,126454441435238),(853,1927609366165757972),(854,4686036006804967432230),(860,139653413060710),(871,16913186940),(872,1116979029250982008),(887,17181909044),(888,1117012568181407864),(901,16912449657),(903,138549069316151),(920,140204444491959),(923,139104932864183),(925,136901479882899),(926,4612068853535994019869),(930,13577366650332836864017),(937,2064508),(938,140202833797267),(942,563012082606710825),(944,125352446558293),(945,13208364209366676987945),(949,15975402840918275301417),(977,123705862897680),(982,8523395679379461947524),(991,1387137825308483604),(999,2031713),(1001,991319),(1002,136905372770487),(1009,1144039658134085701),(1042,100066162368566),(1043,1711436585126035509),(1057,8523409190179820552351),(1070,8301953676905360367766),(1079,991329),(1083,3416445),(1085,1153061708313116883),(1089,140202162667679),(1095,1013411081899655304),(1105,131956831232041),(1107,12215107656),(1108,85838345315523856779345932),(1109,81919253839900),(1110,3416373),(1112,8302034746649542385821),(1113,126450683093077),(1117,3383655),(1120,15435874401),(1123,1153061707440586911),(1127,37783433390979284707196964),(1128,37783433390979284707082260),(1129,4169419053360532946964),(1131,16912449633),(1134,17046241335),(1135,17047142497),(1138,136901613486132),(1141,12214607926),(1143,31435797800010367656861704),(1145,794711),(1146,1148541614467629239),(1147,126450683093065),(1164,8302025743298712887456),(1173,79172421296209),(1191,113260906021007),(1193,175929444081696),(1195,16712007863),(1197,9445746393866908729503),(1206,116010826260630),(1216,122060220588179),(1217,101165808402565),(1220,126451958226985),(1226,122060220784775),(1234,139653412757623),(1236,1148541614467727510),(1243,1711437685778710620),(1246,131949516365865),(1249,999917325514866823),(1252,136905372795105),(1254,1387164214258737193),(1257,1387155418031472669),(1262,1711436585662906427),(1267,1753209),(1268,968374537145335967),(1270,112163407986848),(1273,9150553435095270621214),(1277,309519165813126866775161995317),(1281,1004420922860011550),(1282,1004420922859913246),(1302,2576175539736601708340871393149008),(1303,139104932864184),(1304,140204444491960),(1306,8892375604549394137252),(1307,122060220809399),(1310,139104932995256),(1313,13577312604388730871825),(1315,1013411083510341768),(1316,101165741252743),(1318,101165808386183),(1326,107598678099293235598630948),(1334,828748653032251528),(1336,126457663250599),(1337,123705862881296),(1342,9445881521099398504670),(1347,1387177408398270484),(1353,1616847795254632489),(1358,140754602827983),(1360,13577312605488242302993),(1361,31133566489232894025179177),(1363,136350046085240),(1365,9150598491985956544632),(1366,9150598490336890331256),(1369,136347495620693),(1370,16643711061),(1377,1153061709319774367),(1379,633902378359604195426653110374),(1380,9187559513781452013664),(1385,4612172453919945277469),(1387,9335169517714511872120),(1390,9371648620261259255829),(1396,12214853704),(1404,1040432131183337622),(1406,1387155418165714973),(1417,93094077336386774533316628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2750126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x10a436f851f1559 0x35402b81310272 0x42440c83c507a2 0xefc2c780cd0292) (w 0x1441d80c30e06 0xf4c40c4057808a 0x1c0c02b80d590d2 0x35202bc0050186)) (q (w 0x1c0c02b886b066e 0x114002883b0186 0x11607b85ea800b 0xc0c29f801904dd) (w 0x240ef4019861a 0x30e004828e80af 0xc2206ac0090589 0x243d640f78012))) (q (q (w 0x55600488428293 0x35a0acc00908c9 0x2404640d78012 0x5de004833e811b) (w 0x8f2044c0090111 0x2417f41818012 0x8c18b81168013 0x17940888115050a)) (q (w 0x14435582170416 0x216443182950e7a 0x4ba011c8690aa6 0x11c34240198032) (w 0x69e31f883a822f 0x136402386850659 0x104c04541d58ab6 0xb6c16481ce83bf)))) (q (q (q (w 0x146428589dd01ce 0x1ca4434816500a2 0x22ec35a82ab066e 0x154c57e86190bce) (w 0x7643f480051032 0x21442b18863100a 0x1c0c0d382ad10d6 0x156c08b8504839f)) (q (w 0xffc045411789b2 0x764428811710d6 0x49436f8359042e 0x218c402827501a2) (w 0x22e0d381cf0f86 0x12cc423826b02fd 0x14456982c7059a 0x75c434854d1032))) (q (q (w 0x64c43583ff066e 0x1f0c1158805000a 0x1c0c0d3808b06a2 0x5fe15587288117) (w 0x1f0c0d881cf02aa 0x620e7c1a70116 0x2a9c00cc0d1028e 0x73c0d3808b0212)) (q (w 0xcdc099802283b3 0x6440c8729014e 0x22c381800507fe 0x21aa100c1cf034e) (w 0x4320ecc20103b2 0x211c45684cd03a6 0x4e415a88d30c5e 0x75c01a853b0dbe))))) (q (q (q (q (w 0x84c0848ad7146e 0x147c145801110c6 0xd640c80a701a2 0x4c409981570e51) (w 0x29c01a85d10046 0x4400285a91032 0x8e068851f0516 0x21ac1ff826d1351)) (q (w 0x73c06881d90046 0x8e0d387030116 0xab401ac30b10d5 0x18fc41d80230117) (w 0x2b5c4b682b68213 0x8c049886b019a 0x1f0c13a81a701a2 0x51c096410d8212))) (q (q (w 0x3cc15887290802 0x26dc35a85f90222 0x153436f8139000a 0x3ce3818819014e) (w 0x23d41a9811314e1 0x3cc43583ff0b8e 0x9d4092810d10d2 0x4243e180d10046)) (q (w 0x9d400a40f3834e 0x436156886a802b 0x3cc00a80990f86 0x72200ac1a70046) (w 0x14dc2d081ed08b2 0xd7c15b85a70a2a 0xf6c56b80e10686 0x24c261886b019a)))) (q (q (q (w 0x3440d380230b9a 0x1c0c0538129108e 0x4243e18819002a 0x274a04cc851100a) (w 0x179c45d82f3045e 0x1aa4028816902d6 0x15e44db88d10d6a 0x154c053847b0ab6)) (q (w 0x264434803501c3 0x1fa400288511032 0x1c0c402802310b2 0x20201ac015034e) (w 0x21ac0668ad709ca 0x69c01185cd0126 0x124451a4081806a 0x234442382c702ce))) (q (q (w 0x1bc4053810f00a2 0x344145851f1032 0x1415685790f86 0x69c38188050046) (w 0x21a42a68035002a 0x23bc3e140518102 0x28dc02f8211108e 0x21ec36f84690922)) (q (w 0x171c1ff82d30012 0xd4028886b09c6 0x8c40281a7002a 0x53406381928013) (w 0x1b4200ac009034e 0x32c55580e9040e 0x5fc004814d0092 0x54435875500fa)))))) (q (q (q (q (q (w 0x69c0a680c70f86 0xf7c03640158012 0x8942e8895a8047 0x1240b283dd07be) (w 0x34428f8009029a 0x69c43582ad0f86 0xa0201ac86b154e 0x6c429d89ed1306)) (q (w 0x32c007888307ba 0x1d7442382230092 0x53401a833710d2 0x218c00a8009034e) (w 0xaac0e887c2801f 0x69c01a800f0e52 0x32c07e400f802a 0x3c0508aab07fa))) (q (q (w 0x2a9c00481a7029a 0x3c01182fb10d6 0x3e00481a7029a 0x1240b282e71555) (w 0x10a2011c00f0012 0x13ac2dd403581ca 0x3e401a404987fe 0x8140248aab0de2)) (q (w 0x21ac1ff81d700ee 0x8c39480150562 0x240d3814d001e 0x83410181aa8047) (w 0xb9c1fe89950696 0x284555828b09ca 0x240d38023002a 0x11fc4204009801e)))) (q (q (q (w 0x574516400f88e6 0x12d433a84d90ab6 0x3741d180a4802b 0x8c1d1881c8047) (w 0x1460c88009006b 0xe8c36a80391035 0x32c0fc80ef028a 0xe41d183b68073)) (q (w 0xe8c14d403989aa 0x1f4187803900db 0x120c1258425018a 0xe600480510322) (w 0x60c04f8a7301e1 0x148c29683270e8a 0x12d44fd86870a5e 0x21042bc82cd013a))) (q (q (w 0x14600788551022 0x212c40e87e30241 0x1aa406880468103 0xab44db855b0f72) (w 0x3c0288081002a 0xac4393400f8a9a 0xab43e081db002b 0xc3c017800f10ce)) (q (w 0x106c11f80c500fa 0xe4518824b145e 0x3e004824b000a 0x75436981450475) (w 0xab43d880d105ee 0x3fc4038a2f0ff2 0x1f412583851012 0x11ac2a887ff018a))))) (q (q (q (q (w 0x1ff4401830f0ff6 0x27c5364039805e 0x14657e8a870de6 0x87c45480450221) (w 0x52c04f87170de6 0xbdc07681df0262 0xb3c02887b101a2 0x290c0b986d30fea)) (q (w 0x1a2c332817114ba 0x1fe42f385f90cda 0x1ad435786b10d66 0x17740908827017a) (w 0x10cc01c8425100e 0x200c3fd855108d6 0x1f400787ff0ffa 0xbc002830f0496))) (q (q (w 0x3e0818009018a 0x18b44a981310059 0x1edc0688279008e 0x20cc41f855b055a) (w 0xbc45180c5006a 0x10040a380fc806b 0x55c11240398196 0x2152022c16512b6)) (q (w 0x112023c02f055a 0xe43964045828e 0x2401782ad0556 0x206200801880a3) (w 0x26601787bb0d72 0x1cdc2e580451049 0x12ba04ec161005e 0x2a8425c813f0bf6)))) (q (q (q (w 0x18dc34589530672 0x3844db86b50d62 0x154c04e82b30562 0x228c08184d90536) (w 0x110c109841b005e 0xbc040409d870a 0x53456e84ce8103 0x260c11340a18262)) (q (w 0x284006c1bf001a 0x9e439b82b30536 0x26404e87c701a2 0x3c01a80c500a2) (w 0x219a01ac0050012 0x20400a4051855a 0x219c28780510f82 0x560078009006a))) (q (q (w 0x36201ac8f71065 0x228c06588830826 0xd40c882ab0646 0x1b60368035805e) (w 0xd403680fb0f6d 0xffc2e2821c806b 0x143c017803500db 0x24017801500da)) (q (w 0x260c32a4015801e 0x24ac38b81451492 0x20411d40358562 0x9e408b80350ff2) (w 0x202415687b101a2 0xbc3fe88a3018a 0xaf201ac8030426 0x228c1558717140a))))))) (q (q (q (q (q (q (w 0x16a4401802f0ffa 0x5401a80fb0f62 0x9a007c009001e 0x233c25e86770afa) (w 0x8a404d4015862a 0x1ad42f383a30ff6 0x9e406588d7136e 0x28f42cb80a50aa6)) (q (w 0x6f446f82790faa 0xd615687ba804f 0x61c05282b108c5 0x112013c597004e) (w 0x6441b3802f0b9e 0xbc01a4045804e 0x7f2036c5c90c1e 0x1b3410481510232))) (q (q (w 0x1574339860b076a 0x1ec43d987b902da 0x127403682ad0f6e 0x17242d5860f08d2) (w 0x20601786a680db 0x1edc3d8868d03ed 0x1c5c2ae871e8133 0x20404c87d50562)) (q (w 0x1abc156866d0536 0x1b411f854d136e 0x1160de8027008a 0x54406882790019) (w 0xed43b586e10f8e 0x212c339816d0c16 0x11ec2a9868d035a 0x2154404881d107e)))) (q (q (q (w 0xbc01381bd008a 0xbc460400d818a 0x144c5498762804f 0x116197824509ae) (w 0x1c3a036c4130439 0x5b4012806d002a 0x8ac02285130aa2 0x5e419785c3005e)) (q (w 0x564758027001a 0xbec11f810f0df9 0x20cc40888410126 0x5e4017832f0ffa) (w 0x6e049801a804b 0xcbc2e1831f1061 0xbec3764027805e 0xa6c3db87b1021e))) (q (q (w 0x8fc2a68027003a 0x183c00a80250036 0xbc00685c302f2 0x160028009001e) (w 0x26030806501a9 0x20ac40283991031 0x183c3d8400d800a 0x141ce8020801f)) (q (w 0x8200dc7f5002b 0xbb43fa401d800a 0x64400a80050fee 0x961258a2e802b) (w 0xab438c8ac30315 0x13cc2e585250556 0x8420d800d047e 0xe643d94027800a))))) (q (q (q (q (w 0xd041b54045855a 0x101c46381a50636 0x20740a385c503f6 0x1ecc15583990e32) (w 0x9c2c78399008a 0x140108015001a 0x11627987f4804f 0xc6c33d81a506d5)) (q (w 0x7ec20388c7028e 0xaac40487170b8a 0x1ec4022858f055a 0x8400a800d004e) (w 0x12c0064027800a 0xb2022c0050042 0x1cec0a3802d8192 0x28c440482b10e2e))) (q (q (w 0x34013804504f2 0x1744014027802a 0xab4212818a808b 0x6cc279829b1036) (w 0x12e006824b000a 0x1c644e6803b0cd1 0xab415582390316 0x1a5c409829b0096)) (q (w 0x6cc279802f1036 0x6cc2298005001a 0x1fd201dc005001a 0x172c12a8261000e) (w 0xf8418940078536 0x62c0fd85830022 0xa6c0a6833b055a 0xec15983df0b96)))) (q (q (q (w 0x3400281b309e6 0xe643fe403b804e 0x92c080404b9022 0x5400680a50f66) (w 0x9ca00ec01d0732 0x54006801d017a 0xbc025401d8076 0x12e0028021001a)) (q (w 0x9e40a6873b0059 0xa6c1cc87b10e2e 0x5401382ad0562 0xb60028021001a) (w 0xb844638a9d0065 0xa6c2e282ab0e32 0x1ad417c405d903a 0x28c054832b017e))) (q (q (w 0x15454383bf0066 0x202438b823905c2 0x40c15583990ffe 0x84016804b00ba) (w 0xec00a801d000a 0x202200ec00d004e 0x741cc87b10e62 0x14010802d00ba)) (q (w 0x5600a8027001a 0x5600a800503d5 0x1fe200ec02f0ff9 0x9e3fd849d1392) (w 0x52016c0470019 0x207201dc00d004e 0x2a8c156880f065e 0x8401788110536)))))) (q (q (q (q (q (w 0x540068297000a 0xab44ab87b0808f 0xa5c0c8839d0b2e 0x8400a800d04ae) (w 0x11c0c8404b800a 0x98c01d40558036 0x6c0258021005a 0x3414d8055000a)) (q (w 0x6c1cc88dc8037 0x3a016c0050042 0xe5c0c883990b9e 0x3400280210036) (w 0x1fea007c02d002a 0x5e419787b104c6 0xe7400e85c30c1e 0x5400780050042))) (q (q (w 0xe64023401b801a 0x1400d81910042 0x7413187b0805b 0x170c01080270c1e) (w 0x3c002801b02f2 0x16016800d002a 0x674133400d90de 0x561ec8040801f)) (q (w 0x215200dc0130f8d 0xfdc008401d8026 0xb6009872c804f 0xa6201dc013107d) (w 0x151c116404186c6 0x4c4334047800a 0x156009818a8097 0x207202ec0131011)))) (q (q (q (w 0x60453e40618026 0x1ec41d3800480cb 0xe9c40e406d8f66 0x4c417408180ba) (w 0x1ec41d387b28133 0x9a41f687208137 0xd413a80d10562 0x1b201ac005003a)) (q (w 0x4c040406d86a2 0x192050c005013b 0x12032c35f0806 0xab403640a393ce) (w 0x20405180350146 0xd60c880050026 0x1962e380650175 0x14227886f0069))) (q (q (w 0x1b61d28190806b 0x1edc15880390e21 0x28c0068035055a 0x2a61d3805c814f) (w 0x27600280a70139 0x34401a845b00f9 0x2c4a03ec0a3013a 0x9d42a380ed013e)) (q (w 0x14051809d01a2 0x2ee0068190814f 0x1f42b48615014d 0x4c4d285470176) (w 0x66a01ac005006a 0x2ec03e82b1148e 0x27413a825f000a 0xd409380350146))))) (q (q (q (q (w 0x28c04e825f000a 0xb6155802c806b 0xabc31e401b8036 0x1efc00281030a8e) (w 0x61c00d407d806a 0x159c0d880eb0196 0x2ec0a68005006a 0x1415881f28037)) (q (w 0x441b185d0813b 0x159c48c842b0852 0x10040b280050026 0x29c1ee885c814f) (w 0x594068851f029a 0xa42ce8042817b 0x2f41ef8015042a 0x1344c082270112))) (q (q (w 0x2740b28401075e 0x34407480050ace 0x28405d814d0036 0x179c06f807c802b) (w 0x151c2aa85690d46 0xfc04f8385000a 0x5405580b1044e 0x20740548004802b)) (q (w 0x560028013002a 0x1c2a00dc09d0141 0x147c05383bf136e 0x2ec00d81470196) (w 0x15542b4869d10ee 0x65a014c0050a8e 0x1eec04780010a5e 0x1f402387bf01c6)))) (q (q (q (w 0x13404f82ad044e 0x55444780eb1306 0x32c08185670362 0x6c0b282db028e) (w 0x22ec35185e70176 0x15542b4869b01be 0x141c280350a8e 0xa2c57c80828003)) (q (w 0x3a44e180090032 0x32c4c08147006a 0x662008a370a7e 0x4bc4f48345129d) (w 0x1e403f81fc807f 0xac01f811f02b6 0x147c29f80190172 0xa40008981146e))) (q (q (w 0x51c0658165002a 0x20405d801b0802 0x3da000c0050026 0x260c0bb86170156) (w 0x32c200888f01d6 0x123c574805c802b 0x660008035000a 0x14247823b00b9)) (q (w 0xa1a00dc001006a 0x1fe4200814903a6 0x6c2688011001a 0x26f44c4848507ce) (w 0x1401a8001091e 0x6051801901a2 0x18c2002c38b088d 0x84c246812300be)))))))) (q (q (q (q (q (q (q (w 0x462e986ee801b 0x186a00cc00100b1 0x19c0d4401b8002 0x7c40024029844e) (w 0x40be815f03da 0xae1cb8020800b 0x89a00cc0190f9d 0x2cc0a58a4d06de)) (q (w 0x6404240358002 0xfe0b7825c8033 0x254a021c30f0f9d 0x280c065807b0c5a) (w 0xe7440582ab0e32 0x1fd40218473103a 0x642b3824d055a 0x30438c40478f9e))) (q (q (w 0x4f409b88ab0daa 0x1f3c47280470276 0x401f40478002 0x2cc0a081ca807f) (w 0xa8a026c00108ce 0x1f3c3a982ad0122 0x4202cc001008e 0x427b841b0b52)) (q (w 0x6d400f81ba8023 0x2814065807b0c06 0x1ff415581950e2e 0x84c27b88a30ffe) (w 0x20241cb80210002 0xa542c780110ace 0x10dc1d183c70a96 0x1f3c02c8043005e)))) (q (q (q (w 0x2b2008c0470032 0x420d81e10312 0x1340438706803f 0x24421280c5003e) (w 0x10e000813b0f9e 0x5f40398261007d 0x10c010403f8002 0x1f3c2b3875309e6)) (q (w 0x782021c011008e 0x14c0ac80570256 0x140e381ff009e 0x6e4014806302be) (w 0xbc0be8261007e 0x43e780910262 0x2430b806a800b 0x104c44180ef1306))) (q (q (w 0x31400f85d30196 0x4c427b841b0ae2 0x1401580010122 0x4400c87cf0ace) (w 0x23ac02380430b1e 0x4627981b2800b 0x146a00cc2ad00c1 0x206200fc00111ca)) (q (w 0x205c406801f0032 0x412c4019800a 0xa6000825a803f 0x5d2015c0010169) (w 0x411a403f8002 0x11e000824e8087 0x8da026c00104a1 0x40c2404f8002))))) (q (q (q (q (w 0x15e000825280a7 0xda202cc0011155 0x406140638002 0x1ae000831080cf) (w 0xd3a039c00106e5 0x405740798002 0x1f600080d680f7 0x124a03fc0010bad)) (q (w 0x412340818002 0x21600084388107 0x9c2043c0010311 0x401840898002) (w 0x23e00080908063 0x13fa048c0010165 0x413d409d8002 0x28e000817a8143))) (q (q (w 0x140200bc001002d 0x408340a78002 0x2b600081c08157 0x772057c0010319) (w 0x41c140b18002 0x2d600080b68167 0x218a000c00103c9 0x2a443540b786ba)) (q (w 0x2ee00281908173 0x24407481350665 0x22c15680a8817b 0x1372045c44f013a) (w 0x2aca05fc013055a 0x22c05f80210d1a 0x142045c0190176 0xab456440518026)))) (q (q (q (w 0x1444318005011e 0x14c00540518116 0x32c20084d1011a 0x7401683e70922) (w 0x34c05d8051055a 0x432005c0190736 0x1a34428849100ca 0x2e00580bb00a2)) (q (w 0x102c03a802703ad 0x2ca00ec6a50122 0xbc05b40278142 0x64028800b109e) (w 0x115419a83ca8017 0x1f0a00cc52709b6 0x1f04346802d8136 0x2e00580050f6e))) (q (q (w 0x21a2028c01b1009 0x23c00a4065847e 0x4432b40158286 0x18440c40118d9e) (w 0xee01d883a80c3 0x176156805d1009 0x17203ac0991055 0x22e1568061074e)) (q (w 0xe615580390e51 0x2c27b8337004e 0x21ac41580050076 0x172013c2ad0116) (w 0x184013805d8732 0x72013c30f055a 0xac16c401d82a2 0x6442278038811b)))))) (q (q (q (q (q (w 0x11c00e4099800a 0x10a42a0836b006a 0x12402d803306ea 0x5341ff8755040a) (w 0x20418e88b0803b 0x75c21a801d00ee 0xa24082401d87fe 0x51c29f812d0052)) (q (w 0xaac39488830196 0x75c0158053003a 0x21ac1ff809910a2 0x64400584f70116) (w 0xab403a8005055a 0x76156806100ba 0x3ba00ac0150079 0x1e8c06583af0012))) (q (q (w 0xaac006872d0dc2 0x6c0ca80150e0e 0x2c42a808f018a 0x2ec013802f055a) (w 0x7405d8031003a 0x361aa881c8013 0x742b38021055a 0xe6402840098012)) (q (w 0x6440188008802b 0x1f1a004c01d000a 0x24016401b8562 0x7401780fc803b) (w 0x1c4420080cb028e 0x2400287b70036 0xc01887c28037 0x1edc00584f70036)))) (q (q (q (w 0x1ed2001c0050012 0x2400187b307f2 0xac44f982688007 0x260538002800b) (w 0x732005c3811031 0xc0698397073e 0x159c00a80090322 0x1b3c02a8010802b)) (q (w 0x6e00480d28023 0xe641cb80510321 0x24262401d8736 0x294004c01b003a) (w 0x5400440038006 0x2a001c01b0006 0x12004c1a700da 0x29c3d840058086))) (q (q (w 0x8c00481b3055a 0x1e2005c1910012 0x9f4035401581a2 0x2a00ec02f0037) (w 0x203a005c19111e6 0x252011c8470ec2 0x1cc013c0ef1306 0xa605081470196)) (q (w 0x279c15680a70135 0x2c0148aa68063 0x13a400a87c0807b 0x2c05082ad007a) (w 0xf600e8862802b 0x163e180890009 0x14017809d0035 0xc0058015055a))))) (q (q (q (q (w 0x522002c0310042 0x1f4c0024015838a 0x206455a80048037 0x114005809d0036) (w 0xab40164005800a 0x6c05389e68037 0x6e00d80a70042 0xb600182ad0f71)) (q (w 0x1ac13e8029030d 0x84017800509ee 0xc005801b0ace 0x6c2b38021014e) (w 0x71401581a28037 0x1eca022c073004e 0x17f401f4047855a 0x58c3dd40538bbe))) (q (q (w 0x194003881880ab 0xe14005841b09e6 0x6a003c0310036 0x16e0188819156a) (w 0xabc153820f0215 0x1eec0f781630d5a 0xbc01682ad0f7a 0x1e002800700b6)) (q (w 0x11c279821300a9 0x1c01680050036 0x16156805b005e 0xe6401880510015) (w 0x14018801b039a 0x1e0018022800b 0x2e00280a900c1 0x20141d183370075)))) (q (q (q (w 0x44005800510d6 0x46002875300c2 0x8c445481e700a5 0x218a00dc37b06fe) (w 0x184166819f0602 0x1140a886df100a 0x20ac3e7803b07fe 0x113c050800b10d6)) (q (w 0x1e00280070022 0x14003839b00c1 0x1c55980608023 0x3a003c0050022) (w 0x2012007c2750086 0x46005800703ea 0x4401d802902fd 0x14005882b0f86))) (q (q (w 0x8e03486228023 0x93440283990021 0x99a008c0070016 0x9d402188510342) (w 0x1e003800b0022 0x14003829701b5 0x21b425a828c8017 0x1c1c1d1883f004a)) (q (w 0x3b404f8091103a 0x212c017885508d6 0x2024125806b015a 0x460018005000e) (w 0x8c436819f0dc1 0x1f8c1d1883f004a 0x4417a802b103a 0x92c2b380211012))))))) (q (q (q (q (q (q (w 0x212c003802f10aa 0x34001800510ce 0x1aa005c0050016 0x3d41fa400d815a) (w 0x141c20e81e3075a 0x4440cc82dd0596 0x19b43458665022a 0x1ac435985f91176)) (q (w 0xb8c35a86a90d5e 0xd5c1e68433096a 0x2034409880f0ac6 0x24440b80591022) (w 0x1fd4098809f0f66 0x9c07684690ea6 0x840358425018a 0x7a404b8567005e))) (q (q (w 0x1c005824b1462 0x28c42f08003000a 0x46003800b0496 0x21c08d83050da9) (w 0xc407802f1022 0xa840d781c28047 0x13c011865b02a6 0x2bc05180f1003e)) (q (w 0x1d4c3fa8227010a 0x109406280cf0196 0x28c42b3802f0042 0x2c0f48011102e) (w 0x20c200fc0070496 0x8e00187fb0746 0x19b40cc801b0879 0x1aa435785f91176)))) (q (q (q (w 0x63c17182d10d6a 0x17743fc856307a6 0x1ffc3d8807f1006 0x8c219806b08d2) (w 0x28c42128753013e 0x1c125800b03d2 0xe8c564401b8006 0x9600280070496)) (q (w 0x12d41d1828d0df1 0x1ac234801b004a 0x27c0488023036e 0x28c421287530262) (w 0x1c125800b03d2 0x22cc419401b8006 0x31401380ed0036 0x28c42b3802f0042))) (q (q (w 0x44003800b0496 0x92c518801105da 0x7a008c0070016 0x2c1258a310bc2) (w 0xe8c0c8401b800e 0x92c51880cb114e 0x6c00880070016 0x4417680208023)) (q (w 0x92c51885670036 0x200a008c0070016 0xc3fd87fd0106 0x92c00680108037) (w 0x14404400d800e 0x7e00285968023 0x92c00f81e91005 0x1ec0584021800e))))) (q (q (q (q (w 0x1c125806700c6 0x1ba007c00d001e 0x290c0f3803f0bda 0x19b4345811514ba) (w 0x1ac416782d10bf2 0xb8c0c786b50d5e 0x1bcc2a5846b013e 0x1fec3fe801b0bba)) (q (w 0x1f4007811d100e 0x8427b87f50022 0x10c003824b005e 0x3e001800d002e) (w 0xe8c00680a5000d 0x1cc40c8400f801e 0x1c006800f0016 0x6541548018800f))) (q (q (w 0x182005c007000a 0x36002881d0156 0x1c001804b0079 0x182006c00d000a) (w 0x74003400f800a 0x3c00684f70006 0x3400280b8801b 0x3c0098804801f)) (q (w 0x4c19b88688023 0x10ba00bc00f0012 0xffc0a684170082 0x6600780090b8e) (w 0x6e009809310d1 0x15dc290800b158d 0x147407385950976 0x18b431788bb10ee)))) (q (q (q (w 0x211c2a787e910b2 0xc00684f70026 0xca416986de8017 0x6438183d30016) (w 0x4424382cd0f86 0x171c1ff8013108e 0x1c00780090036 0x2e0538003001a)) (q (w 0x214401982050091 0x13402b83e9016a 0xb5c0e2807102ce 0x1d5401a8037017a) (w 0x19425a83ff0a9e 0x211c431841b0002 0xc003814f0026 0xbf43444019801a))) (q (q (w 0xb6c02f874506b2 0xb3400c84ed0dbe 0x218c1098847090e 0x4c20d800100ca) (w 0x1ca40068003000e 0x2400887c30556 0x29c00780130016 0x5404687288003)) (q (w 0x1b7c18380390266 0x5c16a84b507a6 0xffc00888470f86 0x1c0c00588630012) (w 0x3400780130002 0x60538003000e 0x44000839900e9 0x20fa000c005001a)))))) (q (w 0x74002801f013a 0x1600180070002 0x1600280ab0001 0x1c002801d0001) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h32 h44 h64 h76 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2750126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4109 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1159 85),Z2415,Z3501⟩,⟨(R Z347 u69 69),(R u76 Z1440 76),Z2660,Z3817⟩,⟨(R Z666 u69 69),(R u101 Z1889 101),Z2882,Z3957⟩,⟨Z926,Z2135,(R u57 Z3124 57),Z4027⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4125,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1224,Z2475,Z3569⟩,⟨Z465,(R Z1550 u96 96),Z2691,Z3862⟩,⟨Z721,(R u101 Z1937 101),(R u57 Z2919 57),Z3974⟩,⟨Z971,(R u44 Z2231 44),(R Z3206 u122 122),Z4044⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4141,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1288,Z2567,Z3642⟩,⟨(R u76 Z539 76),(R u101 (R u65 Z1692 65) 101),Z2778,Z3896⟩,⟨(R u76 Z804 76),(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3993 u100 100)⟩,⟨Z1031,Z2332,Z3293,Z4061⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4161,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u31 Z1352 31),(R Z2641 u123 123),Z3752⟩,⟨(R u76 Z597 76),Z1775,Z2830,Z3917⟩,⟨(R u85 (R u65 Z868 65) 85),Z2046,(R u57 Z3013 57),Z4010⟩,⟨(R u21 Z1077 21),Z2375,Z3328,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4113 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,Z2420,Z3512⟩,⟨Z402,(R u85 Z1481 85),Z2664,Z3828⟩,⟨Z671,(R u101 Z1894 101),Z2886,Z3961⟩,⟨Z931,(R u44 Z2179 44),(R u121 Z3143 121),Z4031⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4129,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1235,(R Z2483 u108 108),Z3577⟩,⟨Z479,(R u32 (R u31 Z1558 31) 32),(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨Z763,(R u101 Z1941 101),(R u57 Z2924 57),Z3978⟩,⟨Z982,(R u44 Z2240 44),Z3211,Z4048⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1312 u28 28),(R Z2591 u122 122),Z3653⟩,⟨(R u76 Z544 76),Z1723,Z2794,Z3900⟩,⟨Z812,(R u101 Z2000 101),(R u57 Z2951 57),Z3997⟩,⟨Z1040,Z2342,Z3301,(R Z4079 u100 100)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4165,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1390 u95 95) u123 123),Z2647,Z3775⟩,⟨(R (R u76 Z613 76) u108 108),Z1809,Z2841,Z3943⟩,⟨Z894,(R Z2058 u100 100),(R (R Z3074 u28 28) u64 64),Z4014⟩,⟨(R u21 Z1083 21),Z2389,Z3341,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4117 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1199 32),Z2426,Z3521⟩,⟨(R u1 Z408 1),Z1533,Z2674,Z3833⟩,⟨(R Z694 u30 30),(R u101 (R Z1904 u69 69) 101),Z2906,Z3965⟩,⟨Z943,(R (R Z2220 u108 108) u123 123),(R Z3179 u64 64),Z4036⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4133,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1248 57),(R Z2487 u108 108),Z3616⟩,⟨(R u76 Z496 76),(R u32 (R u31 Z1563 31) 32),(R u101 (R u85 Z2746 85) 101),Z3877⟩,⟨Z777,(R u37 Z1961 37),(R u57 Z2928 57),Z3982⟩,⟨Z989,(R u101 Z2304 101),Z3245,(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1316,Z2615,Z3663⟩,⟨(R u76 Z548 76),Z1732,Z2802,Z3905⟩,⟨(R u76 Z821 76),Z2019,(R u57 Z2955 57),Z4001⟩,⟨(R u85 Z1061 85),Z2347,(R Z3312 u96 96),Z4083⟩⟩,⟨⟨Z284,(R u76 Z1423 76),Z2652,Z3782⟩,⟨(R (R u76 Z617 76) u108 108),Z1819,Z2855,Z3948⟩,⟨Z901,(R u57 Z2080 57),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4018⟩,⟨(R u85 Z1106 85),Z2402,Z3408,Z4101⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4121 u106 106),Z35,Z35⟩,Z1215,Z2434,Z3563⟩,⟨(R u65 Z443 65),Z1545,Z2680,Z3854⟩,⟨Z703,(R u101 Z1932 101),(R u57 Z2914 57),(R Z3970 u106 106)⟩,⟨Z954,(R u44 Z2225 44),(R Z3183 u30 30),Z4040⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1271 121),Z2551,Z3620⟩,⟨(R Z510 u106 106),(R u37 (R u1 Z1666 1) 37),Z2768,Z3881⟩,⟨(R u32 Z791 32),(R u101 Z1985 101),(R u121 Z2941 121),Z3986⟩,⟨(R Z1013 u28 28),(R u101 Z2317 101),(R (R Z3262 u95 95) u123 123),Z4057⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,(R Z1338 u122 122),Z2626,Z3689⟩,⟨Z557,(R (R Z1760 u100 100) u106 106),Z2811,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),Z2030,(R u57 Z3003 57),Z4005⟩,⟨(R u85 Z1066 85),Z2365,Z3318,Z4087⟩⟩,⟨⟨(R Z298 u69 69),(R u76 Z1430 76),Z2656,Z3789⟩,⟨(R Z644 u5 5),(R u44 Z1827 44),Z2863,Z3952⟩,⟨Z908,(R Z2112 u106 106),(R u57 Z3106 57),(R Z4023 u106 106)⟩,⟨(R u85 Z1112 85),Z2411,Z3458,(R Z4105 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4110 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1167 85),Z2416,Z3508⟩,⟨(R Z349 u69 69),(R Z1442 u96 96),Z2661,Z3820⟩,⟨(R Z668 u69 69),(R u101 Z1890 101),(R Z2883 u64 64),Z3958⟩,⟨Z928,Z2142,(R u121 Z3132 121),Z4028⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4126,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1229 u96 96),Z2477,Z3570⟩,⟨Z469,(R u32 (R u31 Z1554 31) 32),(R Z2696 u100 100),Z3864⟩,⟨Z723,(R u101 Z1938 101),(R u57 Z2920 57),Z3975⟩,⟨Z979,(R u44 Z2234 44),(R Z3207 u122 122),Z4045⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1309 u28 28) u30 30),Z2580,Z3645⟩,⟨(R u76 Z541 76),(R u101 (R u65 Z1698 65) 101),Z2790,Z3897⟩,⟨Z807,(R u101 Z1996 101),(R u57 Z2947 57),(R Z3994 u100 100)⟩,⟨Z1036,Z2335,Z3295,Z4062⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4162,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1365 u28 28),(R Z2642 u123 123),Z3756⟩,⟨(R u76 Z599 76),Z1785,Z2837,Z3940⟩,⟨(R u85 (R u65 Z873 65) 85),Z2051,(R u57 Z3014 57),Z4011⟩,⟨(R u21 Z1079 21),(R Z2380 u106 106),Z3331,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1191 32),Z2421,Z3515⟩,⟨Z404,(R u85 Z1490 85),Z2665,Z3829⟩,⟨Z675,(R u101 Z1895 101),Z2887,Z3962⟩,⟨Z932,Z2207,(R u121 Z3144 121),Z4032⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1239 57),(R Z2484 u108 108),Z3579⟩,⟨(R u76 Z486 76),(R u32 (R u31 Z1559 31) 32),(R u101 (R u85 Z2736 85) 101),Z3874⟩,⟨(R Z771 u95 95),Z1958,(R u57 Z2925 57),Z3979⟩,⟨Z983,Z2276,(R Z3232 u64 64),Z4049⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1313 u30 30),(R Z2592 u122 122),Z3654⟩,⟨(R u76 Z545 76),Z1724,Z2795,Z3901⟩,⟨(R u76 Z814 76),Z2009,(R u57 Z2952 57),Z3998⟩,⟨Z1041,Z2343,Z3302,(R Z4080 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4166,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1391 u123 123),Z2648,Z3776⟩,⟨(R (R u76 Z614 76) u108 108),Z1811,Z2849,Z3944⟩,⟨Z897,(R Z2060 u100 100),Z3096,Z4015⟩,⟨(R Z1102 u30 30),Z2391,Z3372,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4118 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1200 32),Z2427,Z3524⟩,⟨Z429,Z1536,Z2675,Z3835⟩,⟨(R Z696 u30 30),Z1905,Z2908,Z3967⟩,⟨Z944,(R (R Z2221 u108 108) u123 123),(R (R Z3180 u30 30) u64 64),Z4037⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1251 57),(R u57 Z2490 57),Z3617⟩,⟨(R u76 Z497 76),(R u31 Z1572 31),Z2753,Z3878⟩,⟨(R u32 Z780 32),(R u37 Z1969 37),(R u57 Z2929 57),Z3983⟩,⟨(R Z1010 u28 28),(R u101 Z2310 101),(R Z3258 u123 123),(R Z4054 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1325,Z2616,Z3665⟩,⟨Z551,Z1734,Z2803,(R Z3906 u100 100)⟩,⟨(R Z827 u96 96),Z2023,(R u57 Z2956 57),Z4002⟩,⟨(R u85 Z1062 85),Z2348,(R Z3314 u96 96),Z4084⟩⟩,⟨⟨Z286,Z1424,Z2653,Z3783⟩,⟨Z618,(R u44 Z1820 44),Z2856,(R Z3949 u100 100)⟩,⟨Z903,(R u57 Z2083 57),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4020⟩,⟨(R u85 Z1107 85),Z2404,Z3447,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4122 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1218,Z2435,Z3564⟩,⟨(R u65 Z449 65),Z1546,Z2682,Z3858⟩,⟨Z711,(R u101 Z1933 101),(R u57 Z2915 57),Z3971⟩,⟨Z957,(R u44 Z2226 44),(R (R Z3184 u30 30) u64 64),Z4041⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1274 121),Z2562,Z3632⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),Z2770,Z3882⟩,⟨(R u32 Z793 32),(R u101 Z1986 101),(R u121 Z2942 121),Z3989⟩,⟨(R Z1014 u28 28),(R u101 Z2320 101),(R (R Z3263 u95 95) u123 123),Z4058⟩⟩,⟨⟨⟨Z151,Z4157,Z151,Z151⟩,(R Z1339 u122 122),Z2630,Z3710⟩,⟨Z558,Z1765,Z2812,Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),Z2031,(R u57 Z3010 57),Z4007⟩,⟨(R u85 Z1068 85),Z2369,Z3321,Z4088⟩⟩,⟨⟨Z331,(R u76 Z1434 76),Z2657,Z3792⟩,⟨Z645,(R u44 Z1836 44),Z2875,Z3953⟩,⟨Z923,(R u44 Z2119 44),(R u57 Z3111 57),Z4024⟩,⟨(R u31 (R u21 Z1140 21) 31),Z2412,Z3473,(R Z4106 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4111 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),Z2417,Z3509⟩,⟨(R Z352 u69 69),(R u31 (R u21 Z1461 21) 31),Z2662,Z3826⟩,⟨(R Z669 u69 69),(R u101 Z1891 101),(R Z2884 u64 64),Z3959⟩,⟨Z929,Z2170,(R u121 Z3137 121),Z4029⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4127,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1230 u96 96),Z2481,Z3572⟩,⟨Z476,(R u32 (R u31 Z1556 31) 32),(R Z2698 u100 100),Z3866⟩,⟨Z724,(R u101 Z1939 101),(R u57 Z2922 57),Z3976⟩,⟨Z980,(R u44 Z2235 44),(R Z3209 u122 122),Z4046⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4144,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1310 u28 28) u30 30),(R Z2588 u122 122),Z3649⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1703 65) 101),Z2791,Z3898⟩,⟨(R u76 Z808 76),(R u101 Z1997 101),(R u57 Z2949 57),(R Z3995 u106 106)⟩,⟨Z1037,Z2336,Z3296,Z4063⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4163,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1381,(R Z2644 u123 123),Z3762⟩,⟨(R u76 Z603 76),Z1787,Z2838,Z3941⟩,⟨(R u85 (R u65 Z875 65) 85),Z2052,(R u57 Z3015 57),Z4012⟩,⟨(R u21 Z1080 21),Z2382,Z3337,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4115 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1193 32),Z2424,Z3517⟩,⟨Z405,(R u85 Z1493 85),Z2666,Z3830⟩,⟨Z684,(R u101 Z1896 101),Z2896,Z3963⟩,⟨Z936,(R (R Z2217 u108 108) u123 123),Z3155,Z4033⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1242 57),Z2485,Z3614⟩,⟨(R u76 Z488 76),(R u32 (R u31 Z1560 31) 32),(R u101 (R u85 Z2742 85) 101),Z3875⟩,⟨(R Z773 u95 95),(R u37 Z1959 37),(R u57 Z2926 57),Z3980⟩,⟨Z985,(R u37 Z2291 37),Z3239,Z4051⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4149,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1314 u28 28) u30 30),(R Z2593 u122 122),Z3660⟩,⟨(R u76 Z546 76),Z1726,Z2796,Z3902⟩,⟨(R u76 Z816 76),Z2011,(R u57 Z2953 57),Z3999⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2345,Z3304,(R Z4081 u106 106)⟩⟩,⟨⟨⟨Z264,Z4167,Z264,Z264⟩,(R (R Z1392 u95 95) u123 123),Z2650,Z3778⟩,⟨(R (R u76 Z615 76) u108 108),(R Z1813 u100 100),Z2850,Z3945⟩,⟨Z898,(R u57 Z2070 57),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4016⟩,⟨(R u85 Z1104 85),Z2394,Z3375,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4119 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1201,Z2428,Z3525⟩,⟨(R u65 Z434 65),Z1543,Z2677,Z3839⟩,⟨(R Z697 u30 30),(R u37 Z1911 37),Z2909,Z3968⟩,⟨Z945,(R Z2222 u123 123),(R (R Z3181 u30 30) u64 64),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1265 121),(R u121 Z2516 121),Z3618⟩,⟨(R u76 Z499 76),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2764,Z3879⟩,⟨(R u32 Z785 32),(R u37 Z1970 37),(R u121 Z2939 121),Z3984⟩,⟨(R Z1011 u28 28),(R u101 Z2311 101),(R (R Z3259 u95 95) u123 123),Z4055⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1336 u122 122),Z2618,Z3668⟩,⟨Z554,Z1757,Z2804,(R Z3907 u106 106)⟩,⟨Z830,Z2025,(R u57 Z3000 57),Z4003⟩,⟨(R u85 Z1064 85),Z2358,(R Z3316 u96 96),Z4085⟩⟩,⟨⟨Z288,(R u76 Z1428 76),Z2654,Z3784⟩,⟨Z621,Z1822,Z2858,(R Z3950 u106 106)⟩,⟨Z904,(R u121 Z2102 121),(R (R Z3104 u108 108) u122 122),Z4021⟩,⟨(R u85 Z1109 85),Z2408,Z3454,(R (R Z4103 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4123 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1220,(R Z2459 u64 64),Z3566⟩,⟨(R u65 Z450 65),(R Z1547 u96 96),Z2684,Z3859⟩,⟨Z715,(R u101 Z1934 101),(R u57 Z2916 57),Z3972⟩,⟨Z967,(R u44 Z2228 44),Z3199,Z4042⟩⟩,⟨⟨⟨Z87,Z4139,Z87,Z87⟩,(R u121 Z1277 121),Z2563,Z3635⟩,⟨Z528,(R u37 (R u1 Z1677 1) 37),Z2771,Z3884⟩,⟨(R u32 Z797 32),(R u101 Z1987 101),(R u121 Z2943 121),Z3990⟩,⟨(R Z1015 u28 28),Z2325,Z3291,Z4059⟩⟩,⟨⟨⟨Z157,Z4159,Z157,Z157⟩,(R Z1340 u122 122),Z2636,Z3712⟩,⟨Z564,Z1771,Z2813,Z3914⟩,⟨(R u21 (R u1 Z849 1) 21),Z2033,(R u57 Z3011 57),Z4008⟩,⟨(R u85 Z1069 85),Z2370,Z3322,Z4089⟩⟩,⟨⟨Z334,Z1435,Z2658,Z3810⟩,⟨Z648,Z1841,(R Z2880 u64 64),Z3954⟩,⟨Z924,(R u44 Z2130 44),(R u57 Z3112 57),Z4025⟩,⟨(R u31 (R u21 Z1144 21) 31),Z2413,Z3488,(R Z4107 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4112 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),Z2418,Z3510⟩,⟨Z401,(R u21 Z1467 21),Z2663,Z3827⟩,⟨(R Z670 u69 69),(R u101 Z1892 101),(R Z2885 u64 64),Z3960⟩,⟨Z930,(R u44 Z2175 44),(R u121 Z3138 121),Z4030⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1232 u96 96),(R Z2482 u108 108),Z3574⟩,⟨Z478,(R u32 (R u31 Z1557 31) 32),(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z751,(R u101 Z1940 101),(R u57 Z2923 57),Z3977⟩,⟨Z981,(R u44 Z2237 44),(R Z3210 u122 122),Z4047⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4145,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1311 u28 28) u30 30),(R Z2589 u122 122),Z3652⟩,⟨(R u76 Z543 76),Z1712,Z2793,Z3899⟩,⟨(R u76 Z810 76),(R u101 Z1998 101),(R u57 Z2950 57),(R Z3996 u106 106)⟩,⟨Z1039,Z2341,Z3298,Z4064⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4164,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1389 u95 95) u123 123),(R Z2646 u123 123),Z3763⟩,⟨(R u76 Z608 76),Z1808,Z2840,Z3942⟩,⟨Z883,Z2057,Z3052,Z4013⟩,⟨(R u21 Z1082 21),Z2388,Z3339,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4116 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1197 32),Z2425,Z3519⟩,⟨Z406,Z1532,Z2667,Z3832⟩,⟨Z686,(R u101 Z1898 101),Z2897,Z3964⟩,⟨Z941,(R (R Z2219 u108 108) u123 123),Z3158,Z4034⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1245 57),(R Z2486 u108 108),Z3615⟩,⟨Z491,(R u32 (R u31 Z1562 31) 32),(R u101 (R u85 Z2745 85) 101),Z3876⟩,⟨(R Z775 u95 95),(R u37 Z1960 37),(R u57 Z2927 57),Z3981⟩,⟨Z988,(R u37 Z2296 37),Z3240,Z4052⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1315,Z2594,Z3661⟩,⟨(R u76 Z547 76),Z1729,Z2797,Z3904⟩,⟨Z818,Z2017,(R u57 Z2954 57),Z4000⟩,⟨(R u85 Z1060 85),Z2346,Z3307,(R Z4082 u106 106)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1393 u95 95) u123 123),Z2651,Z3780⟩,⟨(R (R u76 Z616 76) u108 108),(R Z1814 u100 100),Z2851,Z3947⟩,⟨Z899,(R u57 Z2074 57),(R (R Z3100 u122 122) u123 123),Z4017⟩,⟨(R u85 Z1105 85),Z2398,Z3378,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4120 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1202 32),Z2432,Z3531⟩,⟨(R u65 Z437 65),Z1544,Z2678,Z3841⟩,⟨Z700,(R u37 Z1912 37),Z2910,(R Z3969 u100 100)⟩,⟨Z946,(R u44 Z2224 44),(R (R Z3182 u30 30) u64 64),(R Z4039 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1268 121),Z2541,Z3619⟩,⟨Z502,Z1659,Z2767,Z3880⟩,⟨(R u32 Z787 32),(R u37 Z1972 37),(R u121 Z2940 121),Z3985⟩,⟨Z1012,(R u101 Z2316 101),(R (R Z3260 u95 95) u123 123),Z4056⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1337 u122 122),Z2619,Z3670⟩,⟨Z556,(R (R Z1759 u100 100) u106 106),Z2806,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),Z2028,(R u57 Z3001 57),Z4004⟩,⟨(R u85 Z1065 85),Z2359,Z3317,Z4086⟩⟩,⟨⟨Z291,Z1429,Z2655,Z3786⟩,⟨Z622,(R u44 Z1823 44),Z2859,Z3951⟩,⟨Z906,(R u121 Z2106 121),Z3105,(R Z4022 u100 100)⟩,⟨(R u85 Z1111 85),Z2409,Z3456,(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1221,Z2469,Z3568⟩,⟨Z459,(R Z1548 u96 96),Z2688,Z3861⟩,⟨Z719,(R u101 Z1936 101),(R u57 Z2918 57),Z3973⟩,⟨Z970,(R u44 Z2229 44),(R Z3205 u122 122),Z4043⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,Z1282,Z2565,Z3639⟩,⟨Z532,(R u37 (R u1 Z1678 1) 37),Z2777,Z3886⟩,⟨(R Z799 u12 12),(R u101 Z1988 101),(R u121 Z2944 121),Z3991⟩,⟨Z1025,Z2329,Z3292,Z4060⟩⟩,⟨⟨⟨Z160,Z4160,Z160,Z160⟩,Z1341,Z2639,Z3713⟩,⟨(R u76 Z594 76),Z1773,Z2814,Z3915⟩,⟨(R u85 (R u65 Z862 65) 85),Z2045,(R u57 Z3012 57),Z4009⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2371,Z3325,Z4090⟩⟩,⟨⟨Z335,(R u76 Z1436 76),Z2659,Z3816⟩,⟨(R Z665 u69 69),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3955⟩,⟨Z925,(R u44 Z2132 44),(R u57 Z3117 57),Z4026⟩,⟨(R u85 Z1156 85),Z2414,Z3491,(R Z4108 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
