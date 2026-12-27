import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2755306 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12685058205) (lf 140202699579599) (lf 3309875)) (node (lf 46731190509573) (lf 47833655336967) (lf 7047258153) (lf 109961632350236)) (node (lf 55528894308389) (lf 7449731143) (lf 131407143362735) (lf 14227767363)) (node (lf 11879702695) (lf 122060287959250) (lf 8389615675) (lf 16913358972))) (node (node (lf 11074117765) (lf 2089151) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 117110136348821) (lf 8486430125394151096454) (lf 893035) (lf 125354929586206)) (node (lf 1368103) (lf 62127843385361) (lf 1007733) (lf 17047249022)) (node (lf 132503030833297) (lf 4501428942933745877018) (lf 563013732344234044) (lf 132503030833297))) (node (node (lf 40134926016521) (lf 680003) (lf 9003056068993060733092) (lf 83572547584016)) (node (lf 13745371906056) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 16107044899)) (node (lf 128104984289447) (lf 5839167571) (lf 2056403) (lf 15772319828)) (node (lf 1098981675319574692) (lf 123709890978005) (lf 1153061709118423230) (lf 1098981675319574692))) (node (node (lf 96217938911367) (lf 97926681115943859833552900) (lf 1071984270166999206) (lf 116558433779736)) (node (lf 1302685) (lf 6241787981) (lf 62129856897103) (lf 139649252048936)) (node (lf 7315234853) (lf 522468140014665748) (lf 7852433461) (lf 16107962480)) (node (lf 12685107379) (lf 69825364451415) (lf 3252619) (lf 12685107379)))) (node (node (node (lf 1204359) (lf 16980091037) (lf 15101321437) (lf 3309887)) (node (lf 99516071190675) (lf 98531217785703672605851654) (lf 132506789404901) (lf 125354795368476)) (node (lf 95119098552453) (lf 4058707078566841466894) (lf 9372022478413690945710) (lf 1835075)) (node (lf 16040452263) (lf 123709622509781) (lf 16980599003) (lf 139654083887216))) (node (node (lf 1543577607) (lf 17114325151) (lf 59930162520133) (lf 3318163)) (node (lf 7822230220957885309074) (lf 468418346611163204) (lf 1941739) (lf 138549069316126)) (node (lf 127005338443943) (lf 132506252353743) (lf 974899) (lf 125357748158536)) (node (lf 3959857203) (lf 14967070931) (lf 9445872513900345000124) (lf 3959857203))) (node (node (lf 92919001325703) (lf 1728707) (lf 61029942616135) (lf 116557896908816)) (node (lf 32437673631771) (lf 1695949) (lf 132507057823917) (lf 11274838056)) (node (lf 1044931881915957384) (lf 5839151123) (lf 1728691) (lf 15034138710)) (node (lf 12752142502) (lf 123709890928845) (lf 141304359002337) (lf 12752142502))) (node (node (lf 12013707411) (lf 125908377215173) (lf 1908841) (lf 126454038577176)) (node (lf 1286297) (lf 14832771277) (lf 69826438291535) (lf 116560312827956)) (node (lf 15906250925) (lf 8117540287063797563540) (lf 16443547861) (lf 15301697636)) (node (lf 9224227824150620029082) (lf 52232641437727) (lf 3326229) (lf 9224227824150620029082)))) (node (node (node (lf 1089541) (lf 1564735) (lf 15101305049) (lf 3260741)) (node (lf 117110136283283) (lf 113812943986823) (lf 132506789404841) (lf 131951865233436)) (node (lf 125905424130181) (lf 14027448463) (lf 508967238281003056) (lf 15435874371)) (node (lf 62125695688745) (lf 123709622509721) (lf 9372081034554964132026) (lf 62125695688745))) (node (node (lf 11208302727) (lf 2105535) (lf 4280113054993776934948) (lf 3309933)) (node (lf 17044108140551) (lf 119310502125765) (lf 1941613) (lf 1597475)) (node (lf 11745419399) (lf 132506252353737) (lf 811091) (lf 131954818023496)) (node (lf 12148170899) (lf 51133398294557) (lf 2089087) (lf 12148170899))) (node (node (lf 92919001325701) (lf 55530505183301) (lf 4353900032388126785574) (lf 85772107743256)) (node (lf 981886983952629915) (lf 1695939) (lf 139104127590605) (lf 117659019165736)) (node (lf 1532077) (lf 14698602707) (lf 958565) (lf 15772336214)) (node (lf 12752142502) (lf 139103053717709) (lf 141304224686305) (lf 12752142502))) (node (node (lf 46730922074131) (lf 125908377182341) (lf 57731273498665) (lf 138548666662936)) (node (lf 1843353) (lf 15906611405) (lf 140203907735783) (lf 126455917625396)) (node (lf 15906349229) (lf 9003002018649834291348) (lf 974951) (lf 139653278580836)) (node (lf 68723570810925) (lf 123710025195735) (lf 3227943) (lf 68723570810925)))) (node (node (node (lf 9463472261) (lf 1564859) (lf 17248821465) (lf 3195211)) (node (lf 117108257235077) (lf 127008023109831) (lf 128108474212521) (lf 98966650126366)) (node (lf 125906229436549) (lf 16040845519) (lf 9445818464107210014896) (lf 16107044931)) (node (lf 16174686383) (lf 119311307448473) (lf 563017031416119388) (lf 16174686383))) (node (node (lf 1122313) (lf 140750240579760) (lf 130307497435301) (lf 3342703)) (node (lf 47830836371463) (lf 8560262142083443769540) (lf 68727060930605) (lf 1835043)) (node (lf 1384489) (lf 8265082710607389065360) (lf 2007267) (lf 15034122324)) (node (lf 4094074917) (lf 68725718556701) (lf 572024230268092478) (lf 4094074917))) (node (node (lf 110512261243017) (lf 55531042086981) (lf 128108608413863) (lf 98966247473176)) (node (lf 14832345237) (lf 1925339) (lf 9298240007368015970476) (lf 11275165736)) (node (lf 1417261) (lf 51132995625029) (lf 8389566549) (lf 15302656100)) (node (lf 4228358203) (lf 8265136760400524181660) (lf 3162371) (lf 4228358203))) (node (node (lf 46731190542357) (lf 1630279) (lf 7047274537) (lf 92369446043676)) (node (lf 319523) (lf 5436465223) (lf 140203907735727) (lf 138550545711156)) (node (lf 7449485359) (lf 531476438915366934) (lf 7986798679) (lf 138553901154406)) (node (lf 12685107381) (lf 123710025162911) (lf 3195179) (lf 12685107381))))) (node (node (node (node (lf 1106053) (lf 16980091061) (lf 8265145767599913156766) (lf 3326259)) (node (lf 46732801187861) (lf 56629748359175) (lf 7584161865) (lf 116558702215196)) (node (lf 55528894341157) (lf 5302181903) (lf 140203773255855) (lf 14228676692)) (node (lf 12819243183) (lf 118761685926086) (lf 8523833435) (lf 17046683755))) (node (node (lf 11074183301) (lf 17114325167) (lf 15504023779) (lf 3178845)) (node (lf 117110136283269) (lf 8486466157489704943750) (lf 909419) (lf 126454441230366)) (node (lf 10846892702916925472774) (lf 12396716465226540220432) (lf 958547) (lf 116561655005256)) (node (lf 11879653521) (lf 14967087323) (lf 139104127525053) (lf 11879653521))) (node (node (lf 40134926082057) (lf 811075) (lf 9003074083391570215076) (lf 85771570872336)) (node (lf 14563877013) (lf 8560262142083443753096) (lf 110016824881924623630434348) (lf 16912449571)) (node (lf 792726454291169416) (lf 6107603027) (lf 2056371) (lf 131955623329876)) (node (lf 1098981675319574676) (lf 139103322218715) (lf 1153061708313116862) (lf 1098981675319574676))) (node (node (lf 14027202705) (lf 117111747322053) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 1302681) (lf 7315529805) (lf 62129856897071) (lf 12080144436)) (node (lf 7315365933) (lf 121510599237781) (lf 16980549861) (lf 16913268860)) (node (lf 16845873339) (lf 52232909938719) (lf 3293443) (lf 16845873339)))) (node (node (node (lf 1597575) (lf 103915996946589) (lf 15101321433) (lf 3350935)) (node (lf 117108257235091) (lf 98531217821735768159698950) (lf 128108608659657) (lf 126454307012636)) (node (lf 125905692598437) (lf 14027448519) (lf 1974385) (lf 1835203)) (node (lf 16040583343) (lf 119311441764553) (lf 16980598971) (lf 139654889193596))) (node (node (lf 4764803079) (lf 1564861) (lf 59930430971973) (lf 3309923)) (node (lf 7822230220957885309060) (lf 468414498119122952) (lf 1958123) (lf 139648580960286)) (node (lf 11342766215) (lf 123709085556937) (lf 1007715) (lf 126457259802696)) (node (lf 11289668610479358230546) (lf 14967070875) (lf 9445872513899808129212) (lf 11289668610479358230546))) (node (node (lf 110511187370119) (lf 1859779) (lf 61029808365639) (lf 15033565200)) (node (lf 50029859676187) (lf 1679555) (lf 139104396091597) (lf 13087604776)) (node (lf 1044931881915941000) (lf 14430150867) (lf 1126034062429536434) (lf 125358687682646)) (node (lf 1556658) (lf 139103322218709) (lf 17249067261) (lf 1556658))) (node (node (lf 14161191059) (lf 117111478853765) (lf 62129454243941) (lf 10201423896)) (node (lf 15100780697) (lf 15906513101) (lf 69826438291503) (lf 117659824472116)) (node (lf 12684992677) (lf 9003002018649834406036) (lf 16443547829) (lf 15772450916)) (node (lf 1548349) (lf 69825364418591) (lf 3211543) (lf 1548349)))) (node (node (node (lf 4630585349) (lf 69823216705567) (lf 15101305041) (lf 3293509)) (node (lf 99516339658901) (lf 127008023060679) (lf 128108608430249) (lf 138548935098396)) (node (lf 99517413499013) (lf 14966972615) (lf 508967238012370992) (lf 15436636262)) (node (lf 62125695672361) (lf 119311441666201) (lf 2072701) (lf 62125695672361))) (node (node (lf 13355786375) (lf 1548465) (lf 4280131071041755185188) (lf 3342701)) (node (lf 47830836387863) (lf 110514274869385) (lf 68727060930661) (lf 13422362659)) (node (lf 15503581351) (lf 123709085524113) (lf 679987) (lf 138551887888456)) (node (lf 1532083) (lf 68725718605853) (lf 572024230805094494) (lf 1532083))) (node (node (lf 110511187370117) (lf 55531042054213) (lf 4353927054535982366758) (lf 86871619387416)) (node (lf 1286173) (lf 1794255) (lf 139104127590573) (lf 15033761832)) (node (lf 1532079) (lf 14430134419) (lf 958549) (lf 131955757547606)) (node (lf 434217) (lf 121510330736797) (lf 17249050865) (lf 434217))) (node (node (lf 29139004465171) (lf 7822338331541218279556) (lf 7584161895) (lf 139648178307096)) (node (lf 1843345) (lf 14832738445) (lf 132507192058063) (lf 12080472116)) (node (lf 8707709976289488437388) (lf 1761367) (lf 974935) (lf 15435915366)) (node (lf 68723570810909) (lf 140202833862875) (lf 3309863) (lf 68723570810909)))) (node (node (node (lf 10000343173) (lf 17114325179) (lf 9445746397716005191888) (lf 3244363)) (node (lf 117110136316053) (lf 118211393151111) (lf 132506789159081) (lf 13087522846)) (node (lf 810742502202318980) (lf 1712209) (lf 9445818464107209818288) (lf 16107724912)) (node (lf 11879686313) (lf 123709622395033) (lf 563017031416119356) (lf 11879686313))) (node (node (lf 40133852209159) (lf 1597507) (lf 9003074085041039229124) (lf 3252619)) (node (lf 10256524826167014998022) (lf 7969930299079227113608) (lf 62129722466349) (lf 15301640227)) (node (lf 3837138962656239321096) (lf 8855378520966094717072) (lf 2007251) (lf 125358553464916)) (node (lf 4279914870218672078868) (lf 68725718491165) (lf 572022031244836926) (lf 4279914870218672078868))) (node (node (lf 7379454313395251101828) (lf 55531042021381) (lf 127008828350631) (lf 10201096216)) (node (lf 34636696870935) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 15771959336)) (node (lf 4094042157) (lf 522468140014780484) (lf 8389566517) (lf 15436873830)) (node (lf 4228341811) (lf 9298167940976811278492) (lf 3187075) (lf 4228341811))) (node (node (lf 46730922074117) (lf 47834058006599) (lf 7584161893) (lf 98966515908636)) (node (lf 417827) (lf 6376005711) (lf 132507191861423) (lf 139650057355316)) (node (lf 4228243495) (lf 531472590289027094) (lf 2056315) (lf 139653412798566)) (node (lf 12685107357) (lf 140202833862863) (lf 3244331) (lf 12685107357))))) (node (node (node (node (lf 1204357) (lf 12684992669) (lf 9371954918371161129118) (lf 3178813)) (node (lf 46732801122309) (lf 56630687948871) (lf 7584161833) (lf 117658213859356)) (node (lf 88253503491431971867082756) (lf 7449862223) (lf 8855513644349823500462) (lf 14362001475)) (node (lf 16040468655) (lf 122060287959238) (lf 8523833403) (lf 17047576702))) (node (node (lf 13221666949) (lf 17114325151) (lf 1053968771944571074) (lf 3277149)) (node (lf 6641530511650192507012) (lf 1646665) (lf 876643) (lf 15771877406)) (node (lf 11745435815) (lf 123709085573321) (lf 1007735) (lf 117661166649416)) (node (lf 16174686377) (lf 16846135515) (lf 9445872513900345131228) (lf 16174686377))) (node (node (lf 92918464454791) (lf 1614019) (lf 9003074085041038983332) (lf 98965710602256)) (node (lf 14563877001) (lf 745549) (lf 110016824868412175078228012) (lf 17046683683)) (node (lf 1044931881915957412) (lf 5704933395) (lf 1859795) (lf 138552693194836)) (node (lf 1098977826827436180) (lf 139103053766869) (lf 1148555359906676926) (lf 1098977826827436180))) (node (node (lf 1543675923) (lf 125907840344261) (lf 1071984270166769830) (lf 15033630744)) (node (lf 15100797081) (lf 6241755205) (lf 69826572574799) (lf 13087703092)) (node (lf 11879686309) (lf 121510330671253) (lf 16980549845) (lf 17047486590)) (node (lf 12819325083) (lf 69825364451359) (lf 3326211) (lf 12819325083)))) (node (node (node (lf 1597587) (lf 139100905971885) (lf 15101321425) (lf 3178821)) (node (lf 99516339626131) (lf 118211393167559) (lf 128108608659625) (lf 10469859356)) (node (lf 99517145063557) (lf 14966989007) (lf 62129856946257) (lf 15301640259)) (node (lf 8781505959783715618958) (lf 119311441764505) (lf 17114816731) (lf 8781505959783715618958))) (node (node (lf 2617434119) (lf 1564849) (lf 4280131071041755430980) (lf 3342691)) (node (lf 17044108140563) (lf 468418346611163144) (lf 1925347) (lf 11274616867)) (node (lf 15503532199) (lf 132505178579145) (lf 1007699) (lf 13422649416)) (node (lf 1482931) (lf 1810525) (lf 9335178535360133824700) (lf 1482931))) (node (node (lf 110512261111943) (lf 1613893) (lf 4353927054535982596166) (lf 125353990062096)) (node (lf 87421711769747) (lf 1794253) (lf 139104396091565) (lf 109962437656616)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 2007157) (lf 126458199326806)) (node (lf 1458342) (lf 123709890928797) (lf 17249067249) (lf 1458342))) (node (node (lf 945853788618653843) (lf 125907571875973) (lf 7047274597) (lf 15771828248)) (node (lf 1843357) (lf 14832738501) (lf 110620845065368920025317422) (lf 15033860148)) (node (lf 15906218149) (lf 9002984002601856041108) (lf 16443416757) (lf 131956697071716)) (node (lf 68723570860085) (lf 69825364353055) (lf 3227941) (lf 68723570860085)))) (node (node (node (lf 4630683653) (lf 69823216607263) (lf 17248821469) (lf 3227975)) (node (lf 117108525703317) (lf 118210990497927) (lf 132506789388489) (lf 139648446742556)) (node (lf 125906229502117) (lf 16040714439) (lf 508966138500743216) (lf 1597547)) (node (lf 11879702697) (lf 123709622493385) (lf 68727732019293) (lf 11879702697))) (node (node (lf 13356032135) (lf 2105533) (lf 130307766132933) (lf 3211631)) (node (lf 47830433718279) (lf 114912455614601) (lf 62129722662957) (lf 14227767331)) (node (lf 15503515783) (lf 132505178546321) (lf 4501537042519412064306) (lf 139651399532616)) (node (lf 1466515) (lf 68725718556749) (lf 572024230805094462) (lf 1466515))) (node (node (lf 110512261111941) (lf 46734143692805) (lf 4353927053985891008550) (lf 10200834072)) (node (lf 270231922305826828) (lf 1925327) (lf 139104127393965) (lf 125355600674856)) (node (lf 1925295) (lf 14698569875) (lf 958517) (lf 138552827412566)) (node (lf 434201) (lf 139103053717661) (lf 17249050849) (lf 434201))) (node (node (lf 46731190509587) (lf 8412634141899923931268) (lf 62129454243881) (lf 86871887822876)) (node (lf 1008893188419813520) (lf 8707854109071898083468) (lf 132507192058031) (lf 15772057652)) (node (lf 3288719399) (lf 531476438915366982) (lf 8523800679) (lf 15772467302)) (node (lf 68723570745373) (lf 123710025162959) (lf 3326247) (lf 68723570745373)))) (node (node (node (lf 11074084997) (lf 1564847) (lf 1859683) (lf 3293515)) (node (lf 99516339626117) (lf 127008023044231) (lf 1080992019110461640) (lf 116558836432926)) (node (lf 1026915284316102788) (lf 62127843434569) (lf 9445818464106941382832) (lf 16912449603)) (node (lf 132503030833321) (lf 1008925627905638600) (lf 563017031415988284) (lf 132503030833321))) (node (node (lf 40133852209157) (lf 565315) (lf 9003074085041039229092) (lf 3187075)) (node (lf 1253401) (lf 8560226109437932765320) (lf 68726792429645) (lf 15435874339)) (node (lf 97318121824421) (lf 8855446076609906966672) (lf 2007219) (lf 126458065109076)) (node (lf 134702322458773) (lf 12839352759550854397980) (lf 1153061709118554334) (lf 134702322458773))) (node (node (lf 15944059559941) (lf 97926090784102505085681668) (lf 131407143297191) (lf 13087473688)) (node (lf 52228882915351) (lf 1679437) (lf 1957999) (lf 131952670539816)) (node (lf 7315267629) (lf 522468140014780436) (lf 7852564565) (lf 1835115)) (node (lf 4501284810151336230938) (lf 9298154428528259072156) (lf 3195139) (lf 4501284810151336230938))) (node (node (lf 46732801155093) (lf 56630151028807) (lf 62129454227529) (lf 10469531676)) (node (lf 811043) (lf 7449747535) (lf 140203773452495) (lf 13422362691)) (node (lf 7449468967) (lf 531476438915268630) (lf 8523849851) (lf 16108052592)) (node (lf 16980091067) (lf 140202833862815) (lf 3309867) (lf 16980091067))))) (node (node (node (node (lf 1597573) (lf 16980091053) (lf 9371950412022486253726) (lf 3211583)) (node (lf 83417800140907063963435012) (lf 56630687883271) (lf 7047028777) (lf 15033663516)) (node (lf 99517413531813) (lf 7449731087) (lf 9372026984762365821102) (lf 14362894422)) (node (lf 12819226791) (lf 122060220809414) (lf 17114833147) (lf 138554572243056))) (node (node (lf 13221798021) (lf 12819226783) (lf 1876069) (lf 3211615)) (node (lf 7822122132367603810436) (lf 44535120453701) (lf 1007723) (lf 131951999451166)) (node (lf 96218610196615) (lf 132505178595529) (lf 974931) (lf 15034024008)) (node (lf 1466419) (lf 14832853147) (lf 9445872513900345131196) (lf 1466419))) (node (node (lf 110510650499207) (lf 1630403) (lf 1892455) (lf 13087408144)) (node (lf 118757524668552) (lf 12175328519692063703106) (lf 139104396091621) (lf 98967321215016)) (node (lf 1044928033423917192) (lf 6107619411) (lf 1859763) (lf 139652204838996)) (node (lf 1098981675319459988) (lf 121510733455517) (lf 141304359002353) (lf 1098981675319459988))) (node (node (lf 3422724115) (lf 112713432342661) (lf 1071983720075411622) (lf 125354526933016)) (node (lf 1843359) (lf 7315497029) (lf 69826572574767) (lf 109963242962996)) (node (lf 12685025453) (lf 9003002018649834406084) (lf 16980549813) (lf 126459138850916)) (node (lf 16845889723) (lf 69825364418639) (lf 3350935) (lf 16845889723)))) (node (node (node (lf 106662426886276) (lf 9298010295745849426076) (lf 17248821471) (lf 3227973)) (node (lf 117108525670547) (lf 127007486189767) (lf 132506789404873) (lf 15771861020)) (node (lf 125906229469349) (lf 16040730831) (lf 508967238281003088) (lf 15302418532)) (node (lf 1450033) (lf 123709622509769) (lf 17114816699) (lf 1450033))) (node (node (lf 4764917767) (lf 17248542897) (lf 4280131071041755430948) (lf 3178861)) (node (lf 47830433718291) (lf 468418346611146760) (lf 2056427) (lf 12080021539)) (node (lf 127004935774343) (lf 132506252353741) (lf 1007667) (lf 15772221512)) (node (lf 12550840499) (lf 68725718605909) (lf 9445872510601273245884) (lf 12550840499))) (node (node (lf 92918464454789) (lf 46734412161093) (lf 4353927054535982596134) (lf 15771762704)) (node (lf 981871590655615122) (lf 1925325) (lf 132507057627309) (lf 116559507521576)) (node (lf 1433773) (lf 14295916691) (lf 1024117) (lf 14362173526)) (node (lf 1556646) (lf 139103322218701) (lf 17249067233) (lf 1556646))) (node (node (lf 1220629) (lf 125908377247941) (lf 57731273498697) (lf 131951596797976)) (node (lf 1253521) (lf 15906480325) (lf 110621361578709332567638062) (lf 125356405981236)) (node (lf 12684992653) (lf 9003002017000365523092) (lf 1040503) (lf 138553766936676)) (node (lf 68723570860061) (lf 12913148743045081579550) (lf 3211559) (lf 68723570860061)))) (node (node (node (lf 4630814725) (lf 1432179320012783646) (lf 15101272273) (lf 3162443)) (node (lf 99516071190661) (lf 127007083520135) (lf 132506789388457) (lf 92369580261406)) (node (lf 125905692565637) (lf 13893165199) (lf 132507192107185) (lf 1925315)) (node (lf 132503030849705) (lf 123709622493337) (lf 68726792364093) (lf 132503030849705))) (node (node (lf 891803995215036551) (lf 2105521) (lf 128108474179749) (lf 3285391)) (node (lf 47830836371475) (lf 119310502125705) (lf 68727060930637) (lf 14362001443)) (node (lf 1035923583082487942) (lf 132506252353681) (lf 2056437) (lf 117661971955796)) (node (lf 1482805) (lf 51132995575837) (lf 572024230804963390) (lf 1482805))) (node (node (lf 110512261177481) (lf 55530236715013) (lf 131407277777063) (lf 92369177608216)) (node (lf 414364153013239820) (lf 1794243) (lf 8855504637150434525356) (lf 126455112319016)) (node (lf 128655344124076) (lf 1744981) (lf 8389566565) (lf 139652339056726)) (node (lf 335897) (lf 139103053652125) (lf 17248952545) (lf 335897))) (node (node (lf 46732801122323) (lf 8412670172895966150788) (lf 7047274569) (lf 10469269532)) (node (lf 303139) (lf 1695823) (lf 140203907735759) (lf 131953475846196)) (node (lf 4228259887) (lf 423386199232135190) (lf 8523800663) (lf 131956831289446)) (node (lf 11658617006051033448476) (lf 140202833862871) (lf 3162411) (lf 11658617006051033448476)))) (node (node (node (lf 13221568645) (lf 1564831) (lf 6913040483) (lf 3342667)) (node (lf 117108525670533) (lf 7896134315035445444742) (lf 1080992018976014504) (lf 15033679902)) (node (lf 1026919682631049348) (lf 62127843418185) (lf 9445818463007429755056) (lf 16913031292)) (node (lf 16174686381) (lf 6376104027) (lf 563017030879117372) (lf 16174686381))) (node (node (lf 40133852274697) (lf 581699) (lf 8707908163813707907236) (lf 3219847)) (node (lf 1677893641) (lf 8560262138234951729288) (lf 68726792429613) (lf 1925155)) (node (lf 128104447402149) (lf 1728595) (lf 2056419) (lf 14227955796)) (node (lf 846776247694688404) (lf 12839492372788972978204) (lf 1153061709118554302) (lf 846776247694688404))) (node (node (lf 24740957921293) (lf 97926681079912863791333380) (lf 1071984270166999238) (lf 109961363914776)) (node (lf 10671595673) (lf 5436448837) (lf 69826572574823) (lf 138549740404776)) (node (lf 4094009381) (lf 522464291522641940) (lf 7852564533) (lf 1925344)) (node (lf 12819341499) (lf 1826911) (lf 3227907) (lf 12819341499))) (node (node (lf 29139004465157) (lf 56630687899719) (lf 7047258185) (lf 13087506460)) (node (lf 1351717) (lf 6375989319) (lf 140203773452463) (lf 13423370312)) (node (lf 7449600047) (lf 999917878962176198) (lf 8389615707) (lf 16912449643)) (node (lf 12685058221) (lf 140202699612375) (lf 3326251) (lf 12685058221))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x71a3c6c27f06e9 0x72a0dfc1bf0a7a 0x4340df41c7835a 0x15f42db478f813a) (w 0x1e4e1a083788f23 0x1e562cc852d06b5 0x12cc129847d0865 0x86c11181568f2f)) (q (w 0x149c29685b68437 0xdf429383768f33 0x16bc29b85aa86ef 0x16ae10081c286fb) (w 0xdda2d7c40106fd 0x6240e8479b84fe 0x10fc29c84448f3b 0x11162a38460887f))) (q (q (w 0xdac263802504e9 0x15942c485a506ce 0x14ec1b4479f869a 0x15041b5436986e2) (w 0x16921b8c5650b4a 0xd723d0c5650b0e 0x15f42ce47a38682 0xfd414683848f4b)) (q (w 0x28c135836c8f4f 0x1be426386ee8f53 0x39c35447ab8dee 0x107c22647ad8ec6) (w 0x161c2e585a88f5f 0x1ece31f86188f63 0x1ed607880e30d3d 0x1ede10185670f61)))) (q (q (q (w 0x1ee639383990e71 0x1ee41cd83970e45 0x1eee23985128f73 0x1ef639383930e91) (w 0x1ef41c8839b0e49 0x1ef611481ce8e4b 0x72a3dfc5310861 0x126421d42298452)) (q (w 0x1f0e09684628f83 0xa4c1c147c58526 0x1f262be85b28f8f 0xdd43e5c52d0b65) (w 0xd862a983608f9b 0x16d23e7c26306cd 0x161c2d347d18afa 0x1f5614a83848fa7))) (q (q (w 0x16d23ebc46d0eb1 0x17ac05d47d98ade 0x17ae08381568177 0x1f6e33d809b0d05) (w 0xda23eec19b02ad 0x12c42d647df84c6 0x131c1be45ad875a 0x14f42a185a68fc3)) (q (w 0x159c2b286e88fc7 0x17f4314861c8fcb 0x7323f3c14d058e 0x6c40e147e98256) (w 0xc1c3e647eb8122 0x69411c43038606 0x1fb614a800e860f 0x72a3f7c4f90a31))))) (q (q (q (q (w 0x80c2d447f18422 0x17fa3fac5670fe7 0xdaa2ffc14d0bce 0x4ac0e747f78696) (w 0x1fee1a0835e8ff3 0x1ba23fec1b50395 0x1f6e3ed8093012a 0xf561ea856506d5)) (q (w 0x55a3ffc1ad0385 0x11ec333480182ca 0xeac20248038cde 0x201e0da800e900b) (w 0x73a404c12d08c9 0x3c4376480b824a 0x1fb612387ec901b 0x1d22407c0f10e71))) (q (q (w 0x6940a5481181e2 0x205620f84309027 0x1a7a207c40f0b51 0xdf206fc0eb01be) (w 0x154c3fd48178962 0x20662a481cc8ff7 0x16ea2fec5fd0299 0x4bc0a4481b89be)) (q (w 0x175c28e481d8926 0xa5c40381cc903f 0x1e443384807825a 0x208e29e85a49043) (w 0x209620f84df0899 0x209e0cd81070295 0x20a6266819d0a3d 0x146234dc69b001d)))) (q (q (q (w 0x20ae24d814b02da 0x20b624d81a50291 0x1f7a1d2c3a50a95 0x9a4220482f87a6) (w 0x20ce31d85de9063 0x10ec220816d09b1 0x5a40b6814a906b 0x20cc30d483789b2)) (q (w 0x1642419c2c70002 0x6d42a581cb03ce 0x17ae2f581c49073 0x10ba41dc63b0c35) (w 0x134421d483d8a56 0x17962f385e4907f 0xd6c2f3c5310859 0x210e0d9854a9083))) (q (q (w 0x1662422c1b302ad 0x163c0ab48478afa 0x212e129835a9093 0x2426c0790cf5) (w 0x16722efc5e10bbe 0x60411c45e18ab2 0x94c3774181830e 0xb9c2cc484f8dce)) (q (w 0x4cc42281ca90a3 0x21560d681c090a7 0x55a0f3c1e70a95 0x8442da41298252) (w 0x216608a885490af 0x10b22fdc5fb0299 0x186c163485b8a56 0x21760fc81568c37)))))) (q (q (q (q (q (w 0x12bc2a181e30bd5 0x17ae296859c83c7 0x11f4154485f86b6 0x1e4340447d84a6) (w 0x218e0b581c290c3 0x10f2426c07d1099 0x14bc2db486589a6 0x176c2ec800090cf)) (q (w 0x176e11085be8bb3 0x7a2424c4af1091 0x161c2df41e98366 0x21ae138844090d3) (w 0x155c436c4b30b31 0x21c6297859c90df 0x152a439c27106d1 0x1b243ac34f036a))) (q (q (w 0xd3c0da808f019a 0x21de1a58380819b 0x21e625c81f10b35 0x189e16387b30c4d) (w 0x17823d9c1ff10b9 0x1e8a2f0c1f30772 0x21762ad80830772 0x21ee28e82eb0a31)) (q (w 0x21f613f83eb06ed 0xd7243fc4df0b65 0x8740ab48818772 0x13fc0ab48838432) (w 0x221e1fa837e910b 0x22261a883f106fd 0x147a445c3530705 0x170222bc51b08ae)))) (q (q (q (w 0xe0a446c22107ee 0x29a205c3870816 0x1e043d9488f81da 0x8140ab48918406) (w 0x15741af41fb83f6 0x224e20f844e840b 0x22562be83b90b39 0x4740e048978ab2)) (q (w 0x73244cc151035e 0x3fc0df489b806a 0x227e18a8506913b 0x13ae27484eb0fcd) (w 0x4da450c42308c1 0x7340e5889b030e 0x137c44941878706 0x229626f844e9147))) (q (q (w 0x119a453c4b30b35 0x22ae26e88a984f2 0x732456c4b30865 0x732457c38308b2) (w 0xc8415748b18242 0x16a42a181c29167 0xd7c1d6806f116b 0x4cc0e448b786b6)) (q (w 0x107c13f84509173 0x22f62a787a49177 0x71a45fc5d70a31 0x19b43d988c1843a) (w 0x22f2461c1d30cb2 0x71c32c48c5875a 0x232610e88c783a6 0x1e42465c21902ad))))) (q (q (q (q (w 0x159c41048cd8ade 0xfac46648218ade 0x23460d681cc919f 0x1902469c1d30cb2) (w 0x94c155804101e6 0xe3c13c84810cbe 0xe041c386670cc2 0xf7c29d856b0ada)) (q (w 0x88433983eb0cc6 0x19ba46ac21f0ca6 0x117432f8797117e 0xe041c3838f08b2) (w 0x197409b800f06a6 0x1164004888e88b3 0xfac33183df0272 0x87c32982210ce6))) (q (q (w 0x59407f81ad0386 0x199c2a8811302da 0x234c46a8855022a 0x2324336821902ae) (w 0x11661ab81d30cb2 0x1504447c4110701 0x22fe2ea837d0b4e 0x1984469c38910ed)) (q (w 0x5b445f867108b2 0xfac33188d510aa 0x194c0e9865907be 0x55c1108673043e) (w 0x1166464866d0432 0xe14035889b001d 0x116c41c48bf8702 0x20e6466867288b7)))) (q (q (q (w 0x198445f87a30cc5 0xeb41e584110812 0x20e433885d506fa 0x44c03786670aa2) (w 0x21540e1811502da 0x19b40ab81ad0cba 0x86433984591042 0x74c32c82110442)) (q (w 0x6fa22cc8c31192 0x2232410c01b003a 0x116446348398b9e 0x153c1ae445983ae) (w 0x1caa446c3b90682 0x169a45fc48708f2 0x15bc40d48c3898e 0x231e44086749037))) (q (q (w 0x231a0c1c1831001 0x154c1a088cd07d6 0x231e2a988809003 0xdb2464c5730f25) (w 0xf7c46648d58136 0x236626f87c891af 0x70246dc3eb1191 0x71246ec5390a8e)) (q (w 0x235246fc5390a8e 0x1472470c56d0696 0x2471c4950662 0x14dc2ed45e58bca) (w 0x1214240876c91cb 0x23a609a81cc91cf 0x114a3cbc5590f2d 0x13742df48eb84fe))))))) (q (q (q (q (q (q (w 0x23be460815691db 0x218c0e248f18b16 0x23ce1fb838090c7 0x23d60908211039d) (w 0x227247bc4df0a21 0x107c228489d83d6 0x23ee08a81c091f3 0x233a45dc5791175)) (q (w 0x8840e348fd8422 0x1166078845891ff 0x472480c8490b7d 0x7141b6890384d2) (w 0x241e1908640920b 0x55a484c3cb06d5 0x72a485c20703fa 0xfac34c490d8442))) (q (q (w 0x15840418880921f 0x53c0a9820e8ac3 0x24462a185be841f 0x1962489c21f039d) (w 0x212248ac1d303ae 0x245e2e185c109f2 0x97c163883b0c1d 0x20ee25984b70c1f)) (q (w 0x220634888810f0d 0x14222c8c4af0b21 0x91c15145098956 0x141625585048547) (w 0x1092150c2470541 0x91c14f44258496 0x9de1228276853f 0x9d2139c24504e5)))) (q (q (q (w 0xe3c3d34275848a 0x141e25585068f4f 0x136226bc4a909ad 0x12a426d44d98952) (w 0x23861c688e089b7 0x16aa44fc4ab113d 0x128426245ab8126 0x130e25084c2898b)) (q (w 0x48a260c4a10981 0x3ec0d5412381f2 0x98611e82608357 0xa2a12fc23d04bd) (w 0x8fc144428b847e 0x41607b81048513 0x972277c4a309dd 0x128c276425d847a))) (q (q (w 0x1086252842089db 0x20c240ec04d1039 0x158c43248318ad2 0x21ae2b4886a90cb) (w 0x22ea46ac56d11a9 0x15e43c648bb88de 0x21f6059887c9233 0x78a415c19d1055)) (q (w 0x12a441b41e38a6e 0x228e23588a2906f 0x201a3cfc2d70f3d 0xf9c1814807848e) (w 0x20ee250883a8607 0x22da275c4a309d5 0x178c00048b78ace 0x62ee80008bc7))))) (q (q (q (q (w 0x5322eec5f70299 0x18040d5414d8bf2 0x6ae30181aa8bef 0xb1a2fcc617058d) (w 0x187416346018c32 0xb1e30f82c68c07 0x108230bc62d0841 0x18f42ee44218c56)) (q (w 0x17e631e85f88bbb 0x532000c63f0001 0x18fc300414d8c7e 0x17b631d85ec8c03) (w 0x18522f8c63b0be1 0x18dc30846158c76 0x184e31486128c23 0x180a2f1c6290bc5))) (q (q (w 0x182c2fa46038c52 0x17a630585e88beb 0x3a0d5c60b0355 0xb44007460b8e2e) (w 0x926124800e85a3 0x3a122c245001d 0x1c5400746198d62 0x8ee11d800e8c3b)) (q (w 0x3a123c247001d 0xb2c007424b8496 0xb5e16b800e8597 0x3a30fc6cb001d) (w 0x1bfc00746298e1e 0x18b6381800e8c57 0x3a31bc71f001d 0x1c6c007463b8e42)))) (q (q (q (w 0x18fe383800e8c7b 0x3a358c713001d 0x1c2c007465d8cba 0x1b96372800e8d97) (w 0x3a323c647001d 0x3416d400f8cfe 0x1e00382da801b 0x185a005c00b05b5)) (q (w 0x3f421042db81fa 0x185e42981ce8843 0x1e7a33fc5751145 0x15dc18146ff859a) (w 0x1c0e11e883a8607 0x1c1e2d084b10885 0x1c2e24384810e51 0x16a2387c557114d))) (q (q (w 0x1c5626b871382e2 0xdac1b482ef0a82 0xdc61e583710aca 0x1bc238bc21b0395) (w 0x177a38dc6e704fe 0xde41bb83490502 0x1bdc26f86f08e3f 0x1e7e08681c48e43)) (q (w 0x20ee37b847b0ddd 0x214e3b8847b0f11 0x228e39a847f0ee1 0x229e23d84830e51) (w 0x246e3b7847b0f0d 0x2476236847b0eed 0x247e40c812b0491 0x1dba38ac7150b49)))))) (q (q (q (q (q (w 0x106a490c54f0aa2 0x11fc37749238652 0x4b423049258dce 0x24a6126836e924f) (w 0x6bc495c0230381 0x183412e48999132 0x10bc2958598925b 0xd0c419492f8aae)) (q (w 0x1e41b04345868a 0x6fc07f84309067 0xd841ad806f0a62 0x5b426b49318aba) (w 0x161c2e0493385e2 0x8c0b6811c926b 0x16a42a181c10386 0x22640e1493786fa))) (q (q (w 0x15041c14899835e 0x6c41a9806c9273 0x24f603c835c9277 0x131630186310989) (w 0x72a49fc2e706c1 0x250e0d68941843e 0x24d24a2c4290a69 0xa4415d4947844a)) (q (w 0x16be14685ae9293 0x24d24a5c3d10f9d 0x84c2db494d8b96 0x3f421786ba929f) (w 0x12cc216495181ee 0x90c386871d12a7 0x15f43874955847a 0x7de30281f692af)))) (q (q (q (w 0x1662302c2210b89 0x16042ce4959894e 0x15b43d4495b83de 0x5dc0bc85b48f53) (w 0x90411e835a92bb 0x5dc0bc85ba92bf 0x25862e587d282ef 0x258e2da84dd0a35)) (q (w 0x12842fc862f0985 0x18862fc86208987 0xe02317c29306fd 0x10ba4b2c34b0716) (w 0x7fc48b4967894a 0x25a62e682210472 0x16824acc4a112b1 0x964420496b82b6))) (q (q (w 0xbc2284841897a 0x80c100869292db 0x159c10187fe92df 0xb6016896c92e3) (w 0x147212ec2df04b9 0x107c216496d89e2 0x159c101885492e7 0x25de110823892eb)) (q (w 0x25e625384a30b65 0x25ee2e585d30f11 0x25ec3c385cd0f15 0x25f6149845e92f7) (w 0x23e24bfc34b06dd 0x12844b348f98ae2 0x2606013824492cf 0x1c006800b0c51))))) (q (q (q (q (w 0x25ae0ae896a9307 0x16da4c2c5711125 0x129421649878422 0xbb41ed49898942) (w 0x13343e9498b86da 0x215a106c567041a 0x4840e8498d89ba 0x26460068246931f)) (q (w 0x264e16f82e30f29 0x265630186310981 0x1672276c63909d9 0x4cc23049978afe) (w 0x67c48b499989ea 0x25a62e6822112d2 0x34003800b0c7d 0x87411c499b8ea2))) (q (q (w 0x267e10f8238933b 0x6c404888631209 0xe0a482c7a90ada 0xd0c1ad49a1852a) (w 0x16ec29285b89347 0x173410d89168b73 0x66410d89008b77 0xaaa480c5cd033e)) (q (w 0x2843ff49a584ae 0x18ba4d3c56d0402 0xe12317c38b0696 0xbb413a49a984f2) (w 0x169a4d5c36b06da 0x2c4c049ad8b16 0x26c618a85c4935f 0x26ce0cf819902ad)))) (q (q (q (w 0x712106c20d0435 0xa741c149b58a86 0x24c40f5885e936f 0x284051800e90bf) (w 0xa3414a89909373 0x34005863c9323 0x24412349bb8efa 0x26fe1a587a8937b)) (q (w 0x26e24e0c2670585 0x12b421249b98122 0xb0400f82b8884b 0x2716048836c9387) (w 0x1412495c92b0385 0x13e42df49c78316 0x94425e842c9393 0x17b408242518aae))) (q (q (w 0x97c30986309397 0xd740b180150982 0x12f412c87948c63 0xbe422649cd8aae) (w 0x18d427749cf85fa 0x217e2ab885e8c6b 0xdfa4e8c1250391 0x1ec1b049d387fe)) (q (w 0x15d446c49d584b6 0x275e1f5879291b3 0x103a4ecc211038d 0x131c2d2440f8812) (w 0x217e129885e93b7 0x137c22988f50b69 0x277e13f89dd8afa 0x31a480c4f11201)))))))) (q (q (q (q (q (q (q (w 0x72a4f0c1cd0062 0x11ec36e49e38a92 0x145c4b049e58daa 0x21a427c890b0472) (w 0x145e2e5886889f3 0x9224f3c8190705 0xc4c15049e98096 0x27b61c1838113d7)) (q (w 0x27be36684770dad 0x27c62b6809b0ffd 0x240a4f9c7a50dc1 0x183412f490384d6) (w 0x218c08e45d98bb2 0x1bc3d149f5838a 0x16143f349f78aa6 0x16e42db830109ce))) (q (q (w 0x15b40e149f986ea 0x27f60f588bc93f7 0x1b4a4ffc5430395 0x15744254a0181e2) (w 0x217e23f885e9097 0x1e72501c5770f21 0xd2c1c1479d8316 0x240e4818368940b)) (q (w 0x281e05180910c3d 0x1b1a504c3190a09 0x83427c4a0b83aa 0x20ce129883289f3) (w 0x302488c9110399 0xd72506c0b3007e 0x13942d94a0f80fa 0x5860b084c29423)))) (q (q (q (w 0x1c7c05780b50bc9 0xc22261c61b058e 0x139413d83038606 0x21fe2ba887e8613) (w 0xd9a4a9c55712a5 0x1e744244a138696 0x285610d85c30b82 0x1bc0df80ff125d)) (q (w 0x285e23d84b30f46 0x1b4441c88470dc1 0x153429b86d3142e 0x1b7c259856d0d9e) (w 0x28662b586d50ace 0x28641dc80ed0cf1 0x1b3c2b386df0da6 0x8b44b14a198ada))) (q (q (w 0x12c419881cb0422 0x14f441985990d9a 0xee42b586d50a9a 0x1b742eb80ed0cf2) (w 0x15bc2b686cf1432 0x1b4c41c86e10afa 0x1b7c50086570a6e 0x25a4370454d8ace)) (q (w 0x2cc3c983df07d6 0x1a5c2a686d10ae6 0x1b4c50c86dd01ce 0x280432b856d0d9e) (w 0x1b842e788e48a9b 0x19e43ce83b9117a 0x15340f582010f66 0x15b42b386cf0dbe))))) (q (q (q (q (w 0x153636986db0a7a 0x1b7c2a788ff13e5 0xd9a3c9c1eb0406 0x1a5a4b1c39504d2) (w 0xe5448149f381ce 0x1b441c487f69207 0x71448186cd10fa 0x39c50386d70d2e)) (q (w 0x1b3c0e481310266 0x1b4c3c983ad0772 0x80433c81ff0a9a 0x280432b821d035a) (w 0x80c36f86db0f66 0x23ba098c8ff0dc2 0x16a41be858b02da 0xe3c366479390aa))) (q (q (w 0x1b7450b87970da2 0x4540b686d508ae 0x864116813702ae 0x154c0e388c1039a) (w 0x105c42a80ff035a 0x10443c986df0772 0x19e436d854d0262 0x275a20bc6d301da)) (q (w 0x105a22bc6d10166 0x1b4c07680a70012 0x1b3c3ff81ad1256 0x105e098854d1402) (w 0x71a3c9c0b311b5 0x106420b47978432 0x1f5430f44178da6 0x94c33c86cd011a)))) (q (q (q (w 0x24bc36884330772 0x12cc46683df07d6 0x1a5c08a86d508f6 0x84410e821f02ae) (w 0x24ac07f8797038e 0x15640d688550ffe 0x17542eb86df0dba 0x4c42a686d30db6)) (q (w 0x105c36788ff0dc2 0x4dc1f8845a8cf3 0x2444581cd0702 0x195c36d859308ae) (w 0x116e37086d31402 0xdf4204838108ad 0x29c035845b0dbe 0x55c34b816d01da))) (q (q (w 0x1b6c10e821f0432 0x6b449588550cf2 0x195c098854d0ffe 0x1b4c2b786cf1402) (w 0x71c47f86e1082e 0x105e1e5837c814f 0xdfa22bc3310a3d 0x1b441c4834b1136)) (q (w 0x116e36983df07d6 0x5b420b86df119a 0x87410c8a0702ae 0x8440d688550ffe) (w 0x1b84098854d0db6 0x39c34b80a711fe 0x1e4233cc1c70da6 0x84410f869708b6)))))) (q (q (q (q (q (w 0x6b43ff8a07038e 0x19e42ea86df0ade 0x4c447f86e1014e 0x195c50586d30a9a) (w 0x82c42c40a79402 0x82e1dc88328263 0x116e20f846b085d 0x25522a6c57d0fb1)) (q (w 0x1f4233cc70d08f6 0x3b433e46978422 0x154c1ad83b90e12 0x1b3e38e823d0482) (w 0x9042a9807d06bd 0x80c45b47d9847a 0x9042a986cf0ba6 0x1c643ec86e3047a))) (q (q (w 0xd9c012836a8d9f 0x70c0d8898091b7 0x9ac1b448ef837e 0x43c0df4903813e) (w 0x260602c80c692ab 0x16a24ebc0f10e11 0x9a41b64a078412 0x161c10385a69417)) (q (w 0x242250bc4d30ac6 0xc4c1c149098aca 0x262c1b54a198702 0x16f44e385c09317) (w 0x271e2b48a0a8b7b 0xe2c4a5c5651295 0x158c4ed4a0b8696 0x286e2a0838093b7)))) (q (q (q (w 0x255250ec4df0a99 0x69428f4a1f8402 0x288e13483689443 0x22449d4a258136) (w 0x26b626389ac9277 0x1102513c34f138d 0x17543f94a298846 0x230e2b188c28fe7)) (q (w 0x28ae186830f0b85 0x101a516c5410b49 0xd441c0440781ca 0x28c61a987c6945f) (w 0xc9c24a82690571 0x13ec28c4a33851a 0x12c18682ba946b 0xe645124a37870a))) (q (q (w 0x26c1c687f6944b 0x284e1348a128fef 0x73251cc5871071 0x22c5134a3b836a) (w 0x13be0be84ee944f 0x73a51ec987039d 0x15941b34a3f8442 0x4b40e64a418796)) (q (w 0x26c2b681c49487 0x7c01280c6948b 0xc401989e6948f 0x292e16684049493) (w 0x25c2526c57306e9 0x15ac0e24a4f8136 0x73a528c10f035a 0x25c3164a53825a))))) (q (q (q (q (w 0x6bc0e04a558112 0x6543ee4a57821e 0xc5401982a28fbb 0x9da52cc2b90586) (w 0x46a52dc02506ca 0x5f40914a5d804e 0x1f0a52fc44d08a2 0x2142f24a618846)) (q (w 0x3432e4a6380ee 0x299633680070016 0x299e192832b0015 0x29a623b84830eed) (w 0x26ee3be80071375 0x6601080190285 0x86011801b0285 0x274a509c5691425))) (q (q (w 0x7c42ce49d386a2 0x29ae059837883e3 0xe12536c3410ae6 0x12345304a6f8722) (w 0x14fc10485a694c3 0xf243e742098a72 0x29c610e89d08f9f 0x29ce35d84b312a1)) (q (w 0x8643d988fb02ad 0x1afc53981c71182 0x1af247dc54f035a 0x122c35ec6c1114a) (w 0x11a407e80f9092a 0x61c1a086b6914b 0x235424d848f0d6a 0x10c4259824d0d82)))) (q (q (q (w 0x3dc45286bb12a2 0x11a429a833f035a 0x153c2b780fd0afa 0x235435a48a581f6) (w 0x3dc218824d04a6 0x10dc46a4a7381fa 0xfd41504a75948a 0xe041c181cd0256)) (q (w 0xd0435b88af030e 0x29cc35d8a750d6a 0x14d419f88a50d66 0x6b407e80fb0d72) (w 0x15f42b7854f08d2 0x125c44d8136830f 0xf7c36083870912 0x73410888cd11f6))) (q (q (w 0xd0435b81c71182 0x11a429a833f035a 0x153c2b780fd0afa 0xdba452c56b01f6) (w 0x10dc457c1eb118a 0x1ad404d8a450386 0xcfc0d6856b114a 0x15bc07e857d0a6a)) (q (w 0x70a21bc0fb0a9e 0x22962b6809b115e 0x94c35b83930d65 0x93445286b50682) (w 0xcfc21b86bb0862 0x3dc07d81870a6a 0x153c23481ad01fa 0x1af20c3c57d0ade))))))) (q (q (q (q (q (q (w 0x75c356848d092e 0x15bc23480fd01f2 0x126c0eb86ac81f3 0x94c25986b30d82) (w 0x3e435d89510862 0x153c23480fd01ee 0x15b4051879e81ef 0x23040f181c2886f)) (q (w 0x78e2b681ad0122 0x10dc0f187e90c31 0x1b0424884250a96 0x254419f84b30d5a) (w 0x3e429a86bb03ae 0x195407b86b50ada 0x3ec2b7857d030e 0x153c23481ad01fa))) (q (q (w 0x3e61c589be81ef 0x1b1207dc3f714dd 0x73207bc0f711fe 0x3dc3618975027e) (w 0x116435640f7835a 0x6fa07bc6b901ee 0x3f646086bf0f66 0x1afc07e81071195)) (q (w 0x186207ec1c71182 0x4ac07e8089012e 0x79a07ec1ad039a 0x41c0878157084a) (w 0x1aca0c3c6bf037a 0xe0435c838f1066 0x233440083df0d6e 0xee410f88ff0d8a)))) (q (q (q (w 0x15ac2b386bb0d86 0x7020dec6770422 0x1ad40c381bd0f66 0x1afc048806b011a) (w 0x230403780fd0caa 0x6b40e6812d038e 0x24ac29d81bc830f 0x52c10c815702ce)) (q (w 0x43404e801b0d6a 0x4ac0c38619086e 0x1afc0e688c1038e 0x3f432a80f7035a) (w 0x87440540f780de 0x22320b3c7b301fb 0x1e5c0ab418780f2 0x1afc3d981bf020e))) (q (q (w 0x3de0d68a7101ee 0x22820dec3df06f1 0x154c3d141e38266 0x1ab422c86b883cf) (w 0x1f2c1bc40f781ee 0x19de2a481c48c33 0x271a08ac11510c9 0x21a2356c34b0716)) (q (w 0x108c4be46b389e2 0x1ade17382a88d6b 0x9ca35dc1070289 0xd3c48246bd85de) (w 0x15ac0fc8a568d7f 0x1b0e1cc89808d83 0x52a32ac1d50ca9 0x3c435c46c58212))))) (q (q (q (q (w 0x1e5e0d981c88d73 0x3dc35786b90ca9 0x19560f5823881ef 0x145a357c5830a69) (w 0x11b447c46b98442 0x1e8e21187c48f3f 0x14223e2c21d0a0d 0x1f2e28c851f061e)) (q (w 0x132e265832f0a3d 0x196a400c3930f8d 0x90c210465b93ae 0x90e12182da8843) (w 0x196a16dc2ed14b5 0x172c50b47d98fb2 0x171e2e386b29143 0x284a359c09b14a9))) (q (q (w 0xe6451348a58716 0x1fde2b687f6915f 0x2612462c3931461 0x15ac09848cb88da) (w 0x23e62b489628263 0x1fca47dc5631359 0xe2c51947f38ace 0x1e8e24687a2920b)) (q (w 0x209237fc3c50dfd 0xed44e6446b88d6 0x1b3e367865a904b 0x2102262c4a10989) (w 0x148c2f548418ab2 0x17ae2b389368a47 0x19e2106c5cd0419 0x11ec4a946799242)))) (q (q (q (w 0x24de2ac89929243 0x1862184c3e70611 0x173427c46198aee 0x2a400280aa89f3) (w 0x2ae2ba846a8153 0x24da235c3b51081 0xc741844841876a 0xc762b384f88613)) (q (w 0x13e623c84810ecd 0x26ba49bc10712e9 0x22fc4f74951801a 0x176607b85d8917f) (w 0x68626681a10a3d 0xdea4a9c2ef06f9 0x15e413f8349015e 0x113613f844c92c7))) (q (q (w 0xcfc494497d883e 0x260a494c3750552 0xc4c40249838ed6 0x1b82402c3830702) (w 0x28c4de49858902 0xdbc158836a9327 0x21441ad42b19326 0x6b421b49ad876a)) (q (w 0x26f62988378935f 0x229c3b6847f0e61 0x1d7c0b389f0914f 0x20f641e870e82cf) (w 0x221623384ab1109 0x191a4dfc53d1485 0x193c0058007001a 0x5d40be85128c8f)))))) (q (q (q (q (q (w 0x14b42938a1082eb 0x27361c48a408a4f 0x143c289815d0989 0x275e1fa8380898b) (w 0x10bc17384b50fcd 0x2222173c0f70862 0xf842d944318526 0xfac30c44b58b06)) (q (w 0xf9c3f349ef8166 0x251a4f8c0f707c2 0x3dc27545c98b92 0x607b800089d7) (w 0x17921a2c0f70689 0x3dc2ef45e581ee 0x178e07b85e28bbf 0x17fa2fec0f70bf9))) (q (q (w 0x3dc2fd45ff81ee 0x177607b85dc8bf7 0x1c7a0a6c0f70299 0x3dc3f3471f81ee) (w 0x251e07b89f88fcf 0x298a261c0f70985 0x14a443340f781ee 0x219e1d184048a53)) (q (w 0x17f2245c48b0d69 0x11140e646b58bc6 0x4b4246846093f3 0x4940ab4a118846) (w 0x284e2a1858b039a 0x48e2fd85f10245 0x34003800b0d95 0x179416345f18ebe)))) (q (q (q (w 0x20840d8865c942f 0xd4c1c04a278382 0xcc4263851e9463 0xbb617689529467) (w 0x169c1be858907b1 0x12cc221866692a7 0x110e2a3853d0962 0x20740a480550cb9)) (q (w 0x740a2481d8926 0x150c4114a558292 0x19bc483865e9047 0x245648a80a6920f) (w 0x295e2b785710ef5 0x296e2a3849308c1 0x298e2fc86230779 0x143a08bc117087d))) (q (q (w 0x139627285b305f6 0x15bc1f3827b06e9 0xa0407b824294df 0x405d424384fe) (w 0x4bc14e84628003 0x1c5c09288448177 0x93c50b4717839e 0x2641cc8368908b)) (q (w 0x6c15d4a7384d6 0x29aa53ac26b06d2 0x1b6a535c57707d6 0x69436d4a7783a6) (w 0x8843c24a798efa 0xcc14f4a7b919a 0x12b4255892694fb 0x152c035860a924f))))) (q (q (q (q (w 0x12b4257892b0386 0x186c30a828880d7 0x12bc2b385a68513 0x11e453c460b8952) (w 0x14ec1c34a7988e6 0x2a060eb86da94ff 0x10ea541c1d50de9 0x12b425482690ad2)) (q (w 0x26a64d48452950b 0x8b40e981c70de9 0x12bc2df46db8db6 0x12e43f34a878956) (w 0x8b411b8a868973 0x169c4488a82950f 0x1e042548155095e 0xb542ea85f09513))) (q (q (w 0x224a545c2cf05b2 0x14f42b18983131e 0xb541168a8b1512 0x137c2ba82cf05b2) (w 0x6943be8a790f02 0x263e54387850db6 0x263c33680f10ebd 0x1a9607386a4931f)) (q (w 0xe3c532875113de 0xb54167875f0736 0xf72544c4df05b2 0x1264542841b01da) (w 0x12cc18d876b0ebe 0x21fc47b87bb07be 0x164c26f82d9059e 0xd2c2a543dd8afa)))) (q (q (q (w 0x15b40d684ad095e 0x152e0788166895b 0x1e1453c8a8907b9 0x1b6c0d2877d150e) (w 0x1eea1eec98f031e 0x63c1ee872f0642 0xb6416a81a30c8e 0x6943be84df059e)) (q (w 0x8dc54387850db6 0x554448860a831f 0x249c3ba41a38f02 0x73a0c7ca77031e) (w 0x8b40c78a770282 0x1bd411681c68283 0x116405341418282 0x7ac44a8890831f))) (q (q (w 0xb3e04580c6846f 0x236a16ac34b1399 0xb661e585650696 0x7221eec8190701) (w 0x58c217460b835a 0x14f40e4416382be 0x4142f685fa8c8f 0x15fc1d78598820b)) (q (w 0x1b6e01a83828bdb 0xa823ddc2a10705 0x138c3f34895806a 0x249e2be859a91ef) (w 0x178e52f85e30be5 0x176a2f9c03f0559 0x2a022edc4ab095e 0x12ac28c866d0922))))))))) (q (q (q (q (q (q (q (q (w 0x263e0a084a90efa 0x94c3b58497031d 0x9fc3a884ad0e82 0x146423482ad055e) (w 0xcdc327803f0636 0x12ac28d83310e5e 0x2a0c3be81410952 0x19b44c787750ebe)) (q (w 0x1df42eb875e8283 0xebc4d141418282 0x1884191433784a6 0x1f9c0f78a628647) (w 0x15fc1cf85988953 0x2bc05a85e4873f 0x16040f6859a8c43 0x1cbe540866c8c9f))) (q (q (w 0x68c37a81d50cd9 0x139c2fd41a38baa 0x1e040d1875e8efb 0x56e0ad87e68347) (w 0x23643c285cf0bb5 0x1d7c3978a530eea 0x8442edc1410346 0x68c53d85da8eeb)) (q (w 0x290c15045db8eea 0x107c12989208eeb 0x1664170850e8f03 0x8dc347498f896e) (w 0x68c2a781550402 0xee4076868e82ab 0x15ac3b584b30b32 0x1fa43a0815500d6)))) (q (q (q (w 0x5042a781ad095a 0x1ae39781a30afa 0x50625584af0c09 0x5043c283eb0d49) (w 0x1bd20aac5db07be 0x5043c281d500d6 0x1ae2ed83df0cda 0x1d7c03581550ea1)) (q (w 0x5061a089ac80d7 0x27c43941558a9e 0x8de09084528347 0x3c403544ab839e) (w 0x14ac227406b8ebe 0x12be26f887f095b 0x14ae0bd817f089d 0x26022edc099018d))) (q (q (w 0x94c3df46058726 0x1a3e3ba83868cdb 0x1722352c38d10ed 0xa1c1bd45c987fa) (w 0x145237ac6210bca 0x1f22397c841096e 0x1d061f383750602 0x1d462a983af132d)) (q (w 0x17da3afc8ff0d29 0x173c50a45f783b6 0x8040ff86870d2a 0x1dae03581ad037e) (w 0x12d23bac1d7014d 0x16042cd44b58ae6 0x1efe2bd887e8f0b 0x1a7a420c9130d51))))) (q (q (q (q (w 0x1d62070c0e101da 0x1a42439c68901da 0x1bea4cbc69512d2 0x1a6437c86ed0b92) (w 0x15f40a082c68b93 0xae24e6c3e107ce 0x1b2a529c48f0662 0x73449581350112)) (q (w 0x285a531c1ad0ffe 0x1ffa53bc25504f6 0x21cc04982010ad6 0x3b433d48738ebe) (w 0x21cc53dc6ed14f3 0x5643f8894690e7 0x1d942e9811d0ec2 0x1edc4ba85eb1256))) (q (q (w 0xee43b185670406 0x3a434383b1076e 0x196c1a08573075a 0x6b43ba86650eba) (w 0x1d824a3c42703ce 0x80c3f087f50f7e 0x206a3dfc7b70eca 0x1d84540c4af11ea)) (q (w 0x298c3ad87bf0ba6 0x1d8c10187b70eca 0x1a1c2b983ad0772 0x79c0d6856b0b56) (w 0x1bb433289470eb2 0x3a433d47bf8eea 0x23c603588f0928f 0x1a22531c13508c5)))) (q (q (q (w 0x220c0e54a8381d2 0x11643df488380d6 0xec41db8a168f7f 0xc0428740818102) (w 0x27644664a8585f2 0x2a1e4b8876313b3 0x6dc3df806f08b2 0x253e2c2894e8f7f)) (q (w 0x16dc1808583058d 0x90c3574a898b72 0xd04129824f14ee 0x74c376424380ee) (w 0x1962357c7bf08b2 0xc0430147bf92e2 0x14bc29485b30bee 0x7642db452992f2))) (q (q (w 0x9ec12f45f78b0a 0x188c31285f90c22 0x86a12fc2e5077e 0x6442fd421b80d6) (w 0xebc30d41918326 0x2a0c3334193876a 0x1d9447f86ec877f 0x1abc0e984590c23)) (q (w 0x242c2b187b08c4b 0x1d8a357c06b0ce2 0x2a0e3b286ed0f6e 0x29da3afc75f0cf5) (w 0x19d2140c24f0502 0x8844a640e581ca 0x29de2a1890c929b 0x2a2e2e585d50ec9)))))) (q (q (q (q (q (w 0x170253bca770b89 0x25d43764a8d8442 0xfac3da4a8f8ec6 0x1bb43db87651523) (w 0x1dd41d686650ec6 0x2a4e22c81d30c4a 0x161c5464a9583ce 0x14fc21d4a978df6)) (q (w 0x20603a80809533 0x2a6e3b189710dd9 0x2a5403781d308b2 0x1bec2e58a96952b) (w 0x46e269811a952f 0x185a0abc06b02ad 0x1ac41a461780d6 0x1ece03587b2906b))) (q (q (w 0x60a0fdc06b03f5 0x1ac485418380d6 0x1e03580069217 0x32005c06b0015) (w 0x1ac2dd400d80d6 0xc76035831c8b77 0x8324d9c06b1365 0x1ac480420d80d6)) (q (w 0x264603589909203 0x1f7250ac06b1429 0x1ac53347dd80d6 0x2546035895094cf) (w 0x1c5a094c06b0251 0x1ac509471780d6 0x218e431888280d7 0x1d6437681ad0ad6)))) (q (q (q (w 0x1940004a1388b2 0x74c50940018cb6 0x23fc3b2406580de 0x199407386529427) (w 0x25a43b04a9d8f6a 0x3a4078868692d3 0x22342d58686953f 0x1d64376856b035a)) (q (w 0x4e40e987750cca 0x4c450a4aa180ca 0x19cc32885cf035a 0x1962098c3bf10e6) (w 0x2a844468131128e 0x18941ef81d30eea 0x1b92032c0650272 0x19454a4131800e))) (q (q (w 0x15ac2d540658272 0xfac3ba8a9c877f 0x19609c862500ca 0x12cc497889d0b41) (w 0x1bb43b289690b57 0x18941ef81d308b2 0x154c032806f0272 0x211c0d5894490e7)) (q (w 0x256c439857d139a 0x15cc2a9834106b6 0x1dd432d81d30c4a 0x1d603a80650272) (w 0x10a404380670a69 0x15f44e688470bd2 0xd041ad825b10e6 0x74c31285730aa6))))) (q (q (q (q (w 0x19409c87750cb6 0x1a1a033c1e700ea 0x21e332807581d2 0x7da0d5c5951289) (w 0x63c04341f78bba 0x4e43ba80670772 0x6fc07f896680cf 0x2562043c0930402)) (q (w 0x1bcc043868d0772 0x1dd42a980670cd6 0x196032813903a6 0x74c22c89f71535) (w 0x2a5c37c406780ca 0x10a61f58a9c810f 0x19c03281391525 0x19e040835e80cb))) (q (q (w 0xb1a040c065014d 0x257c03882590dea 0xd044ea835d06b6 0x290a2cac5730aa6) (w 0x3843af45dd835a 0xd041ae8079036e 0x39c35545e98aa6 0x17a62f48a9c8c4b)) (q (w 0x1aae2e785cd0ec1 0x41c0ff853710a9 0x21ce0d68a15151a 0x1994040889d8b9e) (w 0x3b449e8996928b 0x17742ca875a927b 0xf7c0408945113a 0x16562f483e307d2)))) (q (q (q (w 0x19cc2a983411279 0x24bc07f876a8bd3 0x12cc0f3806f00f2 0x19cc3c587650bd2) (w 0x19ca2cac3df0b2a 0x17a62a986fb141e 0x73433481211125 0x170c2a184dd1486)) (q (w 0x19942e78221151a 0x1bb23b5c5730102 0x1f4426889d81da 0x17a43b581e7127b) (w 0x16561ef83410b2a 0x28022f4c84b0e69 0x16ac355887300ca 0x1d8a2d5c55300de))) (q (q (w 0x79c2d586ab81e2 0x203442e8a9e8b57 0x16541ef85ab0d56 0x1dae07887648b57) (w 0x26022cac5950b56 0x804348439b8736 0x1db4337895500f2 0x110c2d045ab80de)) (q (w 0x43c2b581eb038a 0x25ba221c66712aa 0x1dbc338895500f2 0x1a1c07386749097) (w 0x287c34340e181c2 0x1e407048738eb2 0x1e44394945953a 0x7da439c06f0cca))))))) (q (q (q (q (q (q (w 0x143c4b581790b02 0xb7c39781410b42 0xdec140860f0e06 0x110c059807900e2) (w 0xd6c4af824d002a 0x2042b985530682 0x16ea0bcc06f036e 0x199c0fbc95503fe)) (q (w 0x1e40fb86888887 0x5e42d580ed0886 0xf7c4a283e907c6 0x5e6040887300de) (w 0x1e44aa82010d29 0x7de03786730ee2 0x1bc0fb81791095 0x1eca0bcc0810b2a))) (q (q (w 0x5e40f341f7824a 0x110e076865082f3 0x5e433286590106 0x3400581308b03) (w 0x5e449e85808263 0x42c264843c82f3 0x5e40f34581892e 0xd6c126870682f3)) (q (w 0x15ac4aa88df03d6 0xd043ac8763021e 0x16ae03780f10aa6 0x16ac4068083153d) (w 0x5e62ca81790102 0x125c08584c9087d 0xa601482ac8b2b 0x245a0bcc17903cd)))) (q (q (q (w 0x25340bc45ab8436 0x3b434a417987be 0x1d940f3867300f2 0x834183470382f2) (w 0x1daa106c2030b96 0x297a0bcc70302f2 0x1234514402d805a 0x199403e86ec8e07)) (q (w 0x1cbe2688a648e0f 0x1bda113c227039d 0x1962425c66f00fa 0x213642686510106) (w 0x37e06f80e50d0d 0x1c0a072c49b08ad 0x1c5a439c56b021e 0xee453d48df8436))) (q (q (w 0x23fc04388ff02f2 0x754332408787be 0x1a1c0748087122f 0x55a49ec1790772) (w 0x25320cbc197033a 0x24f649e876307be 0x24f422181d5010d 0x7544a68670928b)) (q (w 0x5e41ef89450772 0x3c449e4087810e 0x253436f4087810e 0x15ac08788548dbf) (w 0x1a540768764927b 0x251604381790772 0x251e0df81071105 0x24dc3b2806b0fe5))))) (q (q (q (q (w 0x7543c583ad0df6 0x251403286e102f2 0x21c3b580870ce6 0x8e40cd8716810f) (w 0x154c50741798442 0x604280008e2f 0x24d443483190805 0x49c0308036928b)) (q (w 0x227647f889c80c3 0x22740f388ff1099 0x196405985c892bf 0x22743af88ff0772) (w 0x1726043895f1192 0x17262e488ff1019 0x14723afc57f0741 0x19a44ec3310936))) (q (q (w 0x154c1a0827b0502 0x29843ac40678762 0x245c2e4427b8eb6 0x172c103823892bf) (w 0x66c54f885d0ec6 0x194369822111be 0xbd242ec5c912be 0x9fc532865f04ce)) (q (w 0x10341fd83f30812 0x1974334817102de 0x4ac0968239151a 0x73c0cd8543036a) (w 0x173c11088df0396 0x172442e808103aa 0x21c2b9834106ea 0x290a0b7c85d01e2)))) (q (q (q (w 0x8640ab42f5836a 0x17260b78764881b 0x19cc46480b30c49 0x21e0b780870b92) (w 0x21e04380f10b91 0x1f0a0b7c25b142d 0x124c2e4ca430a8e 0x1efe3df86708c4b)) (q (w 0x1f0a42ec4b1085d 0x251a4afc6b10926 0x7224a3c1ad0402 0x19d4345821f025a) (w 0x273437a81ad128e 0x1c40378341047e 0x20454e818700f6 0x21c1f585730aa6))) (q (q (w 0x154c31089cc80e3 0x1b3c5288678847f 0x1ec038837b047e 0xfac0408341153a) (w 0x1bc2b980870b26 0x41c0d6888280e3 0xfac070423f837e 0x1c60438071111a)) (q (w 0x1a621bdc5470391 0x19d6376862181ce 0x1c604383eb00e2 0x80c44881251081) (w 0x296444e423f847e 0x220a33cc1a50936 0x1eb4420c1ad126e 0x21c1f580710f5b)))))) (q (q (q (q (q (w 0x21c1f586750102 0x22364ec808680e3 0x1bc3df8a6d047d 0x8fe0408071111a) (w 0x6ac29a844b0841 0x16cc2fb878503b6 0x112c14441ab8afa 0x2dc29482810a6a)) (q (w 0x5fc0178553042e 0xc0411e86030c12 0xd042b983750b66 0x8f418086030356) (w 0xebc1af83750b66 0x23340f388c9076a 0x15cc2a983410afa 0x1eb404041db810e))) (q (q (w 0xa06038823f03b6 0x112e2b382031169 0x19a42d3841f10b9 0x3fc33385dd00d6) (w 0x17544ba8937127a 0x199433885670406 0x2042a9828114da 0x1ae038823f03b6)) (q (w 0x21320b7c16f0ccd 0x1e4c34c423f81da 0x1ac376865901ce 0x1f740a5406b810e) (w 0xa0608786c10932 0x1032294c0f1150d 0x24dc3fc840d843a 0x25c0ed86cb0ec6)))) (q (q (q (w 0x3c4294806f0112 0x1c40358081010e 0x49c024814280e3 0x1ac038880c824f) (w 0x1c612a884480d7 0x76e125895f0c55 0x2842294c4e70b69 0xd7a304ca61113e)) (q (w 0x1c1e0db85530e0e 0x21a06fc3b901bd 0x75432e47859522 0x1eb627385108f27) (w 0xfac07381d50ca5 0x245c03580870f0a 0x19923c2c06b0f0a 0x177c0c947bf81ce))) (q (q (w 0xd7c1ad8077010a 0x2a7c2218664908b 0x181c0d582170166 0x5041d786010c06) (w 0x21140bf85610afa 0xdd401787c90602 0xd042a985730fb2 0x1dc04286b48283)) (q (w 0x22f41ae81f10bee 0x1f24017817f0282 0x23343ec88c906ea 0x15cc2a983410afa) (w 0x2163c2806b010e 0x50609680ed0d15 0x1d20d5c4910b91 0xd041af81f18106))))) (q (q (q (q (w 0x1586078806b0aa6 0x154c1a0823f06bd 0x17262b0806b036e 0x1c1a2fbc1b7047d) (w 0x1ac1a085610b92 0x5042c18a3c8ac3 0x2a620a0c23d04be 0x276c24b84c70ac6)) (q (w 0x130c05b8a9c84bf 0x9fc0a083b100ce 0x8f412a825314de 0x15cc1ba802f05ca) (w 0x2cc32840678682 0x38646480ed01c2 0x2dc263828502dd 0x126c32984570cd2))) (q (q (w 0x1efc2ea81a50356 0x8f4338866f0cbe 0xdd40ea802f04f2 0x19a20a0c3410ae6) (w 0x181c09682170166 0x1614108814d039e 0x16cc2dc817702ba 0xbe41808a850a26)) (q (w 0xec40a08a810512 0xdd4017806701c2 0x21c2b983411192 0x8f4042878500d6) (w 0x19e078856105ca 0x48409688cb0cd1 0x506403862481c3 0x94c0a6c27f04f5)))) (q (q (q (w 0xdd413c80670ac2 0x5be3c283410ae6 0x20ac3f08011023d 0xb1c284890b0bca) (w 0x5241428327024a 0x1640a5875b057a 0x2dc0d281ab0936 0x1ed43b085d30e4e)) (q (w 0x16c454f83b10ec6 0x8f412683ad036e 0x2de017827905ca 0x2a0439386250eb5) (w 0xdd413c816f016e 0x21c2b983411192 0x1584042878500d6 0x9e40a640b780ce))) (q (q (w 0x94c2b9834106ea 0x6942e98238829b 0x2a04485876102df 0x189410f875b1016) (w 0x1d8c39380b30d3e 0xdd413c80850cca 0x15cc0a688c90682 0x1e142b08067016e)) (q (w 0x36c1d04067810e 0x90c0388a890a5e 0x1dc1ad824f14de 0x15cc1ba802f01ee) (w 0x1c61a0855306ba 0x403880eb0d01 0x23241cd8375005e 0x1c5c32d8785010e)))))))) (q (q (q (q (q (q (q (w 0xd74041806f0ae6 0x1ac03383410aa6 0x1ac0f881e68003 0x1c61938508805f) (w 0x60338001005d 0x1c5c0f385f70cc9 0x41a0806b00ce 0xb8415440018102)) (q (w 0x4b42278772805f 0x19e25284a30242 0x14d403381a70399 0x154c2528341094e) (w 0x15cc00080650db2 0x73c0c5889e8003 0x4b43128a4314b6 0xcac13382ba80cb))) (q (q (w 0x1ae0d6886280cf 0x72203bca710f65 0x6b403b408191fa 0x21653e814880ef) (w 0x21e11c898d0a31 0x219205bc2a30579 0x13ec28d40db8216 0x3de2e889da81d7)) (q (w 0x53626384970879 0x106a0bbc85b10d9 0xb2416682eb080e 0x1eb20f3c7150b4a) (w 0x9435e41f192ba 0x55a10bc441087a 0x70c0df81af020e 0x90e25b84b8835f)))) (q (q (q (w 0x85a13dc3a307b1 0x21210bc95511ba 0x6cc2228315032e 0xa260968a430356) (w 0x91a15ec27f0155 0x8bc3cb42e19136 0xc5453e422f8fba 0x101e196851e8737)) (q (w 0x2822227c3b90ca1 0x73454688e5024a 0x73a25cc53d0a6e 0x8bc0a444c38316) (w 0x13342068238845f 0x1c0c333452f834a 0x15dc3c6456184a6 0x16ce2bb8a808b0b))) (q (q (w 0x40620f8101085d 0x24d22e4c8a10435 0x17de2c385bf0632 0x1412226c5790899) (w 0x133410d46078312 0x1ad6103811e8c4b 0x2974139820705d9 0x122421d843d004e)) (q (w 0x9e2118563098e 0x158c21d826512a5 0x10ec08d84408913 0x8be096822e8237) (w 0x146208dc5630235 0x240427885c70c4a 0x108c26384888b8f 0x189602c88268913))))) (q (q (q (q (w 0x464139c2ed04e5 0x162427989508d7b 0x81c0cf88c30a32 0x10f421d826514ba) (w 0x19bc2b18423098e 0x195c24084850cce 0x242c29746d988d2 0x199422b889d09ea)) (q (w 0x65411c4707834a 0x16c438bc609081a 0x1e360da81c88f0b 0x1f74094881d081a) (w 0x108c06d878503fa 0x1c1c337847b0cce 0x19a432f86d908d2 0x1f4a36cc001036e))) (q (q (w 0x1abc48583a30e5e 0x24d428b85f709fe 0x199c2b188a10436 0x19cc2e3866f08f6) (w 0x11a42c986690db2 0xc9c28f46af8002 0x16244d9826512a2 0x1c2a36cc43d0876)) (q (w 0x1d62383c6cd004e 0x29a385c6d30902 0x1224385472f83a6 0x122623480e901e2) (w 0xa223c2c8e713c9 0x1eb6096814900b2 0x1e5a3ecc1a506e6 0x5243cbc7dd045a)))) (q (q (q (w 0x19240ec12d100f 0x3c4393482b8b62 0x1cbc3ec882b108b 0x20ae00084690d5e) (w 0x1b6242dc7dd0291 0x158c46188fb0a7e 0x3c43ad46d9898e 0x20ae357882b10bb)) (q (w 0x1b642e389850ee1 0x1e22383c4690e0e 0x46a431c6e1090a 0x2c0068007048a) (w 0x172449a85f70746 0x218c3d887d305e2 0x1c1c3c285630846 0x131c3b842f188d2))) (q (q (w 0x1b8427a84810a32 0x11a44d985c71216 0x13fc28b470783fa 0x218c2e4890b0a2f) (w 0xbc617887070f0a 0x1c1e3b0847b0eb1 0xe8c4a2486381e2 0x158c2e487b1126a)) (q (w 0x219607887608b93 0x172607180f10b91 0x1f641b988630ed6 0x13fc23047d988d2) (w 0x47c02c84230e6a 0x4a452a81450292 0x81c0fe890b0fba 0x11a41ab82f10fb2)))))) (q (q (q (q (q (w 0x26cc3f747d9836e 0x131c46181fd1216 0x11a427c84850eee 0x1f6442e47ef8b0e) (w 0x1abe00086af1056 0x195c36c84810ccd 0x1b1a3ecc4690cbe 0x1c9a415c6ef0902)) (q (w 0x1f641ab80f10912 0x121433744898002 0x121436347d98cae 0x1214500486d8dee) (w 0x424487d910ca 0x26cc27a85188913 0x20ac436890b098e 0x11a424481fd0406))) (q (q (w 0x1962244c6af0002 0xf0c3fa47d9901a 0x13d40ab8a650b16 0x132c44e882909e6) (w 0x69432f86650662 0x11a41b987d90f5a 0x12240d286af0002 0x1f7409481448997)) (q (w 0x108c360810f01b6 0x13cc431880289e7 0x1abc26584690fb2 0x19a2244c0010912) (w 0x122624484cb90ba 0x1b8436c84810ee1 0x120623485c70e6a 0x1abe3bd87ef0dad)))) (q (q (q (w 0x10f421d82030d79 0x158c21184c7004e 0x11a445f86dd0daa 0x444139843a804f) (w 0x158c211814d098e 0x5343d68666829b 0x11a41b98357034a 0x108c06d871684e7)) (q (w 0x16c42348273114e 0x171c0a688a284e7 0x17243c4443b88d2 0x9cc21d88a70cde) (w 0xce2139c37306ae 0x3c407782e9061e 0x131c3f0851f0a32 0x29a43348767034a))) (q (q (w 0x11fc013846904e6 0xd5c15284870906 0x10ee206861684e7 0x62426145c9840e) (w 0x69448584c70a32 0x9cc2e48a690ece 0x121c241847f004e 0x11a41ab8489054a)) (q (w 0x174c3b042738002 0x121436944898baa 0x1dda261c5d50912 0x22e4c6d7090a) (w 0x1c0a261c2730986 0x19235ec26d0222 0x197c13985d30b96 0x16411747038986))))) (q (q (q (q (w 0x10ea117c469114e 0x11a438bc42301b6 0x9cc38185d3045e 0x17543ad80010986) (w 0x1c5c36e422f84e6 0x121c2418a69114e 0x9cc2e9822f054a 0x199a117c00108d2)) (q (w 0x9ce32f866f0db2 0x1b3436e86d90da9 0x254c174851e8987 0x1d642b184c70fc2) (w 0xd5c0d280e901e2 0x130c432800108d2 0x1224000846904e6 0x423c847308da))) (q (q (w 0x115c3324273845e 0x19bc33387dd098e 0x4234865f0cae 0x1b5451986d28e07) (w 0x131c3ac46cd8d9a 0x216c0c4889d0a32 0x26cc366884500b2 0x216a366c00108d2)) (q (w 0x1cc436e8059024a 0x11a40fe890b0d9a 0x9cc0fe87030002 0x4236847308f2) (w 0x42398489045e 0x11dc00041fd845e 0x7a20fec22f03fa 0x6140f141e98b16)))) (q (q (q (w 0x78e20681c8830b 0x6b4096822f926e 0x81c10d851684e7 0x125436c44899216) (w 0x1b3649b840c8a2f 0x18aa178c2f10d5d 0x1b6600680070016 0x1bb40d2852f08ad)) (q (w 0x75436386e70dee 0x1c0e0eb800108d2 0x69438bc6cd0471 0x1a9a381c7030eea) (w 0x1c0c3b080e714da 0x2bc00885d88e07 0x232408d82e5016a 0x108c3fd824d06ba))) (q (q (w 0x1b1c36a85c900fa 0x11a42a983410d92 0x19437840118002 0x16c400881d50dce) (w 0x423d84730a16 0x6b408a88828023 0x11a436a85c90846 0x1f6139876680cb)) (q (w 0x142c0088065127a 0x1c0c000847b08e6 0x11b4357401183ae 0x2be23484c30902) (w 0x75437885c70df5 0x2d6000846908da 0x4563b885170e69 0x69438b80b502f2))))))) (q (q (q (q (q (q (w 0x1e22057c001015e 0x2bc36e80b582f2 0x12060ea86fa815f 0x11cc1ab82f102f2) (w 0x1dea178c001015e 0x5e4234885309e6 0x11cc28582f100ca 0x4400080af08f6)) (q (w 0x27cc369401183ae 0x104c34f40af87d6 0x8e41be851f043e 0x11a405781a50a5e) (w 0x441f581d70002 0x1d8407386a6815f 0x2be00883eb015e 0xbc63ac80e70d41))) (q (q (w 0x441f581d50ce9 0x19449e82f08987 0x142c239847b0986 0xfac0eb8001015e) (w 0x1b7c37040af8022 0x441ef81d70b26 0x1d92008c1fd015e 0x5e4297873508ae)) (q (w 0x11a423d80b5034a 0x440fe80af0002 0x8e40ca8608816b 0xc1c0bc88530ef6) (w 0x5e408a87888987 0x1dec3048770822b 0x11cc2618179043a 0x405a81150a16)))) (q (q (q (w 0x4600881fd015e 0x242c053840d1015 0x7f400881d7040e 0x2be0eb86d28023) (w 0x87414b878d048d 0x1af43048a61025a 0x1bdc23985630de2 0x40ea86e71076)) (q (w 0x17542e981fd015e 0x1e1205ac0110b96 0x4213891d04e6 0x45605a80110ba6) (w 0x19636e847300c9 0x130e3b684730ecd 0x454032893d04e6 0x40fe80b503ae))) (q (q (w 0x2d410180110ba6 0x146427a890a8023 0x1bc43d581a5029a 0x11a42c989250dee) (w 0x11dc013806583aa 0x4243848308fe 0x4415281fd06ae 0x6142808084816b)) (q (w 0x1f0c3048a11025a 0x11a436e8423010b 0x121c2418a69114e 0xdcc05a85d30002) (w 0x2d62d88011054a 0x85a08ac8fb1365 0x9c03e814d821e 0x80c2b382a506ae))))) (q (q (q (q (w 0x11a423f8483090e 0x1b7203ec00108ee 0x1f42e988a7029a 0x4243848308d2) (w 0xd5c05a85670406 0x7f203ec011054a 0x11fc013847700ca 0x121c2c9807d12f6)) (q (w 0x400882a50906 0x8343b6406586ae 0x159c101814d0ee2 0x11a44bd802700ca) (w 0x4243848308fe 0xd5c00882a500fa 0x77c0e440118b26 0x20fa013c19703c2))) (q (q (w 0x13340ab406584ca 0x162c4cc837d00fb 0x21a205ac5a90a7e 0xf5c2d2414d8a0a) (w 0xbac38a418589a2 0x5362fb814c83bf 0x23da0efc1df0b49 0xe3c21841e189c2)) (q (w 0x8361c482d883fb 0x1f2210bc38d059d 0x153c42342658ade 0x6162b18184859f) (w 0x25f2120c2410689 0x156c43c42d98af2 0xcde2ae8336868b 0xac21ebc5571159)))) (q (q (q (w 0x15644d642b18ada 0x8f611e860e8863 0x14ba121c4a10485 0x123427944878ba6) (w 0x12be2ba84ae89e7 0x4020f0c4a303c1 0x172c0bc410188e2 0xa26248828882f3)) (q (w 0xb9a238c5790de9 0x11bc16c42e792ce 0x4062af810085b3 0x169a102c2530409) (w 0x162c03e450182da 0x74203ec5a906fa 0xc44283452f8a86 0xdc03082c108ca))) (q (q (w 0x1a030c297025e 0x197a097c32b064a 0x1354003450790c2 0x1b5423686d689ab) (w 0x11e43ad44f989f2 0x11e436e45638da6 0x151c0e545a588e6 0x176614b82468b8f)) (q (w 0x183e3b8846d0ef5 0x1a9e377846d0de1 0xdd2357c7d70eb5 0x11b439544498892) (w 0x11dc3b346bd88fe 0x130a35ec6bd0e52 0x14e42d444c3923a 0x62c30445398a7e)))))) (q (q (q (q (q (w 0x1bdc23986f08c13 0x1cc4239872a8d93 0x1b5e02186c68dab 0xf56047834f07a9) (w 0x1ec22fbc2210bed 0x13d428e46dd8912 0x123c05a890b0466 0x13d62ea83cb0662)) (q (w 0x15942c387130f41 0xf141e88a648a3b 0x5b408f46df8bee 0xb0a37ac14514aa) (w 0x121c28f47038656 0x13d41444713834a 0x1f0c3ce889e89eb 0x16a429c854308c2))) (q (q (w 0x4444354539825a 0x182450847178846 0x1a6450686448c13 0x1b9c37680e701e6) (w 0x202a3bac49303aa 0x14e43c6c90b0456 0x1f941e584f50dba 0xdcc2ea81d50dd2)) (q (w 0x12240bc45398022 0x12260ea86ec82f3 0x14e648a87750a72 0x186249804d00c1) (w 0x1374108837b08cd 0xddc30c879904f2 0x22a4526461986f2 0xfac2dc879909ba)))) (q (q (q (w 0x73432982110a8e 0x5e43398913039e 0x5e648a8539025a 0x15041a78a070149) (w 0xe541e588f906d2 0x1b9229cc2690baa 0x9e41554775811e 0x1eae241850e8f3b)) (q (w 0x14ba3e1c3951445 0x1f5e2bd8577130e 0x284413c84dd0f99 0x9123e6c57714c2) (w 0x9c4137800b001a 0x19d61f5867484df 0x39c34c80b30c31 0x1bb433a812d0aee))) (q (q (w 0x100a30cc1d5122a 0x1b72201c2c9059a 0x443f286e90796 0x1bb40ea86190df6) (w 0x19d63df861983aa 0x145428984bb0ef9 0x64630d8191063e 0x2e62ef80b90e3d)) (q (w 0x4b43e687d70e29 0x186c0c882dd0cae 0x19842b2866b0cb6 0x19bc18484830022) (w 0x17ec0ac86168323 0x12d42db84e70422 0x1cc05c81910b06 0x1754076865100fe))))) (q (q (q (q (w 0x19ac32d8179129e 0x19841e586590aee 0x186433783eb0022 0x1f0c2ea837080e7) (w 0x1bc039865f072a 0x186433083cb02f2 0x159427a40738022 0x4433083730e5e)) (q (w 0x1964339865300e6 0x186433286750c32 0x172c36f86dc80e7 0x4433080730aca) (w 0x22ac1ba40738c32 0xfac03fc7990b72 0x151c108821f0d3e 0x1b2a05cc1cd039e))) (q (q (w 0x79a045c08b0132 0x73c2a186090baa 0xe5c1e585651486 0xdcc0bcc18f025a) (w 0x2e43b2419180e6 0x15cc0c8872f025a 0x2e40bc86ec8173 0x1eb205cc07306e6)) (q (w 0x124409680b5004e 0x63c2e883cb0aca 0x2d62ff84ec804f 0x5e624881a50f59) (w 0x2e403983730e5e 0x64401386ec8323 0x9e03983730172 0x242c2d1823301d5)))) (q (q (q (w 0x147c266840c81d7 0xf1438a41918472 0x25341108403128a 0xd9a0f3c5870aca) (w 0xb762b283c5069a 0x536112880b0299 0x20b2112c51d11bd 0x754339437180b2)) (q (w 0x12ee08381c08807 0x2c12480a506dd 0x1344137800d000e 0x1ad42d344ed8aca) (w 0x13d637a814514aa 0x276c12f858904dd 0x1d64080875a84bf 0xd9a080c6ed0da6))) (q (q (w 0x242c03e45158a82 0x168e2b2807d81fa 0xc1c0c6831101d5 0x53c0d28125081a) (w 0xf441e285f109f6 0x13ee45888ba81d7 0x69424d83270321 0x64427d87268323)) (q (w 0x5e42d3875b0a86 0x242c2b28373090e 0xf142f8875901d6 0xf442f840eb87a2) (w 0x28d40ab4179878a 0x14fc2c580db032e 0x146a06dc497098e 0xb6432f4191865e)))))))))) (q (q (q (q (w 0x36c12f41978cd2 0x1edc258810081b7 0x1d942b286dd0f42 0x13ee1cc894a8203) (w 0x86c080814d1289 0x1c5436e851d059a 0x1d942c3856506e6 0x5e43978a828203)) (q (w 0x14763b285f70b26 0x159416e80c306dd 0x3141b545b7869a 0x10e4093814b0116) (w 0x75433285b7086a 0x242c2f88195069a 0x2a0c3d087b109a2 0x1d942b2859302f2))) (q (q (w 0x17dc3b241278a3a 0x8961e58224886b 0x23c221cca690da9 0x1bec268c7f5126e) (w 0x43c2a181c08a3b 0x170a2dbc2030fea 0x135c20b45d18a0a 0x1c542a182030976)) (q (w 0x146a20bc5650796 0x28b452046578a12 0xf2c2b2826f09da 0x614005824889db) (w 0x29041ea81a30a82 0x6161e5826f09da 0x1bb20d1c1d70cc9 0x75c3978665149e)))) (q (q (w 0x38c0f343d58da6 0x19d60c481ce89db 0x161643f852d0b09 0x1ad6134839906cd) (w 0x14562b285150b51 0x271a369c121095d 0x26c03546d58732 0x138414287ae80d7)) (q (w 0x1b764bc878289c3 0x119236fc09506d1 0xe640634465826a 0x1c7e2e98a208e2b) (w 0xe6402c84990585 0x77d84d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,16979255381),(12,792726454290980997),(16,792726454291046533),(19,9372085527158065627223),(20,3837283095438648598535),(22,727944410248868925175312482327),(23,3837341644433029382212),(48,628946084029518707484823642247),(50,76473561146694288360972489),(51,68010047270111171421732997),(53,134154714259609),(56,76775681952659249403863214),(57,1139537711398584407),(58,15033638940),(59,12685058217),(62,9445872510601608790185),(63,571996608583544968053508464702),(64,6567788557606121562143),(66,5152326320672602235073673196798121),(67,5192893616968946675109815739433078),(69,1008923424788226182),(83,1376296),(84,954862087519273109),(85,572019281996062790),(87,15033761817),(90,277332120402588641210264829996),(91,4706088545150464936051577227116678),(92,76776124679021168084549719),(93,8560329705974398263431),(102,117108659953811),(109,633901773933556344464890044585),(111,689119468706242590),(112,6235751681621865832472),(114,77380144848953015792959657),(117,42540427911503047777947168596741529687),(123,9335178533710396661980),(124,968391031363379333),(125,1148541614467629209),(126,1433769),(128,5192923328738667932052234429251671),(130,262460819671553603842240454660),(138,9445872508951535780017),(139,8707908163811694452869),(141,626467786025566774630070681732),(145,32038674249289998237229062),(147,77380587539285038480343166),(148,1040433780048076967),(151,1013429776953188485),(152,981897982156111924),(160,127007083274372),(166,77380661434356521609011359),(170,563017029469773901),(171,12483674284),(173,2150158270771006118243477641109550),(176,307042983687519092713074475045),(177,4280113054993776877613),(179,1008923426667438233),(183,1139543209628106921),(186,508963937866604583),(187,309520072839564499570345607236),(188,1139533865859850446),(192,140750106255527),(193,105015844151461),(194,42540427881791579919349884147113296024),(195,562997787881611289),(199,1843368),(200,77380144857966263972503728),(201,119688268305299409180672066),(203,69520614010078284644802584),(208,77380587593332631719485585),(209,15033630761),(213,132506654916777),(215,9002857884217687482516),(222,1004367593928802326),(223,103366241058964),(227,1556661),(237,59848063728020279710761032),(239,633901773896676373164203933905),(240,279808000370424893023302664236),(241,11946786982),(243,5192928284428276727195245473341598),(244,1139515171947372698),(248,38387896309805347112812591),(251,103915996913831),(253,12685000861),(254,1040455223679312073),(258,454910297112125460),(260,1153060608667312285),(261,4612140928723895689241),(262,1139534415213011077),(263,1135011022027219100),(267,968391028141875336),(269,17114325164),(274,9445881522747592057001),(275,11745411231),(276,17114218655),(279,1139510223473811622),(283,6161744005855139651654),(285,80273342496835),(286,262473514794756239832910438404),(287,1013408882406105109),(288,32039670540121858879045636),(289,309519165997544756919495245870),(290,108311694327940),(291,109411205955716),(292,116008275722372),(293,124804368744580),(296,4612154448320548937801),(302,11953868506667541897220),(303,633901773564567414846898421929),(304,11953940565911115702276),(306,69827377872990),(311,1031444175731146949),(313,139103724544169),(314,1026932878649892996),(315,1026937276964839556),(317,8265145769249046364316),(320,1031434827734524040),(324,1085494518152233129),(325,12027736550504854511622),(335,963883583378350214),(336,1035941177416278150),(337,1035945575865442438),(344,66498779337646440900370566),(350,4685981958111746515017),(355,15053020595190753755202),(357,112709740839044),(359,69827377856604),(360,113809252466820),(362,1139534415213011140),(363,120406322233476),(364,495452590638293065),(365,125359158239381),(366,1139531116745236676),(368,109413353537668),(371,157909795706376601273423300837851877720100),(374,1153060606586691772),(376,15301640222),(378,15503532179),(385,38387453479846891496267846),(387,1153054008510218409),(388,572019280922140745),(398,140204713058485),(401,277330608654923736974124138512),(411,563005484866117705),(418,563017031214342189),(432,50583239688212),(436,990910679573102740),(440,1085478022457639065),(443,51682885550102),(445,15235268774),(446,1153060608667254972),(461,1076477972109123721),(463,563013732344258651),(466,9003029042996780351666),(479,1031423832416821401),(490,139103255044264),(491,4612194982366663966756),(494,122060287959206),(513,139648178307125),(515,77380144848956864352297136),(517,123709488251078),(518,1564844),(519,9335178535359395651772),(523,5192923328738667936551985162395817),(528,222108194734179),(530,15436906723),(532,69825364418584),(536,563017029335531597),(538,1153060607861842046),(539,959366238378991749),(540,131956832010345),(541,1892524),(543,1062977070777794724),(545,123705258901528),(546,1071984270166614182),(548,35667407328750516205969490),(549,1153060607593193620),(550,4058752127208774099017),(551,5756068766866458976280),(555,77380144848956865694474416),(556,1843241),(557,4280153591239049781284),(562,1071984270166769799),(565,563007134804648013),(568,1012666085185398941849200246788),(574,4169419070955336572998),(576,139650057355289),(579,1139543212782223529),(580,15033860121),(581,1071983720276877513),(596,170158797617900329604000243328580049027116),(597,7010294233245779025990),(598,4538430527368699109414),(599,4685981958661636603942),(602,69826371084375),(604,9445881518350552318121),(605,9002857884217955950761),(608,13429734148748914294828),(609,131956832239721),(610,20605326119329653072614739004164243522),(613,15435874328),(616,1153060607593193641),(618,9335119974269313196165),(619,1080994217999302828),(620,1135039063399170220),(621,1135037413527748780),(624,35667481111223211886567503),(626,38387896309805347112812623),(629,314470321470415540720478142508),(630,5192928284428276727195245473341593),(631,13503584177088541343783),(633,1139537714687156393),(634,42540427933790804483541884296897044646),(636,126459139391593),(637,9335011883480142913689),(640,77380587633871624093409445),(642,1080995317645164718),(643,7379400274594278998037),(644,1144045712428351662),(650,77380587498748243787415740),(651,9445872508951535886524),(654,77380624540857374979637300),(657,68725651431484),(659,572019281391935567),(660,4686022498755535159343),(661,4353900032388126728239),(663,16845881510),(668,5132053813682349049980728527487108),(677,117110136447129),(678,69827377872958),(688,40546139593381956226398483050922549272),(689,126458870956137),(704,9003096601389706879145),(706,4685981958111276752969),(712,1144052860663316666),(714,1085493417432424617),(721,9445872508950932005033),(722,131952670482535),(725,1153061708514443436),(726,9335178535356911689821),(727,9408812373322977894601),(729,4685981958661636603991),(731,77380587606841782139527337),(732,69826371108926),(733,140203907596460),(734,77380661420845722727334094),(739,1859774),(740,1080990365681262694),(744,633902377990588238712735776942),(748,1040442028197036164),(749,972894627769155717),(750,15503630505),(751,1787965337157812228),(752,563017029335293981),(753,19608222563471558257265569583452962820),(754,1842008532686258180),(755,4280131071041755308100),(756,76774168810667520975085650),(757,77380587534779238151790760),(758,563013732344225877),(760,123159933731020),(761,3837283095438648614929),(762,3350823),(763,140754603188431),(764,14352044320389790793794),(765,1783483730447679532),(766,1819512527466643500),(767,1842030525603495980),(768,14499618272979467206722),(769,14942340130748496445506),(770,968384432145899668),(771,1080995317645164711),(772,9372026980363983642793),(773,12752167078),(775,1144040764491153513),(776,15033417780),(777,3318085),(778,3252551),(779,15503704236),(780,9335092931777203462169),(781,14610298737421724516418),(782,80273342496875),(783,756685010740740136),(784,123707138146334),(786,8560194573243746951321),(787,12950091770787864870978),(788,1026900988382969956),(789,900800198816596040),(790,954843394345042004),(791,1040453574143418569),(792,157909629654286698483545790378371950616637),(794,14462814868921438027822),(795,1134987379439861884),(797,1143994578694602878),(798,1080944183911415920),(799,963850593599782998),(803,16443228326),(807,563013732343963701),(810,140750240481341),(811,5192925804921273132636621099106478),(813,548888),(814,684627416702812184),(822,35062686146501874832449572),(826,16040575151),(827,1098994319703179412),(828,42540184495352216104079571086688682153),(831,572019281996062758),(839,549710364954073490817711153286),(843,860257356205703278),(845,711649014467035166),(850,122060220833945),(851,1035953270701236276),(853,16912687228),(854,1031442526463664276),(855,126459139850345),(856,1035908187637710950),(857,815235655193903188),(858,73752924596187168736092313),(859,4021858626415561875526),(860,17114833134),(861,8560104498502420471974),(862,126459139653737),(863,7969952817076222886035),(864,125906632220841),(865,959377232891158676),(866,8560081978854747472005),(868,1080990366486569012),(869,123155101302916),(870,139101040189609),(871,7516889155),(873,6161784539901053427806),(874,8449568167941815607444),(875,6641584511408501104649),(876,981897982156275784),(877,972895731106242695),(878,139645896450142),(879,8117540287062857719961),(882,810728206269186100),(890,71637415128336662732808358),(895,77380587593325485431103688),(897,70125999545371894375547016),(899,131956697989225),(901,125359359328361),(903,563017031214735420),(905,77380587593332631719608489),(906,959377231817375880),(907,8560329707623531487365),(909,8486403092793753395252),(911,9335137998565172445353),(912,8855473082259450224692),(914,119307279974472),(919,1376309),(928,4686036009552672604239),(936,68725584339004),(943,4612109407376003186714),(949,17046904958),(954,64381941429492603098791988),(958,8449568166842304110745),(960,4612194981816908292169),(962,131956697530473),(966,16980091049),(967,846776247090651269),(968,572025880072405054),(969,684627416702812213),(970,4612208495363965493316),(971,11879653542),(973,463922444504735766),(974,896273505350877192),(975,56631627399206),(977,1040457422434017449),(978,572025879938170940),(979,123709488226505),(980,7969952822025367494789),(981,508967238280806473),(983,4353927054535982620742),(985,12685058222),(986,1253406),(987,140204712886453),(988,119307279958088),(989,69521204589670402503540870),(990,17114120351),(992,73753182891143743537709225),(993,8449622216635707891860),(994,1144046262788145343),(995,1040450275608510665),(996,572025880072536158),(997,633902075796053850299794063534),(999,73752777004220180550230217),(1000,572025880072536126),(1001,9445881522748867313852),(1002,999917878962102407),(1004,12080021528),(1005,689132662241525788),(1006,12483698857),(1007,8117540287063462060180),(1008,9445872508951536042172),(1009,1153060608666992819),(1011,262470492037476332793191841836),(1012,11946762375),(1013,1098995419684708499),(1014,968384434159108228),(1016,1458239),(1017,1139548159779504309),(1018,1153060609606779061),(1019,990910129817165977),(1020,12752068743),(1022,1556627),(1023,134153036538004),(1024,1040449725517078681),(1025,1080989265095893016),(1026,76775054659769705579135131),(1027,127554691580040),(1028,1071984270166769833),(1029,12752117929),(1030,12080848948),(1031,14228332628),(1032,14362550358),(1033,1085495064887853192),(1034,4280113056093489889316),(1035,1153060607593250925),(1036,1728678),(1037,572019281996005438),(1038,127558852354184),(1039,8892402627797768077488),(1040,103366240837765),(1041,1153060608667254963),(1042,68726255427661),(1043,1044934630963486856),(1047,7969952819276588228756),(1048,8560320698775009566884),(1049,3726656680789190877209),(1050,623995533130310267332200071364),(1051,76171182140357687318487176),(1052,140204511600855),(1053,1080989266974941236),(1054,309520072839564499570345345060),(1056,16980025513),(1057,1126034062429536443),(1060,140204578291884),(1061,8855247886883912065045),(1062,810733705034899477),(1063,8412616116498780954676),(1064,4612235521359776161861),(1066,134153036538020),(1067,860257356004376686),(1068,1099004215777730733),(1071,6678284360167790911561),(1075,9371954918371362455710),(1077,8560320698775009263749),(1079,563017031214735452),(1080,563013731270230067),(1081,1040457421158785193),(1082,1126034062429560979),(1083,122060287959253),(1085,9445818464106941358256),(1086,4685936913317500280857),(1088,623994321104915166432152141844),(1089,1458348),(1090,77077544414117043620905126),(1091,8302007728900404797638),(1092,1013430327178879174),(1093,118761685827731),(1095,1013431976781865170),(1097,4353927054535982620710),(1098,1035941177416278183),(1099,572025877857533981),(1100,9003038032051945513128),(1102,77380144857960215047700649),(1103,1144046262788087982),(1106,1031445275377049801),(1111,1031441426146336915),(1112,1458215),(1113,4169432575156343152648),(1115,633901771608996313068376571972),(1116,127006345150639),(1117,463926292795432998),(1118,69827377725500),(1119,126457260343401),(1120,1482927),(1121,9445872513900143747260),(1122,1040449724912705683),(1123,562996688168656916),(1125,60480052568102),(1126,69827377741886),(1127,572025877991768095),(1128,1482918),(1129,123709958054101),(1130,7969952822025031950489),(1131,122604070346814),(1132,572025879736934494),(1133,9003002018649834406021),(1135,17114169513),(1136,968391031027835033),(1137,77380144857962415681773744),(1138,140754603122926),(1140,15503605895),(1141,35667370430758768689618982),(1142,1153061709118161007),(1143,9002898420463094104198),(1144,139105066721452),(1145,1148541614534877394),(1146,516135),(1148,8449622216635707965641),(1150,860257356205449247),(1151,2089141),(1152,140203907670193),(1153,8117540287063193264261),(1154,8892362086054467592393),(1155,8855337958878606925848),(1156,9335065929974743187604),(1157,16980091054),(1158,2089138),(1159,6641539505101927538740),(1160,1153061708312854694),(1161,1360031),(1162,12080971928),(1163,15033630773),(1164,463922444504809545),(1165,1135039062794535017),(1167,116009819324548),(1168,563012082607079492),(1169,77380144799411771899838671),(1170,1026930678283706420),(1171,572025879938302012),(1172,332152148205239737023341769194789487059014),(1173,1098981675319574661),(1174,14315051745353585434628),(1175,4612172464368527310884),(1176,56826191711672146827321412),(1177,1080994217999442085),(1179,139100369035433),(1180,138003206561990),(1181,968373436022988947),(1182,125906699329705),(1183,490942942623146004),(1184,1458335),(1185,1482911),(1188,65289669037080275546341511),(1191,572022030170808351),(1193,5192923329947888899567644306800796),(1195,572025879736918076),(1196,68727262240860),(1197,563013731270221853),(1198,572024230804594735),(1200,1148557009576886460),(1201,463918595274121235),(1202,122060220833993),(1206,77380661380308928101482672),(1208,16980025492),(1209,4280131071041889673284),(1210,16980025508),(1211,140754602655920),(1212,69826908086366),(1215,9003002018100078477460),(1217,1026940575633997924),(1220,522476387627212868),(1221,5111771402567281864138860839272596),(1223,37783433390990833404936269),(1224,8043748802220925706372),(1225,959376134184804486),(1226,2271899778577775274351287710793772),(1229,981902380337037398),(1230,140750106263727),(1231,140750106263711),(1232,972895731106521223),(1233,522468140417458244),(1234,3837377671030823256069),(1235,14295670941),(1236,549710667369599468961901895718),(1237,604183655912936430039030988932),(1239,117110136447109),(1240,9408965499558397796542),(1241,16174760113),(1242,1130537659036631188),(1243,1040450275608510599),(1244,959366236432547868),(1245,1080983771162443888),(1246,531479188164239382),(1247,16443564201),(1248,70125667467949770584162437),(1249,8560262142083443769477),(1250,73752444949314404689027219),(1252,9445881521099398168751),(1253,14646949005897947717636),(1255,4353900032388126875727),(1256,104465551450281),(1257,1148538315999994054),(1259,1013428677844287695),(1262,38388006990269789101678662),(1263,314474553264290112320951738441),(1264,972875386315767943),(1265,1728702),(1267,118761685827750),(1268,7785431306752970793092),(1269,1035950523265114246),(1270,8486475169637500256390),(1271,572017631654305817),(1272,2576128491667288936085707345477676),(1274,73752887527039391577047172),(1276,130857454854310),(1277,959370086871089300),(1278,103912372674652),(1279,2056382),(1281,572025878461734974),(1282,118761685950662),(1285,1139528917520589001),(1288,130857387729065),(1289,15033868414),(1292,118761685926095),(1293,138003609223383),(1294,572025879736934462),(1298,8449599694788474871961),(1299,604171565363247490315808981016),(1301,1153061706366836926),(1303,122060489294039),(1304,122060287959187),(1307,534855084371945943980223701127),(1308,140204712927447),(1309,1360019),(1311,2089126),(1312,9335065929974743187652),(1313,15503605929),(1314,959366238378950809),(1315,118760477499525),(1316,118761685328007),(1317,9371954918370355814558),(1319,139102516584601),(1321,72846304040972138493558980),(1322,1044931881915957381),(1323,17047535735),(1324,591805464962424588981524570308),(1328,127008962560169),(1329,1044962122311188615),(1330,981897982155882520),(1331,1013429776953188487),(1333,572004986935042073),(1336,11946811561),(1337,990909029500002437),(1338,66498890031625530464845957),(1339,140203706269886),(1340,123707138146332),(1343,134705074331846),(1349,17249050750),(1350,140754603163870),(1351,123156309180468),(1352,84121163128919),(1357,123155235438644),(1358,245784),(1359,1253404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755306,get4 s2755306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6625182d90ee5 0x22ec300817d0c69 0x98216cc79905b2 0x4e15682a90026) (w 0x18f2032c54500c9 0x114a130c04d00aa 0x1b340b7463584f2 0x1264418416f8406)) (q (w 0x1e8608789748f33 0x22bc13485d9057d 0x176638b839900b2 0x1eb633484730cdd) (w 0xa8c005806509f5 0x1df416e82bf0616 0x9a42b2839900b2 0x130c21c87ad00cb))) (q (q (w 0xf4419c42dd88d2 0x3bc28c830f04be 0x131c0d285d30e3e 0xc3e003824884bf) (w 0xce637884770dcd 0x1862263c059100d 0xf52139c0bd04e6 0xe6436f44fb831e)) (q (w 0x12ae10f84aa8c33 0x1c84310c9ef0c41 0xcc15c46df8df6 0x3ac2d1471f8586) (w 0x135c3e940eb8ba6 0xf4427a819b0466 0x2a2c3b281010b0e 0x1c9c45d82bd0242)))) (q (q (q (w 0x1d6427d8565093a 0x1fe404544d78ec2 0xfac40d80c70422 0x40427ac0e30d3e) (w 0x2a2a2c3c0eb0ec2 0x3ac3b0858709ea 0xb9a27ac39900b2 0xa1c0bd81230206)) (q (w 0x224c25a881b129e 0x15cc26f83eb0156 0x2742091c41f0aa2 0x5ee2a4890b0456) (w 0xa4401b83110575 0x1b0c1b2808b0256 0x13d40bc839900b2 0x19940b380eb09ae))) (q (q (w 0xf2c2d1403789f6 0xa1e01b84fb0ba6 0x48a148c0f1006d 0x196c09c857309c2) (w 0x2a7433786670cd6 0x48e2ea82250ce6 0x105c10182630a29 0xe54091865905cf)) (q (w 0x89433984df032e 0xa44333866f0baa 0xdc1e582870986 0x5bc244403789f6) (w 0x13ea091c03709f6 0x48c1e5856500fa 0x17dc0bc407d8ba6 0x2ac54587650202))))) (q (q (q (q (w 0x1d643b0872704fe 0x1b9c15e86f68203 0x17541e5851c8247 0x24dc47887f2832f) (w 0xf2c0ea81970246 0x48e08085d5044a 0x1dc42c283eb05e1 0x894091876d0e52)) (q (w 0x79a080c1010baa 0x6b41174123829a 0x224c09081d50dda 0xdcc091876509be) (w 0xdc3ac876109f6 0x48e2b9807d0986 0x53609089130d3d 0x2a2c26f889313de))) (q (q (w 0x15cc3ac87610246 0x48e03e84c3006e 0xe542ea83cb05cd 0x65c0ea86de832f) (w 0x40409185d5044a 0xde03e803709f6 0x178a03ec03d1349 0x3da080c27f12c6)) (q (w 0x49a06dc3cb01b6 0x19ca07bca8b086a 0x2a2c07b822501e2 0x48e24c806481ef) (w 0x49e27d80f7006d 0x5320cbc49704bd 0x137c2c2845307d6 0x9fc2b981970ec2)))) (q (q (q (w 0xdcc33281230e4e 0x48e093803709f6 0x16ca06dc5d301b5 0x19bc073865307d6) (w 0x48c06d812701e2 0x1992091c4fb006e 0x11dc06d872700ca 0xdc091846905ba)) (q (w 0x16da091c37309f6 0x15143cc41278baa 0x43c547414d91f2 0x65e2c981d50dda) (w 0x53629c81110299 0x159411281270df5 0x7540cb8a8b0796 0x79e27d80370246))) (q (q (w 0x1614112c0e7121d 0xf2c2b281270dee 0x36e0ea819701b6 0x36c093814d0dcd) (w 0x2f42b281d503ce 0xdc09181970796 0x36e265803789f6 0x12ec3ee899d02ad)) (q (w 0x80c3f985430b16 0x15942ea81d50de2 0xdc3ad83cb09f6 0x2a2c276403781b6) (w 0xf5407583730eca 0x36c2d880b881b7 0xdc33280eb02ce 0xdc1ea827307aa)))))) (q (q (q (q (q (w 0x1ca06dc18f0173 0x2e605c803701e2 0x36c05c85dd006d 0x36e096860a8173) (w 0x9c05e85b101ed 0xdc013c4f300e6 0x9c0c783d50172 0xdfa013c0370172)) (q (w 0x20e42a083f7071e 0x1cbc0968a3e806f 0x2e447f86f28173 0xa4c24984628173) (w 0x1dcc05c878281d7 0x3de44a81ce8173 0x1152091c0530bb5 0x128c1ee81210ae2))) (q (q (w 0xfdc07d8279094a 0x8844ff883881f7 0x23fc0ea86f2824f 0xe241bf414d8f06) (w 0x53433541978696 0x1d741c880fa829b 0x1d3c3c180b9029a 0xe041c8875c8173)) (q (w 0x1b740e5854907be 0x129c42b856f0b62 0x16e207dc56f0946 0x73c1ee821107be) (w 0x15bc1ef8978829b 0x8be129898883cf 0xb3a12fc53b06fd 0x26bc346873f0772)))) (q (q (q (w 0x1dc3f4861d0f1e 0x7540c786f3035a 0x9ce3bf84a11462 0x24f43b4847f045d) (w 0x7540c786f300ee 0xe241c7873f0e5a 0x19ac3bf854f04e6 0x8be3a780b901f6)) (q (w 0x72409ec13d0471 0x1b344ba82030baa 0x63c0ea86f3035a 0x1d3c05c80fb0cd6) (w 0x2e605c81e7045e 0x1d7207dc33f070d 0x14c41ba40b98172 0xcea0f3c9cf05f6))) (q (q (w 0x8be16682d30dfe 0x8bc19888f903bd 0x15941a683c30b12 0x8be517881083bf) (w 0x1fd4139c1d50dd5 0x441e185890cc6 0x8be008822f145e 0x754037844b0dd1)) (q (w 0x1c8c059803f0182 0x1a7433086490e6e 0x3c407983c303be 0x28bc1e1841b01ce) (w 0x7543304287845e 0xaf60ea86e88523 0x162440786610fea 0x106c143833303be))))) (q (q (q (q (w 0x17920efc22f0786 0x2b616380ad0162 0x198a058c2730cc5 0x137c3d5422f83aa) (w 0x197c33986690cde 0x14f43f4868e850f 0xdf216ec78d0b52 0x63a103c4cd040e)) (q (w 0xfc40ef838f05ba 0x162416985d506a2 0x5ec2d441df8786 0x4437542dd8a76) (w 0x4414842e78dd2 0xbc62b282e7045e 0x63c178878d0b51 0x17542c483c30fea))) (q (q (w 0x2a320efc0f103be 0xfc39142f187e6 0x4431643118c92 0x9c3744333804e) (w 0xd46420818e8677 0x19841a881d50675 0xa341bf433b804e 0x834052890886a3)) (q (w 0x612106c34b0712 0x6161a5838913ae 0x61433187a104e5 0xcec0ef85d50f42) (w 0xcec1174185831e 0x1754268833b0dd6 0x105a139c3cb031e 0x1754101816f05da)))) (q (q (q (w 0x8ac176800c8677 0x6d451881cb07ea 0xb5419d80ed041a 0x17540c282730712) (w 0xaf20c2c18f03be 0x63c0c286611082 0x1b410c80d0830b 0x1b60da83530396)) (q (w 0x102412384d506f9 0xe3c3d383810706 0x1bbc4b986f0841b 0x9ce26181d5109e) (w 0xdf425884d3090e 0x22541fa83810822 0x17540ef820d0816 0x1c3d38272841b))) (q (q (w 0xf3c25884d3090e 0x14ec48f82dd0b4e 0x8ac2a9820d0a82 0x290c0e58883039a) (w 0x3b4073806d0fd2 0x16a2106c1df0baa 0x15243c6840f111e 0x175410685430a7a)) (q (w 0x9ce12988b2841b 0x1c18b83150319 0x1024208837f048e 0x94c4b9418d879e) (w 0x2104054820c857b 0x8360c2835701da 0x8b43ee823303d1 0x197c139866683d3))))))) (q (q (q (q (q (q (w 0x5cc01c805509a6 0x295400c814308d2 0x12b42da40198212 0x4b433487ad09be) (w 0x84420680190242 0x66337856f0472 0x103c2d4841107b9 0x4ac3c685430a7a)) (q (w 0x19ca119c5d50fd2 0xc5428d40198032 0x10442098a65070a 0x121c1be83cf0812) (w 0x2a403680cf03d2 0x39c0c283571082 0x17540ef844301a6 0x190451c8019041a))) (q (q (w 0x175406781e901e6 0x2a403682330cba 0x39c0c283571082 0x77c106844301a6) (w 0x22cc2b082868033 0x15400f865f120e 0x6ec07f81430072 0x11a432085530cde)) (q (w 0xaf4334403994aa 0x125c248865f0cce 0x11a425880390936 0x72452a8823034e) (w 0x5ec092818d0c8e 0x640f5822b1216 0x3cc42685531472 0x175406781e90cb2)))) (q (q (q (w 0x2a403682330cba 0x39c0c283571082 0x77c106844301a6 0x4442080b08033) (w 0xd4200cc019030a 0x92201cc3f5071e 0xe43ea8a311386 0xfd41c78325051a)) (q (w 0x2a610a852880db 0x2c60788019031d 0x33e2a985550dd1 0x5ee2cf85210b41) (w 0xe141c183a90809 0x9bc1e48366830b 0x69e2a4837e831b 0x77e123824906fd))) (q (q (w 0x4cc30b818b13f1 0x6cc4d94133829e 0xd1c1f089188317 0x83600f883683d3) (w 0x8ce00880270e71 0x12720d7c7b3035d 0x51c0d287dd0d82 0x9c173426f8286)) (q (w 0xb9401742738dd6 0xa1e31383ee805f 0xd2c35289eb0705 0x9f415442dd871a) (w 0xbfc3f342e7939e 0xc5e150819685db 0xd7219dc2a1070d 0x12dc3ca43518a46))))) (q (q (q (q (w 0x7543724365849e 0xea61e680a486fb 0xd421e1c1d70cb9 0xc5a1e7c54f00f2) (w 0xb3a18bc2d307e2 0x154c1a843d58962 0xeb440b842c86a3 0xed41b243dd8a62)) (q (w 0x924123838686cb 0xe44071840487c3 0xfbe2d882d705a2 0xfce12482470705) (w 0x924123838707de 0x187a202c79307df 0x101437281d701b6 0xfbe10883ef0cba))) (q (q (w 0xdfe1bf83df04c9 0x9941ef841903bd 0x18dc1f786b109be 0xe3c1bf440b8baa) (w 0x18dc31487810db2 0x15b42b3856b0c5a 0xb4426f8249048e 0xfbc35882cb05ae)) (q (w 0x72409e885486ff 0x102c1bf81ad00ee 0x21ba09ec211031e 0x4f42f8437f8afa) (w 0x4f616582d105ae 0x4f609e84050dc9 0x260a1f7c56d06cd 0x142c234847b106a)))) (q (q (q (w 0x10142b58982880b 0xf7c1f0440588f6 0x2c409e8637119a 0xb5c16582d10be2) (w 0x18ec1fb85f0827b 0xb5c16582d1027a 0x4f61248247070e 0x1b941f0c0771279)) (q (w 0x102e0eb81d50c3e 0x15a424c83331069 0xe643c9440f8496 0xb4416b86d90823) (w 0xeec0f044138596 0x5ec28781030afe 0x157c22d864f0e1e 0x12e2081c1f30966))) (q (q (w 0x40c35841e18b9e 0xafc007831b0926 0x299402c86190576 0x159431b847b03aa) (w 0x103c314841306ce 0x91c122823b0a16 0x1b6409e899b0492 0x187c16582d105ae)) (q (w 0x7cc0bd440f83a6 0x105e1d683cd001e 0xf6c0ea80e914c9 0x18a431b84b3082e) (w 0xb4416b85690aca 0xcf220bc40f0596 0x15e15c82bf00ae 0xccc1ed80950f25)))))) (q (q (q (q (q (w 0xb4416b813d1336 0x18a220cc40f0596 0xc6c23484990206 0x29402c82bb057e) (w 0x29041e68637001e 0x91411d836d0832 0x6dc36c8249048e 0x105c20781d30c3e)) (q (w 0x40e16b82cb05a2 0x40a20cc4991069 0x1641d441038826 0x104415f805706da) (w 0x40c3588493082e 0x91c122850b081e 0xb4416b86d90492 0x74c30f81b70596))) (q (q (w 0x423981da80af 0x18b40e9861f048e 0xb5c09e80571336 0x215202bc2d10596) (w 0x24bc0bd80ff03d6 0xe542f841038966 0x1014000862d0db2 0x266c12582450666)) (q (w 0xb5c16582d1027a 0x260a0bdc0570dca 0xd9c1d681030832 0x4316856d02f6) (w 0x142c19984050c6e 0x266c12482450496 0xb4416b86d9027a 0x40e02b86e50596)))) (q (q (q (w 0x92412288d50785 0x5ee000862d0c3e 0xb5c36c83990785 0x40c30f82cb05a2) (w 0x40c02b86e502f6 0x4f44cd80010c5a 0x121416b82cb05a2 0x277a02bc1030c3e)) (q (w 0x18dc02b85730906 0xb4409e899b0666 0x1f9a081c2d70596 0xecc0f781f503e2) (w 0xdbc4dc817b8776 0x21bc259870f075a 0x40c35888730c52 0x8ec30e857d0612))) (q (q (w 0x43168249048a 0x15cc19986370906 0xb2c168813d1336 0x18ea081c05705ae) (w 0x1e4c372810311fe 0x40e32e81d70c3e 0x119c22f812d093d 0xd1c1cf837483b7)) (q (w 0x40c2b6837c83e3 0x120c000862d0cba 0xb2c168813d1336 0x17c202bc05705ae) (w 0xb44165805701e2 0x7d42cd405785ae 0xdb2081c5ff0486 0x5ec387413d8132))))) (q (q (q (q (w 0x12cc2be82cf09ca 0x9261ce80c682f7 0x217a165c09b13f5 0x21c40dd43338772) (w 0x19b41ad41bb8ab2 0x15e4080436d8aba 0x1f2a01dc03d0076 0x4060a7816502da)) (q (w 0x59644181b302ad 0x27120b6c299110d 0x4ac31d437d8ada 0x175c183439d8fd6) (w 0xf0e0eb86e08753 0x202c0e787b30739 0xf0c083810d081a 0xe763a384810ada))) (q (q (w 0x19ca1bec34f06f9 0x28ba1cec39d0ed6 0x6940a243c387e2 0x103e1498a52880b) (w 0xdaa09ec26b0279 0x1a4123426b878e 0x133c20340238046 0x10461c58a04880f)) (q (w 0x104e16482d307b5 0x105e4c8828d000d 0x120c364862f0dcd 0xf0409844198a16) (w 0x10d600180a4885b 0xca6194832f0261 0x1bc437b86c90b65 0x1374132432f87d6)))) (q (q (q (w 0x1b9c19781a5113a 0x1a641f580b30f36 0x63c07880e70cb2 0xdcc13986f90de2) (w 0x1bc411288d8865f 0x1bdc1b982730df2 0x832112c32f0bae 0x44421e844105de)) (q (w 0x62e0c58238841b 0x452177c1d70fb1 0x4c208ac1991216 0x5b420781fd04c6) (w 0x1f3c21641998696 0x1a9c2b488a5120a 0x6661c4834b0332 0x6362b4818d0261))) (q (q (w 0xce4492816d0786 0x6661a583890332 0x10640b683f10319 0x66437b86c91076) (w 0x5b61a586ed0712 0x1bda0ccc18f0dd9 0x1ba2197c6e70906 0xe5c207c6eb0002)) (q (w 0x61c32c43978722 0x7f409841878cf6 0x174c08a4419864a 0x5600a823c822b) (w 0xe1a11ec0b10dd9 0x14c4f4442d8a92 0x112e1648a4a887b 0xa2a22ac49b031d)))))))) (q (q (q (q (q (q (q (w 0xae15482af0056 0x2ee211848d0175 0xa2e03d824106b5 0x9a41a7808f06dd) (w 0x6d4441436f8ad2 0x9343ce838288bf 0x1dd2240c34b06d2 0xf24098409f813e)) (q (w 0xe8c37683f5090b 0x225409686d6890f 0x8441c181d10902 0x4c413186e7119a) (w 0x203432c83f107ea 0x14f41b483df02da 0x121c1b585650df2 0x120643b86ed0696))) (q (q (w 0x222a243c3c90dd9 0x1912155c2ab04f2 0x294155803f01e6 0x1964069824d004a) (w 0xf7c3f888cc814b 0xd9c37c853d0702 0x5b440680a505aa 0xd2c37684870902)) (q (w 0xaae090879e814b 0xf7c466821103a2 0x14f437882790702 0x1f3c3e384110df2) (w 0x1bb40c686ef047a 0x636166834b0592 0x29e40c680a50dcd 0x13ac3d740a58dda)))) (q (q (q (w 0xb360048434831b 0x234c1f883f50261 0x12ba052c0a50dda 0x1bb216ac81b11ea) (w 0x249a052c0a50712 0x17cc37343f18a9e 0x191418d82790cb2 0x4c42c685bc8637)) (q (w 0xc6c19584190662 0x65c20d830b01e6 0x20341c483f70b9e 0x5b60b680a50df6) (w 0x5b418dc3c10909 0x12cc2f382048823 0x14bc2e2441984a6 0x79e17c81e6886b))) (q (q (w 0xb3c1f881f10951 0xb620f8c54f0ae6 0x8dc0e842d9888e 0xe041c2854904f2) (w 0xdd4298802c846f 0xc4c4d8402d86ee 0xa5c531429f853e 0xd561aa83a485f3)) (q (w 0x298a1d2c0570c79 0x1ecc42c4481853a 0x1216460856b081a 0xee41e74487838e) (w 0x1be40c386e8879f 0x227c0a98590830f 0x60e0d981828913 0x1aa24ec493098d))))) (q (q (q (q (w 0xe64091406b8ada 0x1276096849c8247 0x1bbc37b89210df1 0x1e7c27787ae893f) (w 0xfdc2e844a58ae2 0x29c41108a430b9e 0xa2e1458360894f 0x6437c83b914f1)) (q (w 0xa9c14586ed031e 0x19642a986f3063e 0x902145c27d0506 0x2fc1af8361076a) (w 0x29e201ec2af007a 0x90411f86ed118e 0xa2c01e824f04aa 0x154c379828304fa))) (q (q (w 0x196400c86f90906 0xaa200cc6ed031e 0xc2417e84c104ae 0x1ada01ec4a30c06) (w 0xbe01782cf05c6 0xf417e80290bbd 0xdd41a383490fce 0x27c431987c906ee)) (q (w 0xa62fe85ff0bf6 0xf6501817f0f91 0x17da05fc5a50b91 0xf2c0bc423f8b96) (w 0x906246871682f3 0x234a12ac56d0fd5 0x28404f425787f2 0x9f60ff84ba813f)))) (q (q (q (w 0x1762141c5690d69 0xe543e7428b8932 0xaa62c682f0854f 0x17b2157c55b0c9d) (w 0x174c28b42e38ab2 0xc262bc84e085e3 0x2d215ec55d0579 0xa2c03240b58946)) (q (w 0x79e2bc81e680cb 0x1c4a145c25306d9 0x11ec0bd431f8ba6 0xee021803a82f7) (w 0x1a82021c08f0fbd 0x1dba047c6a308da 0x3921a4c77908da 0x194432f83b907aa))) (q (q (w 0x3b42eb81a508fe 0x19c400088030cce 0x238c32f436d8022 0x19a43d684770bae) (w 0x7fc3d981290312 0x289a094c6c10fba 0x5140a581290062 0x1b042b5810f0fba)) (q (w 0x63c000846906da 0x2084034840a8253 0x7dc2b581bf0382 0x1f740a2814b0062) (w 0x63c08784690d82 0x41c20240698002 0xd241d4812d081a 0x1aea0c4c4691236)))))) (q (q (q (q (q (w 0x36c10c840d0fba 0x23f404740db825a 0x36c26180e70752 0x11a400880770312) (w 0x4a40348001031e 0x884242860e80d3 0x4034846901b6 0x1dc1d44069831e)) (q (w 0x1a406d83e10986 0x1a60c7800108d2 0x3b442688c70ca1 0x1a41a080110ce2) (w 0x7540768186811f 0x1a40088357011e 0x23e4f7869880d3 0x52034c0f100d1))) (q (q (w 0x561ad835d12b2 0x1d4417186311345 0x154c1a082c5075e 0x61e22487c88253) (w 0x626264819d08ad 0x268a00ac1550029 0xebc17181290856 0xe92094c5530002)) (q (w 0xef41674155800e 0x15f42a782430206 0x40e2fc8623058e 0x13ac28c84910e55) (w 0x69410885b509ba 0x175c258818f0752 0x7d40bd8731059e 0x15f445e81eb03de)))) (q (q (q (w 0x231c1a186fd0e5a 0x217c283836104b2 0x6fa069c0d30ade 0xc04132419d812e) (w 0xbec132424385fe 0x16040ab425985fa 0xbee2e3880b058b 0xb162a381b30589)) (q (w 0x23e217ec3cd1205 0x51217fc34d0782 0xd2608786c10fba 0x52a1adc0550d89) (w 0x83c0c0436d8222 0xdd603487628303 0x25b21d4c031039d 0x14dc4da43af8b9a))) (q (q (w 0xef629d8676876b 0xf2e2a8846d12e5 0x58e25f816307e1 0x1374390829708c9) (w 0xf562fc892c852f 0x9721fcc5770e81 0x17f43f3861305c6 0xa9c098425d85be)) (q (w 0x15041fb83fb081e 0xaa447285bf0b86 0x270216fc2210b9e 0x1304171440580aa) (w 0x1b92205c633058e 0x1374310420d841a 0x10ae0968491088a 0x10ac07380810d31))))) (q (q (q (q (w 0x2f403986f9025a 0x206376818f0dee 0x216211848d0109 0x214377817b14f1) (w 0xdcc2b786e30de6 0x1bb4042c50b0df6 0x2f403986f9054a 0x1bb40c786fb0102)) (q (w 0x122443a86e48857 0x90453082ff05f2 0x124c2b484231422 0x18414b808e8483) (w 0x1b9c0cc8493072a 0x1bb403486e90856 0x18637d80810a16 0x127c05983eb1379))) (q (q (w 0xda4066824d0d32 0x240c030809f0dca 0x1bbc0bd867b079a 0x1b9c1ca81990482) (w 0x1ba4040850b0856 0x1cc37c86ed00d2 0x1bec2b786e30de6 0x84c12e4061817a)) (q (w 0x16d42878287042a 0x96c0b182e304ca 0x12cc24f898f09ca 0x20ec20e857d09ba) (w 0x3ac37c88090dde 0x8f414987a30926 0x15bc37186f3054a 0x1bac05280cf0dd2)))) (q (q (q (w 0x272a039c6f7025a 0x1ec272819302be 0x12cc1bf870f07ae 0x1b8c379857d0832) (w 0x1be203dc2530ade 0x1ee376807b0162 0x2c43238a3b0419 0x108c24686090176)) (q (w 0x33c376807b0dde 0x1b9c37b812d0272 0x2943748073065e 0x1ce37d80610dd6) (w 0x2954372829d0355 0x124409681a51476 0x20629e82c480f7 0x184375807b00e5))) (q (q (w 0x31a030c0bd122a 0xa7437280510042 0x4b417a89e70f2e 0x1bb41cb82ef0d8e) (w 0x1bda010c0610cb2 0x196424e8289010a 0x1bb417786c700c2 0x8413986f90dd6)) (q (w 0xcbc16289248043 0x12744df8a430266 0xbbc363802108d2 0x4b451f80610cb2) (w 0x212442140218332 0x11742e2406182ae 0x84411b4073870e 0x1c6c0cb86ea80f7))))))) (q (q (q (q (q (q (w 0x2040e5408584f2 0x1541b6408181fa 0x2062068080811f 0x175c23483390312) (w 0x1bc423c86c70d4e 0x89437d409f8042 0x84c01481f08177 0x944467816309d2)) (q (w 0x22ec20f844d02fa 0x2442014c54f0ae2 0x48401486fb0442 0x107c22688bb09ba) (w 0x125c373871b0dde 0x1bc437186f30936 0x175c05886f90042 0x39c34c8069013e))) (q (q (w 0x14b40de40298dda 0x12c40b8859b0b76 0x7ac32c851f0166 0xaa44bb80f10652) (w 0x1a6401482250df6 0x1bc42b880e7034a 0x2c437c854f0042 0xa60cc86ed0bae)) (q (w 0x21a04fc5ff0815 0x16742cc81eb0962 0x694076867b0772 0x843788571031e) (w 0x1be42be85d70a9e 0x29437486ed0162 0x1bba043c0290dd6 0x203424b86591066)))) (q (q (q (w 0x19ec1dc818f010e 0x1bb405886f901da 0xa437580a50dd2 0x1b9c24d8086819b) (w 0x21e376818f019a 0x4c426784550a3d 0x16ac11085c309ee 0x20e42c789b307ee)) (q (w 0xaa419480290dd6 0x1bb42eb80870df6 0x19ec10586ee819b 0xbbc36380ed0b02) (w 0x1ba2067c0b10df2 0x33437380cf0822 0x16ac40684f70cb2 0xfdc29b853f0b86))) (q (q (w 0x21c37d82211072 0x1bb42eb80290dd6 0x150c45884528053 0x170c546808509ba) (w 0x15c401486c90442 0x21637680210de2 0x27bc38d84ab0d31 0x1b2405287210dd6)) (q (w 0x8437885710052 0x2960598376810f 0xff437586990e36 0x212066c3df07ee) (w 0x21c37d80cd0b9e 0x2163ec80210dda 0xfc19080190559 0x1bdc37680f30c8a))))) (q (q (q (q (w 0x21437480290d92 0x196401086f10dce 0x1ec50e4019901a 0x1be437885710e42) (w 0xa436486f70162 0x64376838f0042 0xa34253407b87be 0xde41c80370a86)) (q (w 0xdc37d807b11b1 0x1bc41ab840f031e 0x1bdc37680b10df2 0x6401080290d92) (w 0x5b401c831a80f7 0x1ba400c86ed0696 0x263c1ea408580f6 0x1bec2be8721096a))) (q (q (w 0x116c18481e1002e 0x1bcc490824d06ce 0xa94364854f0dc6 0x107c04286eb072a) (w 0x1be425980210de2 0x1bbc17786c70162 0x1ec374801911f2 0x21e01486f70dda)) (q (w 0x29c428282df0175 0x6401080290d92 0x21c2a480850dd6 0x1ec37486ed0636) (w 0xf7c46c40bb8332 0x106c2e786fa819b 0x2cc1bc83df07d6 0x21c19f80e70d32)))) (q (q (q (w 0xc9403d86e9072a 0x21437580190176 0x1bb401086f10ae2 0x16743ee86548033) (w 0x884546857b0b1e 0x1bec1f588d880f7 0x102420a869900f6 0x21437586f701ce)) (q (w 0x153c01086f10052 0xeb437680b10df2 0x63c40686590032 0x9e407d40198dda) (w 0x19ba010c47d040a 0x26ca014c69100f2 0x80c2b381151132 0x1f842f5407b834a))) (q (q (w 0x21e3d98018810b 0x62059c3310cf1 0xb9442840bb8406 0x3ae2c685c0819f) (w 0x291207dc9b70749 0xdd43a24115835a 0x1c428c41318eaa 0xffc51740718a3e)) (q (w 0x1edc49981be8267 0xa0209cc20312c2 0x7dc1a4415f80b2 0x1e1406d84c282db) (w 0x250c00c417d88d2 0x64e0ea80188313 0xa043a1817d0001 0x6660d68261086e)))))) (q (q (q (q (q (w 0xc601a80310575 0x1d0c0d7884b06bd 0xcfc126802514e2 0xaec0d3819704be) (w 0x26ec19283f50072 0x1e1c2a7888900ce 0xe3c02a80bd0162 0x19e249881c804b)) (q (w 0x6bc09580910749 0x9f420680fd039e 0x6b403487430ada 0x84446b8a30832f) (w 0x1fa43c481c7074a 0x65c3a98037071e 0x65e0d680b10f0e 0x256c1a182790319))) (q (q (w 0x20941dc8881004a 0x1e3c348802902c6 0x15c420f878900ee 0x1ddc3b684c3006e) (w 0x19c14087530e86 0x1402a8199135e 0x63c0ea8019032e 0x1e1c2a780f10cde)) (q (w 0x1cc438c87610162 0x10141ad84da800b 0x69424d8457011e 0x9619885d7031e) (w 0x71c0e7818102c9 0x62c0e54029881a 0x6060f983f0806f 0x96058838f0049)))) (q (q (q (w 0x62e2b985710e99 0x2da0c6c19f080d 0xc24d805500ce 0x198a033c2670592) (w 0x63a05bc66100d2 0x19e012833100ce 0x65e3ab80690e8d 0x3941ad808f09b5)) (q (w 0x175c05881a50936 0x19e0028067031e 0x23e34280690d05 0x6660d6856d13e9) (w 0x36c26d82690165 0x2c40d6856d04fa 0x175c0d280e50936 0xa3c53240b3872a))) (q (q (w 0x9a417f82b914b2 0x38433341a7872a 0x640ea81a70dea 0x126c07883310166) (w 0x694072889d09ba 0x65a059c5d7031e 0x5c44bb83070d2e 0x175c0588131034a)) (q (w 0xbea070c0db0316 0x103426d86c10ad6 0x2dc0ea801901c2 0x227407284dd0166) (w 0x63c0d2849b01e2 0x2ce00285d70162 0x2c00682450571 0xe3c03683c3082e))))) (q (q (q (q (w 0x222c1e1841681c3 0x115407040e5871e 0x19c00280b30662 0x26cc26786568167) (w 0xb2410c840d043a 0x146c093850881c3 0x67c20384cf091e 0x2c40768029029e)) (q (w 0xa616483310bae 0x22740c688df0a11 0x69424d814101fa 0x2cc0c782c90bae) (w 0xc1a033c00500ce 0x15b413e87b3081a 0x3f40ea8019035a 0x3c432f85d7031e))) (q (q (w 0x62059c067000a 0xee406940fd838e 0x1dc39489770e6a 0x64c058873307c2) (w 0x3b4340818f034a 0x1c8c00285d70cbe 0x19e07880670166 0x28fa059c1f306a1)) (q (w 0x1ac00c40d38db6 0x49e15787e680d7 0x2120a0c9a70031 0x2162e9816f0406) (w 0x24f20b8c0670e4d 0xadc1c3416d82da 0x84c10a87e6831b 0x26844dc836a8327)))) (q (q (q (w 0x69e2b6834b0716 0x67209bc8c5026d 0x48c0cc41138226 0x1c2c00087390136) (w 0x1abc0004199890e 0x152c06d815f0e72 0x18920ccc1990936 0x4dc1f9419d8936)) (q (w 0xc9c13b8030826f 0xa543ea81850896 0x44c165819d026e 0x23040b284850f66) (w 0x1c944a181c711a2 0xc60d681990e92 0x11a438580db0d5d 0x15ac2b687390002))) (q (q (w 0xf7c0c6838081b7 0x14ec06d8749119a 0x220c24d827d104e 0x2bc0e38211035a) (w 0x16c43b180310cca 0x640b88067000a 0xc40338a128063 0x123c07040318032)) (q (w 0x2be110832d080e 0x123c02382d10a11 0xcd428d81a10576 0x9541b180f505c2) (w 0x13340578953149e 0x36416d811d0442 0xbc411c899d133e 0x25c403d80851256))))))))) (q (q (q (q (q (q (q (q (w 0x159c0b7820312ea 0x640d680310ba6 0xc60b88067000a 0x82407a40478e5e) (w 0x4b402c82b508c6 0xc7c0388335103a 0x26cc26680470936 0x174c0b88067081a)) (q (w 0x87410f8219000a 0x1d22038c21d1216 0xc1c397407b8466 0x1c400285d30062) (w 0x1c43c6804680e3 0x1c60088748808f 0x2062042c21d1171 0x2be07d8057026a))) (q (q (w 0x36625985571079 0x5da05ac3010169 0x49a06dc4b30aae 0x1c439c40e1868a) (w 0x3ee498801880e3 0x270a089c34d04d5 0x299c1874127825e 0x552097c32b064a)) (q (w 0xc3a09ac00d0016 0xf4409a41378016 0xcac09a4155878a 0xb0c1a7812e82df) (w 0x5c613482ff11f2 0x61a0bbc1b90e1d 0x5a408b41878aea 0x5a61008018822f)))) (q (q (q (w 0x10e1e9838b0085 0x28da0c6c92b0031 0x7f40934199851a 0x2860508018824f) (w 0x62049c0930031 0x2574289419d8362 0x174c10341a189ce 0x35e1dc80d68357)) (q (w 0x62083c1070031 0x71400c41af8382 0x6f60e180188363 0x620e0c1f90031) (w 0x26c00c41c383fe 0x6fe0df80188137 0x6204ec09d0031 0x22400c408d811a))) (q (q (w 0x24604880188113 0x6204bc0970031 0x159c00c40a38146 0x71e2b68018838b) (w 0x620f0c56b0031 0x6b400c410d821a 0x43e0878018835b 0x47a08cc1190031)) (q (w 0x215400c411f836e 0x7de47f801883e3 0x620fcc8210031 0x238400c41fd91aa) (w 0x80645b801883ff 0x83a101c8c10031 0x25d400c4207836e 0x82e3ff80188413))))) (q (q (q (q (w 0x62106c6bf0031 0xc7400c420f8f52 0x8ce5128018844b 0x6211bc8ef0031) (w 0x24ec00c423d8fea 0x93635980188483 0x6207cc0f90031 0xac400c425b8fee)) (q (w 0x59e0b3801884bb 0x6212fc85f0031 0x152c00c42619326 0x9ae0db891484cf) (w 0x6203bc0770031 0x177400c4273877e 0xa2649e80188503 0x6208dc1b70235))) (q (q (w 0x9f400c428f8596 0x9be137801884fb 0x6214bc3ef0031 0x95400c42a986fa) (w 0xabe242801884ab 0x620dbc1b70599 0x234400c42b1890e 0xade1da8018856b)) (q (w 0x62162c3bd0031 0x45400c42cb8666 0x5b60b68018822b 0x620d3c1a70031) (w 0x57c00c417d82fa 0x6609c801882bf 0x19a09cc2810315 0x62e1dc825f02f6)))) (q (q (q (w 0x1d2a140c9fd0511 0x7dc0cb82810316 0xee40c7822f0272 0x1d3c07880ed011e) (w 0x2c409887370e0a 0x2ce1dc80b28273 0x62e1f683e50325 0x16d43c88305050d)) (q (w 0x90c156418f8afa 0x3c4117419384b2 0x103403b8306832f 0x198c0eb86d104fa) (w 0x65c0e381ad01e2 0x1de3a985d70272 0x4e61e383d30269 0xe7c0ec895d02b5))) (q (q (w 0x15341f884e50a22 0x153c2b7898f0f92 0x854081415b8afa 0xf941f682870426) (w 0x5be192816e832f 0x12b20ecc3a701a1 0xe2c2d742158a4a 0x6c123422f8696)) (q (w 0xd3c09782b9036e 0x23e413481710f86 0x1b4c3b3417185fe 0x60410884b303a2) (w 0x19c01484c3119a 0x98c14b88a5054a 0xf7c1a582a70a7a 0xe3c44582931462)))))) (q (q (q (q (q (w 0x1de405580668053 0x229415280290ede 0x222c14982791416 0xaac0e64029871e) (w 0x229401487710ef6 0xa9c29b88390a7a 0x222c14982790696 0x12cc0ad4029871e)) (q (w 0x1a54033846d09be 0x19f434986890d16 0x10c44582930052 0xdcc05c88a5054a) (w 0x14dc41c838f1416 0x1942014c34b054e 0x15c17e8a7303aa 0x26840d382a500ce))) (q (q (w 0x100a021c38f0696 0x236c07c85371072 0xa94033805714e6 0x56e1c7834b1342) (w 0xe3c53a888902dd 0xa4c0558778834f 0x19c01281a704f2 0x229415286370ede)) (q (w 0x2c41c7834b1342 0x65c50e402582b6 0x1c34350876711b2 0xa4c0c084b3096e) (w 0x142c02b81a701f2 0x22941ab82a500ce 0xe3c1a589a104ae 0x56c02183730172)))) (q (q (q (w 0xa40724025804a 0xf240724025804a 0xe409a4029804a 0x941e483c10696) (w 0xe61a580388087 0x91c12284550571 0xcc401c800b000e 0xf041e480290086)) (q (w 0x1ce2012c38f004a 0x5c08240298162 0x12cc49780db12b6 0x460088374802f) (w 0x1b5201cc56f0151 0x26c0634043812a 0x1cbc457843d0732 0xba41ed40958efa))) (q (q (w 0xbac18581368153 0x15a424c87c1057e 0xd342a2839904d2 0x1cbc04a88af087a) (w 0x9c13980a88157 0x4bc05582331022 0x15241a6834b012a 0x252409a4095915e)) (q (w 0x9a417f83c914ce 0x22bc1d2804b0506 0x15a41cc8095027a 0x5541d180a88157) (w 0xa540cc83850576 0x52206dc04b0732 0xba401a833d00c6 0x1943be82bf0826))))) (q (q (q (q (w 0x12c0fe872f0932 0x22bc1d280ab01b6 0xa0c2b48399027a 0x18e13480950086) (w 0xb0c15c804b048d 0xafc01a837080cb 0xe640258063092a 0x2540fe872f04d2)) (q (w 0x46a055c2690732 0x92c15f83db00b2 0xcc4055824705ae 0x18c24a806505d2) (w 0x7f40218283027a 0x15a44578399012a 0x1654040404384d2 0x18e021826904d6))) (q (q (w 0x196152850b0061 0x192040c5cd1391 0x2441d2406380c6 0x25603186ad01f2) (w 0x18e27c8063117d 0x15d40d081750429 0xd0400a40ab89be 0x6f200ac0110ab2)) (q (w 0x6fa06dc1c50176 0xf7410040e5821a 0xc0a082c25301f6 0x46e12c84e907ce) (w 0x234a097c0b10cc9 0x884339821111ae 0x198a09ac12f0ce2 0x194c1088135119e)))) (q (q (q (w 0x19c41108673043e 0x19a209ac665025e 0x16d426e84df0916 0x15bc338857d0cde) (w 0x4dc2858066826f 0x1cba09bc2a5016e 0x153426e8519092e 0x19c42eb89b30992)) (q (w 0x884339812f055e 0x19941088219081a 0x14d41ac859c827b 0x18540d481ed0056) (w 0x186c3f3850d0842 0x14a42da80e10c06 0xfb41f28365143a 0x4f43378483119a))) (q (q (w 0x19ac32d856f00d2 0x15f40ac821f0ca6 0x109c33886610ab2 0xabc33281370cbe) (w 0x884339812f026a 0xb2a015c211081a 0x19c07686510bc2 0x110a070c6610a16)) (q (w 0x15bc070866f02f6 0x199c2be866b0cb6 0x19c409a802b0cca 0xae1108673025e) (w 0xf62070c46f0579 0x2812097c2c905a6 0x83c1228135852a 0xe340ff8267041a))))))) (q (q (q (q (q (q (w 0x291c4d541378696 0xd2c1c6809b038e 0x4de408813703fe 0x5a40e081d90481) (w 0x96c0e38237048a 0x4f604d80e303fe 0x26c06380331409 0x9c409b4155871a)) (q (w 0x20440ff8155027a 0x4f604b80c6826f 0x660e282250031 0x1eea0a5c14b014d) (w 0x8d42df850309fe 0xee445e87650436 0x70c04386ab0d0e 0xadc0f580bb02d2))) (q (q (w 0x740fc8053058a 0x14e39c8097027a 0x4f60e1821b01f9 0x1c2c54f83b90515) (w 0x39407f81190eb2 0x1aac09e8155837e 0x4640df413d812e 0x25c09e80bb0032)) (q (w 0x3ec2d684328033 0x4643ac870b04a6 0x6fc072854301fe 0x25c0e280bb037a) (w 0x25c0aa40e58aa6 0x5a444b868681f7 0x39435580fb03d6 0x14c39280190eca)))) (q (q (q (w 0x3c409b88110e72 0x3ac3d287648033 0x8ac11a80d10756 0x2012029c1eb0382) (w 0xd4c2d882cb0e4a 0x14c0de81e10eb2 0x3a40718a9f0772 0x36c35587390aa6)) (q (w 0x1b2c044819d0482 0x204409b801901e2 0x181412f872681cb 0x3ae3ac81bf023a) (w 0x1c2c099828b0e49 0x3ac0a8810701a2 0x7843ac80e50eca 0x14c0df81bd01fe))) (q (q (w 0x3a40718a9f0772 0x1aac12087390aa6 0x1b2c044819d01b6 0x64408813701e2) (w 0xfb41f287e68033 0x263c05581ef03ea 0x154c19088bd04ca 0x137c239857d0772)) (q (w 0xa54066838480a7 0x2f432d80530e4e 0x3bc32587b50eba 0x2bc3ad4053953e) (w 0xc004850b00a6 0x5fc218809e8013 0x99446681ef03ea 0x15f41dc825f117a))))) (q (q (q (q (w 0xb0424a827680a7 0x14c393804b0332 0x61419f82f7061a 0xc05e865b0706) (w 0xf7c39c87610eba 0x242d883850896 0xe39c80e3153e 0xe00180350569)) (q (w 0x1f8446188671435 0x2408287588013 0x11dc2d885530536 0x112c13d823c8013) (w 0x1d6a025c3851272 0x174c025829d0012 0x2605d85b10e72 0x104053810f04dd))) (q (q (w 0xd423e82ad0eb2 0xc8413c829d0066 0x3f2019c7270906 0xcc01ac04b0462) (w 0x1ce439380090ec2 0xa5401a40098b62 0x16c400186ab0012 0x3bc32580e301d2)) (q (w 0x4dc40880190c22 0xabc16587588007 0x2a7c09b87391536 0x3f400180c30e4a) (w 0x2608780a68007 0x1d1a001c0f10005 0x22f429187710bd2 0x1ce438380008033)))) (q (q (q (w 0x6b4105828f03c2 0x922019c0f10006 0xc1b981ad051e 0x220c083805a806b) (w 0x6fc00e81ad13c2 0x1940778035018a 0x1a7a019c0f10066 0x964494403587d2)) (q (w 0x5b4357404b87ce 0x21400084690ac6 0xcc0018739010e 0xa940184053835a) (w 0x18e03180be80b7 0x18342fc80e30069 0x2f432d80131252 0xc2b981c706ae))) (q (q (w 0x21c042816700c6 0x4e0d6803300a6 0x9fc0fb89dd0ec9 0x3643ac80430e4e) (w 0x15cc08a80ff03d6 0x1d6c0b380630006 0x6b40298087010a 0xcc05d86ab0ec2)) (q (w 0x1d6415582b4806b 0x21c042875b04fe 0x142c01881ad0066 0xad2032c003006a) (w 0x26540ae813b0242 0x4c19183f10082 0xbc1d683b30096 0x109c0fb8765117a)))))) (q (q (q (q (q (w 0x1a1c3ad827f00ca 0x7ac05e865b0eba 0x3fc05381c702d2 0x2ec3558573022a) (w 0x21c042816700c6 0xc40d6803300a6 0x3c400180350a16 0x11d400087388027)) (q (w 0x3c400180130136 0xce1528031014e 0xc01ac4730001 0x7dc3a3404180b6) (w 0xa439d86ab02f6 0x16c02087db0e7e 0x26c32d803302be 0xc2bc80bd0026))) (q (q (w 0x4c04d87388053 0x43c409403381e2 0x10e435e88bf0092 0xc315800108d2) (w 0x111c0098089012e 0x423b80330052 0x1a1a014c0030066 0x4c049806f118e)) (q (w 0xc03483410022 0xce02480a68007 0x93439e81ad11d1 0xa4009809b0006) (w 0x4e06983f28007 0x8b4397810b0285 0x9d400181cf081a 0x112c3f6886706ce)))) (q (q (q (w 0xe0436d8a051432 0x85c1f980f10026 0xb84502401381c6 0x4e10b80130a7a) (w 0x21a014c147014d 0x150c3978239010a 0x17c2020c9010b7e 0x240443d83af1456)) (q (w 0x13c411085bf0b1a 0x88402040498b9a 0x12424885cd09e2 0x1260cf81728083) (w 0xf2a025c0690cc1 0x14e2a784bd019e 0x1b2a02dc49b014d 0x5ba031c6370162))) (q (q (w 0x88c04040658662 0x21601283168103 0x78a01ec5770079 0x4a40084093835a) (w 0x27e2a881628137 0x5ea055c4a11329 0x11b425240af8ade 0x2fe142811a8177)) (q (w 0x5c2016c5790059 0x66c05340c3872a 0x33e08480a6819b 0x29a068c107014d) (w 0x69405340d3832a 0x36e24b80a681b3 0x29a072c48d014d 0x124405340eb8932))))) (q (q (q (q (w 0x41624980a681f7 0x29a02cc059014d 0x13c053405180a2 0x11602280a6809f) (w 0x29a026c04d014d 0x4940534107821a 0x43609680a68213 0x29a085c10b014d)) (q (w 0x154053410f8222 0x44609f80a680ab 0x29a08ac12b014d 0x50c0534119828a) (w 0x29e0a480a68237 0x110200bc557002d 0x29a004c1e10012 0x434231411d81b2))) (q (q (w 0x4a60e98002824b 0x4ae02b81d50061 0x1b2a01bc221006d 0x36c004412d81e2) (w 0x4ce09687928013 0x77a09bc10d039d 0xd2c1c483670812 0x4ee0998245038e)) (q (w 0x3c03c83b906c1 0x18b4129806301da 0x24314812b0276 0x4cc096865d03ae) (w 0x1b2c1d282450496 0x92c1238124801f 0x18e209dc3a501f6 0xb6405d834708e2)))) (q (q (q (w 0x1a6a05dc96304fe 0x2ec43e86cb01ce 0x944156807d03ce 0x18c02b823b0076) (w 0x9fc314841f08fe 0x4ac0eb813b0d62 0x3c31f812d0cba 0xec0eb80088077)) (q (w 0xe94122824b0266 0xb2004c12d0cba 0x28ec007402d84fe 0x3a00ec01d001f) (w 0x33c206400f80a2 0xb0201dc0290392 0x73202bc05900b6 0x9c3304063821a))) (q (q (w 0x151c03f407d8ce2 0x4340e781cd0422 0x27b203fc3eb0ade 0x2ee0e789e30db6) (w 0x203a095c0cf0235 0x26602880c70132 0x3da096c115039d 0x3de1a58a051432)) (q (w 0x17c209ec80f0cc1 0xaa4365413f93a6 0x44c2f840f981f2 0x2860e380a1105e) (w 0x4842a188ed1195 0x44e1108a3f121a 0x21aa0a1c115147d 0x5160728423021e)))))))) (q (q (q (q (q (q (w 0xd2c1ab80990025 0xa5c05482ba8027 0x274c2f88a0b04c6 0xd5204cc22f0696) (w 0x6744c58293084a 0x1fb4130809502f2 0x83c04c829504ba 0x256117834b038e)) (q (w 0x8bc13182b3027d 0x26409a80f88133 0x4844d44095812a 0x137c16a814d07be) (w 0x55c0d9803a8133 0xa406680d3023e 0xee082810d014e 0x47408a808b018d))) (q (q (w 0x2a646c876100b6 0x3e6400810d1031 0x6fa08fc3131129 0x3a09ac097020e) (w 0x60c053413f821a 0xb20a3c1cf039a 0xbc16385f51522 0x1d74384827f03d2)) (q (w 0xdcc03d8763017e 0x1a7c1f580a88293 0x1c9c3dc805901c6 0x1d8c00087390292) (w 0xc0e9837300f6 0xfac06f80148153 0x15f404d8187017e 0x11b41b9807b0ec6)))) (q (q (q (w 0x10c39c834108e6 0x111c35784770e4e 0x1fc34f40158152 0x1d6c08681cf043e) (w 0x29a00ac129002a 0x1c9a03fc10d01f6 0x232c47587590086 0x26e00087390ae6)) (q (w 0x7cc04183b90375 0x22c02c8714814f 0x6d4486408b8286 0x334028812a8153) (w 0x15240da80610012 0x50c086853d0a8e 0x41414f40df80c6 0x150c2a3888508c2))) (q (q (w 0x4340a7815309fe 0x88406f80630286 0x543b2837303a6 0x28fc3b240df8006) (w 0x29a095c121002a 0x3a40a5868701fe 0x1d8402180d90e72 0x1d8c23484730d5e)) (q (w 0x1d6c001837300f6 0x10e094805901be 0x10c000808b0e71 0x4a400a87650e4e) (w 0xf7c1108a768087 0x114426e85311232 0x543b285730136 0x10c13f84770256))))) (q (q (q (q (w 0xa200ac0df0eb6 0x14ac1764029828e 0x13ac2da87af0f92 0x10e2be8575083e) (w 0x29fa03dc1110201 0x4bc4a9827b0542 0x73408a810d05ba 0x133402487e305e6)) (q (w 0x36411c840d0356 0x36c08987588093 0x50c36580510296 0x26cc0ab816b03a6) (w 0x24342a181b30102 0x1043ad80030152 0x422040c9170083 0x70c043809303ae))) (q (q (w 0xdc02086650102 0x21c0848092806f 0xb9c0b040418386 0x20620f80e1102a) (w 0x13402d81150239 0x222c08f8a30809b 0x31400780090117 0x122049c03300a2)) (q (w 0x424485816500f6 0x8ac280404981d2 0x46c2a1853d081a 0x24c02481cd039e) (w 0x12606c8047054a 0x23ca03dc3f51245 0x88409b40938712 0x2c00380088137)))) (q (q (q (w 0x3442064007801a 0x364020823903e2 0x361d4811a8017 0xce01980510265) (w 0x1d22028c1150569 0x19d428240a7802a 0x1d8c11f86b90442 0x2ce04180b28153)) (q (w 0x1d6054800300ea 0x1d603a891703ed 0x1d401bc5cd006d 0x2a6058867080eb) (w 0x110a062c0f103aa 0x3c406280b303aa 0x1ce403ac07503ee 0x3140788290818b))) (q (q (w 0x1c9a03ac1f700ea 0x19c2062c75b08ee 0xa206dc6510166 0x108c240810d027e) (w 0x150c41c40df81ca 0x120c32f40e180c6 0x26c03a40e58cde 0x1524039407583a6)) (q (w 0x1ce11485430f7a 0x199a03ac07503ed 0x85c3f640ff8006 0x11402783a48223) (w 0x13e1c680f6808b 0x16409181110705 0xcea07bc38b0696 0x44603a81430696)))))) (q (q (q (q (q (w 0x4441c3831514ed 0x259403a82210696 0x43c0a5411180ea 0x4ea089c05501d6) (w 0xe1c0e8829d036a 0x4e407a411f821a 0x11400d801f12fe 0x18406680cf0236)) (q (w 0x191c2a384fd09fe 0x47c51d843500e6 0x4341a5822100c6 0x38403a86a50222) (w 0xd2c04980370222 0x1a940d1401b80ea 0x6a00fc01b00ea 0x13a00dc01f08b2))) (q (q (w 0x10ba00fc2210136 0x7c332403782ee 0xa9400d83f700ea 0x1ff4099401f83aa) (w 0x74c00f81f6808b 0x3dc393401f83ee 0x6c1fb8075003e 0x74c00d83f7122e)) (q (w 0x13c0508094809f 0x100400f87270716 0x6e03a801b07ee 0x151c1c3831908cd) (w 0xa6408681cd1032 0x47451d8032803f 0x52a027c0fb021a 0x174c02440618216)))) (q (q (q (w 0x150c30385be80c7 0x2672039c1cb039e 0x113c330409381a6 0xd0c12780aa812b) (w 0x26e1ae83610b32 0x44c21f811709b1 0xa4c09340a181d6 0x18607580608157)) (q (w 0xe4c193828d00ad 0x3ec1bd812480af 0x32c3af40e1821a 0x1c0c05040f587c6) (w 0x286075826d021e 0xa8a038c0b100e1 0x10b207bc2b90e3e 0x73c1ef81210c6a))) (q (q (w 0x137c10f894105aa 0x75401581368217 0x4460ea8669021f 0x62a089c0b10ea9) (w 0x28744c78653068a 0x2a408588d90afa 0x198c00d867309be 0x19ac337865b122e)) (q (w 0x3942aa81110ae2 0x277a08bc2a503aa 0x1f415280e50ae2 0x754088866f006a) (w 0xfec5464035822e 0x173c0e580730a86 0x4440158447122e 0x74c0ea80350ce6))))) (q (q (q (q (w 0x39603a8764806b 0x74240854711d1 0x3ec06c811d0232 0x6c3a6401d821a) (w 0x6c3aa41118ef6 0x7433141178f16 0x46601a81d50cd2 0x111208fc4810011)) (q (w 0x1fc0e480e10736 0x36407d810d0056 0xd40ea866906e6 0x199203fc119054a) (w 0x642070c1d50152 0x12c403d80070a12 0xfc41c48085075a 0x7cc3308207117a))) (q (q (w 0x175c32880db0472 0x1fc223866501da 0xd406c801b0ce6 0x754015812d0b26) (w 0x1e0ea866301c2 0x18042f784290059 0x196c05f802f03d2 0x403e827f0cd6)) (q (w 0x75403f8477000e 0x16fc26e88ea8003 0x72c0e785430242 0x433985cd0056) (w 0x11dc0038571006a 0x60e981d500fe 0xa1a003c0b10edd 0x44c3a4402d815a)))) (q (q (q (w 0x6c0588764805f 0x22017c117005e 0x1d1a01ac14506de 0x1dc3a4407b80ea) (w 0x1fe06c881e80ef 0x2161f3852707f1 0x7542aa80950f49 0x9400d867301da)) (q (w 0x9600081d50cbe 0x75401281f30885 0x960ea86630cca 0x19c4000801b008d) (w 0x960ea8663004a 0x12cc334841f006d 0x15f433388030076 0xe3c05480b10142))) (q (q (w 0x15400d86730aaa 0x4b4012850b008a 0x75432f86630056 0x960ea86650002) (w 0xf2438f80350185 0xbfc2b4883500ca 0x9c1ca842304d2 0x4140128373016e)) (w 0x9e00081d50cbe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10201145397),(1,1253428),(2,16107044936),(3,125359426076772),(4,9798992004),(5,1153055661199097896),(6,7010555472814518886440),(7,7932847633355085234216),(8,8322211925),(9,7969961830870668083240),(10,15033638999),(11,170159960956102633712411874417619782402077),(12,76775202215699644704063548),(13,2089175),(14,132506655055912),(15,127008023109672),(16,549710361374932199328688185364),(17,896314743211597958),(18,83568655507496),(19,72544072604087824222167080),(20,127554490007592),(21,12819038232),(22,17614197995917684079190267902617116676),(23,8456732758),(24,7516782644),(25,689131016530862120),(28,572024230469034015),(30,572025878461734959),(32,12684001320),(33,172884213733463819398723349341585698930732),(36,42540448223627141602754907468223873064),(37,1013426474592165912),(38,132504641134632),(39,1085494514057388072),(40,9060122664),(41,563017030543646797),(43,8892299031260832145448),(44,110511187370024),(45,132506789158952),(48,8449514106052710301736),(49,5152358509833669833081539252846632),(50,123709689569481),(51,15100411976),(52,15100207189),(53,14295441460),(54,1044958823038181577),(56,16980295892),(57,9445881515601101963454),(58,2089172),(59,14362214486),(61,14228111444),(62,684615318920396824),(63,8892402627797768077352),(64,11327953591190840475725988886720005280399106801730),(66,572025879736803407),(67,12685000756),(68,84122639949876),(69,8486475169636828897427),(70,86321663205428),(71,1013427578130890780),(72,117107988783156),(73,140750106255400),(75,84122639835188),(76,65289926931163701987573863),(77,1393962651979299180688857950266638652225716244),(78,86321663090740),(79,4686036001857030864941),(81,117107988668468),(82,423386198426509337),(83,15034138777),(85,70126220946839223790018693),(87,38388006967747942472499229),(88,2072801),(89,68725181423645),(90,33854018585800178959499308),(91,1013427578130858008),(92,876630),(93,1035946675981058238),(98,126458871218281),(102,11879686184),(103,95118829854760),(104,95118829191208),(105,11879702568),(107,4612068857383009550348),(108,16174686248),(111,1040457422433624104),(114,15034122366),(117,128108474212392),(122,37782326473742124616769565),(123,574473699433001613256558190788),(124,1040449724912705576),(126,1556532),(127,125351036878872),(128,77380624486820780614983845),(129,172884213875445634454806026741069583433774),(131,90718635196456),(132,11745419304),(133,64985629440923789224116327),(134,15503515688),(135,127003793989672),(136,126452293746774),(138,11208286248),(141,792724804889280552),(142,1085495064686297128),(143,8560329705974398075012),(150,12751790120),(152,138552828133500),(154,846760851511083048),(158,14227767320),(160,14295474228),(165,1044931881580167208),(171,12483674284),(178,1425580),(189,314474553264290113420328976413),(190,131956697014324),(194,76775054659769705311027358),(196,1302580),(197,314468810017930061362114166815),(198,1098981675117879348),(199,21104030026471885067521747659228954654),(201,4686036001855554265096),(206,12013690932),(214,1466420),(215,1098981675118133300),(216,1098976176620339252),(223,103365100077108),(227,16443416628),(237,72544330867513709645332678),(241,11946786982),(248,134153036398644),(251,2089012),(253,12685000861),(257,1433652),(258,454910297112125460),(260,16979886132),(275,11745411231),(288,968358592548855860),(298,117110606028852),(303,4612140932572992053300),(344,1876020),(346,1359924),(357,4612140928723895877661),(359,69827377856604),(362,572019282063188062),(383,1031448024424554697),(392,7822320286348798533641),(411,563005484866117705),(424,563000536660934676),(462,139649050722388),(487,562996686692261913),(518,1564844),(541,1892524),(556,1843241),(559,1409171),(565,563007134804648013),(609,131956832239721),(610,20605326119329653072614739004164243522),(644,1144045712428351662),(739,1859774),(813,548888),(831,572019281996062758),(853,16912687228),(871,7516889155),(903,563017031214735420),(982,1080990364607520792),(994,1144046262788145343),(995,1040450275608510665),(1000,572025880072536126),(1025,1080989265095893016),(1032,14362550358),(1042,68726255427661),(1049,3726656680789190877209),(1050,623995533130310267332200071364),(1086,4685936913317500280857),(1093,118761685827731),(1125,60480052568102),(1126,69827377741886),(1127,572025877991768095),(1132,572025879736934494),(1183,490942942623146004),(1191,572022030170808351),(1195,572025879736918076),(1209,4280131071041889673284),(1223,37783433390990833404936269),(1271,572017631654305817),(1294,572025879736934462),(1309,1360019),(1316,118761685328007),(1323,17047535735),(1333,572004986935042073),(1359,1253404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x200a008c01100f9 0x19c28587ad004e 0x1ca013c1d50002 0x1c3c2bd85c107f6) (w 0x19c2e7850b0056 0x7540128011021e 0xd64ab86730002 0x9c2aa81b9085d)) (q (w 0x12cc0878669083e 0x94008800100ce 0x4033803503aa 0x75433280250022) (w 0xb242e38834804f 0xbfc2b4806501ee 0x9c33380eb04d2 0xe54033850b021e))) (q (q (w 0x432f8665016e 0x44015859306e6 0x60e981d5004a 0x2044000401181e2) (w 0x1d6c0278760804b 0x22013c0010022 0x76c08d829d019e 0x151c3e28033019a)) (q (w 0x7340e78a3b0876 0x6c08680f9003e 0x94008875b0002 0x1d6a00fc0270a16) (w 0x7c00880a701be 0x3c400a401f8002 0x200ac01f0002 0x111c00a402581d2)))) (q (q (q (w 0x407880a6802b 0x72c1188100804f 0x614084802302ca 0x16c02b811d0296) (w 0x16406380e301b2 0x2cc3554023809a 0x4c118813d0092 0x2ec0128687017a)) (q (w 0x5400d87610046 0x3a009c0270002 0x4c52480330116 0x7c04c87610046) (w 0x5400d8a5706e6 0x443b280270002 0x2007c0270036 0x9c00d801500c6))) (q (q (w 0x2cc54f40138a16 0xe4439c80130ec6 0x9c0078001071a 0x13141db893e8027) (w 0x192c19080210a1e 0x1a1c04180b301de 0x1c9c05e865b004a 0xfb41ef84df0e72)) (q (w 0x42c34f82d507ca 0x1d6c07280130ec2 0xe4c00a801b14ae 0x9c0078391071a) (w 0x334030400f8002 0xa4261810902ca 0x541c980590046 0x11a401380010036))))) (q (q (q (q (w 0x3c00a80c5001e 0x1ac000c1d30022 0x4600082b0801f 0x4e1a383b301e9) (w 0x40ce80910361 0x12dc1dd82ce802b 0xe00080028037 0x4c01c82130205)) (q (w 0x4e00d857d119e 0x6c200dc001035d 0x407e401f8002 0x8e00081be8043) (w 0x25a012c0010111 0x405140278002 0xce00081c68053 0x7c201ac0010359))) (q (q (w 0x404340378002 0xee00082028073 0x632022c0010411 0x412040478002) (w 0x136000825e8093 0x7da027c00104a9 0x415a40558002 0x18600082ca80af)) (q (w 0xc2031c00102f9 0x40a040318002 0x1ae000808c80cb 0x272039c0010311) (w 0x400b407d8002 0x20e0008106802f 0x4d2043c00101a1 0x400540898002)))) (q (q (q (w 0x14600080508017 0x3fa020c0010081 0x1f400440018002 0xd0c06583a080fb) (w 0x22e2c183e50762 0x1d603a80690ec9 0x263c1e781f50315 0x154c2be8a1d11b2)) (q (w 0x11c004408d89be 0x7a023c033009e 0x7e01980290106 0x24619b8825031d) (w 0x31c01280270011 0x9e028839300b2 0x8c0f2808702ad 0x22400480250092))) (q (q (w 0x1260418022804b 0xd40288041008d 0x24014804880b3 0x20c22f80088053) (w 0xa2024c051010e 0x16439c4029809e 0xd401581ca809f 0x13c041c00303ae)) (q (w 0x7d402f80d6809f 0x1ae035807c80bf 0x1a1c030817b0061 0x114011876300d6) (w 0x1d7402880410092 0x13c2b787590e12 0x202018c0830022 0x424113404588de)))))) (q (q (q (q (q (w 0x440038030809f 0x641dc868880fb 0x9c01281eb03f6 0x84018845900a2) (w 0x16c4007873b0076 0x1d2c03e86670022 0x17c04d400f8022 0x16439d83b900f2)) (q (w 0x193401f819308b2 0x3b423b80f30d12 0x153c2be870d00ce 0x44018800f00fa) (w 0x1d9c22c801c801f 0x1d2c3b68031001e 0x175c005400f8022 0x1cec019800b88b2))) (q (q (w 0x3c3b6803100d2 0x16c03f400f8022 0x151408f40198662 0x2ac14987c71116) (w 0x1a42010c38f091e 0x24c284402580d6 0x16c03680410032 0xc42eb80210b62)) (q (w 0x8607680308033 0x175c06c80410471 0xc422c80030056 0x20cc1db8044804f) (w 0x1a4c3bc82530116 0x3c38e86a90e8a 0xb402e80d48057 0x10c06081ef0192)))) (q (q (q (w 0x192418883e500a6 0x1a0c34e87010e7a 0x374060402d8afa 0x10c01f859703ba) (w 0x1a2c32189730a66 0x814048846b009a 0x1b3c0308253066e 0x23343e88305005a)) (q (w 0x10340ac802b0afa 0x8c11c806f0422 0x10400e801901e6 0x2c406c80590092) (w 0x154405c85d700ce 0xc422c800f0ade 0xc200cc021004e 0x6603b801901ce))) (q (q (w 0xc4007847f00cd 0x9401140198032 0x1e1c3a1804100c2 0x2c402c804900a2) (w 0xc422c800f000a 0x2d200cc019000b 0x27bc052894f007a 0x7600c857707d6)) (q (w 0x29ac00e8531013d 0x11fc43e8019001e 0xc2007c00f0032 0x12a005c0330016) (w 0x3c34e40038006 0x64018806900ce 0x1c409880e70006 0xc400c83730016))))) (q (q (q (q (w 0x440034003800a 0x1e33f8002800b 0x15c090810d0ef2 0xc400284590162) (w 0x1a240468766800b 0x1c3400086a10e76 0x1a2a000c0110006 0x4003871102f6)) (q (w 0x1ac02b8121021a 0x10403180b90046 0x1cc02c80510092 0xc422c850b0ade) (w 0x60088003000a 0x4b4014804f0071 0x21400986a1043e 0x21c0f140078d12))) (q (q (w 0xcc023801b022a 0x194003400b806a 0x1a4001870d0ed2 0xc422c80050002) (w 0x7ac00540078022 0x14001800712ae 0x23a003c03108b2 0x1c0439d80af01da)) (q (w 0x1a400280070e7e 0x41b980030062 0x87400640018022 0x2401c811501a6) (w 0xcc00f8037002a 0x401a807b073a 0x232c27180168007 0x48408681f50222)))) (q (q (w 0x1bc23d805706a2 0xee402080490046 0x13403340058002 0x1ac34a83b9000a) (w 0x14402480410046 0xd5c3b28075005e 0x43c187710006 0x4180550022)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h48 h60 h64 h75 h80 h81 h91 h96 h123 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755306 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1538 96),Z2425,Z3560⟩,⟨Z477,Z1774,(R u60 Z2662 60),Z3949⟩,⟨Z898,(R u37 Z1970 37),Z2851,Z4081⟩,⟨(R u85 Z1156 85),(R (R Z2219 u75 75) u123 123),(R u57 Z3112 57),Z4159⟩⟩,⟨⟨(R u65 Z67 65),(R u96 (R u91 Z1586 91) 96),Z2511,Z3689⟩,⟨Z504,Z1814,(R u37 (R u21 Z2710 21) 37),Z3973⟩,⟨Z936,Z2030,(R u57 Z2915 57),Z4102⟩,⟨Z1224,(R Z2299 u173 173),(R (R Z3184 u64 64) u190 190),Z1224⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1677 1) 37),Z2591,Z3895⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z1869,Z2776,Z4009⟩,⟨Z1022,(R u57 Z2067 57),(R u121 Z2940 121),Z4119⟩,⟨(R Z1336 u92 92),Z2356,(R Z3260 u123 123),(R Z1336 u92 92)⟩⟩,⟨⟨Z343,Z1737,(R Z2642 u123 123),Z3929⟩,⟨(R u96 (R u80 Z806 80) 96),(R u37 Z1907 37),Z2812,Z4033⟩,⟨(R u21 Z1083 21),(R (R Z2143 u44 44) u170 170),(R u57 Z2956 57),(R Z4137 u48 48)⟩,⟨(R u85 Z1478 85),Z2394,Z3322,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1542 96),(R u80 Z2465 80),Z3611⟩,⟨Z488,Z1788,Z2674,Z3953⟩,⟨Z921,(R Z1983 u167 167),Z2858,(R Z4085 u48 48)⟩,⟨(R u85 Z1168 85),Z2250,(R u121 Z3137 121),Z4164⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1598 91),Z2547,Z3756⟩,⟨Z508,(R (R Z1839 u44 44) u164 164),(R u101 (R u85 Z2736 85) 101),Z3979⟩,⟨Z969,Z2045,(R u57 Z2922 57),Z4106⟩,⟨(R u57 Z1242 57),(R u101 Z2313 101),Z3207,(R u57 Z1242 57)⟩⟩,⟨⟨Z175,(R u101 (R u65 Z1703 65) 101),Z2600,Z3907⟩,⟨Z621,(R u101 Z1889 101),Z2792,Z4020⟩,⟨(R Z1040 u92 92),(R u57 Z2080 57),(R u121 Z2944 121),(R Z4124 u48 48)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2366,Z3293,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),Z1752,Z2647,Z3933⟩,⟨(R u96 (R u80 Z815 80) 96),(R u101 Z1933 101),Z2823,Z4039⟩,⟨(R u85 Z1106 85),Z2165,(R u121 Z2980 121),Z4142⟩,⟨Z1496,Z2400,Z3420,Z1496⟩⟩⟩,⟨⟨⟨Z35,Z1553,(R u80 Z2474 80),Z3637⟩,⟨Z495,Z1798,Z2680,Z3957⟩,⟨Z925,(R u101 Z1988 101),(R (R Z2881 u64 64) u184 184),Z4089⟩,⟨Z1189,Z2256,Z3155,Z1189⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u80 Z1642 80) 96),(R Z2565 u178 178),Z3816⟩,⟨Z517,Z1846,Z2753,Z3990⟩,⟨(R u91 Z979 91),Z2054,(R u57 Z2926 57),Z4110⟩,⟨(R u121 Z1271 121),Z2336,Z3211,(R u121 Z1271 121)⟩⟩,⟨⟨Z181,Z1724,(R Z2618 u179 179),Z3918⟩,⟨(R Z668 u69 69),(R u101 Z1894 101),Z2796,Z4024⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),(R u60 (R u57 Z2948 57) 60),Z4128⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2372,Z3304,(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨Z463,Z1758,Z2651,Z3938⟩,⟨(R u96 (R u80 Z822 80) 96),(R u101 Z1939 101),Z2837,Z4043⟩,⟨(R u85 Z1111 85),Z2169,(R u60 (R u57 Z3001 57) 60),Z4147⟩,⟨Z1518,Z2409,Z3501,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 (R u91 Z1580 91) 96),(R u80 Z2480 80),Z3663⟩,⟨Z500,Z1808,Z2689,Z3964⟩,⟨Z929,(R u101 Z1998 101),Z2907,Z4095⟩,⟨(R u96 Z1217 96),Z2264,(R (R Z3179 u64 64) u190 190),(R u96 Z1217 96)⟩⟩,⟨⟨Z141,(R u96 (R Z1654 u92 92) 96),Z2586,Z3825⟩,⟨Z530,Z1865,Z2768,(R Z3999 u48 48)⟩,⟨Z989,Z2059,(R u121 Z2932 121),(R Z4115 u48 48)⟩,⟨(R u28 Z1299 28),Z2348,(R (R Z3235 u64 64) u191 191),(R u28 Z1299 28)⟩⟩,⟨⟨Z187,Z1729,Z2630,Z3923⟩,⟨(R u80 Z710 80),(R u101 Z1901 101),Z2803,Z4028⟩,⟨Z1076,Z2122,(R u57 Z2952 57),(R Z4133 u48 48)⟩,⟨(R u21 Z1449 21),Z2377,Z3317,(R u21 Z1449 21)⟩⟩,⟨⟨Z472,Z1765,(R u60 Z2656 60),Z3943⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),Z2841,Z4048⟩,⟨(R u21 Z1133 21),(R (R Z2193 u44 44) u171 171),(R u57 Z3013 57),Z4152⟩,⟨(R u96 Z1527 96),Z2415,Z3519,(R u96 Z1527 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1539 96),Z2430,Z3561⟩,⟨Z478,Z1775,(R u60 Z2664 60),Z3950⟩,⟨Z901,(R u37 Z1971 37),Z2852,Z4082⟩,⟨(R u85 Z1157 85),(R (R Z2220 u75 75) u123 123),(R u57 Z3117 57),Z4160⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1588 96),(R u121 Z2516 121),Z3742⟩,⟨Z505,Z1817,(R u37 (R u21 Z2716 21) 37),Z3974⟩,⟨(R Z957 u27 27),(R Z2035 u48 48),(R u57 Z2917 57),Z4103⟩,⟨(R u96 Z1225 96),(R u101 Z2304 101),Z3204,(R u96 Z1225 96)⟩⟩,⟨⟨Z161,(R u37 (R u1 Z1678 1) 37),Z2592,Z3896⟩,⟨(R u80 Z604 80),Z1870,Z2777,Z4013⟩,⟨(R Z1036 u92 92),(R u57 Z2070 57),(R u121 Z2941 121),Z4120⟩,⟨(R Z1337 u92 92),Z2358,(R Z3262 u123 123),(R Z1337 u92 92)⟩⟩,⟨⟨(R u80 Z399 80),Z1749,(R Z2644 u123 123),Z3930⟩,⟨(R u96 (R u80 Z809 80) 96),(R u37 Z1908 37),Z2813,Z4036⟩,⟨(R u21 Z1085 21),Z2156,(R u121 Z2977 121),(R Z4139 u48 48)⟩,⟨(R u85 Z1482 85),Z2395,Z3325,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1543,(R u80 Z2468 80),Z3613⟩,⟨Z489,Z1791,Z2676,Z3954⟩,⟨Z922,(R u101 Z1985 101),Z2859,(R Z4086 u48 48)⟩,⟨(R u85 Z1170 85),Z2251,(R u121 Z3138 121),Z4167⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u80 Z1635 80) 96),Z2553,Z3773⟩,⟨Z511,(R (R Z1842 u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z3980⟩,⟨(R u91 Z970 91),Z2048,(R u57 Z2923 57),Z4107⟩,⟨(R Z1256 u27 27),(R u101 Z2317 101),Z3208,(R Z1256 u27 27)⟩⟩,⟨⟨Z176,(R u101 (R u65 Z1704 65) 101),Z2606,(R Z3909 u48 48)⟩,⟨Z622,(R u101 Z1890 101),Z2793,Z4021⟩,⟨(R Z1041 u92 92),(R u121 Z2093 121),(R (R u121 Z2945 121) u123 123),Z4125⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2367,(R u96 Z3294 96),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z441 65),Z1753,Z2648,Z3934⟩,⟨(R u80 Z816 80),(R u101 Z1934 101),Z2824,Z4040⟩,⟨(R u85 Z1107 85),Z2166,(R u121 Z2981 121),Z4143⟩,⟨Z1500,Z2401,Z3424,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1569,(R u80 Z2476 80),Z3639⟩,⟨Z497,Z1799,Z2683,Z3959⟩,⟨Z926,(R u101 Z1995 101),(R (R Z2884 u64 64) u184 184),Z4090⟩,⟨Z1195,Z2258,Z3158,Z1195⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u80 Z1646 80) 96),(R Z2567 u178 178),Z3817⟩,⟨Z519,Z1848,Z2764,Z3993⟩,⟨(R u91 Z980 91),Z2055,(R u57 Z2928 57),Z4112⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2339,(R (R Z3232 u64 64) u191 191),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z182,Z1726,(R Z2619 u179 179),Z3919⟩,⟨Z671,(R u101 Z1895 101),Z2797,(R Z4025 u48 48)⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R u60 (R u57 Z2949 57) 60),Z4129⟩,⟨(R u60 (R u28 Z1409 28) 60),Z2373,(R u96 Z3305 96),(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨Z465,Z1760,(R u60 Z2652 60),Z3939⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1940 101),Z2838,Z4044⟩,⟨Z1128,Z2170,(R u60 (R u57 Z3002 57) 60),Z4148⟩,⟨Z1519,Z2411,Z3505,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1583 96),Z2482,Z3665⟩,⟨Z501,Z1809,Z2692,Z3968⟩,⟨(R Z930 u81 81),Z2011,Z2909,Z4096⟩,⟨(R u96 Z1219 96),Z2267,(R (R Z3180 u64 64) u190 190),(R u96 Z1219 96)⟩⟩,⟨⟨Z150,Z1659,Z2588,Z3854⟩,⟨(R Z533 u27 27),Z1866,Z2769,Z4001⟩,⟨(R Z1012 u148 148),Z2060,(R u121 Z2933 121),Z4116⟩,⟨(R Z1313 u154 154),Z2349,(R (R Z3236 u64 64) u191 191),(R Z1313 u154 154)⟩⟩,⟨⟨Z190,Z1732,Z2636,Z3926⟩,⟨Z736,(R u101 (R Z1904 u69 69) 101),Z2804,Z4029⟩,⟨(R u21 Z1078 21),(R (R Z2138 u44 44) u170 170),(R u57 Z2953 57),(R Z4134 u48 48)⟩,⟨(R u21 Z1458 21),Z2379,Z3318,(R u21 Z1458 21)⟩⟩,⟨⟨Z474,Z1770,(R u60 Z2658 60),Z3944⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),Z2842,Z4049⟩,⟨(R u21 Z1140 21),(R (R Z2194 u44 44) u171 171),Z3105,Z4153⟩,⟨(R u96 Z1529 96),Z2416,Z3521,(R u96 Z1529 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1540 96),Z2432,Z3598⟩,⟨Z479,Z1782,(R u60 Z2665 60),Z3951⟩,⟨Z904,(R u37 Z1972 37),Z2855,Z4083⟩,⟨(R u85 Z1159 85),(R (R Z2221 u75 75) u123 123),(R u57 Z3118 57),Z4161⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1589 96),(R Z2537 u81 81),Z3746⟩,⟨Z506,Z1818,(R u37 (R u21 Z2719 21) 37),Z3976⟩,⟨(R u91 Z967 91),Z2042,(R u57 Z2919 57),Z4104⟩,⟨(R u96 Z1226 96),(R u101 Z2310 101),Z3205,(R u96 Z1226 96)⟩⟩,⟨⟨Z173,(R u101 (R u65 Z1692 65) 101),Z2593,Z3901⟩,⟨(R u80 Z609 80),(R u37 Z1875 37),Z2778,Z4015⟩,⟨(R Z1037 u92 92),(R u57 Z2074 57),(R u121 Z2942 121),Z4122⟩,⟨(R Z1338 u92 92),Z2361,(R Z3263 u123 123),(R Z1338 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),Z1750,(R Z2645 u123 123),(R Z3931 u48 48)⟩,⟨(R u80 Z810 80),(R u37 Z1910 37),Z2814,Z4037⟩,⟨(R u85 Z1103 85),Z2161,(R u121 Z2978 121),(R Z4140 u48 48)⟩,⟨(R u85 Z1487 85),Z2398,Z3327,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1544,(R u80 Z2470 80),Z3632⟩,⟨Z491,Z1796,Z2677,Z3955⟩,⟨Z923,(R u101 Z1986 101),Z2862,Z4087⟩,⟨Z1180,Z2253,(R u121 Z3143 121),Z1180⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u80 Z1640 80) 96),(R Z2562 u178 178),Z3774⟩,⟨Z513,(R (R Z1843 u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),Z3981⟩,⟨(R u91 Z971 91),Z2049,(R u57 Z2924 57),Z4108⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2329,Z3209,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z177,Z1712,(R Z2615 u179 179),Z3910⟩,⟨Z645,(R u101 Z1891 101),Z2794,Z4022⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),Z2946,Z4126⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2368,(R u96 Z3299 96),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R Z455 u75 75),Z1754,(R u60 Z2649 60),Z3935⟩,⟨(R u96 (R u80 Z819 80) 96),(R u101 Z1936 101),Z2829,(R Z4041 u48 48)⟩,⟨(R u85 Z1109 85),Z2167,(R u121 Z2982 121),Z4144⟩,⟨Z1507,Z2402,Z3491,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1573,(R u80 Z2477 80),Z3645⟩,⟨Z498,Z1800,Z2685,Z3960⟩,⟨Z927,(R u101 Z1996 101),(R (R Z2885 u64 64) u184 184),Z4093⟩,⟨(R u96 Z1213 96),Z2260,Z3166,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u80 Z1648 80) 96),Z2579,Z3820⟩,⟨Z521,Z1851,Z2766,Z3995⟩,⟨(R u91 Z982 91),Z2056,(R (R u57 Z2929 57) u185 185),Z4113⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2346,(R (R Z3233 u64 64) u191 191),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z183,Z1727,(R Z2620 u179 179),Z3920⟩,⟨(R (R Z692 u16 16) u142 142),(R u101 Z1896 101),Z2799,Z4026⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),(R u60 (R u57 Z2950 57) 60),Z4131⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2374,(R u96 Z3306 96),(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨Z466,Z1761,Z2654,Z3940⟩,⟨(R u80 Z825 80),Z1957,Z2839,Z4045⟩,⟨(R u21 Z1130 21),(R (R Z2191 u44 44) u171 171),(R u57 Z3010 57),Z4149⟩,⟨Z1520,Z2413,Z3506,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 (R u91 Z1584 91) 96),Z2488,Z3668⟩,⟨Z502,Z1811,(R Z2694 u124 124),Z3970⟩,⟨(R Z932 u81 81),Z2017,Z2910,Z4099⟩,⟨Z1221,(R Z2270 u124 124),(R (R Z3181 u64 64) u190 190),Z1221⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1666 1) 37),Z2589,Z3866⟩,⟨Z565,Z1867,Z2770,Z4003⟩,⟨Z1016,Z2061,(R u121 Z2934 121),Z4117⟩,⟨Z1334,(R Z2351 u48 48),(R Z3258 u123 123),Z1334⟩⟩,⟨⟨Z258,Z1734,Z2639,Z3927⟩,⟨Z737,Z1905,Z2806,Z4030⟩,⟨(R u21 Z1080 21),(R (R Z2140 u44 44) u170 170),(R u57 Z2954 57),(R Z4135 u48 48)⟩,⟨(R Z1470 u157 157),Z2380,Z3319,(R Z1470 u157 157)⟩⟩,⟨⟨Z475,Z1771,Z2659,Z3947⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1961 37),Z2849,Z4079⟩,⟨(R u21 Z1142 21),(R (R Z2195 u44 44) u171 171),(R u57 Z3106 57),Z4155⟩,⟨(R u96 Z1530 96),Z2418,Z3524,(R u96 Z1530 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z1541 96),Z2434,Z3608⟩,⟨Z480,Z1785,(R u60 Z2667 60),(R Z3952 u48 48)⟩,⟨Z920,(R u37 Z1974 37),Z2856,Z4084⟩,⟨(R u85 Z1166 85),(R (R Z2222 u75 75) u123 123),(R u121 Z3132 121),Z4163⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1596 91),Z2541,Z3752⟩,⟨Z507,Z1819,(R u37 (R u21 Z2720 21) 37),Z3977⟩,⟨Z968,Z2043,(R u57 Z2921 57),(R Z4105 u48 48)⟩,⟨Z1235,(R u101 Z2311 101),Z3206,Z1235⟩⟩,⟨⟨Z174,(R u101 (R u65 Z1698 65) 101),Z2594,Z3905⟩,⟨(R (R Z615 u75 75) u92 92),(R u37 (R Z1888 u5 5) 37),Z2790,Z4017⟩,⟨(R Z1039 u92 92),(R u57 Z2076 57),(R u121 Z2943 121),Z4123⟩,⟨(R Z1340 u92 92),Z2362,Z3292,(R Z1340 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),Z1751,(R Z2646 u123 123),Z3932⟩,⟨(R u96 (R u80 Z813 80) 96),(R u37 Z1911 37),Z2815,Z4038⟩,⟨(R u85 Z1104 85),Z2164,(R u121 Z2979 121),Z4141⟩,⟨(R u85 Z1488 85),Z2399,Z3328,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1551,(R u80 Z2471 80),Z3635⟩,⟨Z492,Z1797,Z2679,Z3956⟩,⟨Z924,(R u101 Z1987 101),(R (R Z2880 u64 64) u184 184),Z4088⟩,⟨Z1182,Z2254,(R u121 Z3144 121),Z1182⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1641 96),(R Z2563 u178 178),Z3810⟩,⟨Z516,(R (R Z1844 u44 44) u164 164),(R u101 (R u85 Z2746 85) 101),Z3983⟩,⟨Z972,Z2051,(R u57 Z2925 57),Z4109⟩,⟨(R u121 Z1268 121),Z2335,Z3210,(R u121 Z1268 121)⟩⟩,⟨⟨Z179,Z1723,(R Z2616 u179 179),Z3913⟩,⟨(R Z666 u69 69),(R u101 Z1892 101),Z2795,Z4023⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R u60 (R u57 Z2947 57) 60),Z4127⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2369,(R u96 Z3300 96),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z459,Z1755,Z2650,Z3936⟩,⟨(R u96 (R u80 Z820 80) 96),(R u101 Z1937 101),Z2830,Z4042⟩,⟨(R u85 Z1110 85),Z2168,(R u60 (R u57 Z3000 57) 60),Z4146⟩,⟨Z1510,(R Z2404 u48 48),Z3500,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1574 u27 27) u32 32),(R u80 Z2479 80),Z3661⟩,⟨Z499,Z1801,Z2686,Z3963⟩,⟨Z928,(R u101 Z1997 101),Z2889,Z4094⟩,⟨Z1215,Z2262,Z3178,Z1215⟩⟩,⟨⟨(R Z139 u75 75),(R u96 (R u80 Z1652 80) 96),Z2583,Z3823⟩,⟨Z525,Z1853,Z2767,Z3997⟩,⟨(R Z985 u81 81),Z2057,(R u121 Z2931 121),Z4114⟩,⟨Z1288,Z2347,(R (R Z3234 u64 64) u191 191),Z1288⟩⟩,⟨⟨Z186,Z1728,Z2627,Z3922⟩,⟨(R (R Z697 u16 16) u142 142),(R u101 Z1898 101),Z2802,Z4027⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2117,(R u57 Z2951 57),Z4132⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2375,(R u96 Z3310 96),(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨Z469,Z1763,(R u60 Z2655 60),Z3941⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,Z2840,Z4046⟩,⟨(R u21 Z1131 21),(R (R Z2192 u44 44) u171 171),(R u57 Z3011 57),Z4150⟩,⟨(R Z1521 u32 32),Z2414,Z3517,(R Z1521 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 (R u91 Z1585 91) 96),(R u57 Z2490 57),Z3670⟩,⟨Z503,Z1813,(R Z2699 u124 124),(R Z3972 u48 48)⟩,⟨(R Z934 u81 81),Z2023,Z2911,Z4100⟩,⟨(R u96 Z1223 96),(R u37 Z2278 37),(R (R Z3182 u64 64) u190 190),(R u96 Z1223 96)⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1672 1) 37),Z2590,Z3868⟩,⟨(R u28 Z579 28),Z1868,Z2771,Z4006⟩,⟨Z1019,Z2064,(R u121 Z2939 121),Z4118⟩,⟨(R Z1335 u92 92),(R Z2353 u48 48),(R Z3259 u123 123),(R Z1335 u92 92)⟩⟩,⟨⟨Z261,Z1735,(R Z2641 u123 123),Z3928⟩,⟨(R u80 Z804 80),(R u37 Z1906 37),Z2811,Z4032⟩,⟨(R u21 Z1081 21),(R (R Z2141 u44 44) u170 170),(R u57 Z2955 57),(R Z4136 u48 48)⟩,⟨(R u85 Z1475 85),Z2382,Z3321,(R u85 Z1475 85)⟩⟩,⟨⟨Z476,Z1773,(R u60 Z2661 60),Z3948⟩,⟨Z883,(R u37 Z1969 37),Z2850,Z4080⟩,⟨(R u21 Z1144 21),(R Z2217 u123 123),(R u57 Z3111 57),Z4158⟩,⟨(R u96 Z1537 96),Z2420,Z3525,(R u96 Z1537 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
