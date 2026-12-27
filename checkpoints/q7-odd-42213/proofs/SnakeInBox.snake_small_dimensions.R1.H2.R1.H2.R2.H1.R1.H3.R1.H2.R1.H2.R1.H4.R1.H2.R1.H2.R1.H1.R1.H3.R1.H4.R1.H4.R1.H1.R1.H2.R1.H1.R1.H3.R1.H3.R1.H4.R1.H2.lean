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
private def s2755306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953475846196) (lf 57349) (lf 57349)) (lf 16040583343) (lf 14430150867) (lf 9445818464107209818288)) (node (node (lf 110512261177481) (lf 139654083887216) (lf 110512261177481) (lf 110512261177481)) (lf 68723570810925) (lf 8389369933) (lf 563017031415988284)) (node (lf 10268876937) (lf 97926090784102505085681668) (lf 130307497435301) (lf 3350935)) (node (lf 11745435815) (lf 1794243) (lf 1941613) (lf 92369446043676))) (node (node (node (lf 4630585349) (lf 16107044931) (lf 4630585349) (lf 4630585349)) (lf 132503030833297) (lf 134705007206597) (lf 2007251)) (node (lf 14027202705) (lf 139100905971885) (lf 1826911) (lf 572024230268092478)) (node (lf 1302559) (lf 47834058006599) (lf 128108608413863) (lf 3211615)) (node (lf 92919941079177) (lf 15906611405) (lf 132507057627309) (lf 98966650126366))) (node (node (node (lf 1543626759) (lf 125358553464916) (lf 1543626759) (lf 1543626759)) (lf 3557072917) (lf 122610110881991) (lf 8389566517)) (node (lf 46731190509573) (lf 12819226783) (lf 105785658223678075989245982) (lf 3227907)) (node (lf 1286289) (lf 118211393151111) (lf 7047274537) (lf 9663963152)) (node (lf 1925295) (lf 16040730831) (lf 110621361578709332567834702) (lf 13422362659))) (node (node (node (lf 40133852274697) (lf 15772450916) (lf 40133852274697) (lf 40133852274697)) (lf 434217) (lf 14967087323) (lf 2056315)) (node (lf 117108257235077) (lf 565315) (lf 753744) (lf 3227943)) (node (lf 99517145063557) (lf 119310502109321) (lf 132506789388489) (lf 92369177608216)) (node (lf 15906349229) (lf 62127843385361) (lf 9372022478413690945710) (lf 125355600674856)))) (node (node (node (node (lf 286739) (lf 13423370312) (lf 286739) (lf 286739)) (lf 62125695688745) (lf 14430134419) (lf 958563)) (node (lf 7379454313395251101828) (lf 12685107381) (lf 68725718556701) (lf 141304224522429)) (node (lf 1269787) (lf 125907840344261) (lf 9003056068993060733092) (lf 3211591)) (node (lf 15503532199) (lf 5436448837) (lf 68727060930637) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 17046683715) (lf 10000343173) (lf 10000343173)) (lf 16174686353) (lf 9003002018649834406036) (lf 2056371)) (node (lf 3422724115) (lf 1564735) (lf 6376054863) (lf 1153061709118554302)) (node (lf 14966579355) (lf 56629748359175) (lf 1044962122311188646) (lf 3309933)) (node (lf 792726454291169416) (lf 1695823) (lf 139104127393965) (lf 116558836432926))) (node (node (node (lf 4765048839) (lf 131955623329876) (lf 4765048839) (lf 4765048839)) (lf 134702322458773) (lf 122060287959238) (lf 16980549861)) (node (lf 83418980732527781374738436) (lf 17114325167) (lf 140202699579599) (lf 3350935)) (node (lf 319523) (lf 8486466157489704943750) (lf 7047258185) (lf 13087408144)) (node (lf 3288703013) (lf 16040845519) (lf 132507192058063) (lf 15435874339))) (node (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 4094124083) (lf 14967070875) (lf 8523833435)) (node (lf 117110136348821) (lf 1614019) (lf 15504023779) (lf 3195179)) (node (lf 125906229502117) (lf 8560262138234951729288) (lf 1080992019110461640) (lf 109961363914776)) (node (lf 3288719399) (lf 132505178579145) (lf 62129722499121) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 62125695639569) (lf 522468140014780484) (lf 974899)) (node (lf 17043571204103) (lf 139100906021021) (lf 121510733455517) (lf 9445872513900345000124)) (node (lf 120407060603027) (lf 125907571875973) (lf 61029942616135) (lf 3162443)) (node (lf 127005338427527) (lf 7315497029) (lf 68726792233005) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (lf 12550840499) (lf 1761367) (lf 1126034062429536434)) (node (lf 945853788618653843) (lf 1432213954964701214) (lf 6375989279) (lf 141304359002353)) (node (lf 10671595673) (lf 98531217785703672605851654) (lf 62129454243941) (lf 3309935)) (node (lf 1044931881915941000) (lf 6375989319) (lf 1957999) (lf 15771877406))) (node (node (node (lf 891803995215036551) (lf 126458199326806) (lf 891803995215036551) (lf 891803995215036551)) (lf 1098977826827436180) (lf 119311441666201) (lf 16443547829)) (node (lf 117108257235091) (lf 1564849) (lf 1004422578034032798) (lf 3211543)) (node (lf 55528357437477) (lf 468414498119122952) (lf 62129453998121) (lf 126453501706256)) (node (lf 7315234853) (lf 7583965263) (lf 132507191861423) (lf 16912449571))) (node (node (node (lf 110512261111943) (lf 139653412798566) (lf 110512261111943) (lf 110512261111943)) (lf 16845873339) (lf 6241869909) (lf 16980598971)) (node (lf 7822230220957683957892) (lf 1613893) (lf 59930162274341) (lf 3178801)) (node (lf 1026915284316102788) (lf 12175328519692063703106) (lf 893035) (lf 126454038577176)) (node (lf 7449468967) (lf 941365585509941392) (lf 508966138500743216) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 16174686383) (lf 121510599237829) (lf 811091)) (node (lf 96217938911367) (lf 12684992669) (lf 139103053717661) (lf 2089087)) (node (lf 981886983818403986) (lf 7822338331541218279556) (lf 4353900032388126785574) (lf 3293515)) (node (lf 26940786663461) (lf 15906513101) (lf 132507057823949) (lf 138548935098396))) (node (node (node (lf 7231862348606289805445) (lf 131954818023496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550824083) (lf 423386199232135190) (lf 958549)) (node (lf 46732801122323) (lf 17114325179) (lf 69825364451359) (lf 141304291885296)) (node (lf 1302681) (lf 127008023060679) (lf 7584161895) (lf 3219847)) (node (lf 1433773) (lf 7449731087) (lf 69826572574799) (lf 11274616867))) (node (node (node (lf 13745036271621) (lf 138552827412566) (lf 13745036271621) (lf 13745036271621)) (lf 1556658) (lf 119311374549144) (lf 974935)) (node (lf 86321931657349) (lf 2105533) (lf 6308986960) (lf 3326235)) (node (lf 88253503491431971867082756) (lf 119310502125705) (lf 128108608659625) (lf 139647641436176)) (node (lf 12685025453) (lf 7583965261) (lf 140203773255855) (lf 13087604776))) (node (node (node (lf 92919001325701) (lf 16913358972) (lf 92919001325701) (lf 92919001325701)) (lf 9224227824150620029082) (lf 68725718605853) (lf 2072701)) (node (lf 47830836371475) (lf 46734143692805) (lf 4280131071041755185188) (lf 3326269)) (node (lf 25841275035655) (lf 1925325) (lf 1941739) (lf 138548666662936)) (node (lf 12819243183) (lf 6107603027) (lf 141303419347153) (lf 125356405981236))))) (node (node (node (node (node (lf 286725) (lf 138550545711156) (lf 286725) (lf 286725)) (lf 8781505959783715618958) (lf 14698586323) (lf 9445818464106941382832)) (node (node (lf 110512261243017) (lf 139654889193596) (lf 110512261243017) (lf 110512261243017)) (lf 68723570810909) (lf 6241755165) (lf 563017030879117372)) (node (lf 14563877013) (lf 97926681079912863791333380) (lf 9003074085041039229124) (lf 3178821)) (node (lf 96218610196615) (lf 1925339) (lf 68727060930661) (lf 98966515908636))) (node (node (node (lf 1409392645) (lf 16107724912) (lf 1409392645) (lf 1409392645)) (lf 11879653521) (lf 121510330671253) (lf 2007219)) (node (lf 7674638247921714299016) (lf 139100905971869) (lf 6376087639) (lf 572022031244836926)) (node (lf 34636696838159) (lf 56630151028807) (lf 131407143297191) (lf 3318163)) (node (lf 128104447402149) (lf 14832738445) (lf 139104127590605) (lf 10603749406))) (node (node (node (lf 4764852231) (lf 126458065109076) (lf 4764852231) (lf 4764852231)) (lf 33538661720085) (lf 999917878962176198) (lf 7852564565)) (node (lf 46732801187861) (lf 17114325167) (lf 140202699612375) (lf 3252619)) (node (lf 1253521) (lf 127008023044231) (lf 7584161893) (lf 92368640737296)) (node (lf 1925307) (lf 14966972615) (lf 110620845065368920025317422) (lf 14227767331))) (node (node (node (lf 40134926016521) (lf 131956697071716) (lf 40134926016521) (lf 40134926016521)) (lf 434201) (lf 14832853147) (lf 8523849851)) (node (lf 117110136316053) (lf 581699) (lf 1859683) (lf 3309863)) (node (lf 125906229469349) (lf 8560262142083443769540) (lf 132506789388457) (lf 98966247473176)) (node (lf 15906218125) (lf 7583965201) (lf 1974385) (lf 126455112319016)))) (node (node (node (node (lf 548883) (lf 14227767363) (lf 548883) (lf 548883)) (lf 26941055115281) (lf 14698569875) (lf 958547)) (node (lf 24740957921293) (lf 12685107357) (lf 68725718491165) (lf 139104127525053)) (node (lf 10404369013426366930962) (lf 112713432342661) (lf 9003074083391570215076) (lf 3227975)) (node (lf 127004935774343) (lf 6241787981) (lf 68727060930605) (lf 116558702215196))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (lf 1466419) (lf 9002984002601856041108) (lf 1859795)) (node (lf 10403094675) (lf 69823216705567) (lf 8523604055) (lf 1153061709118423230)) (node (lf 14966579343) (lf 56630687948871) (lf 1071984270166769830) (lf 3211631)) (node (lf 1044931881915957412) (lf 5436465223) (lf 8855504637150434525356) (lf 117658348077086))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 846776247694688404) (lf 122060220809414) (lf 16980549845)) (node (lf 83418980840616371454885892) (lf 17114325151) (lf 122609976598687) (lf 3326223)) (node (lf 417827) (lf 1646665) (lf 7047258153) (lf 109960827043856)) (node (lf 4094042157) (lf 1712209) (lf 132507192058031) (lf 876579))) (node (node (node (lf 110510650499207) (lf 15772467302) (lf 110510650499207) (lf 110510650499207)) (lf 8254906427) (lf 16846119067) (lf 8523833403)) (node (lf 117110136283269) (lf 1630403) (lf 1053968771944571074) (lf 3244331)) (node (lf 125905692565637) (lf 8560262142083443769480) (lf 1080992019110461608) (lf 116558433779736)) (node (lf 4228259887) (lf 114912724066449) (lf 508967238281003088) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 11215841098488869093392) (lf 522468140014780436) (lf 1007715)) (node (lf 9961593105863934074886) (lf 12685058221) (lf 139103053766813) (lf 9445872513899808129212)) (node (lf 120409073885339) (lf 125908377247941) (lf 61029808136231) (lf 3195211)) (node (lf 15503515783) (lf 7315628109) (lf 110016824881924623630434348) (lf 10469859356))) (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (lf 12148170899) (lf 52232641470535) (lf 2007157)) (node (lf 1220629) (lf 1432213954964602910) (lf 8523603999) (lf 17249067261)) (node (lf 10671595665) (lf 98531217821735768159698950) (lf 7047274597) (lf 3342703)) (node (lf 368675) (lf 7449731143) (lf 69826572574823) (lf 131951999451166))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 9002857884217955877012) (lf 119311307448473) (lf 16443416757)) (node (lf 99516339626131) (lf 17248542897) (lf 1144036915530023070) (lf 3277079)) (node (lf 55528894308389) (lf 468418346611163144) (lf 7047028777) (lf 15771762704)) (node (lf 7315365933) (lf 5436465169) (lf 140203773452495) (lf 17046683683))) (node (node (node (lf 84122371432581) (lf 16107044971) (lf 84122371432581) (lf 84122371432581)) (lf 12819325083) (lf 8389369947) (lf 17114816731)) (node (lf 47830433718291) (lf 46734412161093) (lf 4280131071041755430980) (lf 3326257)) (node (lf 1026919682362613892) (lf 1695949) (lf 909419) (lf 10201423896)) (node (lf 7449600047) (lf 1080978823360118928) (lf 141303419363565) (lf 109963242962996)))) (node (node (node (node (lf 106662426886276) (lf 1925187) (lf 106662426886276) (lf 106662426886276)) (lf 11879686313) (lf 121510599237781) (lf 4501537042519412064306)) (node (lf 927828394321764486) (lf 16980091053) (lf 139103053652125) (lf 572024230805094494)) (node (lf 1286173) (lf 8412634141899923931268) (lf 4353927054535982366758) (lf 3342667)) (node (lf 26940786663433) (lf 14832738501) (lf 132507057823917) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 138551887888456) (lf 1105927) (lf 1105927)) (lf 1482805) (lf 531476438915366934) (lf 958517)) (node (lf 46731190542357) (lf 1564847) (lf 69825364418639) (lf 3162371)) (node (lf 1302673) (lf 118210990497927) (lf 62129454243913) (lf 83572547584016)) (node (lf 1532077) (lf 4058707078566841466894) (lf 69826572574767) (lf 12080021539))) (node (node (node (lf 40133315338245) (lf 139652339056726) (lf 40133315338245) (lf 40133315338245)) (lf 1458342) (lf 119311240331416) (lf 8523800679)) (node (lf 99516339658901) (lf 2105521) (lf 770140) (lf 3178789)) (node (lf 99517413531813) (lf 128106595147913) (lf 132506789404873) (lf 85772107743256)) (node (lf 15906250925) (lf 5436448785) (lf 9372026984762366017742) (lf 109962437656616))) (node (node (node (lf 110511187370117) (lf 17046683755) (lf 110511187370117) (lf 110511187370117)) (lf 1548349) (lf 6241820749) (lf 68727732019293)) (node (lf 10256524826167014998022) (lf 55530236715013) (lf 130307497681061) (lf 3211583)) (node (lf 56628003282983) (lf 1695939) (lf 1958123) (lf 139648178307096)) (node (lf 16040468655) (lf 5704933395) (lf 9445818464107210014928) (lf 126455917625396))))) (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 1450033) (lf 14295916691) (lf 9445818463007429755056)) (node (lf 6198790635083801870468) (lf 68723570745373) (lf 8389369885) (lf 563013732344234044)) (node (lf 14563877001) (lf 97926681115943859833552900) (lf 9003074085041039229092) (lf 3227973)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 62129722662989) (lf 10469531676))) (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (lf 16174686377) (lf 9003002018649834406084) (lf 2056419)) (node (lf 1204243) (lf 139100905906333) (lf 8523604059) (lf 141304358756543)) (node (lf 423355409148067854) (lf 56630687899719) (lf 1071984270166999238) (lf 3309923)) (node (lf 128104984289447) (lf 15906480269) (lf 139104127590573) (lf 13087522846))) (node (node (node (lf 2617434119) (lf 14227955796) (lf 2617434119) (lf 2617434119)) (lf 4279914870218672078868) (lf 122060287959250) (lf 7852564533)) (node (lf 46732801122309) (lf 17114325151) (lf 122610245099679) (lf 3293443)) (node (lf 86871888822416) (lf 7896134315035445444742) (lf 62129454227529) (lf 98965710602256)) (node (lf 128655344124076) (lf 16040714439) (lf 110621361578709332567638062) (lf 14362001443))) (node (node (node (lf 40134926082057) (lf 138553766936676) (lf 40134926082057) (lf 40134926082057)) (lf 335897) (lf 14967070931) (lf 8389615707)) (node (lf 99516339626117) (lf 680003) (lf 6913040483) (lf 3326247)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 128108474212521) (lf 10201096216)) (node (lf 8707709976289488437388) (lf 101553901283135817486237712) (lf 62129856946257) (lf 11275165736)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228676692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672361) (lf 1744981) (lf 1007735)) (node (lf 774704907479523460) (lf 16980091067) (lf 105181121517887267174711324) (lf 9445872513900345131228)) (node (lf 87421711769747) (lf 125908377215173) (lf 9003074085041038983332) (lf 3293511)) (node (lf 11745419399) (lf 7315529805) (lf 68726792429645) (lf 117658213859356))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 11289668610479358230546) (lf 9003002017000365523092) (lf 1859763)) (node (lf 12013707411) (lf 69823216607263) (lf 6376054815) (lf 1153061708313116862)) (node (lf 14966841503) (lf 56630687883271) (lf 1071983720075411622) (lf 3260783)) (node (lf 1044928033423917192) (lf 6376005711) (lf 9298240007368015970476) (lf 125354929586206))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 1098981675319574692) (lf 119311441764553) (lf 16980549813)) (node (lf 86321931657363) (lf 140200551768223) (lf 140202699579551) (lf 3178773)) (node (lf 811043) (lf 44535120453701) (lf 7584161865) (lf 116557896908816)) (node (lf 7315267629) (lf 5436465225) (lf 140203907735759) (lf 1925155))) (node (node (node (lf 92919001325703) (lf 131956831289446) (lf 92919001325703) (lf 92919001325703)) (lf 12819341499) (lf 9224371956933029675162) (lf 17114833147)) (node (lf 6641530511650192507012) (lf 1728707) (lf 1876069) (lf 3309867)) (node (lf 125906229436549) (lf 8560262142083443753096) (lf 1049465172316979368) (lf 117657945423896)) (node (lf 7449485359) (lf 132505178579089) (lf 508967238281003056) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 11879702697) (lf 522464291522641940) (lf 1007699)) (node (lf 87420906365063) (lf 12685058205) (lf 139103053717709) (lf 9335178535360133824700)) (node (lf 120407194820755) (lf 125907840311429) (lf 4353927054535982596166) (lf 3244363)) (node (lf 1035923583082487942) (lf 14027432133) (lf 110016824868412175078228012) (lf 15771861020))) (node (node (node (lf 13221666949) (lf 13422649416) (lf 13221666949) (lf 13221666949)) (lf 1532083) (lf 52232641372183) (lf 1024117)) (node (lf 46730922074131) (lf 1564859) (lf 69825364451415) (lf 17249067249)) (node (lf 1302685) (lf 118211393167559) (lf 57731273498697) (lf 3252619)) (node (lf 483375) (lf 5302181903) (lf 62129856897103) (lf 138549069316126))) (node (node (node (lf 40133852209159) (lf 15772336214) (lf 40133852209159) (lf 40133852209159)) (lf 1098981675319459988) (lf 119311374647496) (lf 1040503)) (node (lf 117108525670547) (lf 2105535) (lf 6376104017) (lf 3326231)) (node (lf 55528894341157) (lf 468418346611146760) (lf 132506789404901) (lf 131951059927056)) (node (lf 3984766962290204639244) (lf 5436448841) (lf 140203773452463) (lf 98967321215016))) (node (node (node (lf 92918464454789) (lf 16108052592) (lf 92918464454789) (lf 92918464454789)) (lf 16845889723) (lf 6241869853) (lf 17114816699)) (node (lf 47830836387863) (lf 55530505183301) (lf 4280131071041755430948) (lf 3326259)) (node (lf 1026919682631049348) (lf 1679555) (lf 876643) (lf 15771828248)) (node (lf 4058562945784431820814) (lf 1728595) (lf 132507192107217) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 1597547) (lf 1089541) (lf 1089541)) (lf 132503030833321) (lf 134704738771141) (lf 2056437)) (node (lf 1187857) (lf 16980091037) (lf 995415378645057692) (lf 572024230805094462)) (node (lf 14832345237) (lf 8412670172895966150788) (lf 131407277777095) (lf 3178833)) (node (lf 3288670245) (lf 15906480325) (lf 139104396091597) (lf 10603487262))) (node (node (node (lf 1543577607) (lf 139651399532616) (lf 1543577607) (lf 1543577607)) (lf 4094074931) (lf 531472590289027094) (lf 8389566565)) (node (lf 46730922074117) (lf 1564831) (lf 69825364418591) (lf 3187075)) (node (lf 10537345169) (lf 127007083520135) (lf 62129454243881) (lf 85771570872336)) (node (lf 1925293) (lf 14027448519) (lf 69826438291535) (lf 548899))) (node (node (node (lf 40133852209157) (lf 126459138850916) (lf 40133852209157) (lf 40133852209157)) (lf 1556646) (lf 1794139) (lf 8523800663)) (node (lf 117108525703317) (lf 140750240579760) (lf 6308986960) (lf 3227941)) (node (lf 95119098552453) (lf 114912455598217) (lf 132506789404841) (lf 86871619387416)) (node (lf 12684992677) (lf 7583965257) (lf 8855513644349823500462) (lf 116559507521576))) (node (node (node (lf 110512261111941) (lf 17047576702) (lf 110512261111941) (lf 110512261111941)) (lf 68723570860085) (lf 8389369941) (lf 563017031416119388)) (node (lf 1253401) (lf 55531042086981) (lf 130307766132901) (lf 3309887)) (node (lf 56627600613383) (lf 1794255) (lf 1925347) (lf 86871887822876)) (node (lf 12819226791) (lf 6107619411) (lf 9445818464107210014896) (lf 12080472116))))) (node (node (node (node (node (lf 548871) (lf 13422362691) (lf 548871) (lf 548871)) (lf 26941189333009) (lf 14698602707) (lf 1007733)) (node (lf 7379382255801213173892) (lf 11658617006051033448476) (lf 68725718556749) (lf 141304224653501)) (node (lf 118757524668552) (lf 117111747322053) (lf 8707908163813707907236) (lf 3342661)) (node (lf 11342766215) (lf 1679437) (lf 62129722662957) (lf 13087506460))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 8117540287063797563540) (lf 2056403)) (node (lf 1543675923) (lf 9298010295745849426076) (lf 6376087583) (lf 1153061709118554334)) (node (lf 423372451913875470) (lf 47833655336967) (lf 1071984270166999206) (lf 3178861)) (node (lf 128104447385737) (lf 8707854109071898083468) (lf 130307497500845) (lf 109961766567966))) (node (node (node (lf 4764917767) (lf 15772319828) (lf 4764917767) (lf 4764917767)) (lf 99517816152213) (lf 118761685926086) (lf 7852433461)) (node (lf 83417800140907063963435012) (lf 140200551866527) (lf 140202699612319) (lf 3326211)) (node (lf 303139) (lf 8486430125394151096454) (lf 62129454227497) (lf 9664225296)) (node (lf 1417261) (lf 13893165199) (lf 140203907735783) (lf 15301640227))) (node (node (node (lf 84122371432583) (lf 139653278580836) (lf 84122371432583) (lf 84122371432583)) (lf 4228358203) (lf 16846151899) (lf 8389615675)) (node (lf 117108525670533) (lf 811075) (lf 106993846205060452603936802) (lf 3162411)) (node (lf 99517413499013) (lf 8560226109437932765320) (lf 132506789159081) (lf 13087473688)) (node (lf 1433647) (lf 132505178595529) (lf 62129722695729) (lf 15771959336)))) (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (lf 62125695672337) (lf 51132995510293) (lf 974931)) (node (lf 918828892453707908) (lf 139100906021045) (lf 139103053766869) (lf 9445872513900345131196)) (node (lf 120407194837147) (lf 117111478853765) (lf 1892455) (lf 3342663)) (node (lf 15503581351) (lf 6241755205) (lf 68726792429613) (lf 125354795368476))) (node (node (node (lf 11074117765) (lf 117661166649416) (lf 11074117765) (lf 11074117765)) (lf 1482931) (lf 9003002018649834291348) (lf 1728691)) (node (lf 14161191059) (lf 1432179320012783646) (lf 8523604047) (lf 1148555359906676926)) (node (lf 999903581552459918) (lf 98530627489893313900199942) (lf 1908841) (lf 3285391)) (node (lf 1044931881915957384) (lf 7449747535) (lf 9298226494919463764140) (lf 126454441230366))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 1098981675319574676) (lf 119311441764505) (lf 16443547861)) (node (lf 99516071190675) (lf 1564861) (lf 140202699514015) (lf 3227925)) (node (lf 1351717) (lf 468418346611163204) (lf 7584161833) (lf 117657408552976)) (node (lf 4094009381) (lf 62127843434569) (lf 140203907735727) (lf 16107044899))) (node (node (node (lf 110511187370119) (lf 138553901154406) (lf 110511187370119) (lf 110511187370119)) (lf 12685107379) (lf 1810525) (lf 16980599003)) (node (lf 7822122132367603810436) (lf 1859779) (lf 59930162520133) (lf 3326251)) (node (lf 810742502202318980) (lf 647235) (lf 1080992018976014504) (lf 125354526933016)) (node (lf 4228243495) (lf 132505178546321) (lf 508967238012370992) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 15435874371) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 522468140014665748) (lf 1007667)) (node (lf 96216999387271) (lf 16980091061) (lf 121510330736797) (lf 9445872510601273245884)) (node (lf 981886983952629915) (lf 125908377182341) (lf 4353927054535982596134) (lf 3260747)) (node (lf 1384489) (lf 14832771277) (lf 139104396091621) (lf 131951865233436))) (node (node (node (lf 13221798021) (lf 15772221512) (lf 13221798021) (lf 13221798021)) (lf 1466515) (lf 531476438915366982) (lf 958565)) (node (lf 46731190509587) (lf 12819325087) (lf 52232909938719) (lf 17249050865)) (node (lf 10671562897) (lf 127007486189767) (lf 57731273498665) (lf 3187075)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 62129856897071) (lf 139648580960286))) (node (node (node (lf 40134925950983) (lf 131955757547606) (lf 40134925950983) (lf 40134925950983)) (lf 12752142502) (lf 119311374647448) (lf 974951)) (node (lf 117110136283283) (lf 1548465) (lf 6308986960) (lf 3277083)) (node (lf 55528894275589) (lf 114912455614601) (lf 128108608659657) (lf 138548129792016)) (node (lf 11879686309) (lf 62127843418185) (lf 131407143362735) (lf 11274838056))) (node (node (node (lf 110510650499205) (lf 16912449643) (lf 110510650499205) (lf 110510650499205)) (lf 16845856923) (lf 68725718605909) (lf 16846119099)) (node (lf 47830433718279) (lf 55531042054213) (lf 4280113054993776934948) (lf 3178813)) (node (lf 1368103) (lf 1794253) (lf 1007723) (lf 131951596797976)) (node (lf 11879702695) (lf 5839167571) (lf 132507192107185) (lf 117659824472116)))) (node (node (node (node (lf 1409359877) (lf 1925315) (lf 1409359877) (lf 1409359877)) (lf 16174686381) (lf 119311307415701) (lf 2007267)) (node (lf 216182128902242312) (lf 103915996946589) (lf 1135028616763637916) (lf 572024230804963390)) (node (lf 8117414155484147122316) (lf 1630279) (lf 131407277777063) (lf 3178845)) (node (lf 3837138962656239321096) (lf 13758931085) (lf 139104396091565) (lf 92369580261406))) (node (node (node (lf 4764803079) (lf 117661971955796) (lf 4764803079) (lf 4764803079)) (lf 4094074917) (lf 531476438915268630) (lf 8389566549)) (node (lf 46732801155093) (lf 2089151) (lf 69825364353055) (lf 3195139)) (node (lf 1286297) (lf 127008023109831) (lf 7047274569) (lf 86871082516496)) (node (lf 1532079) (lf 14966989007) (lf 69826438291503) (lf 1597475))) (node (node (node (lf 40134925950981) (lf 15301697636) (lf 40134925950981) (lf 40134925950981)) (lf 12752142502) (lf 6376104027) (lf 7986798679)) (node (lf 99516071190661) (lf 1597507) (lf 770128) (lf 3211559)) (node (lf 125905692598437) (lf 128107668906181) (lf 128108608430249) (lf 10200834072)) (node (lf 15906218149) (lf 5436416017) (lf 9372026984762365821102) (lf 117659019165736))) (node (node (node (lf 92919001391241) (lf 138554572243056) (lf 92919001391241) (lf 92919001391241)) (lf 68723570860061) (lf 6241820701) (lf 563017031416119356)) (node (lf 13745371906056) (lf 55531042021381) (lf 128108474179749) (lf 3326271)) (node (lf 10846892702916925472774) (lf 1925327) (lf 2056427) (lf 10469269532)) (node (lf 16040452263) (lf 5839151123) (lf 8892402629997261095088) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x952442c325086d 0x962125c24b0c46 0x5841254255845e 0x198c34f488781ca) (w 0x222e1fb843a9113 0x223633e86150821 0xae615c82c30389 0x223e30786150d3d)) (q (w 0x10e621f860f0871 0x10fe34b861d0d25 0x93a307c4ad0871 0x13242214693852a) (w 0x224619284388d2f 0x97a449c48109b5 0x225616486a903fe 0x141e283861f0a19))) (q (q (w 0x1a9a286c62d0a4d 0xd418d48978c4e 0x1a3421284290b2e 0x2266201864b0cde) (w 0x109e2178621084d 0x10be325866d0d19 0x1a0244dc3f70825 0xc3c215489d8cc6)) (q (w 0x183a450c0eb113f 0x165c3fc460f81ea 0x712451c8011006 0x145215bc2b70582) (w 0x1acc34848a589ca 0x38c21448a78cda 0x22ae39c87129153 0x22b614b864d114d)))) (q (q (q (w 0x17ba457c4cd0889 0xb2c12e48b18a72 0x22d630c84f69167 0x140a45bc2cb04b1) (w 0x159428148b98b2e 0x22f60c485289177 0xce422348bf8672 0x230e331869a9183)) (q (w 0x231621b86150d35 0x105a463c4ab09bd 0x232623f84178c72 0x1a3a465c3070849) (w 0x194c45448cd8cda 0x58c43081c49153 0xcec22448cf82b6 0x234e32a869c91a3))) (q (q (w 0x3ea46ac13f0ef9 0x56c0e246d18da2 0x1e0c071878a91af 0x236e10d81c491b3) (w 0x237641680e30fe5 0x1a3a46fc597087d 0x1fd2470c6230c52 0x38c42648e38c96)) (q (w 0x193447148e5900a 0x239e32a869e91c7 0x1c62474c6610d3d 0x6dc1b886ed0e46) (w 0x23b60c3825a91d7 0x35c477c233049d 0xed41dc88c491e3 0xee611282dc876b))))) (q (q (q (q (w 0x17f2462c33b0035 0xa5c34848f38b9e 0x1b2437748f58c9a 0x100421446ef836e) (w 0x23e60c3825c91ef 0xfdc20a48fb857a 0x56c15c82dc91fb 0x8dc12c48ff852e)) (q (w 0x240e2cf81c49203 0x236406d80dd0fe9 0x1264325842891b3 0x241e117824e920b) (w 0x24261b4839506d5 0x1b52485c4a109bd 0x75c0e246d58d92 0x126c2ce843e921b))) (q (q (w 0x125c06a8426921f 0x150c3b74911860e 0x8dc00d49138eee 0x245e151824e922b) (w 0x111248cc18104b9 0xbac462490b9216 0x246e11281b0918b 0x13da48ec62f088d)) (q (w 0x18e447e491f89ca 0x2486334869e91fb 0x11b2491c62f04b5 0x1bb40db49258cde) (w 0x249e2d986a28ddb 0x24a62af818b035d 0x96a495c3c50bc1 0x24560c4833d122a)))) (q (q (q (w 0x11b2496c6230d19 0x1452088c40b0222 0x24be272840b8b66 0x6c2498c21d0361) (w 0x1812499c21b02b6 0x6a49ac59f043a 0x193448b47a58f4a 0x8940d74917845e)) (q (w 0xa0c34049378ace 0xc342844939890a 0x19de33b86309277 0x170c1b888ab0e55) (w 0x24fe33686a6927b 0x16b24a0c7350d81 0x250e281850903be 0xa3e14782a10389))) (q (q (w 0xdc400689410e29 0x251631486ae9283 0x250a46bc8d704a1 0x1cd438a4947862e) (w 0x252e30984f49293 0x253632e84ab086d 0x253e087849308d9 0x18c24a8c5a30a05)) (q (w 0x7124a9c2390ce2 0x137a148c291054a 0x1b2436349558966 0x1b2611980b08d8f) (w 0x10444abc61909e5 0x256e11a863092b3 0x245a477c0d311dd 0x8d40e2495d81a6)))))) (q (q (q (q (q (w 0x2586072891692bf 0x258e1fb865d086d 0x104a4b2c6630cf9 0x259e323847f0186) (w 0xe124b4c3dd09c1 0x180c2fe83bd0b42 0x76c2fd496b85d6 0x19d40e2496d8c06)) (q (w 0x25b64b681c492df 0x10424b8c3e309bd 0x2ec3c1497385ee 0x25de1e584e092eb) (w 0x324bcc5810cf9 0x16ba360c6c30d82 0x16be2fe86030732 0x1fe233bc4070ced))) (q (q (w 0x19f2361c7f305ee 0x257c12c497b8722 0x8bc126497d831e 0x260613a863092ff) (w 0xd4a4c1c1850389 0x261603283dd0aa2 0x13824c3c16912fd 0x8e4318498987be)) (q (w 0xf741a7498b8cea 0x1bae37581b6931b 0x263e31f860d0cf9 0x13ca4c8c1890fb5) (w 0x1c541b849938c26 0x265614481c48e2b 0x15fc314827111ad 0x235e30a868084e3)))) (q (q (q (w 0x128435749978822 0xbdc2a2834e9333 0x254e20489529337 0x25d24cec1dd049d) (w 0xf8c3a54975817e 0x1694282499f87ba 0x268e30b869e9343 0x324d2c47b0821)) (q (w 0x104a35dc6bd0d76 0x269e3cc86bd88fe 0x1aa24d4c47f09b5 0x12ac4b149ab857e) (w 0x25be2bf896e92c7 0x136a4ccc6611331 0x19b435449ad8942 0x26c618b8508935f))) (q (q (w 0x26ce31e85830cf9 0x1a024dac2cb0d5d 0x12ac3f646178c2e 0x8dc31849b78fbe) (w 0x43405849b9880a 0x436202823701aa 0x226a163c2c70d5d 0x26ee061864708fe)) (q (w 0x19fa4dec4010889 0x1c824dfc58b0502 0x130626083711156 0x22da163c675058d) (w 0x2652390c2cb128a 0x100421548ab8526 0x180c1cc85fc928b 0x270630c8514932b))))) (q (q (q (q (w 0x1a3c31481d70499 0x16cc34d49c383b6 0x271e2448412938b 0x272615a82bb0389) (w 0x111a4e5c5d50389 0xc4c21249cd8812 0xa5c43c88aa939f 0xa2c14c81c493a3)) (q (w 0x274e32184148517 0x9324eac4e50a2d 0x6ee0dd823102e2 0x92a4ebc04f04b5) (w 0xf142ef49d9829e 0x16f42df88ea93b7 0x277e30c851893bb 0x149a4f0c03702e1))) (q (q (w 0x7f40ca49e389d2 0x18bc491825913cb 0x9644eb89e493cf 0x27524f2c44704b6) (w 0x16cc28b49e98b66 0x27b6309851493d7 0x14b24f7c5830cfd 0x13e24f8c5b1063e)) (q (w 0x148412d49f38b06 0xf841aa49f5888e 0x93a4fbc06307c3 0x95a4fcc6910c52) (w 0xc9428c49fb831e 0x22724ffc4e513fb 0xaec12a4a018c6a 0x28162378a009407)))) (q (q (q (w 0x96a503c6551111 0xac1254a09845e 0x2cc4ec4a0b8052 0xc944ef8436941b) (w 0xfdc31a8412941f 0x15044194a118912 0x165c3474a138aa6 0x21242d98842942b)) (q (w 0x249e32a8926942f 0xd4a486c1f91219 0x18e44e34a19863e 0x287632c888a9437) (w 0x230a50fc0e30855 0x18b41264a218b66 0x18b41284a238c3e 0x100450f4a258c3e))) (q (q (w 0x1b1c0064a278ca6 0x13a42aa85288d8f 0x28ae03183549453 0x28b62a7854b10c5) (w 0x146a517c19304b5 0xac0b84a31864a 0x28d62d886a89467 0x71244ac66d1129)) (q (w 0x281a51bc6711406 0x26741284a398552 0x28ee154825c933b 0x28fe3518a3d82ee) (w 0x2762520c5b30bd9 0xae412a49d984f6 0x291627285189487 0x1a52523c1690499))))))) (q (q (q (q (q (q (w 0x27fa524c5810cc2 0x8443bb49ff8cbe 0xafc12a4a4b8e76 0x8bc44a828e949b) (w 0x29464b786a8949f 0x944215830d02e1 0xa6c14681c494a7 0x295e15f825894ab)) (q (w 0x271e32380c3138d 0xa9e0dc81bf054d 0x149252cc6290d51 0xb42154a5b89d2) (w 0x297e15e825c94bb 0x984530c2650ec5 0x1aac2e7896e94c7 0x25243824a658d5a))) (q (q (w 0x299e181894986e2 0x29a62a9854f1071 0x2192535c22f116d 0x1782536c83b05ee) (w 0x15ec2ed45e18af6 0xd2617583488bb7 0xd1a2eec57b0bb9 0xbbc275434785d6)) (q (w 0xd16175834489d7 0xc6218ec2e90639 0xba418d431985d2 0x177e2bd85de8637) (w 0x16b22d5c5790b55 0x15ec49545ad8af2 0x289e2278a269257 0x1a4a4edc57b13b5)))) (q (q (q (w 0x15c42ca469381b6 0x164e2b885928b2b 0x8b20bfc14902fd 0xb84182422d8296) (w 0xc0e1708302860b 0xcca197c2e3065d 0xb8c198433385c6 0x5660a381588663)) (q (w 0xc022e2c5730b89 0x15cc2e0430185c2 0x170e2b985c28b83 0x24a2273c57509cd) (w 0x193c49d492980e2 0x268632489a09277 0x287a4d8c64f1361 0x14d44ff4a1f8ca6))) (q (q (w 0x29be32f888493ff 0x25aa4e1c2a11385 0x187413841bd837a 0x25ae29889e884e3) (w 0x245244cc3811131 0x12ec1da491585d6 0x251e3278946876b 0x27724f4c48509b5)) (q (w 0x1b1400649dd8ae6 0x3635f800c8d8b 0x6da35fc6e7036d 0x1bd411641b78dd2) (w 0x1b9e3888370845b 0xdc2374c71306e1 0x1c641b846f58e2e 0xdc638d83708e23))))) (q (q (q (q (w 0x1afa273c72509cd 0x1cdc37346bf8e6e 0x3639c800c8dcf 0x1ba20dbc739036d) (w 0x1cd436746e98e72 0x1b7639a86dc8d9f 0x1c12370c7350dc1 0x1cd438547058e6a)) (q (w 0x1c4e397872c8e17 0x1c3237ac72f0de9 0x1c8c362470d8e46 0x1c4639187108d8b) (w 0x1b2a37fc7010dfd 0x1c0436c46cb8e02 0x1b9638086e48db3 0x1bca37cc7010df1))) (q (q (w 0x1c0411646f38e02 0x1c0640f801a845b 0x6a1bdc37b0035 0xba400d42ed85da) (w 0x1c5e3df801a85d3 0x6a38cc81d0035 0xbac00d42df85be 0xbbe177801a85d7)) (q (w 0x6a1bac3750035 0x1f6400d43818702 0x1c8e40a801a8e37 0x6a392c8090035) (w 0x209c00d472d901a 0x1cd6415801a8e5f 0x6a39bc8230035 0x206400d47399022)))) (q (q (q (w 0x1d9e3b3801a8f7f 0x6a3ecc7f10035 0x1e1c00d47498e92 0x6600c83848037) (w 0xe12009c0130709 0x5342734017802e 0x139e32689c2870b 0x25aa3c3c97d04b9)) (q (w 0xddc44c47f18cb6 0xed632e83b49013 0x142a406c55113ed 0x152c41848118b02) (w 0x267451948158aa6 0x18f44f7481984a2 0x16cc51f89d4903b 0x208e0f08690903f))) (q (q (w 0x75c0ba48278b56 0x8cc128482b835a 0xae412c489982c6 0x25f6061841492d7) (w 0x1c6a4e1c62304b1 0x17f24f7c0d101c2 0x1b024fbc55d0b8e 0x10ec21c83ff064e)) (q (w 0x20042d987fa9467 0x29c60b08250947f 0x29ce40085430ff1 0x29d643385431101) (w 0x29de41e854910cd 0x29e63d685490f4d 0x29ee2a1854d1061 0x29f642085491059)))))) (q (q (q (q (q (w 0x29fe299854310d9 0x2a06491818705d9 0x1fe2413c8270d19 0x209a541c6370c76) (w 0x1fe2542c425073a 0x25ba543c7f30a92 0x1aa4293859b030a 0x158c27485c713ee)) (q (w 0x2a2e0c485269513 0x932546c2f10859 0x6ec1188a8f8066 0x2a4638183008377) (w 0x18f427a86130cf9 0xfec1fc89409527 0x2a561ec84e09283 0x1864125814f09ed))) (q (q (w 0x190c20b84110166 0xe840ef85aa952f 0x2a6e250844a9533 0x5c254ec66d0d55) (w 0x934127803303be 0x2a7e21f86910c52 0x6ee11881bb049d 0xdc2550c4a51241)) (q (w 0x1cb2551c3d107b2 0x16142f54aa581a6 0x2aa63138446954f 0x1a42555c4a709b5) (w 0x2ab634f846f0cc2 0x19bc2628407129d 0x1c443948594929f 0x1ca615e82588b2b)))) (q (q (q (w 0x13bc30d4aaf845e 0x2ac6238841089df 0x11c4559c4a509b5 0xac40da82b2956b) (w 0xaf415f87b6836b 0xace2388aaa8563 0x2a52555c6710d21 0xb1454e4a9588f6)) (q (w 0x2ae635984cd156f 0x23a559c4751565 0xe84348408f873e 0x2af619a86969577) (w 0x1a6a465c4951195 0x2afe2f58a499492 0x21f400980170e69 0x2b0e3598a9c9583))) (q (q (w 0x1f1a562c2ab0d3d 0x2b1e0a3814d09ea 0x2094564c58309e5 0x2b2e17082e71026) (w 0x21da566c47d09c1 0x2b3e2b885770cfe 0x2a8a37bc6f7050d 0x11f45494ad18dde)) (q (w 0xafc3574ad38b06 0x2b5e2bb867c95ab 0x1a0256cc44d0851 0x2b7613f8adb8cce) (w 0x1a72450c6531141 0x104256fc1eb03da 0x1a8a570c2e505c2 0x23320f5c1eb03da))))) (q (q (q (q (w 0x1c9c2c94ae38d66 0x1c72572c5710dce 0x110a1f2c3e50dce 0x1b1c383471d8672) (w 0xc0617080270602 0x1c1e200844d0889 0x13d2573c6b1127d 0x1ac454e4ae98aea)) (q (w 0xb741498a6495d7 0xdc2576c6b5057e 0x15c456b4aef8de6 0x2bc60e5868495af) (w 0x2bce2c682fd12b1 0x275257ac0470a31 0x13d257bc1ed03d2 0xedc28a4af989ca))) (q (q (w 0xa543cc4afb8762 0xa5c4834afd852e 0x11457a4aff8c9a 0x2c062e3860295eb) (w 0x25fa581c4e509e5 0x220a582c64d052e 0xb72583cb05149a 0x100456c4b09857e)) (q (w 0x94c314869095b3 0x15dc2b9869a84a7 0x1acc35b88809617 0xc062078300961b) (w 0x2c3443f86b51105 0x2c3e57e824a961b 0x94a588c39309e5 0x171c35642538c9a)))) (q (q (q (w 0x2c5619c85249627 0x10b258bc4e515e9 0x195c5224b198802 0x137c1d7869a948b) (w 0x15c45744b1b895e 0x163c0e5867e95d3 0x264e4c9867e8397 0xd5258ec03705d1)) (q (w 0x252c0e54b1f87be 0x5c39141cb8b1e 0x2bc2590c0130032 0x11344604af1839a) (w 0x195c4ea4b238802 0x2c9e2598a06964b 0x10b2594c0eb0e5d 0x1a7a595c40101d2))) (q (q (w 0x12842244b2d8552 0x2cc60a784f8965f 0x25661c4838d12b1 0x2cce215839b093d) (w 0xa8459ac59f1199 0x6ec0e24b378c9a 0x2cee00c82ea9673 0x2cf61c4838d1119)) (q (w 0x136a59fc7330b85 0xae43544b4188fa 0x172c0c785269687 0x2bb410f8a64968b) (w 0x1ce2576c6b5057e 0x215400c8013002e 0x2d2615d82dc968f 0x294a5a5c2bd05b9)))))))) (q (q (q (q (q (q (q (w 0xcec2234a53933a 0x2d3e200844a969b 0x2ce25a8c3f90821 0x18343504b39851e) (w 0x19c434a46a18d46 0x1ad415c8a648d47 0x86415c8a5096a7 0xd42528c6b5043e)) (q (w 0x3a448342fb85f6 0x19f25aac653052a 0x26525abc63d0b1a 0x171c528855b0b8e) (w 0x100438e4b598d6a 0xc7c224471d889a 0x14940ff81c496b7 0x167c31286710a52))) (q (q (w 0xc6a5aec43f0d22 0x2d7e214842b0736 0x1a3a5b0c01101ae 0x12cc4414b638ce2) (w 0x172c2954b658f6a 0x2da62cf868e96cf 0x2c725b5c4b309b5 0x12943884b6d802e)) (q (w 0x129438a4b6f895e 0xfe45584b71895e 0x21f400c8ac09563 0x2dce2c185f09583) (w 0x1aba5bac46f09b5 0xf6c2704b77878a 0x87c10c81c487b7 0x2dee1ef84de96f3)))) (q (q (q (w 0xae25bec3df0e99 0x4740774b7f966e 0x112c315852881df 0x2e0e1a184469703) (w 0x2a5e54b827b132d 0x2e1607480eb0035 0x2cee19a833b1675 0x21d400c80170e6d)) (q (w 0x2e2655184e0970f 0x22825c5c38909e5 0xc2c1b64b8d8802 0x2e46332867c971f) (w 0x2426484831d06d1 0x13aa5c2c0d71709 0xb41b144eb8afa 0xc741b14b9386d6))) (q (q (w 0x2e5e06b842a972b 0x1772547ca8f049d 0x2a7449f8b998402 0xc2c1f583649737) (w 0x1024176407780ee 0x167424a842e8617 0x2e76501828e87d7 0x286a5cfc061163d)) (q (w 0x16342794a1b8176 0x202a5d0c63d05ea 0x2bec26f4ba395c2 0x2e96024832e95f7) (w 0x18f42c682fd1119 0xebc1d58514911b 0x171257dcafb174f 0xca40bf4ba98e56))))) (q (q (q (q (w 0xb841a788069757 0x18f454b4bad85c6 0x2ebe25884de952f 0x110a5d8c18104ad) (w 0x156c2924bb38986 0x2f420b4bb58b8e 0x16c428b4bb785fe 0x1a0433086130d5e)) (q (w 0xf141a34bb98cae 0x12b426d451d8a3a 0x22864508a529777 0x952510c65b1441) (w 0x128421b4a538552 0x2efe2cb868c977b 0x264a54bc2f7152d 0x264e17b85830c7a))) (q (q (w 0x16cc28d8a3d0d39 0xae25e0c3250cc6 0x171c5284bc38b36 0x9be137825894a3) (w 0x287a5e2c5990c09 0x11bc26c4bc785e2 0x96c02581069793 0x2bec0aa8ae49797)) (q (w 0x196427284f709e6 0x156c3ef87e10fc6 0x18ec3eb8b4d061a 0x2f3617885e30a5e) (w 0x27bc5e68b7b0fb5 0x121423a8429084a 0x1f7a5e6c46f0906 0x2f3e25084ad088a)))) (q (q (q (w 0x1d0c5e78bcd09b5 0x1e7c09f87810286 0x25c43f44bcd8272 0x1d0c5e78bcd17a3) (w 0x2f3609c879f0286 0x9643f582cf0d21 0x12b426d846f090a 0x189c31784010fbe)) (q (w 0x1e0409c879f179a 0x27a43f54bcd827e 0x18843258bcf17a7 0x2f5e35b8bd097ab) (w 0x2f665e789e90fd6 0x2f645edc62f04b1 0x1e045ea8bcd05aa 0x1e7c0a18743027e))) (q (q (w 0xb543484bcd8272 0x136c2378259059e 0x1fa25eac9e90fd6 0x1f6a5ecc7e10a86) (w 0x2f543c04bdd87be 0x18bc3108627027e 0x1e7c20087df095a 0x17dc5714bd58272)) (q (w 0x26bc2e78a5505ba 0x270c5e78bd30bef 0x12cc4f44bd38fce 0xf2c11a896c97bf) (w 0x96412e818d0b62 0x10a44f7869b09be 0x19543f384db08de 0x2f545e987ed0966)))))) (q (q (q (q (q (w 0x1e0409c879f179a 0x63412e496d827e 0x1a444f78a5517c3 0x19845ba87e70852) (w 0x12cc5ef87eb12da 0x1e045ea8bd30fda 0x25b609c879f027e 0x25b43258bdf0fd5)) (q (w 0x1e7c5ea8bd30fda 0x2f4409f87810272 0x1e7c0a18743179e 0x18124b6cbd50272) (w 0xf2c1f187e90b3e 0x27bc55684dc93df 0x12cc44487eb0c96 0xafc0e287ed0caa))) (q (q (w 0xb3c16882bb056a 0x2f343f3896d0552 0x50c3a181390f3e 0x50c5eb874292db) (w 0x27be09c879f179e 0x137624283e309b9 0x1fa435a8bdf0fd9 0x2f3c4f787eb09ba)) (q (w 0x1d0c3cf8bd512da 0x4fc0a181390f02 0x271c1fa8bce89bb 0x4fc09c87810f3e) (w 0x25b626e87dd1682 0x1e7c2598ac30fd9 0x6524e3c4a10272 0x27be02781ff0a46)))) (q (q (q (w 0x1e02556c6b3135d 0x271c5e6c13f1352 0x13743ee896d0fd6 0x271e1ee84de92db) (w 0x2f325e8c4b31681 0xaf43f6879f0966 0x13743ee896d057e 0x25b6491844689bb)) (q (w 0xbb25e6c3e30be1 0x2f3c26d4bd380de 0x2f5e1f184e097ab 0x12b45e784090fbd) (w 0x2f8e1e18346979f 0x12844d44be5888a 0x1f6c29f87e297cf 0x1f7c46887da97d3))) (q (q (w 0x1e7c3a184ad07be 0x2fae25081390286 0x1e7a5eecbdd0e85 0x2f3e5e78bed8272) (w 0x41c0a1807b17b9 0x2fac5e7871b01be 0x1e0423f84e11352 0x13743ea87dd027e)) (q (w 0x2f7625989a8979f 0x13743ea87e71739 0x77c28089e0973b 0x18a4317868f143e) (w 0x38c5ce824f0496 0x13743ea8bcf0ca6 0x194c071890693c3 0x13743ea8bcf173b))))) (q (q (q (q (w 0x9445e58b1c97d7 0x22a4213862f080a 0x27845f586891153 0x1f545e7865301c6) (w 0xc941a7468989ba 0x22bc5ea879e93c3 0x1e7a457cbcf0802 0x13743ea84ad14d6)) (q (w 0x22be45787df09b6 0x9ec457889d0fd9 0x1a2634487eb0c6a 0x194c071846f1151) (w 0x137626e87d5179e 0x137626e868917d5 0x10ea344ca250a11 0x1c0c181489d8cb2))) (q (q (w 0x26740b843038d76 0x1f7c2568bec9153 0x1a52457c4db08a2 0x14e45204a258b4a) (w 0x23aa5e7c5811483 0x1a7c1d985bb0cd6 0x1e025eac4370d42 0x22bc23f8beb827e)) (q (w 0x22be26e84530fba 0xafc3cf89550fd9 0x26da5f7c3dd057a 0x113c4e384a11586) (w 0x12cc5f64bf197de 0x27bc55687ed17db 0x18bc26b84a10896 0xf7422a825d04b2)))) (q (q (q (w 0x2fc43ee847f17de 0x137409f87810fb6 0x12cc4e344dd915e 0xf7424284e097df) (w 0x1fac45787db17e3 0x1d0a26ecbeb09ba 0x22bc3ed814316f6 0x2fce329824e915f)) (q (w 0x9740bb89df14dd 0x14fc32c8a070552 0x18a412c49df864a 0x1fb415f86b50d56) (w 0x1fa445784a117da 0xf7426b44dd89ba 0x105412084f6915f 0x12b426f42418c86))) (q (q (w 0x25ce321897297db 0x222254bc549152d 0x10042234bf58cba 0x2fe65bf85f697ef) (w 0x1d841318b550fa9 0x296412d4bfb89ba 0x2ff60c785d514b3 0x12143ee8bfb0f01)) (q (w 0x29343ea47dd88fa 0x2fee26e876104c6 0x2ffe14e8499114d 0x1d8413182550fa9) (w 0x2dd421f4c0189ba 0xad40e281df1807 0x2c1460087e70576 0x13743b082630faa))))))) (q (q (q (q (q (q (w 0x16ec3358ad09803 0x1a84550869f09be 0xaec15a81c5038e 0x1adc3f482550552) (w 0x1f5c3dc87e71802 0x2fec3f686550fca 0x13743b082630faa 0x1fac3ee84da95a3)) (q (w 0x1f72568cad10fbb 0x98c3ea8ad1052e 0x104a3eec4dd0ec2 0x240c21f4ad1817e) (w 0x240e15a82cf0576 0x13dc5fdc1d115c9 0x3cc07b86c69803 0x28ce38a83711466))) (q (q (w 0xeea0edc1db05b9 0xed62dc8321076a 0x2b221ddc65b1389 0x2bbc10949c58c7a) (w 0x2bbe20084249593 0x462602c2f709ed 0x1e7a603c12f026a 0x30263f684b3155e)) (q (w 0x1f7413187d5149a 0x95226ec4dd0ec2 0xa7c4c347dd856a 0x302e17b8416853f) (w 0x3036272853109e9 0x303e23984a309b5 0x2b2a469c66311a5 0x1052565c8130a86)))) (q (q (q (w 0xb841728639017e 0x109401a84289823 0x11f431f8ae09827 0x93c1198b1c982b) (w 0x30662168c178496 0x109a60dc5cf0d59 0x263260ec0e7061e 0x307e17082e30a9a)) (q (w 0x174c19bc3370a49 0x308e2a584f69843 0x1a9a612c1630495 0xb8c4a64c278b8e) (w 0x4c16f4c2985ca 0x154c1a84c2b8032 0x308a616c2e105c6 0x18ec17382e102a6))) (q (q (w 0x308e0ef816e82a7 0x41a617c29d087d 0x11fc5d14c318106 0x30ce405813f0f0a) (w 0x205a61ac30d0855 0x133c3564c37948a 0x23044034c398b9a 0x2e4c5ca4c3b902e)) (q (w 0x30f614d868e972b 0x30fe2d286490cda 0x310622283c3088d 0x310e22383c309a5) (w 0x3116214839b0855 0x1aaa599cb330851 0x1a32139c27704e6 0x1aaa13bc31b073a))))) (q (q (q (q (w 0x140a5ccc6a71732 0x1b40d74c47861a 0x30d63278c349893 0x1134625c64b1195) (w 0x11ac08c4c4d8802 0x198447341198ce2 0x239e60a882488d7 0x14a25dfc649177d)) (q (w 0x313e19e84e90316 0x234a628c6270889 0x89430248d38b66 0x38c186842698a7) (w 0x30ae00b8c2a98ab 0x30aa5b1c59716c5 0x7e43004c2b9036 0x16b60f185ac98af))) (q (q (w 0x142262cc4051869 0xb8c1a84c5b89d2 0x192450a4c5d85c2 0x2ffe3258bfe942b) (w 0xe6421286270d19 0x111262fc64b072a 0x34416f4c61880e 0x319620488c098c7)) (q (w 0x180a631c0e118c5 0xefc1b24c6787ce 0xdea634c44900de 0x1e416f4c6b80de) (w 0x114c62a4c6d80da 0x31be23e841098ab 0x23de071844f11ed 0xda2577c30d15dd)))) (q (q (q (w 0x2cec61589cd18d6 0x23244054c6b9036 0x3340688c718f0a 0xb7c11b80b10166) (w 0x101c2228b4d08d2 0x134a234c2e118d6 0x2794096815f12d6 0xddc1b9881b04b2)) (q (w 0xb7c11b8409088a 0xe6419d83390a0e 0x4b6234836d06d2 0x8dc20488c113c9) (w 0x4b4041806f05be 0x3640708c70825b 0x4b403d81070166 0x4f43c2412d85c2))) (q (q (w 0x18c4be84698e8e 0x5b43eb87ef185a 0x202c16f81650c72 0x100420483410a12) (w 0x111422486210c56 0x4b440382e105ca 0x20842cb88e692fb 0x140c4058c2d983e)) (q (w 0x111c310862b0802 0x4b4403897d0786 0x26a41ef846892fb 0x11a617082e3069e) (w 0x96c12e82351219 0x1f5c0c481ad035e 0x206c29f8553102e 0x202c327842498d7)))))) (q (q (q (q (q (w 0x1114250846108d2 0x31ac4be8c2b080e 0x2092234c12d100e 0x1e14250849513d2) (w 0x10ac06e8445084a 0x140a4bec4010c9e 0x2cc0834c718c56 0xb841728c73882a)) (q (w 0x11a44be880b0c72 0x140c324882488d3 0x33c44c4c75982a 0x8dc12d48998ca2) (w 0x1f5c0c48c6d18ef 0x31b629f8553102e 0x201c234805318ba 0x308c281412d825a))) (q (q (w 0x11a6310862b0a12 0x4c4611c4ad0f45 0x20a453587a298f3 0x1e8a63dc4ab095a) (w 0x4b440784ad0272 0x196417282e3086e 0x3162096c12d101e 0x14c6394c5981a2)) (q (w 0x18e417082e518ba 0x11841e18c2a98e7 0x25f42128447088a 0x31cc405497d8802) (w 0x25f6096852f12fa 0x5dc083835b12d9 0x18e420a85190166 0xb9c17082e505c6)))) (q (q (q (w 0x155c40b86570a5e 0x2d3407082de86b7 0x202c2008c590856 0x4b44be880706b6) (w 0x41c03789e686b7 0x9843f780e3143e 0x4b42ab85650fae 0x202c31c8c3292fb)) (q (w 0x201a4bec97d13cf 0x308c21b4c73983e 0x31740318747026e 0x1f5c32c82e505c6) (w 0x14bc63988210ac6 0x203c4be8807025a 0x239c405406386b6 0x18c096c6490c9e))) (q (q (w 0x206c15c878680c7 0x239e0ef8c7486b7 0x166c4becc1f1041 0x13a41ad88e70a0e) (w 0x195c40b86551052 0x1144403844f1016 0xd6e0318659101e 0x201c1ad855512f9)) (q (w 0x195c407881708a2 0x20821adc0630cb2 0x239e2aa855718e6 0xb1c2cd818f0389) (w 0x193c2e385030a4e 0xd2c60f84551042 0x18c47384e91036 0x259c63c8784858f))))) (q (q (q (q (w 0xb1c40384531016 0x31ec25687ef0f46 0x128403182e50862 0x208432488b8858f) (w 0x201c60a8c1f104a 0x18c22784511016 0x203c16384369173 0x13a417282e31172)) (q (w 0x201a163c35b11ce 0x113c228880b185a 0x20a40318c29101e 0x31b463542c7858e) (w 0x13a416385029173 0x102a096c8e7025a 0x30ca163c2e705c6 0x1712205c639081a))) (q (q (w 0x146428a88e783e2 0x3ec3698c1f0e26 0xb8c21e8437095a 0x2c00382e506de) (w 0x253429f80fd05ce 0x102c405844f101e 0x1e8a003c2e505c6 0x16c433686af0596)) (q (w 0x209441484a1095a 0x30544a684370a2a 0x2e17382e505c6 0x1aac35785f30a05) (w 0x22dc31486230c5a 0x128425687a30596 0xb8c4a684371052 0x14bc29c882105ca)))) (q (q (q (w 0x114c407880b0016 0x18c003880708a2 0x1e096881706b6 0x5dc005c189186d) (w 0x1e8c0a988b30fae 0x20a463d84ad0fde 0x19642a1894d086e 0x1c40982e505c6)) (q (w 0x1e8c2e3872080c7 0x128425584ad1052 0xb941718817086e 0x1e8a096c6591042) (w 0x20a425681771166 0xb8c4a68437148a 0x4b4299865905ca 0x1c4098063025b))) (q (q (w 0xd6e0a987d680c7 0x30ac4f484970f09 0x109c3258461104a 0x111c1e184a10856) (w 0x203c2278401088a 0x2dd4212436f80c6 0x318c4eb86230817 0x111422384a106de)) (q (w 0x18c407844f0802 0x17ce15f825c86df 0x1b4e2a485331875 0x3174403808306b5) (w 0x41c48b80530fde 0x11fc05988250f0a 0x1b4c5d18415182a 0x202c31b82e105ca))))))))) (q (q (q (q (q (q (q (q (w 0x1a54148878486b7 0x11bc23f88250b02 0x206c5d18c1509e6 0x18dc40582e705c2) (w 0x205c0c487d68da7 0x1b4c389c5330a96 0x18bc491825903fa 0x7f61ad86270c42)) (q (w 0x20943f789170f09 0x30540a9847f0166 0xb841728ba3082a 0x1f5a0a9c80b0c6e) (w 0x152417181530016 0x9043f7400b82ee 0xb94005825b045e 0x152440582e705c2))) (q (q (w 0xdbc0fe8451100e 0x1c4098063101e 0x2e0c4825a800f 0x18e071865304a1) (w 0x31ca0a9c37709a5 0x2b2a0fec007061a 0x7f4409863d0cf2 0x203c25089bc83fb)) (q (w 0x12140fe812d09b6 0x203a120c13f0f0a 0x7f4120844f025a 0x7f60a18088825b) (w 0x50c3a383df1759 0x1c1868241900e 0x22e21adc12d1026 0x201c1ad836f8a5e)))) (q (q (q (w 0x1c0968813061a 0xd6e0718afe825b 0x31141e1848f1855 0x100422284470852) (w 0x4b4412864b089e 0x318c19d82408da7 0x113c20084470da6 0x2332120cc29101e)) (q (w 0x29540e281db83b6 0x96412e823503fe 0x20a415f8aad0d66 0x2094325881b0482) (w 0x2454294412d825a 0x96c40b87d70c5a 0x204c38985330a96 0xdbc403830d061e))) (q (q (w 0x279c096852f000e 0x4b61588ac2800f 0xd8c5c9839d0639 0x4c00c872c8483) (w 0x1cb21b7c847002e 0xc2a369c0cf01be 0xc2e22484450686 0x33606680d90e59)) (q (w 0x932389c1fb0bbd 0x236a390c1630462 0x108c18e4747842a 0x117c1b84423806a) (w 0xdc0b747858726 0x14640f8817e900f 0x13a445e480f8a2a 0xa7435b843e9027))))) (q (q (q (q (w 0x71414886a2902f 0x2e406286c68d47 0x209623e89969037 0x4c00b80190ecd) (w 0x35c36448b98eea 0x153443646c9880a 0xae44d748db8a7e 0x78413681c492fb)) (q (w 0x2e1a0f0c6910d1a 0x6a2136c8750026 0x2bba4cbc0330052 0x101c5d949e78c9e) (w 0x2bbe33189389597 0x10ea5c3c2810d01 0x2e8e1fb865901ea 0xc545d6c5a70a15))) (q (q (w 0x204e2ac8812862b 0x187c312829d0d1d 0x30561d583309767 0x27f260fc2bb1761) (w 0x27f60a681490cbe 0x308e3e38583158d 0xad44558a470389 0x1f3461182551406)) (q (w 0x308a523c635045e 0x30ae31a8a470ca2 0x1f1c3e18bc709ed 0x38c4504bc787ee) (w 0x1f043e185670ca6 0x8bc25589df07ee 0x186c1fa8c2b0f9e 0x19540a686630a5e)))) (q (q (q (w 0x1f12450c14b0c6a 0x146418f88a1088e 0x14bc30d83f50292 0x18d432a814d0cc6) (w 0x2f1c3e248a18296 0x22843e489f50aaa 0x51c0a5861b07ea 0x195431a822f029a)) (q (w 0x14bc61587cf0cc6 0x27d64f587c89143 0x275c0ca4bc78f9e 0x1f3c22585550ac6) (w 0xaa45038a470942 0x1f1412a8a0304b6 0x186c1fa822f07ee 0x19540a686630a5e))) (q (q (w 0x291e328814b0c6a 0x281613d8a050859 0x38c031824f09fe 0x8bc3288a470f86) (w 0x534331861b07ea 0x13fe0a586350caa 0x194c0718a05049d 0x1f1422887c0940b)) (q (w 0x28143e183f705ee 0x13fc3e384f705e2 0x52c450861b07ea 0x14bc117814d028e) (w 0x13fe33186550c6a 0x2f1a450c9eb0f9d 0x9943dc85590ac6 0x1954297814d0292)))))) (q (q (q (q (q (w 0x159c13287b8940b 0xbdc2c187c10f9e 0x28143e38ac709ee 0x18d4297814d028e) (w 0x194c0758a70948f 0x280c138824e94e3 0x9c6329822f01ae 0x29c413888ed0e2d)) (q (w 0x1f3c2ae84eb0c62 0x2b1c1fa85830f72 0x281430d87c704ca 0x1d7c52387c30ca6) (w 0x52c32a866309fe 0x18d4297822f029a 0x13fe2268b8c84e3 0x28160a681471809))) (q (q (w 0x9c61388a4d0fa5 0x28143e0855f13e9 0x18dc297814d0292 0x68c12d4a478caa) (w 0x8bc13887d1160a 0xaa4259888e971b 0x104c55782550f3a 0x1a4c059877f08fe)) (q (w 0x1934117863915fe 0x2f1e3af82710fa2 0x1f445e3835b0f85 0x2ce25e3c75f04e2) (w 0x293c44a8b37142a 0x193411787cd0d62 0x64c2b548958cda 0x1c5c521825b02d2)))) (q (q (q (w 0x2a3c127824d019e 0x2254326822f0f9a 0x290a44ac2710fa2 0x2f1c3e988950542) (w 0x9c43e887cd0ebe 0x2e343dc8265171a 0x5340a489f484e3 0x7142758980912b)) (q (w 0x1f34124815b02c6 0x1e7459387d28493 0x19343e882bd149a 0x22ac12649818552) (w 0x1f3405782491302 0x96c0c482551406 0x26045474249845e 0x6c415a81c503b2))) (q (q (w 0x92438b81610052 0x96c5018255030e 0x766138822f0f9a 0x6aa124c2bb1231) (w 0x1f740e241f983f2 0x1f34455824b02b6 0x7661178c1f03b2 0x226a138c18f13c5)) (q (w 0x26a43bf47dd8c72 0x19341ad86930f86 0x1e742598a070fa2 0x1f4c12a82a9057a) (w 0x8bc132875f149a 0x1f220ecc1d90f72 0x52418f8339148a 0x278e31782509303))))) (q (q (q (q (w 0x4c00b80190e2d 0x290e0b489a093eb 0x293e200844d1869 0x2c5259bc5c7135d) (w 0x1adc4504b3989d2 0x1a52450c14d0292 0x56c0d54b8d9792 0x30ae1ce8318978f)) (q (w 0x27aa54dc31f1535 0x1a6a4f5c14d0292 0x226a616c6630956 0x1b438b489b88fa) (w 0x6145b34c3380f2 0x19441448720830b 0x30de1a684d696cf 0x37412282830efd))) (q (q (w 0x19040a3814b0166 0x30c461dc1d90f76 0x9843dc4c5d88a6 0x1eec3e08c5d18c7) (w 0x137a62ec7c303b2 0x1b3437383cd0952 0x1a041c984850192 0x2400182450cfe)) (q (w 0xff43e587bd028e 0x190430d8c5d01fa 0x52c0a681d90f76 0x1e411b87168007) (w 0x14fc4fe400984b6 0x1f2e09f877e8193 0x7643dd80030506 0x1eec3208c228007)))) (q (q (q (w 0xc3421649fd83b2 0x27f43e74c238c9e 0x31762ae855913fb 0x31ae0ec82630f75) (w 0x27da001c0030ebe 0x30c24fbca891786 0x1eec131875f08a6 0x17346334a8983b2)) (q (w 0x319e131875e9787 0x7643dd8a891876 0x166c35a8b429513 0x193c18684e90a06) (w 0x1f243e387cf0b8e 0x1ee42a0854b0a9e 0x1f4c33087cd1512 0x27da544c52f0cc6))) (q (q (w 0x1f3c3e38a510d6a 0x15342a487c90f72 0x1f043e6853f0aa6 0x27de33187d31512) (w 0x71403c815d0361 0x61c0c087470e2e 0x96412e8237046a 0x1d7c544c2bf0f9a)) (q (w 0x1eec13082630f72 0xc33187d303b2 0x159c2b289fc9687 0x31743e480c90f82) (w 0x7643dd82610f72 0x2d0c3e1800313ee 0x1e745ef877e8007 0x95a4fbc139027e))))))) (q (q (q (q (q (q (w 0x12b45a049fd846a 0xe00181390f3a 0x52c14180c30489 0x7643dd8641028e) (w 0x62411181ae8297 0x1eec0018c669687 0x1524502400383b2 0x28160ec87bb0c8e)) (q (w 0x31ac3af89670f95 0x30ee0ec87bb07ee 0x295262ec27b05b9 0x12ac26d4c6d8b9e) (w 0xeac30a894c98e7 0x150c5634c759636 0x7643dd863b0f8e 0x31ee1e584de98f3))) (q (q (w 0x5c540848f0849 0xdb41de8349001e 0xc3462c856506d2 0x3243e084530106) (w 0x192c21887cd0a1e 0xc3e88c3b0f86 0x98c3af82610f72 0x1c5a63ec1d90f76)) (q (w 0x316419e893b02ca 0x31fe2ac84e908a6 0x275c62482350e8d 0x149c1e28c7f068a) (w 0x204c27481890ab2 0x31c44654c7f8f9a 0x168c3e084530aca 0x1f2463e80c90626)))) (q (q (q (w 0x1f0c325843118fe 0x1ee400187d11876 0x1eec131875f04c2 0xafc55640c983b2) (w 0x27ac2d887d31197 0x5260a681490a2e 0xafc5718bfd14a9 0x2e324f5c7cd0d66)) (q (w 0x1a8452a86610bca 0x97415482bb0d3e 0x6244f587d30956 0x31e42c081490f92) (w 0x1f3406487c70a86 0x1eec13087b90c96 0x1f4461d87c303b2 0x312400449eb8006))) (q (q (w 0x8942ae8189035e 0xe4423a8ae48013 0x2b1c27b8afb09b6 0x12b400487c90a66) (w 0x1dfc064879d0f8e 0x27ac3e7813f0272 0x98413187b90ebe 0x5340a380030c76)) (q (w 0x7643dd87bd0366 0x1f344fa40038cb2 0x51e2998a448193 0x26043e4818912d9) (w 0x53600187c50292 0x1f220d9c4e9117d 0x5343e381b30292 0x1f1454487d30caa))))) (q (q (q (q (w 0x1eec13087b90006 0x6cc3e4414d83b2 0x5342a185390f8e 0x7643dd82610f72) (w 0x177a0a6c0030f8a 0xcfc28684758576 0x6244b6825b04ba 0x1f4c32a88950f3b)) (q (w 0x153413087b91512 0x1f143e7814d0f82 0x5360ec87bb0006 0x17f430283c10bc1) (w 0xad40e2859f0f7b 0x295244ac7cd0576 0x22fe16e825d0302 0x2a241128009112a))) (q (q (w 0x1eec3e682610f72 0x5360a6800983b2 0x1dfc44ac47f09c1 0x1f0c3e783dd027e) (w 0x1f1422887c1089e 0x319c004814d0006 0x6a2004c1d90f76 0x1d1c34781df1866)) (q (w 0x188c11b8a55038a 0x96c15d82b50c52 0x9843dc818904ba 0x1eec3e68c6b0ebe) (w 0x1144460414d83b2 0x1f2432b814892db 0x2429787cf029a 0x12742ce868e8293)))) (q (q (q (w 0x964481813f059e 0x100420381490f9a 0x111431386210c5e 0x1f1a0a6c0030f8a) (w 0x9843dc8563140a 0x113c22887c30f82 0x1f140ec87bb029a 0x319c0a480090006)) (q (w 0x243a0a6c1d90f76 0x2f244814981853a 0x53425081490f9a 0x50c3a083df117e) (w 0x1ee42b382250f82 0x7643dd87cd04c2 0x31ac3af81490012 0x27dc3af40098fa2))) (q (q (w 0x5260ec87bb04c6 0x384599414d8012 0x8dc261804f0e2e 0x96422284470c46) (w 0x113c20082bf04ba 0x52c3e180030f8a 0x2433c813f0efe 0x1eec633814d0fa6)) (q (w 0x52c3e5400983b2 0x8dc0158716829b 0xd0c12d81af0356 0xc3e288130312) (w 0x156419f85270e26 0x1f2427488130312 0x153450288a10f8e 0x1adc3e987cf0caa)))))) (q (q (q (q (q (w 0x9843dc80090d66 0x11443e0844f0f86 0x7643dd82630ebe 0x1f423a0c0030f8a) (w 0x113c3e18741029a 0x98c3af80030f8a 0x22820a6c1d90f76 0x1f3c3ce87c90a72)) (q (w 0x1f144fb87d10d6e 0x1a640a680090006 0x7643dd8c670caa 0x123c62080c88e83) (w 0x10040a68429188a 0x1e7632580030f8a 0x61c3dcc2d504b9 0x1d7c07080d10e2e))) (q (q (w 0x1c5e004879d18d6 0x22843e385590f91 0x1f3c38b87c3148e 0x14bc32a80090d6e) (w 0x1c5c0a487d08e2f 0x295c3e941498e82 0x1f4238bc62f0292 0x1dfc3e1814b0d66)) (q (w 0x1e408380d901c2 0x32411b818706ea 0x130c264825904ba 0x31ac3af84450d4a) (w 0x2400187c50e2e 0xe0a487d3029a 0x318a004c4a1138d 0xe0ec87bb0006)))) (q (q (q (w 0xe12003c0070ec9 0xe942d640c985ce 0x52e1cd84228293 0x30fa0a6cc11000d) (w 0x1ac459b41d98d66 0xe9607186d2870b 0x3162211c44d13cd 0x194c47b45ad88a6)) (q (w 0x1b4e2288c648d4b 0x2caa38bc6b71301 0x14cc59247418ca6 0xa7e328829e8ebf) (w 0x2d8a3b2c39718bd 0x196c163477f8c92 0x1e162b88784858f 0x612390c6510e41))) (q (q (w 0x15640d941858aba 0x1e7624788088367 0x2d82298c531125d 0x121c44647bb8ca6) (w 0x1f0e3208aee8f83 0x16523e2c6b311fd 0x18fc57945958ae2 0x1f2632189588f8f)) (q (w 0x235a3e5c38b16ad 0x193454f47cd8c16 0x1f4635a8b7e8f9f 0x27123e9c6531831) (w 0x18fc59e48098a86 0x72e0e481ca911b 0x2fe21dac4bb0769 0x1acc2fb48a18d6a))))) (q (q (q (q (w 0x22fe31a8bb88bef 0x1eea298c65b0a61 0x197461647bb880a 0x23de1bc8b5891af) (w 0x1f223e3c4870f8d 0x121c44647c98716 0x72e31e81ca911b 0x22821dac3cf0769)) (q (w 0x152c42e43cf8c9a 0x2a0422348a18a82 0x56c58248ff939a 0x11c423d83709207) (w 0x256600c8b6c925f 0xc0a4c0ca1317d1 0x88430243038006 0xe7421f42218b3e))) (q (q (w 0xffc079843c938b 0xbb24f3c65f064a 0x18bc015881900da 0x139419285149033) (w 0x9941ad876e93d7 0x27de4308b2093eb 0x10fa502c66d0c61 0x30ba509c59f0542)) (q (w 0x18242094a458d66 0x29ac3da46098c32 0x2a264018883148f 0x6b254fc0f30875) (w 0x1fb2563c06d030e 0x30dc28c4aef8a96 0x115422586090942 0x3c2304c4170696)))) (q (q (q (w 0x1382579c015001e 0x101c2254b2188de 0x121c4bd8410964b 0x1aec36680c6890f) (w 0x22a40314b2b8006 0x29c2454c0e30ca6 0x12144c44a71845e 0x1d1c0ff81a8966f)) (q (w 0x10b259ec57b1156 0xdd41c082e9093e 0x2d6618d842c96af 0x2d8625984ad10b5) (w 0x2d843d584ab0f6d 0x218c2a4883896c3 0x27a43ca4a7b94f6 0x60c45589d116c7))) (q (q (w 0xb6435481a916c2 0x2cf409c82cf05ae 0x18a43178b5700da 0x194c44c816304a2) (w 0xa5c2278a7101c6 0x1aa244cc2950512 0x280443e82cf05b2 0x15ec43c8795090a)) (q (w 0xa5414b827b0afe 0x2d5c0c1825c967b 0xa5414b86531502 0xb3c5388b3d1156) (w 0x118c5ac4a8181c6 0x1014364811706ee 0x38c32981391502 0xa54144845314e2)))))))) (q (q (q (q (q (q (q (w 0x20645ab41179132 0x241a231c0e30ca6 0x45e07181170ca6 0x6a2364cb6109b5) (w 0x252c40e48198306 0x6bc62484629133 0x58c14a829714e2 0x118c04187ba88c7)) (q (w 0x45c16b8163035e 0x1d1c40c81c488c7 0x2ccc5ab838300da 0xa2414a862f0466) (w 0x92c1288293052e 0x45c53880e30ca6 0xa240d081068513 0x41a3ddc11701c6))) (q (q (w 0x1eec5ce8463034e 0x45e07181170512 0xa26296857b1395 0x118e1f183df1071) (w 0x164a3ddc6230015 0x182c27b84f303a2 0x643a445938c32 0x182e3a980170026)) (q (w 0x17ba40cc47d09ad 0x16524a5c1e903e2 0x272e2f585ef039a 0x23aa540c04d0891) (w 0x13dc27a83910b0e 0x12dc21d4b3d8006 0x18ac216443b81ea 0xe2c26d461f8c3e)))) (q (q (q (w 0xc4ee4b5789be 0x1aee00186ba93bb 0x2502006c0030019 0xc36349418006) (w 0x1b0600186c08d8f 0x1bb2362c0030d89 0xc37746ed8006 0x1bae00186ea8ddf)) (q (w 0x6da35fc0030d7d 0xc47541b78006 0xc06001830091d7 0x28ca5acc00317a9) (w 0xc40d4a338006 0x206e23084d08007 0x268a5b6c3cd11d5 0x61c0d746118c22))) (q (q (w 0xbd427949a380da 0x118426942f591d6 0x2ce62ab8b3896ff 0x310a5c6c6c50dd9) (w 0x143412d4b9d891e 0x6242ac85269773 0xf7c3ab4bc989d2 0x18a460f4bd59076)) (q (w 0x712351c6950d46 0x18a4338825b0302 0x77c0eb85fe97d3 0x1bac370817e97f3) (w 0x2ff61ee85ee8dd7 0x17ee2ce83e90bf5 0x22e2608c6c706e1 0x2ab454e84610792))))) (q (q (q (q (w 0x2b8c45683a10d66 0x299a60cc2970c9a 0xafc60c4c2d87ba 0x30be20484449833) (w 0x11bc23e86950ef1 0x47e094811e9867 0x1272094c39b1389 0xe6e347843f0cde)) (q (w 0x1d9a4e2cc6d1559 0x157c49481af00fa 0x6bc01581aa986f 0x24b6314892c9877) (w 0x21c261fca6309b9 0x149a621c6550cae 0x1122624c62d0abe 0x17aa62cc30b068e))) (q (q (w 0x317e2dc869b075a 0x195425d8321086d 0x3600686d098c7 0x62e0c583430a51) (w 0x1c52368c0a71655 0x2a82632c4a90946 0x6044af4c678cba 0x30424afc25d12d6)) (q (w 0x114c2134c6b85e6 0xd92636c30f01c2 0x31c618784270052 0x1f9a63cc1890a59) (w 0xafc43e4c7d84c2 0x320623e841298ff 0x15e43278557188d 0x192c3474c478afa)))) (q (q (q (w 0xd12641c5790afe 0x15ec5454c85809a 0x15542934a8b8afa 0x32263178a1e990f) (w 0x93c31880af0e01 0x322e2be857f151e 0x323638a870b0661 0x2cc06d8a110f29)) (q (w 0x15fc326868e9423 0x233c3f34c8f8af2 0x70c0e085410a66 0x38c50888469923) (w 0x324e63e87fe9423 0x112a64ac9dd0d39 0x9943f34c978c42 0x326e13187fe9933))) (q (q (w 0x15e4186864f0a05 0x2d6c28d4c9d8afa 0x98412a87fe96b7 0x32863f382d1193f) (w 0x328e2bd857f0d51 0x51a2c5c58b11d5 0x3443804ca5863e 0xb4416d8ca2994f)) (q (w 0x8141f188b085b7 0xe0c1bf82230c16 0x89443a85b306f2 0xb6e16d887d1942) (w 0x15f42bf84010c61 0x20da305c653045e 0x274464748b1962a 0x140a647c8790382)))))) (q (q (q (q (q (w 0x21aa650c505100e 0x31f416d8ca39516 0x1c06480870085b7 0xb6c63e81a504b9) (w 0xb4412a41a585a2 0x1a520d2c1a50ffe 0x15fc43c864d093a 0xb6e2bc838306f2)) (q (w 0xbaa63ec0d1020d 0x22a2654c0350156 0x233c28248a9845e 0x15e40e181c110c2) (w 0x248c22241c38afa 0x329e0708ca6919f 0x70a655c22f04ad 0x13d20e1c8610ca2))) (q (q (w 0x20da656c1cf03a6 0x14cc29f8861193a 0x32be3118256993b 0x111a658c6c70e1d) (w 0x13c1a34cb3809e 0x32de2db88ea996b 0x93a65cc6630cfd 0x12ac4e34cbb81c6)) (q (w 0x203c36286e2997b 0x1b8e24287948d8b 0xf7465fc4ab09ad 0x330e33288ea9983) (w 0x138424281410f29 0xf2c1bf837907e2 0x15ec2bf89aa86f3 0xde464749ab8d6a)))) (q (q (q (w 0x323e2b38c9886f3 0x6942bc857b0bfa 0x33141bc8c9a998b 0x6942bc857b0c02) (w 0x21521bcc77510ea 0x128425588470e0e 0xf2c27084df08fa 0x15e42bd81a50bfe)) (q (w 0x154c0328a18998b 0x15ec54587e70a4a 0x11f454b4a198afa 0x277e25589de952f) (w 0x70c3058a97108d 0x21ac4ef88551936 0x17fc1e58c991432 0x20dc2bc857b034a))) (q (q (w 0x21e44d5887d198a 0x215250cc8750d6e 0x2802305c9df0c16 0x1b8e13d82950dc6) (w 0x1ffc54b860b108d 0x158c435886104c6 0x21f435b88790aba 0x21d450c8c991356)) (q (w 0x12bc2de869a8c17 0x182c64788369357 0x21d43ba83791432 0xbdc23b8b5086f3) (w 0x5f4196814688ef 0x182e3258ad882fb 0x1a5250ccc4710c1 0x1b1a56cc795053a))))) (q (q (q (q (w 0x330a5a8c0f301ee 0x9f433f4c478cce 0x32643ba4c8f8cce 0x14e458a886a9933) (w 0x326e2be857b0a5e 0x330e2f781cd0bd5 0x19344e88b750d29 0x7042bf82630ffe)) (q (w 0x331643c87750af2 0x2d044238b5516c5 0x1dd466282630ffe 0x8bc4768c8a96c7) (w 0x11ec2704c8b8c9a 0x1ffc4e88c8a998b 0x32643ba81c104c6 0xe2c2f541c190f2))) (q (q (w 0x2b524e8c5890cfa 0x1ec2645c57b0afe 0x1ae425986e31696 0x98c3ff8c8b10fa) (w 0x2d8c25081c10cf2 0x6943ba83790bc6 0xde650c88368383 0x18d4243c3f7090d)) (q (w 0x1dd650881c08d73 0xa5c1ad869305b5 0x8bc0e086790c9a 0x2846309851685b7) (w 0x211a50cc5b30776 0x25c43a94b639352 0x21e264cc1c10286 0x33263008cc78d6e)))) (q (q (q (w 0x4fc3298b630f29 0x21e43ba86e3120e 0x21f425581c105b6 0x21f42558c9885b7) (w 0xf2c3e18cc88dc7 0x21d409f84df0f2a 0x6942bc857b0dc6 0xb6c3ff84ab0382)) (q (w 0x4e426842db90fa 0x7041c1837f1916 0xf6a16dc2db0862 0x7cc28b43db8902) (w 0x38408346e383de 0x180423e8cc68eeb 0xf8c3528875108e 0x136c26f846f0796))) (q (q (w 0x7040d285790af6 0x1d4e0a1875296c7 0x70416d885516c6 0xaa464f87e696c7) (w 0x30c62288c309933 0x30c441b83df0ea5 0x2cc0e08c9f89be 0x111c6528860998f)) (q (w 0x32960e084510aca 0x11f423f8ad910f1 0x113c423860908de 0x329441b8cb5088e) (w 0x331c122814f0362 0x6942bc837f0afe 0x8ac0bb8bdb0c76 0x1c0403c82590c46))))))) (q (q (q (q (q (q (w 0x6244358657030e 0xaa416d885504ba 0x32645b187ff0382 0x4fc4d487948c13) (w 0x2d8c6494ad98382 0x184463f82589927 0x2dec3a946118456 0x302c41b4753906e)) (q (w 0x211c652886108fe 0x3840d8850b0f2a 0x21ac03c803501b2 0x61c0c486230e02) (w 0x97412c8bdb02ee 0x7040d2857d0af2 0x1c1c56c884681b3 0xafc15e84d30ea6))) (q (q (w 0x7041c1837f01b2 0x331c122814f193e 0x215430881c10c76 0x2d8c3ff860905b6) (w 0xf2c1b240d99926 0x184665381c08c13 0x1a5443a846f115d 0x15fc64186b70c96)) (q (w 0x2d34308457f8af2 0x70422784011862 0xa0c2bf88788c23 0x184441b813f0f2a) (w 0xb6c42a8ad9108e 0x2d8c3ff80d904f6 0x22d206cc1c11926 0x4fc0e042db85ee)))) (q (q (q (w 0x12cc09c87b08aff 0x3642508c8b10fa 0x113c4de40d98382 0x21f423e8cbe8c23) (w 0xf2c35b86b510f2 0x153c43a85ff0bfa 0x14bc0d285790af6 0x14cc651470181b2)) (q (w 0x1f9c06c852f0386 0x1ffa0e1c8550e02 0x70c1fb879512ce 0x21aa0e1c8550afe) (w 0x15ec2a085531162 0x1c0606c852f0afa 0x1ad407884d3185d 0x4e42fe80331922))) (q (q (w 0x30c443a81b110d6 0x326c0418b1508a2 0x15e41c1837f0af6 0x36429781a50afa) (w 0x6960e087010fce 0x69441b853f1945 0x70c38087e70afe 0x69620680d90a5e)) (q (w 0x21ac2a5855306f1 0x14bc0d28847193a 0x2a2c3f341c181b2 0x211c64e886b0382) (w 0x36606c852f034a 0x30520d2c0470da1 0xcb421e41c19962 0x10420e1cb510d8e))))) (q (q (q (q (w 0x10da1bcc2fd1622 0x163c33f437f982a 0x15e6526879a8707 0x2b0a2bdcaaf0f69) (w 0x99426e457d858a 0x1b46330869a8aff 0x19841dd47018d2a 0x1e562f588728ea7)) (q (w 0x281c13381f3055d 0x121c1b847b19186 0x121e25a84bb0cc6 0x245a25ac3ab09bd) (w 0xc8460844bb81b6 0x5ec47547e785f2 0x12ec3cd417b8656 0x20de53587b28fff))) (q (q (w 0x1c0440f83b31919 0x5c435b81df0eee 0x1c58289610f9e 0x1d6c57e864d09da) (w 0x11c23787630ef2 0x211e23f847d08e2 0x1d8c3bc8c190ef5 0x218609f879890ab)) (q (w 0x1e6a435cafd0f9e 0x21d609f8799115a 0x1cf243cc22f0d25 0x22be09f887d8286) (w 0x22c650c8a3d124d 0x32340ef83b30e01 0x1e5c547881f02e2 0x1adc3268b05045e)))) (q (q (q (w 0x211c09f886b0f32 0x11bc276800715fa 0x11fc23e847b08e2 0x1e0a380c0471616) (w 0x211e61f881f827e 0x105421b82f70e02 0xfdc32c8639143a 0x2152380c47f0afe)) (q (w 0x21d6423886b90ea 0x11bc23e847f0e02 0x28da380c7dd0afe 0x292c2f848b581b2) (w 0xda41b1806b0796 0x64c29449178eee 0x1da45378771146f 0x165c27d84fd122e))) (q (q (w 0x1d9c45a8c330b02 0xa7c4ae8961160a 0x115c3bc875b0ca2 0xfdc218840d0ede) (w 0xa7e23e847f15fa 0x323248bc13f0f1d 0xf2c2f583b30b66 0xc7c3c4806f06ce)) (q (w 0x29bc51b87909497 0x13ec27e87971496 0x23d434a86b70b02 0x33c0b4801b116a) (w 0x12ec57f8b05151e 0x12ee326831f045e 0x12ec32888790f31 0xc7c023829f122e)))))) (q (q (q (q (q (w 0x105421b8b0b05e2 0xfdc32c8639143a 0x11c4237857f000e 0x11f423f8afd08f6) (w 0x11bc380857f10d6 0x96214fc47f08fa 0x96225dc661165a 0x211a27dc0d91392)) (q (w 0xa7e3ee847f053e 0x10fc12985811661 0x13f63ff877a84a7 0x2b12380ca53140d) (w 0x25402847ff8cd6 0x25657f876280a3 0x211e33582670d3d 0x2c2c435c4b5125d))) (q (q (w 0xecc36a892e90f3 0x19ac3ff869b01f6 0x245e0238b0b000e 0x21ae585800710d5) (w 0x67a4e4c8610ef1 0x49a525c1eb03e2 0x144c0cf40938126 0x24c5bd820b0662)) (q (w 0x2c2c3508a4b0dda 0x49e45780948127 0x48c376820b013d 0x1ba43848093055a) (w 0x11c58580070e22 0x3ec4e48127096a 0x1b2c36c86d50216 0x11ec23e891710d6)))) (q (q (q (w 0x8c01284111562 0x29c595801f004e 0x98414f89a90166 0x18e450e8437008e) (w 0x15fc00383f70cb2 0x15542e38a5a8047 0xc9438880c88127 0x3644be409f8642)) (q (w 0x3ee06c82b88193 0x1de452a8649114d 0x22b427e412381b2 0xae62bc8782824f) (w 0x104421b80270349 0xfdc32c8639143a 0x2bfc40241a5800e 0x6964d481a48643))) (q (q (w 0xcc6237847f10e9 0x692289c3211105 0xa7c011857f0662 0x11f40d2402384c2) (w 0x15fc130829f0046 0xbcc19387e68047 0xcc615f8ac2853f 0x15e6357862914ad)) (q (w 0x1b2e27485c7190d 0xd4236ac2bf0d55 0x20123f3c32700ae 0x2a24093812d825a) (w 0x15fc25684ab08fe 0x11bc13080230942 0x1b52435c7dd024f 0x140a43ac8050cda))))) (q (q (q (q (w 0x1acc43a48af8c4a 0x2a2457f8875900a 0x21ac05984ad0956 0x21ae13080230942) (w 0x5ba48bc5550a05 0x13a448b497d8b4a 0x71606c81c4922f 0x1f1215bc0d9056d)) (q (w 0x3644a347c581b2 0x1e1e06c8786928f 0xa422d7c0d90b5d 0x3644a1429181b2) (w 0x22ae06c88aa9287 0x2432145c0d90515 0x36452a490d81b2 0xa3e06c828e9393))) (q (q (w 0x4a4b5c0d912d5 0x36400b401381b2 0x6606c8018802f 0x2d4a525c0d916b9) (w 0x3641e74a5381b2 0x17de06c85f6879f 0x1f4252ac0d916f1 0x36452847d181b2)) (q (w 0x2a2e06c8b3a94a3 0x1d1a0f0c0d903c1 0x3644ac474781b2 0x1a8e06c86a292b3) (w 0x27124c1c0d91305 0x3644af49c581b2 0x36606c8be892bf 0x2b160cb867910d5)))) (q (q (q (w 0x138243bcad710ed 0x13821c4c40f0712 0x1b1c053843d069a 0xdc40138a6707ee) (w 0x103c32c88770712 0x12a42518639158a 0x65c2bf80070046 0x2b660a18744869b)) (q (w 0xac412a4b118ec6 0x15c1a983df1622 0xe24533834d064e 0x18e4207802710ee) (w 0x2b142bf800704c2 0x128c25584a9095a 0x31ba02bc1970046 0x15c43583278c72))) (q (q (w 0x13ea02bc19707ee 0x29c006434d933a 0x11f43ee4389800e 0x1f6202bc05710ef) (w 0x15c435499d8026 0x19443494057832e 0x1df4535879a90d7 0x2b162e3852494d7)) (q (w 0x81e104820707c9 0x1d8c104c1390f41 0x2c460cf814f0496 0xfc588403d807a) (w 0x5e4103803d087a 0x9ec14288eb09c2 0x138201ec0b3000e 0x1040fa8207840e)))))))))) (q (q (q (q (w 0x17041b886ff036a 0x5e400387110e62 0xfc103819e8083 0x23ac0bc8041087a) (w 0x1a14278858f0b06 0x5f456e8007007a 0x12a42518c650d82 0xf632c8007095a)) (q (w 0x160c54989d90d09 0x15fc130803c8083 0x30405b81970046 0x104402b89730f8e) (w 0x13ba01ec63907ee 0x198c2438965045a 0xfdc2088add007a 0x98401186590c72))) (q (q (w 0x15c0cb857f000e 0x32b4143403d816e 0x1ab435a883682f3 0x1dec09f879a82fb) (w 0x67e25082b102fa 0x67c40282bf117d 0x160c0bd89d50b62 0x199c0bc86850b1e)) (q (w 0x10f464684e50c36 0x31c00280a70152 0x31941b886cf0df2 0xc9c17f82f705fa) (w 0x12b425484ab0946 0x98432c863907ee 0x8c250857f000e 0x1f7401e8057032e)))) (q (q (w 0x2a635f86f6807b 0x2ba201ec47d0079 0x36c14a824b029e 0x1e4c2448ad682f3) (w 0xf43b987fd02f2 0x65c130857f0c72 0x2a745b0403d80ae 0x2a2415888550272)) (w 0x128421884ad0956 0xaf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,548888),(4,14966202441),(5,15503605929),(6,19948382936384840604368900),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,6198574434810541547561),(30,563007133865123881),(32,448179029088841898906497097820),(40,7305658338148032249991),(43,9445291464325725585432),(49,959366238378950809),(59,7969916788280344584325),(71,887303695062114436),(73,1148550411634647238),(74,1139494278540984344),(79,2150183035919168982243682177048642),(84,32038784983802034472189980),(100,1153061709319880876),(102,7822126636516986896468),(108,139105066647721),(119,8154415727273508487300),(125,17114325164),(134,117108659953811),(136,9224371956933029240979),(139,117110136447129),(140,1139548704904274066),(143,67405731857672160349945996),(145,77077470600105954596847640),(147,50779459684770199682850857),(148,1153060606586691772),(150,9335052399378812010526),(163,56631627399206),(164,138554573168781),(165,125359158239381),(166,5704802357),(169,1144036914724708510),(172,10773132750418941878276),(190,77077802650515278662598686),(191,1324083581899038726),(194,1085494517078286505),(197,8560329705974398263431),(210,28413151353713248478363669),(217,1040457422434017449),(219,1769972931565568044),(221,9003038032051945513128),(222,633898146676441616215547707565),(224,252564251418715710793019604996),(225,8295797712875854511016283685928964),(226,12483674284),(229,563007134804353069),(236,140204712960173),(237,77380661434358717948068013),(240,77380587633871626241040558),(245,572022030170726447),(252,8560149533948669903012),(254,7379454318343053426820),(260,98966314582046),(272,77380587593332631719485585),(288,586853704731496090487578239174),(292,1433769),(293,103366241058964),(297,42540427859497475283016244316735316036),(298,1556661),(310,1080983771162443888),(311,12752232635),(312,1071984270167023791),(313,1153061707239088283),(315,5192923331761572794913563709317252),(324,77077544414117043620905126),(325,12685000861),(327,139100905971886),(328,139100905914525),(335,2150158273491421285300415744196626),(339,1135011022027219100),(344,12818825246),(345,6107602975),(347,12819202207),(348,85770363109404),(355,572019282063188035),(365,35062686146501874832449572),(367,80273342496835),(372,108311694327940),(373,109411205955716),(374,116008275722372),(375,124804368744580),(378,10597091255186772397815503801025967503148503646252),(381,3837377671030823256069),(384,28110329535436439895031814),(385,247610980104290664207699984388),(386,11953940565911115702276),(389,1040453574210543748),(394,73752924623204365970473093),(396,954875284611965060),(397,1026932878649892996),(398,1026937276964839556),(400,1144053403506163764),(403,68725181661252),(407,12027664488512367419398),(408,17114833118),(409,12027736550504854511622),(411,8781695141208057831625),(418,963883583378350214),(419,1035941177416278150),(420,1035945575865442438),(422,134152566751380),(429,139102516584601),(439,981901280825409620),(440,15053020595190753755202),(442,112709740839044),(444,35062686146509021792321613),(445,113809252466820),(447,6612357715470792687868834457649158),(448,120406322233476),(449,4612235521360380002349),(450,1148557009375518910),(452,1106912743459423043588),(461,633901773675279400087896686748),(466,815235655193903188),(474,572019280922140745),(476,1153054008510218409),(477,572024230469492830),(487,140204713058485),(493,8389238801),(496,4169432575156343152648),(498,2271892346101135253292025345753104),(501,9445881522748665798861),(517,9002984002601856041054),(523,50583239688212),(529,1031445275377049801),(531,990910679573102740),(535,9445881522748330311893),(540,51682885550102),(541,4353841476795803885593),(543,1153060608667254972),(561,131954817769489),(564,70126147096801536703266948),(565,137997232881726),(570,1144046262788145343),(571,4612208491515607687241),(602,6308880455),(605,1130501371528659038),(608,2555846082063747991168796903096350),(622,1376296),(627,1153060604975915181),(629,15436906723),(637,1458348),(638,9372085499664435216408),(639,968391031363379333),(643,1062977070777794724),(646,1071984270166614182),(649,1143995677669294132),(654,1076488417469587590),(664,572019281996062790),(700,140203706269886),(701,138550612819998),(702,140204712902815),(703,1376281),(709,20771479616327491572077834781940203566),(713,901257829432703996034072281156),(714,307042076661112988414421516332),(725,1080994217999302828),(726,1031441426146336915),(727,633901471333153050184327233708),(737,13503521126143398363182),(738,13503584177088541343790),(749,1144046262788341966),(750,1080995317645164718),(751,1144046262788145326),(752,1144045712428351662),(761,2089126),(763,1148557009576927422),(765,77380587593335931865243849),(772,7969898772232433369169),(773,9335043411426850447508),(775,47833453682713),(776,122060220833945),(779,563013731270230067),(783,1022438075987951764),(827,9003029041897000100018),(836,73753035317174659844440212),(841,1098977826827378841),(843,9408812373322977894598),(848,69826371108926),(849,626471413061253009553180926109),(850,990910129817165977),(860,563017029469773901),(861,1751936540138848260),(862,522464291522322452),(863,1751958533056086060),(864,1787965337157812228),(865,8412616116498780954676),(866,19608222563471558257265569583452962820),(867,1842008532686258180),(868,139652339318876),(869,1148550411634647206),(871,3252501),(872,1130473333378105438),(873,1040449724912705683),(874,140754603163870),(876,3350811),(878,3252517),(880,3252519),(881,4353900032388126728239),(882,3350823),(883,14352044320389790793794),(884,14499618272979467206722),(885,32038674249289998237229062),(886,1819512527466643500),(887,1842030525603495980),(889,3350833),(890,14794766178158820032578),(896,99514326163550),(898,3252549),(899,122060220833993),(901,3252551),(902,3318087),(904,14942340130748496445506),(905,1144046262788145329),(906,14610298737421724516418),(907,139104395829405),(908,80273342496875),(909,756685010740740136),(910,1040453574143418569),(912,1031427681311695017),(913,1026900988382969956),(914,900800198816596040),(916,1458335),(918,954843394345042004),(919,1134987379439861884),(922,1143994578694602878),(923,1080944183911415920),(924,963850593599782998),(928,8117535783463230546077),(931,12483698857),(932,657604719426961424),(937,1130473333042503774),(943,60480052568102),(946,9445872495206566863053),(947,684627416702812184),(954,972894627769155717),(959,9445872508951535780027),(962,15053034108739421585474),(963,15503704236),(970,8854932610720404930640),(974,77380587593325485431103688),(978,711649014467035166),(984,96114288695372572531335198),(988,2105510),(989,16443564201),(990,633902075796053850299794063534),(991,1035908187637710950),(992,68726255427661),(993,69827377405981),(994,9408978987815210918053),(995,563007134804648013),(996,468429892288651341),(997,563017030409265229),(998,68725651431484),(999,77380587534779238151790760),(1000,1148557009375191221),(1001,66498779337639292866560134),(1004,810728206269186100),(1006,50583374045204),(1011,3837314620635906121735),(1016,572019281996062758),(1023,572022030170808351),(1027,887308094182588581),(1028,563012082607079492),(1030,508946894631018513),(1031,727944410248868925175312482310),(1032,9003042556542897651821),(1033,127008962560169),(1034,125357748199465),(1035,1139543212715376797),(1036,68725785665616),(1037,1004424227301474462),(1038,563017031214735420),(1039,98966314582044),(1041,77380587633871627382128813),(1042,563013730800533564),(1043,633901773896676373164203933900),(1045,574473093641759578005508784260),(1051,1148549858522431518),(1059,572022030170824763),(1066,684616420914790424),(1072,138548733771804),(1077,1031423832416821401),(1082,1139532763596046388),(1083,68725315903508),(1084,1010197459805498059687404822594),(1086,85772174852112),(1090,4353895523839958990921),(1091,846776247090651269),(1092,572025880072405054),(1093,531476438915391510),(1094,68725181653069),(1095,69825297276990),(1096,463922444504735766),(1097,8389378125),(1098,5704908829),(1099,1153061708313116883),(1100,309520072839564499570345345060),(1101,563013730934890516),(1102,51682885648406),(1103,73752444949314405024301189),(1104,126459138875433),(1105,8744567407048492089396),(1106,4353927054535982620742),(1107,1148557009576755388),(1108,8412674663849263308932),(1109,12685058222),(1110,140204712886453),(1111,9261364533069216522436),(1112,4686004481607642964062),(1113,17114120351),(1114,139105066721452),(1115,17114218655),(1116,981897982155882520),(1117,73753182891143743537709225),(1118,1044962122311188649),(1119,5172564151737207253092909745405990),(1120,1040450275608510665),(1121,572025880072536158),(1122,968384434159108228),(1123,8523538512),(1124,46733807820820),(1125,17114833134),(1126,9445881522748867313852),(1127,122060287959206),(1128,999917878962102407),(1129,572025879736934462),(1130,86871686496284),(1131,69827377872983),(1132,689132662241525788),(1133,131956831232073),(1134,7379386762146062336052),(1135,9445872508951536042172),(1136,1153060608666992819),(1137,139104663273524),(1138,9371635122109512581172),(1139,13503584177088541343783),(1140,1130473333377974334),(1141,262470492037476332793191841836),(1142,11946762375),(1143,1098981675319402643),(1144,1098995419684708499),(1145,77380661380311127191584943),(1146,1153060609606779061),(1147,1148550411634450633),(1148,12752068743),(1149,11342700679),(1150,47834460618772),(1151,972895730300952708),(1152,1556627),(1153,139100369035433),(1154,9335025395928627650708),(1155,134153036538004),(1156,574473094970082794893887996036),(1157,118761685925968),(1158,105015844151461),(1159,9445872508949925167261),(1160,7969952819276588228755),(1161,1080989265095893016),(1162,1040442028197224580),(1163,9003096605238333579460),(1164,12752117929),(1165,1085495064887853192),(1166,118761685827763),(1167,4280113056093489889316),(1168,572022030171070526),(1169,1728678),(1170,9335052421375286984858),(1171,572019281996005438),(1172,1040442026653720711),(1173,1144045712428294318),(1174,1153060608667254963),(1175,15053020596840490975298),(1176,8892375573760652378248),(1177,1044934630963486856),(1178,77380587593332631719485609),(1179,1085478022457639048),(1180,563017031415668765),(1181,8560320698775009566884),(1182,2271904730338006202848682145497134),(1183,1153061709319880926),(1184,262468981064678267941168398340),(1185,623995533130310267332200071364),(1186,9002984003701568995476),(1187,623994323909329235074650570885),(1188,11990861078954968186946),(1189,508963937866604583),(1190,69824827506758),(1191,1139531116677685405),(1192,76473561146694288360972484),(1193,9335151503865355395219),(1194,8523481119),(1195,4280131071041755308100),(1196,981897982156251301),(1197,1126034062429536443),(1198,139100368904339),(1199,140200484634793),(1200,139100368904325),(1201,69824827531334),(1202,572025879938302044),(1203,46734747541533),(1204,7584055369),(1205,17114218668),(1206,1040449725517078681),(1207,140204578291884),(1208,7584071697),(1209,454914145604223049),(1210,810733700538114069),(1211,1712220),(1212,1067421839351775324),(1213,4612235521359776161861),(1214,76473302878739515617616004),(1215,134153036538020),(1216,126457260343401),(1217,1040433780048076967),(1218,508946894765236249),(1219,1099004215777730733),(1220,6174613521),(1221,9408938480159858057363),(1222,508963937397030980),(1223,563015381611675733),(1224,1040441476293132328),(1225,37783101295547712356819004),(1226,9445818464106941358256),(1227,792726454291046533),(1228,1148548759614873695),(1229,4169419070955336572998),(1230,65894058146388948185825332),(1231,109960827379793),(1232,9335097462319832473764),(1233,1044931881915850887),(1234,522464291522715716),(1235,76168082578382766559870996),(1236,6308929565),(1237,572024230805037135),(1238,1826908),(1239,1153061709319880894),(1240,8560320698775009263749),(1241,563017031214735452),(1242,1148555359906676895),(1243,1144031964371345448),(1244,1126034062429560979),(1245,47834460495901),(1246,122060287959253),(1247,4612235521361185251373),(1248,4353927054535982473286),(1249,2007230),(1250,1148557009375183037),(1251,7584071753),(1252,16980091054),(1253,20605326119329653072614739004164243522),(1254,118761685827731),(1255,73752924596188818204934349),(1256,37783433390990833404936269),(1257,454910297112084500),(1258,4353927054535982620710),(1259,13356122247),(1261,1144046262788087982),(1262,314470321470415540720478142508),(1263,572025879065714761),(1264,3837386685927331012676),(1265,1098994319703179412),(1266,8486475169637500076200),(1267,463918595274121235),(1268,8389378077),(1269,35667370430758769629257801),(1270,4538430527368699109446),(1271,131404995559591),(1272,1040455769877504071),(1273,37783212016546201601605668),(1274,9335079439122209472553),(1275,1026940575633997924),(1276,77380587606836832189718676),(1277,127006345150639),(1278,12752216230),(1279,463926292795432998),(1280,69827377725500),(1281,1482927),(1282,9408979022453182972082),(1283,69827377741886),(1284,1482918),(1285,103366240837765),(1286,103366240018453),(1287,35667149065321336745304102),(1288,4538430527368699109414),(1289,9445872508950931742893),(1290,9445872513900143747260),(1291,8855473099851636269140),(1292,38387748713329811161595942),(1293,562996688168656921),(1294,51682885672982),(1295,7969952822025031950489),(1296,572025879736934494),(1297,124807187701924),(1298,76473782561666368001245357),(1299,968391031027835033),(1300,1085494519158849702),(1301,3837283095438514528273),(1302,131956697014313),(1303,15503605895),(1304,35667370430758768689618982),(1305,160630891364396463137371789459258297491460),(1306,1153061709118161007),(1307,1044962122311188615),(1308,105011884302430),(1309,1359935),(1310,516135),(1311,8855473082259450224692),(1312,572019282331623472),(1313,9335097462319832539309),(1314,1148557009039884445),(1315,1148556455592296478),(1316,5132053810960900509431155993190494),(1317,5192923329948073403047624855568572),(1318,2089141),(1319,1031442526463664276),(1320,140203907670193),(1321,140203907596460),(1322,16174760113),(1323,2089138),(1324,1153061708312854694),(1325,1071984270167023814),(1326,73752444949314401467441285),(1327,1360031),(1328,98966247473193),(1329,12080840745),(1330,9445881516150320775340),(1331,2150183033198643116711202311913476),(1332,131954817966121),(1333,815237302916988956),(1334,9298185943824139460677),(1335,463922444504809545),(1336,117110136447109),(1337,1080989266974941236),(1338,1144046262049292393),(1339,1144039663100477545),(1340,1026930676807311390),(1341,131956697792617),(1342,1026937276695650388),(1343,131956831232101),(1344,999917878961578119),(1345,15302295669),(1346,348491185633614272747359012979740235178194),(1347,1026930678283706420),(1348,1134976383651840030),(1349,8043748802220925706372),(1350,9003002017000365129797),(1351,1098981675319574661),(1352,14315051745353585434628),(1353,4612172464368527310884),(1354,7583998029),(1355,815220258809487433),(1356,1080994217999442085),(1357,118211593625671),(1358,1153061709319749822),(1359,4353854987594685947923),(1360,69826907955262),(1361,15053052129185043718210),(1362,64079746868077093224218708),(1363,4169459613798752714829),(1364,138003206561990),(1365,9445872510600199241915),(1366,140204713033918),(1367,1482911),(1368,63777782014020),(1369,8523571229),(1370,8523571285),(1371,1153061709319749791),(1372,140204712845471),(1373,77380587633871627382005948),(1374,9408812373322977894601),(1375,344406301240456781604946178421155097722960),(1376,1144034165945630846),(1377,140204712902846),(1378,9408924972660920434886),(1379,1044928033289609351),(1380,17614096554156082120596519043035627536),(1381,1148538315999994054),(1382,8389304400),(1383,138546250604604),(1384,4280059003001081602073),(1385,4612194982366664106020),(1386,140204511707358),(1388,98966314582032),(1389,563013731270230075),(1390,563013731270221853),(1391,572024230804594735),(1392,63777849122883),(1393,1148557009576886460),(1394,307042983687519092713074475052),(1395,1148557009375576286),(1396,522476387627212836),(1397,1148557009375445182),(1398,140203907596469),(1399,1144006672785416293),(1400,563013731270139949),(1401,954862087519248519),(1402,4353900032388126400519),(1403,4353900032388327940143),(1404,4280131071041889673252),(1405,531481937547378767),(1406,103915996545052),(1407,16980025492),(1408,77380661380308928101482672),(1409,4280131071041889673284),(1410,16980025508),(1411,99516809199740),(1412,140754602655920),(1413,69826908086366),(1414,141295700902000),(1415,815241702440665116),(1417,9445881516150925017278),(1418,8781695141208057897161),(1419,4353900032388327727111),(1420,9003002018100078477460),(1421,69827176611919),(1422,108312969494662),(1423,468414497984487432),(1424,1810512),(1425,127008023158985),(1426,122060489285830),(1427,69827377479711),(1428,76170185763930494244798588),(1431,118761685827679),(1433,623995532318581461697774715028),(1434,77380661434358721370620077),(1435,68724375920657),(1436,1071983720276877513),(1438,1293597046759004971236982133828322460260745252),(1439,15053047628335000698926),(1440,8389378133),(1441,1044962118485549192),(1442,1085495069049110703),(1443,981902380337037398),(1444,140750106263727),(1445,140750106263711),(1446,972895731106521223),(1447,122060220833990),(1448,15089828501747556081668),(1450,14295670941),(1451,770125),(1452,1416257952161376861082128031654718503565901868),(1453,549710667369599468961901895718),(1455,604183655912936430039030988932),(1456,139652339318879),(1458,1144052854421422175),(1459,125906632220841),(1460,77380587633871627650302125),(1461,8523579423),(1462,2150158271677700514482395692777516),(1463,14942434715137905098818),(1464,14610393321811133169730),(1465,4612194982366664065072),(1466,1810526),(1467,9408965499558397796542),(1469,6308831249),(1470,954842291477553225),(1471,1144036915731349662),(1472,8560329703775375245478),(1473,1040450275608510599),(1474,959366236432547868),(1475,4612235521359775965229),(1476,15053052129185178009666),(1477,35062833733974060490694733),(1478,262463237744553761983627837444),(1479,70125667467949770584162437),(1480,563013732344234075),(1481,8560262142083443769477),(1482,574473094970082798742581878982),(1483,73752444949314404689027219),(1484,77380661420845722727334094),(1485,77380661434356521609445582),(1486,5152358504393171567393588203110558),(1487,468414497984552977),(1488,4612154448320548937801),(1489,423386199433142297),(1490,12027664488512367419431),(1491,4353900032388126875727),(1492,14462814868921438027822),(1493,88859848099756237056704551),(1494,73752924623204367514050724),(1495,5369356319),(1496,104465551450281),(1497,1153060608667312285),(1498,9408924972110828871878),(1499,454914145603756037),(1500,130857454854310),(1501,6174728223),(1502,1004367593928802374),(1503,9445872513900143747292),(1504,314474553264290112320951738441),(1505,77380661380308926490812592),(1506,77380144830940816776732848),(1507,8560104498502420471974),(1508,130857387729065),(1509,972875386315767943),(1510,508966138500481041),(1511,1067422938259316784),(1512,69827377668127),(1513,7785431306752970793092),(1514,1135017066924834897),(1515,7584055313),(1516,1080989266169634856),(1517,1728702),(1518,69824692871197),(1519,69827377225757),(1520,12752117895),(1521,1035950523265114246),(1522,69521204589670402100879494),(1523,14965973021),(1525,92369244717084),(1526,5839126559),(1527,69826572263455),(1528,68727060635677),(1529,959370086871089300),(1530,572025878461734974),(1531,118761685950662),(1532,8892402627796626940069),(1533,307042983687519092713074475045),(1534,508967238012313648),(1535,140204712829085),(1536,1382804111938552931379938955723127713404846146),(1537,1153060608666992734),(1538,35062686146509021792247844),(1539,67103426624814251013980302),(1540,1144013822429487144),(1541,454914145604149268),(1542,4280153591239049781284),(1543,8389353559),(1544,262470492037476332790507159556),(1545,9003002018649834406021),(1546,12027736547755672788998),(1547,9002898420463094104198),(1549,9445881516150320775343),(1550,8117540287063193264261),(1551,11946811561),(1552,9408884439714182586569),(1553,8449599694789079015572),(1554,1031427680908943508),(1555,9445881521099398504670),(1556,8523538499),(1557,1067469673342738564),(1558,18777495623495135458572459769307086852),(1559,122060287959187),(1560,968384432145899668),(1562,8449581680390569533588),(1563,571989053166296435671879008280),(1564,9445881516149314142367),(1565,1044931881915957381),(1566,9445872513900345131181),(1567,12080971928),(1568,118761685926095),(1569,17047535735),(1570,9002984002601856114836),(1571,309522188201359284755134529580),(1572,8781690621112601616550),(1573,9335025395928628043977),(1574,1139528917520589001),(1575,8560329707622726180999),(1576,138003609223383),(1577,9445818463007429755049),(1578,8449599694788474871961),(1579,77380144857966262831538351),(1580,67103352950438944727679108),(1581,9003056070092773687460),(1582,140750240481341),(1583,38387896309805347112812623),(1584,122060489294039),(1585,572004986935435337),(1586,14610298740171107565634),(1587,69825095983166),(1588,534855084371945943980223701127),(1589,17614096571487847391846150224063021060),(1590,990909029500002437),(1592,66498890031625530464845957),(1593,8523579479),(1594,572022029701226575),(1595,1360019),(1596,1071983720075411625),(1597,1712222),(1598,972894627769245832),(1600,563013730800648212),(1602,963883583378350217),(1604,7969952814327443906713),(1606,2150187984958800258232302042628102),(1607,563013732343963701),(1610,21103969179242167418100723351493754924),(1611,134705074331846),(1616,604186074354943536044875022504),(1620,896324638145159302),(1621,12752167078),(1622,4280113054993776877613),(1623,16443228326),(1625,972895731106242695),(1626,1035941177416278183),(1627,18777597050402363529304283675741339692),(1628,572025879938302012),(1629,9002970478057132277913),(1630,69826572378185),(1632,572019281257750601),(1633,508967238012370989),(1634,5704908877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755306,get4 s2755306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7405986b30641 0x12b425580571512 0x65c01182610afe 0x21d44014023807a) (w 0xf40cb812680af 0x6439740238046 0x49e01184dc807b 0x2d417e81c306e1)) (q (w 0x2edc209841115c2 0x5e632c863907ee 0x2a0bdcaed10d9 0x73c0ac419f845e) (w 0x6d62c18ad30d0a 0x95c0c4817910e1 0x1dec5b0822f057a 0x12a40938431149a))) (q (q (w 0xcb436041798946 0x1c5421e80c1016e 0x18e41fb87c70826 0x4d43ad40b78cb2) (w 0x21dc103c0c303eb 0x8b63bc875d0ec6 0x25d4143c1350f41 0x98c4014487817e)) (q (w 0x5e4116848710ee 0x2014568877a82f3 0x12b40bc422d8c72 0x2dc09f8a6a82f3) (w 0x16c40bd88a5086a 0x6d441b817d0b8e 0xbfc17e8c650dba 0xfdc1588a89064e)))) (q (q (q (w 0x1c25086590c72 0x5e4011823b01fa 0x235205bc4a30952 0x4e40bdc7a10186) (w 0x2de3ee80b702f2 0x5e405b81390f6d 0xa543cb40b7895a 0x218c3bb8c250176)) (q (w 0x2a5461641798166 0x12a40bec2e109c2 0xfdc19380270946 0x158c3288688836b) (w 0x4d43c742fd82c6 0xbf43b787ad0176 0xc9c17881b502f2 0x2cc256812707ee))) (q (q (w 0x309405d8afc82f3 0x2cc0bc88650ef2 0x18e41fb8413024e 0x6044554179816e) (w 0x1d8c103875c836b 0x2672103c4ad090e 0x81a17fc019002e 0x166c282417982f2)) (q (w 0x10d62b1820782be 0x1aaa0bcc1790fb9 0x18a407d848785b2 0x194461282510526) (w 0x13be250886302c6 0x1eb419382f105f9 0xbf61fb84ad0f6a 0x128c208802702f9))))) (q (q (q (q (w 0x5f631c83f70952 0x5f4277813905f9 0x4fc3cb417d8166 0x4e4256817a85fb) (w 0x2dc0bc812702fa 0x57c2cd8506816f 0x4e45b0417b8ac6 0x5e4193c43102fb)) (q (w 0x299205bc7dd016e 0xcc405b417981f6 0x4d43cd40b78942 0x10c45b087dd0176) (w 0x1d1a05dc0b70ef6 0x92c12787c50462 0xee2277c64d052e 0x170614b86b30fa2))) (q (q (w 0x24cc2ee851f0351 0x1a9c0dc821b02b6 0x12741be85c10b56 0x2b8c06d83a10202) (w 0x193414b88ad09de 0x2352277c6b30cda 0x3ec16e46898272 0x13bc5b381d90e8e)) (q (w 0xc9a277c6b3052e 0x306a05bc0bb016e 0x5940d640bb859a 0x1b7657a880e859b) (w 0xf237bc55918b5 0x22e201ec013002e 0x30c3b146f98b46 0x1d1237fc9750eb6)))) (q (q (q (w 0x159c0d7479397ae 0x58c37b47c5844e 0x3ec4af47c78ca2 0x235607d8bb0906f) (w 0x2dc250847d00ad 0x11f405b4975949a 0x85c10e81c4933b 0x1de42be875c93b3)) (q (w 0x25d425684a104c6 0x11fc344457d933a 0x15f62be84ad016e 0x1faa4bac4a10661) (w 0x58c4bf4a658662 0x257439a4a6b8ca2 0x2d8423f88fb0f36 0x19341178297151e))) (q (q (w 0x10c41318883100a 0x267401187ed016e 0x15f4193857d0ef6 0x22b45d18a46816f) (w 0x1772193c47d08de 0x188c10a82250016 0x2ab445382dd0792 0x1e0c15f86b3053a)) (q (w 0x49c19380571006 0x11f442a847f08de 0x257a193c0b709b6 0x15f615f82dd0436) (w 0x1acc2be829b12bd 0x257e3bc895d857e 0x2d044af863915a1 0x15f24afc12707ee)))))) (q (q (q (q (q (w 0x1de43ad86b3053a 0x11fc23e812704c6 0xc9e05b832712be 0xb721c4c0c50711) (w 0x257e15f8225138a 0x1e5a0d2c1a50fb9 0x2faa3eec79912be 0xf24268499d92ce)) (q (w 0x1cf2523ca9d135e 0x50c26f87dd07c6 0x2fac43086b3027e 0x136c23e847f0046) (w 0x6a193c0b7064e 0x1f760098019002e 0x1d6c06980e50ecd 0x2a2611b800a90c3))) (q (q (w 0x15742e3821d0bf9 0x2b4615a81c4843b 0x58c0b089091079 0x2c1c19281a30342) (w 0x2d044388a5f063e 0x3d400587b7086e 0xfdc206822f143a 0x68601187ed0cb2)) (q (w 0x287407a81350f6d 0x684116847f0f36 0xfdc218840d08ae 0x68619380b70ef6) (w 0x201427e847f0349 0x8b623f879a834b 0x2dc5a081a51105 0x2de19381a101fa)))) (q (q (q (w 0xfdc09f89670f35 0x68419380b7034b 0x2c31688bc816f 0x2d02193c55f0343) (w 0x2543bc44fd8956 0x2d441d5837095a7 0x2f426f8ab516ae 0x2b4a56bc2e30956)) (q (w 0x28740598ad709fa 0xfdc05b894d0956 0x3d457f857a95c3 0x160427a4af595a6) (w 0x1a8c272814f160f 0x1dbc3268b051206 0x67c3bc875b0ee2 0xd92351cafd14d6))) (q (q (w 0x16ac1cc8241034e 0x240c47a86950d6e 0x3d42bd864d160a 0x8bc53584bb0d46) (w 0x287405b840d15fa 0x69e17886590c72 0x34c3d388fb0e49 0x1e2441d80f512c2)) (q (w 0x115c57a81a70ed2 0x253418f840d0862 0x105443b84ab143a 0x2b84209847f08de) (w 0x49c31c80b707ee 0xbe451986a2834f 0xb8c25581a718c6 0x10541c78877129a))))) (q (q (q (q (w 0x104c23f847108de 0x18e405b83f715c2 0xa1a0d3c1270cb2 0x69c3b1878301ea) (w 0x104c23f84ab143a 0x18e405b83f715c2 0x1efc2af88bc834f 0x15ee0c48256850f)) (q (w 0x95a351c18114bd 0x62445e89618c5a 0x6040e24ae1857a 0x9e615b8a5f04f2) (w 0x193448386a3051d 0x2c4657f879895eb 0x27e6326829713f1 0x2d9c2b287470361))) (q (q (w 0x12ac05b4b2b82c6 0x2d0423f8b10965b 0x24da588c13f09b6 0x1e243cb8b31830e) (w 0x1cf400d8b7b12e2 0x4fc0a184db08fe 0x2b4615d8ad09677 0x33c06f81011675)) (q (w 0x2cb40d381271622 0x2cee4d487829623 0x69c5968b11027e 0x2c4617c8c6a834f) (w 0x2d605a80bd0d8d 0x2f617782870e49 0xa1e3b888130edd 0x2f225a8c4e506f1)))) (q (q (q (w 0x1d9a5a9c81313b6 0x16ec2f64b5d84c6 0x2e40628b8c96c7 0x28042098b87108e) (w 0x230c02381f308fa 0x281c0a68a1d086e 0x196431c83f70cc6 0x2de659681a7016e)) (q (w 0x21e20d0c55d0341 0x2e406280470d8e 0x53450e8415086e 0x2dc32c863907ee) (w 0x22ba062cb2d034e 0x2efc2b185970c92 0x30ec0ba81aa90f3 0x245648a8326970f))) (q (q (w 0x11fc14f80f90d11 0x10dc06282e108e2 0x2cb450e83f70cb2 0xa7e09f879081f3) (w 0x4fc3c44b8d864e 0x159c63d83669747 0xbc45d182fd0106 0x2ec61fb8967063e)) (q (w 0x259c18f8b8d1745 0x10dc07c8bb11162 0x69c05b865907ee 0xa1a07cc0c5165a) (w 0xc7c19284711466 0x19641fb843718c6 0xe3c17082f905ee 0x89435b82dc850f))))))) (q (q (q (q (q (q (w 0x3d409a87a685f3 0x902519c7690f12 0x205c2b3859718f6 0x98c3bc875b0eee) (w 0xc7c23f8a3308de 0x2de450e83f7086e 0x115c32c80b7050e 0x31407c840d0862)) (q (w 0x32320d3c1a7165a 0x69c4588241896a 0x11c1c782e108e2 0xa1c50e83f7086e) (w 0x2cb406280f90cb2 0x1b8438a40b7816e 0x3e61f385e0818b 0x49c05b8b2d09b5))) (q (q (w 0x49e1c5834e816f 0x5dc0c4851710d1 0x96a0d3c5750ae6 0x15dc30d81a70456) (w 0x1f9431c857507ee 0x8e32c80b70046 0xe205bc9db0a4d 0x276a0d3c5070292)) (q (w 0x2c624825d0402 0x10da143c189064e 0x19741fb888b15ae 0xd36117834c864f) (w 0x2a60f981d30151 0x25ba1c5cc1f1155 0xe2a22bc6310302 0x32140d7438b845e)))) (q (q (q (w 0x15de0af89a0896b 0x6ba3e2c0810f89 0x18020c1c2170306 0x16cc4f6488b8ba2) (w 0x165c2b1850493b7 0x288c4d081c493db 0x6c40fb828f0e42 0x58c0418565035a)) (q (w 0x1c8656f8b6283ef 0x142428280351855 0x26860f381c4806b 0x92c118815b0389) (w 0x18fc6404a33849e 0x162e2c4858a95af 0x1e0a596c6131679 0xdd42d54b3d853a))) (q (q (w 0x1664184850696c7 0x2e36230849c96f3 0x288c01a4bb18742 0x173c2d74035984a) (w 0x1d1214cc28b0532 0x276425a45af80c2 0x68411a850d078a 0xbaa4ecc1890016)) (q (w 0xb4c4fe4a2393ae 0xf1464242d38e8e 0xdfe1bf84d6976f 0x23aa5f4c3e90c09) (w 0xcac6084c1982aa 0x80412e4c1b865a 0x30ae2b28c4e984b 0x1a32169c2d3035d))))) (q (q (q (q (w 0x19242d18309115e 0x167c56882dc915f 0x19744424c2d844a 0x30ce061879a910b) (w 0x28aa458c65d1161 0x76407d4a2b87be 0x229a627c6ab1893 0xf2454e4c5b853a)) (q (w 0x2c42631c66d0d52 0x167c07d4b1185c2 0xb742cf82b698d7 0x7740b74c6f8d1e) (w 0xc6414d812882df 0x140c2828037100e 0x13a432485970aaa 0x16ec2dc8b2c98f7))) (q (q (w 0x2cb63ff86a10d3e 0x71419e81910a51 0x140c4be85088323 0xb4e0c482d292fb) (w 0x17f24bec64912f9 0x29442e3838518d6 0xc440b6850898ff 0x4a609483189907)) (q (w 0x17244ac416d82da 0x87c50a85fd0cde 0x140c18488070536 0x192427485970a0a) (w 0x152c2a7876f0eee 0x24d218cc52f0ec2 0x95c56888c70796 0x8940c48c37046e)))) (q (q (q (w 0x2b4410a82dc900f 0x321e34c88c796a6 0x2b44645c23704ad 0xa343a38983186e) (w 0x1dbc2748577190e 0x14bc40387770a86 0x8ec3b887690632 0x1be446643198046)) (q (w 0x175409189c908c2 0x3ec54e8aad18c6 0x150c3b7864903b2 0xc643bd8c7f0eee) (w 0x8c29786790ee2 0xdfc001870e8247 0x18e432c83f70826 0x25641f386048007))) (q (q (w 0x140c3378a550612 0x31ec40a41d98a0a 0x98426e43198fb6 0x11ec238824086ff) (w 0x253450e80470006 0x2f62001c3f70956 0x29a43ed4241945a 0x1e042a787968df3)) (q (w 0x6bc04189d88e1f 0x89421888078312 0x1d1c16889fc902b 0x624516c1af12b3) (w 0xa61bc52f17b3 0x1d1c0d74003800e 0x1dfc31281d8990f 0x7662cb8649142a)))))) (q (q (q (q (q (w 0x324609f89670f21 0x31fc577caef10cd 0xc66297831903b2 0x324e3f6854f1101) (w 0x6400982e912f9 0x2a746318461002e 0x229c46683a11892 0x90432484e91926)) (q (w 0x219a18cc52f0632 0x172c2a585fd0b2e 0x295463f89c90fda 0x2ab264cc28d0a5e) (w 0x31244e48c9b8baa 0xc6464c82411926 0xfdc4b387968633 0x150c4b3878e9933))) (q (q (w 0x326609f83f71932 0x229c54e8461148d 0x69464ec6491892 0x32720d2c1390862) (w 0x69464c4c9d8272 0x149a0d2c52f102a 0x13a441e8c998baa 0x6ac0d781750106)) (q (w 0x27243a389831876 0xc640d2829b051a 0x69611d852f081a 0xa344e48a5511e5) (w 0x153c4368597142a 0x23ce336852f1142 0x48c00181a51921 0x1f52001c02307ee)))) (q (q (q (w 0x31ca091c7f90a96 0x48c3e781a588de 0x140c0b687f2942b 0x13a42cb81d90a0a) (w 0x14bc2068a150c92 0x1dda50ac0030046 0x1f523b0c7610a9e 0x31ca648c8010a9e)) (q (w 0x4fc3878c9f88fe 0x28560118a150ec2 0x328e52a85cb0bf9 0x48c64889c90b2e) (w 0x14bc50a828d052e 0x2eea50ac0030046 0x4fc3d0878308fe 0x27e2652c7630272))) (q (q (w 0x31cc237847f10c2 0x201c11287691252 0x8c2978431194a 0x218650a82250006) (w 0x15dc3a389830355 0x24a62748b6702c6 0x1e3a4fcc9a90f2d 0x27e42a18ca79352)) (q (w 0x24a4489813f0956 0xc430852f194a 0x1e42430c023142a 0x21843b8813f193e) (w 0x7642a5886690c3 0x14bc63f883d0fda 0x318c09c881a93f3 0x324c62488ad153a))))) (q (q (q (q (w 0x285618c89f90482 0x23ce43888f30fc5 0x23cc18c82971429 0x201464e8a72942b) (w 0x13bc5d888cc993f 0x4fc4948a75115a 0x103440a8c9f0c9a 0x2172277c52f0862)) (q (w 0x1fec0fb85c114fe 0x6ba40ac8711066 0x1d1c4c187f30106 0x13bc14d828d052e) (w 0x218442a8a15102a 0x19e4218840d0006 0x5b2001c0230a5e 0x31ec2828503052e))) (q (q (w 0x1f8432484e90b2e 0x5b629789810fd2 0x165c0b281290a05 0x4a632484e913da) (w 0x89409488070edd 0x13be2978431081a 0x29ec2748577118d 0x13be34c852f09de)) (q (w 0x14bc63f812914ed 0x1ddc64e8880902b 0x1034277881514f6 0xf041f844ef8862) (w 0x18142fe8143072e 0x2174112859711be 0x14bc27788db0ee2 0x154c2a6854902da)))) (q (q (q (w 0x1e1a277c40d0696 0x218614d881595a2 0x165c2fe81ff1849 0x236c42e82251392) (w 0x15240b684ef10c2 0xc1a585530a9a 0xe011852f081a 0xfdc17ec96705f9)) (q (w 0x153c4ce44ef8d6e 0x1cda277c3f709de 0x1a4c47782310322 0x30402381c08323) (w 0x253450e84d7014e 0x12ac31c83f70826 0x64438780a788fe 0x320c52186b31926))) (q (q (w 0x90432484e90df2 0x2faa060c52f0d6e 0x153c06040a7814e 0x324c2778c91014e) (w 0x21b2053c6b70d66 0x3282060c7e30a9e 0x29c14d82970d0e 0x1d8432480c109d2)) (q (w 0x8c29780070482 0x1bda053c0030d6e 0xa1a0c8c31102ca 0x1da400186b70d66) (w 0x20c16941c1814e 0x2052169c52f14f6 0x14bc277c4e90aee 0x321a169c6b705a6)))))))) (q (q (q (q (q (q (q (w 0xb4c0e046939306 0x70601180a70006 0x2cac3fd89bb053d 0x20cc53f808310ba) (w 0x8c05381c10ee2 0x1fa2053c0030d6e 0x153446d8a7b09de 0x1adc053834b0aa6)) (q (w 0xe011852f0006 0x153c42f81d910e5 0x30da053c52f0a96 0x1dcc05387e50106) (w 0xc41a802310d2 0x21ec2558b0a814f 0xc32c80a70d66 0x7060418692814f))) (q (q (w 0x21cc2cb86b71945 0x1f942a5854f10be 0xa6c14689c90382 0x21a43b98835014e) (w 0x29e00180230a5e 0x217c35b88610251 0x15342a487e510e6 0x14bc053834b0aa6)) (q (w 0x103400188690046 0x29e0fd85dc8007 0x1da43bb81d90edd 0x1fa40ec87e08383) (w 0x7643d6429f8fb6 0xe5c30242d38f4e 0x19242cb88df0736 0xb4c25e8ca709df)))) (q (q (q (w 0x14bc2068225027e 0x2002169c1390046 0x7de43181f705fa 0xb4e1fb82d31072) (w 0xb7427782bf10cd 0xbf62068225027e 0xe8424e84610da9 0x4fc32488cd114e)) (q (w 0xbf444088630cda 0x10340e0829f05a6 0x1dda0e0c0230a5e 0x1adc41c87e903ee) (w 0x150429c85330382 0x70600183f70046 0x17f20fbc9bb0eb5 0x165c169cc8703fe))) (q (q (w 0x1e3c3a380831392 0xa343c087971746 0xa740fb89bb053a 0x14e42a0852f0382) (w 0x7de00180230a66 0x20c4e4874705a5 0x1d8c3ea88011146 0xa3433c81f70fe6)) (q (w 0x150429781c1052e 0xc01185330a72 0x1e5c4b3880083ef 0x8c29c81f70d6e) (w 0xfdc0e0829d052e 0x14fc01141c18006 0x9c2001c0030382 0x2dc29441c183f6))))) (q (q (q (q (w 0x7de5688256816f 0x7ee11781891206 0x272414d80fb1935 0x7662b081d885a7) (w 0xeea17ec90315a1 0xc6447944bd8c26 0x20046168c028633 0x1c92277c2630faa)) (q (w 0x1a4e00c8013002e 0x292a277c26509dd 0x2534209831f08de 0xa7c29987e3064e) (w 0x14bc31c83f70fca 0x23a447a43278046 0xaa432c84db08de 0x1934193822505ba))) (q (q (w 0x7ec53f8862864f 0x8c19387e914d6 0x1be617e82dc864f 0xc9e132832709dd) (w 0x3dc079801d0605 0x104c50e897d071e 0x2fc27488fd05e2 0x1f5c3ea87e10182)) (q (w 0x8c297863907ee 0xc0e0a0878281e7 0x98c3f982870ff5 0x14e42f1869901e6) (w 0x13ea277c0230a86 0x304274822f1486 0x2172387c52f0fc2 0x1c3c535876183f6)))) (q (q (q (w 0x150c29c85e309de 0xc9e13283270046 0xa7c4fc853311e5 0x31fc402429f8a5e) (w 0x14bc29982630ff6 0x76441e44ef8046 0x13bc2be878f90ce 0x8c14f82250df2)) (q (w 0x13be2be8880853f 0x201214fc29f0fd2 0xc642be86f984c6 0x8c14f8539081a) (w 0x29d449488708633 0x1c3c2be87d78a5e 0x150c29c85e30632 0x9941938023053e))) (q (q (w 0x1fb218cc4ab053f 0x1284132867914ca 0xc9e0018319053e 0xee42be82bd16c1) (w 0x8c218854309de 0xc9c0018319053e 0xb7410a8b52853f 0xee42be8a7510e2)) (q (w 0x15f43c7888089df 0x21c45a988668f1f 0x14e4277857d0576 0x8c14f878f0bc6) (w 0xa7e19380030632 0xc6644085390fad 0x2462193c181170d 0xa6c4e484dd15a2)))))) (q (q (q (q (q (w 0xa7e001829f04ca 0x13b429c84ab01e5 0x99401182410fd2 0xcf464582ea81e7) (w 0x2d4c40981890576 0x14e432487fb0322 0x98c3f98a731002 0x1adc00180f30046)) (q (w 0x902079c29f0d66 0x8c2768a7f03f6 0x906079829f0d6e 0x13be3f485390e1d) (w 0x1c3e431853910b9 0x9042778a6b03f6 0x8c00180f304ca 0x1be2120c29f0d6e))) (q (q (w 0x8c0018c930632 0xa7e14f86b30d6e 0xa7c07982970481 0x17f42e589c881e7) (w 0x1fec45182250252 0x14bc33c8a871002 0x14fc0b6812984c6 0x8c2a9854d0a92)) (q (w 0x3cc1a58003081a 0x7042eb84b48483 0x22f45a98bc90312 0x29ec29787e909d2) (w 0x8c2a9854d11b6 0xd2c21882410d6e 0x29520e0c69901e6 0x58c01a42418efe)))) (q (q (q (w 0x10340b68761006b 0x154c14b864d0696 0x14fc29785490a9a 0xd43f4429f8046) (w 0x14bc14f86b714f6 0xa5c01185530a9a 0xd2c20681c10c9a 0x4a400141c181e6)) (q (w 0x2c342a4816d0a7e 0x15342a986790382 0x103401180f30696 0x219c2e088628007) (w 0xc3268297006a 0x15242978b0d02da 0x70401185530a9a 0x19e420680f30696))) (q (q (w 0x7144c18c988007 0x3ce1848950806b 0xcda094c59f0389 0x173c064416d8b92) (w 0xa4614882a50383 0x1a4214fc53715f1 0x17744d742a58da2 0x131c267826c8633)) (q (w 0x126c346426d956e 0x318c18c43378b46 0x9c62ea82708633 0x23a25ac5b5196d) (w 0x37406640318062 0x3362618b24811f 0x2de2267c11b0d11 0xe3c18044ef8ac2))))) (q (q (q (q (w 0x14de2278c7c8603 0x25922e0c6551185 0x156c0b645cb8c6a 0xcde324833682db) (w 0x10ea172c2e51281 0x197c4f5443b87fa 0x36003800c8baf 0x26aa368c641137d)) (q (w 0x190c23b47618cb6 0x1e3e31e89f288ef 0x25c21c4c0bf0711 0x1ac414847d78966) (w 0x1f9631f88248523 0x299a412c65f141d 0xb8c646485f85c2 0x27e173809e90c3))) (q (q (w 0x306a173c5710b15 0x1adc61642e385c6 0x228e32d8a188b17 0x12ea25ac5730969) (w 0x190c1bc44bb8c52 0x15f6359857c86f3 0x70a463c55d13b1 0x1ad414c41c38cbe)) (q (w 0x10631b80408533 0x16aa474c65d16b1 0xc6c1b0835f0306 0x8c40e28429073a) (w 0x1f4c00781df02e2 0x1a54317842d0a02 0x193424c824f0c52 0x3a615180e90496)))) (q (q (q (w 0x27a0c1c5350bad 0xa7414c409f8aea 0x1062a180408463 0x1a3a127c2f713a5) (w 0x17c608429983be 0x19c409442a387ae 0x180a094c691087e 0x97a1afc3e70ba2)) (q (w 0xa8c1a843618c52 0x2332151c551069e 0x30c3f943d79576 0x14cc3f145018f12) (w 0x1fa22a8c8a10fc2 0x21c22bac5390a82 0x9622d5c7ed0a82 0xcf417545d78c5a))) (q (q (w 0x219c29988708ce3 0x1fe429987fa8fa7 0x97c15486a09143 0x14a4295862d0b62) (w 0x14ae255894d063e 0x24c2463c915118d 0x144421b48ef8106 0x1dbc29987708a23)) (q (w 0xa3c55581c491e7 0x14cc41948fd8c9a 0x14fc42e49158a92 0x1c3a42ec9151062) (w 0x8045a9470f94fe 0x200429c87fa922b 0x6040fc82569253 0x141c343868b11fa))))))) (q (q (q (q (q (q (w 0x29ac150822f02c6 0x1ddc041883883f3 0x20e429c88328d0f 0x23f6337868c8d17) (w 0x241606a84051209 0x4b2498c2bf18c5 0x4b625084ab095a 0x128425583310ef5)) (q (w 0xb4e16988a69283 0x10ba4a6c4ab0975 0x208e325866d1046 0x22e24a8c18f0389) (w 0x2596498848f092a 0x24ee27485571275 0x26e460980ed0851 0x259e325866f0806))) (q (q (w 0x6ac61d81df02e9 0x8942c58604933b 0x13a40b289b09357 0x16c4286825e9363) (w 0x1854447869b0552 0x22f2295c4ab0a56 0x2f224ddc2ef05d6 0x297c3d04915922a)) (q (w 0x27241678918937f 0x146034805093a7 0x20024ecc0fb13f9 0x3543ec49eb8aba) (w 0x27ce18f835093db 0xba24fcc54d0bd5 0xc5c18980170032 0x19740c4852a8627)))) (q (q (q (w 0xc12507c55d13fb 0x157c4fe4a158e06 0x4b44e387f313fb 0x4b61318801187e) (w 0x25c450cc1410e89 0x4b45078c3e9487 0x283e2378bba825b 0x13461b9837709a1)) (q (w 0x131c17f849505a5 0x1fd44718ab718c6 0x4b440282cb0006 0x4b440286b304c6) (w 0x125417f4a4b84c6 0xc47182d294cb 0x283c131812d100a 0x4b61318a4b0f42))) (q (q (w 0x30fa525c48f14c9 0x1ddc65e8769050e 0x231a143c12d0ef6 0x15740c482251876) (w 0xa1e1438431187e 0x192c359896505a5 0x4b4001876b050e 0x1a844f88436918f)) (q (w 0x1bbc59f4965911e 0x1574112880693e3 0x299615f85f6900f 0x299e4e482cf17c1) (w 0xb74302859f15a1 0x22e04581d494eb 0x1344523848f104d 0x19b43258331057e))))) (q (q (q (q (w 0x123c201842483ab 0x246418c44d18c96 0x29fe1318776904f 0xb72555c48f114d) (w 0x2ade1128ae318d6 0x2adc14d81c11391 0x2aaa0e0c64b06fe 0x10c415f8a47138a)) (q (w 0x20c49b4aab8c96 0x1d441ef8832956f 0x1f163e281449577 0xbfc0e284c70175) (w 0x30e414b829b051a 0x293417f40bb858a 0x30e405d88a7091e 0x2ee162864b07d6))) (q (q (w 0x2004456849504d9 0x56c12640bb8176 0x31bc15b862904db 0xade14b82250772) (w 0x2a3c273824102e1 0xadc582822f1696 0x3ec4e242c5852e 0x19bc18944c78536)) (q (w 0x2efa273cbbf10f2 0x295444548798cde 0x22a445c28d1392 0x2a3c0b8408b8416) (w 0x82e14b822f160a 0xa5c3258a8d04a5 0x4a2129c8f50c4e 0x271612481299392)))) (q (q (q (w 0x8942b383e714e9 0x2a362298c4a94eb 0x1a2a57cc26310e9 0x6044e4468b91b6) (w 0x2cfe2f0860091b7 0x1d6205dc0bb1555 0x283c3db4aab8286 0x201410582c51426)) (q (w 0x2dd412942c58c96 0x120c270425381c6 0x2d5c4304a0f87aa 0xdfc05d82c490c3) (w 0x178c05d42c58bc6 0x1e84129875c8177 0x16040a8808a9427 0x9ec3468ab311d6))) (q (q (w 0xb7425d878307a6 0x86415d813f0e8a 0x1ffc094814303ce 0x192c07e82531426) (w 0x11bc26f8b571616 0x31b4454408b89b6 0x22e09c808a84a7 0x22c61f82970f9d)) (q (w 0x30a41bf84db08de 0x13742a582c50956 0x1fe2045c6590c6e 0x22c3f0837f13ea) (w 0xa7c0cc875e8117 0x196463a41998c6e 0x2d240b481c4853f 0xa5c3bf8241160a)))))) (q (q (q (q (q (w 0xa5c44582fe858b 0x24b414d84fa87a7 0xf4a3bfc59711be 0xf4e1bf859712ee) (w 0x233463982c51009 0x11bc2cb864b07a6 0xdfc3bf8495091e 0x16cc0cc408b8116)) (q (w 0x176435641999482 0xb1614d89c901f6 0xa5c402813903a9 0x2b621e9c67910aa) (w 0x200409c87a10fae 0xf4c14b837f187e 0x10c41bf84dd04ca 0x4ec3a143d38116))) (q (q (w 0x138425683e30f3e 0x1766453846f09b6 0x1d0a3bfc7e90c96 0x1d0e3f4814312e2) (w 0x1f8c3a187cf050d 0x192c34886610776 0x1dfc4db87ed0fd2 0x1dfc4db8b750862)) (q (w 0x1f3c40247438862 0x1dfe32588a706fe 0x136c250837f00ad 0x1e7e3bf846f0cf2) (w 0xac40718ac30641 0x1284256826510aa 0x1dfc3cf823b16ea 0xa1a158c7430cf2)))) (q (q (q (w 0x200451f897115b2 0x196434d869906fe 0x192c34886610956 0x22c1e982b10f9e) (w 0x22c1e982b1034a 0xac614b8b3c834b 0x324190c1ff04b9 0x208c14681c51892)) (q (w 0x144e472851287a7 0xdfc132885507a6 0x69426e80030cf2 0xa5c16282fe87a7) (w 0xbfc1e480c8858b 0x144c14d8297058a 0x12541bf826510aa 0x19e426e83d3091e))) (q (q (w 0x17643f640c98006 0x291a162c64b0fd2 0x99442a8c490272 0x1a4424784310cf2) (w 0xb141bf864b0cda 0xf4e04581a50192 0xdfc132851310a9 0xf4c16280030cf2)) (q (w 0xaba064c08b0192 0x9ae49383bb04d6 0x50c157c9710e89 0x30fc1e9c801058b) (w 0x32414b84ab06fe 0x185444245d98116 0x114c64447438776 0x114c212477f9976))))) (q (q (q (q (w 0xd6c3bb479f861a 0x12ac16247e19002 0x1f8e1ad82650fc2 0xa92442c19304ad) (w 0x22143b885b316ea 0x8bc3b3816915a2 0x2b4c06b80eb160a 0x9943f087e3187e)) (q (w 0x192c33c837f09ba 0x12ac0d2808b0cb2 0x228a045c5d90192 0x114c61a40c982ee) (w 0xa96071842c834b 0x135a2ecc0e30699 0x137a3f1c3d90906 0x29240cc429f853e))) (q (q (w 0x3a414387710b66 0x192c3ad8499053a 0x9aa074c6b30cb2 0x666451892703de) (w 0x29bc0bb8a3b111d 0x170a0f7c4ab104a 0x109a135c69b03e6 0x1b7421c449981ba)) (q (w 0x170e53783250c32 0x1f82412c6b70115 0x1374132837f058a 0x23a2162c35b104a) (w 0x22141548c67111e 0x1d9c45887710fc6 0xcc12380d7038e 0x1ddc582820b01d2)))) (q (q (q (w 0x1dbc42a877315a6 0x192c33c82c5187e 0x994003837f0116 0x144a074c82509ba) (w 0x19e425588550d66 0x20941e9420b8006 0xdfc26e82650416 0x972123c35b0116)) (q (w 0x2b4444287710192 0x8bc582876702d2 0x2b4c3bb80eb01ae 0x3a41238c3f10aa) (w 0x99410588250cf2 0x22e045837f09ba 0x2094045854f0fc1 0x22e1bf84dd04ca))) (q (q (w 0x2202064c6b70381 0x75455540e983aa 0x70609c80e907c6 0x1d420eac2ad0d41) (w 0x25c43a589fd1162 0x1b843b087148417 0x29bc2e1861507fa 0x1adc62942479616)) (q (w 0xf4e2b18597058b 0x114c041856506d9 0x50c3a54513861a 0xf2c28983d308c6) (w 0x1d641238aba87a7 0x10c45328143100e 0xd2c07e8007032e 0x50c3aa45c387be))))))))) (q (q (q (q (q (q (q (q (w 0x22c1ef864b0b86 0x271c26f8b570cb2 0xf0459084e68b87 0x89416285fd0796) (w 0x1f862cb85630d6e 0x1f8e32586b71389 0x3a633c8b0d01d1 0xb5415d894d03c1)) (q (w 0x41c068873711f2 0x1a1c2298c6d01d2 0x3f432584311072 0x7043598aaa81d3) (w 0x7040a1820a8383 0x10c43f180e907c6 0x11bc26f85c30116 0xf4c09c865909b6))) (q (q (w 0x3a62e1808b09be 0x7062b9818310d1 0x82e2b885730f29 0x27fc37481f11751) (w 0xc120e0c1c10306 0xc161a9834f0042 0x3ca1e9c97501d1 0xf4c0be45718c56)) (q (w 0xada074c43101d2 0x2574045417d8d6e 0x4a449a8326856f 0x1f8435b82250ace) (w 0x22c43bb43278c96 0x11bc1238769064e 0x137c26d8b570796 0x196411d82870ee2)))) (q (q (q (w 0xadc3bd8941000e 0xa1e074808b032e 0x29c406b88f90ecd 0x22c3b1809505fa) (w 0xa3a04ac28701d2 0xa1e11782a111aa 0x209a15bc2630129 0x22c35982bf12be)) (q (w 0x1fca1e9c0e9118e 0xf2c2378247064e 0x196426f84db16ae 0x91e3f7808b032e) (w 0x201412388b11001 0x1fea123c3d3056e 0x91c07488c7056e 0x128457c809481d3))) (q (q (w 0x146a074c0e90956 0xbf417c4247863e 0x22c07482b7852e 0x22d4583869485f3) (w 0x53c431863709ca 0xa5c4818b0514d6 0x192c26d846f05f2 0x2d8a17cc0e90116)) (q (w 0x22d412e8695030e 0x240c17e8a6b01ae 0x178c325829715fe 0x11bc04580e914e2) (w 0x1cd217cc2f909b6 0x29c457a88fb01ae 0x12ac250833116c2 0x22c07482f9064f))))) (q (q (q (q (w 0xa1c2be42f98862 0x67c15b886c850f 0xf4e074808b05f2 0x3d421c843b10c1) (w 0x23ec4e387af053e 0x2bfc06b87bf0076 0x25432c886910e2 0xbe414383d314e2)) (q (w 0x22c0cf808b01d2 0x22c218832701d2 0x32405d409581d2 0x19c41b440bb8d66) (w 0x114c04185ad061a 0x153441e40c99362 0x67e131892881d3 0xa1e3b885390eed))) (q (q (w 0xd2400b85711519 0x144c2688369077a 0xc3432584530106 0x3a60748880853f) (w 0x1c3c345829f050d 0x17842fe42f98a5e 0x6044e4858b14ea 0x24dc11286b70176)) (q (w 0x254297885d0106 0x12541f840bb8116 0x50c2fe83c109ce 0x165c11286b7058a) (w 0x22c21880bb053e 0x228205dc0950a5e 0x22c47982b704c6 0x140a193c0bb012a)))) (q (q (q (w 0xc4c009801705de 0x1e743b283c10032 0x89435b82c50bfa 0x14bc22c85970c96) (w 0x95c46d81d8858b 0x140c31686b715a2 0x165c162830d02f6 0x192c21880bb064e)) (q (w 0x2ee04a852f0116 0x10c440382b7118d 0xbb205dc08b0176 0x14fc41e42c58026) (w 0x14fc3f9432790e2 0x14fc3b443d38ff6 0x7e40cf443b8ee2 0x1c3c34582f9061a))) (q (q (w 0x254297808b0862 0x20c516419f8176 0x29ec0c4852f1226 0x3f40fd812c83f3) (w 0x2540cf808b03f2 0x3ec48a412d8176 0x3240b188c683f3 0x7e447c41fb9276)) (q (w 0xf142bb81fb068a 0x4b45e4881309d2 0x25429780bb033e 0x1262045c4310116) (w 0x384234409588a6 0x4b6472877a8177 0x4a0cfc0eb0ecd 0xbea0fcc3e707d2)))))) (q (q (q (q (q (w 0xcb421c41fb80ba 0xffc54f40f781ee 0xc944f386c485f3 0xb1e163882085f7) (w 0x32aa196c4a114dd 0x1afc37844698312 0x146e4908b2c8933 0x2d1429281bd0389)) (q (w 0x1aa431286730cea 0xafc35a85c714a2 0xce42af8528837b 0x21cc1ee820a8ae3) (w 0x15f665a825c8417 0x11122e1c07b0ee9 0x1284350467197b6 0x1a1e12e88cf0552))) (q (q (w 0x112a35fc5c914b5 0x2ec21246c587ea 0x186421b40bb884e 0x1daa1d6cba7075a) (w 0x98c3b646f184c6 0x1dd6027825e8ecb 0x1e562cf829b087d 0x1f863fa80030fed)) (q (w 0x1f8e04580030e59 0x216a403c2f71605 0x254429648138caa 0xc1b7482189d2) (w 0x18ec3fa436f968e 0x181c34248258c72 0x119426946078d06 0x2782232c449088e)))) (q (q (q (w 0xcfc292453b8a76 0x13c36546838ba6 0x8dc05848278126 0xbb422148618812) (w 0x1d0400d486985d6 0x11bc23e84850e5a 0x21b61ec8aa68e83 0x2ee23a1c4ab0e85)) (q (w 0x6e40c787870402 0x21ce11a8a548f0f 0x2b74340866505cd 0x1e44dd4885890a) (w 0x2a240c481ad158e 0xe2c1368ad09117 0x28ca454c255045e 0x130c17f48b59156))) (q (q (w 0x22c3f048cd8992 0xe3c09347e18fee 0x160c2f48304824f 0x109c23786068bd3) (w 0x18445f18446919f 0x233a46ac44f0802 0xd3a278c2f109e2 0x1af2467cba70646)) (q (w 0xec447546bd8c72 0x236e1a3844a8763 0x1aac35686270b9a 0x23a63e6841291cb) (w 0x112a24cc4990425 0x1f6228ec6af0a3a 0x2e9428a492184c6 0x11cc5c8492d8a2e))))) (q (q (q (q (w 0x2046408867c926b 0x23a24a0c2650ecd 0xacc5c4494d8c72 0x8bc3268a0492a3) (w 0x1efc2d88c7892bb 0xbac17789270d42 0xbb4175844a92bf 0xdec09c84d292eb)) (q (w 0x111a4dbc6990702 0x112a4ddc2ed05d6 0x26de17682eb136e 0x14a429281ff0bbd) (w 0x27864db8b5c938b 0x1f6413284690e35 0xaa44db876713c2 0x18c42598752936f))) (q (q (w 0xbbc557822f0f4a 0x1d4e4db87bf05da 0x11f44dbc6631365 0x1cb4397872313eb) (w 0x1d4c329864d0ca2 0x1d4c4f087d88ea7 0x1c54385892c8ea7 0x150c4a189f693c3)) (q (w 0x27da4fec5e30a5e 0x27f62a189fd0ca2 0x281c4bac4a112e9 0x18c2502c7530e5e) (w 0xbbc34f8661045e 0x1d4c502864d05da 0x2abc3d24a058caa 0x257a502ca050966)))) (q (q (q (w 0x1f641bf844b0942 0xbb41758753140a 0xf7440c872e8ea7 0x1774392872d155a) (w 0x111c0c48451089e 0xdfc15f825d1232 0x128417682eb0bc6 0x20661bd87530e6a)) (q (w 0x1cd440c8a4d0fb1 0xbb4175844b0ea6 0x257e1c58a6a9033 0x994131871b0fb2) (w 0x284e40c8a058ece 0x96c329826d08ad 0x1c6c3ec822f0716 0xbb4177826504c6))) (q (q (w 0x104c30a89b288af 0x1cbc23e80410166 0xbbc13187d912ba 0x284c391864305da) (w 0x20643b384570e5a 0x250a22bc7530e6a 0xbbc32785650fc6 0x11cc25488ea8ea7)) (q (w 0x138426f81ed0902 0x2d7240cc5eb0be2 0xdec1c0869308a6 0x122c25a495d86ea) (w 0x181c2f581550cca 0x19146068c8f103a 0x157c3df82830b06 0xd941b4801b0796))))))) (q (q (q (q (q (q (w 0x98c45c8083012a 0x1094325872f0a86 0x178c3a9872312ba 0xbb417582e905be) (w 0xe043498457168e 0x98438d837506f6 0x98c09f88b8812b 0xdec1c0864b093e)) (q (w 0x2d72322c09506ea 0x2d1c3f1849f01ba 0xdd41bd838108ae 0xbb4174842b012a) (w 0x2f204ac95d0c8a 0x1c6c17580230a72 0x2545a3872d04c2 0xdec1ba838108ae))) (q (q (w 0x12145c2842c812b 0x25fa05ec65308de 0x2a4c303814f04f6 0x250c322c7230b06) (w 0xbb405e86530bc6 0x1f644fe80230e5a 0x1cbc17782e9012a 0xe0422b8b470fc6)) (q (w 0x19123a9c37506f6 0xbb405e87530aca 0x1cb4329872f0d26 0xba43f189fd0046) (w 0xdec22b8b4705de 0x2543ec838106ea 0xba450f89408c8b 0x8c396871b05da)))) (q (q (q (w 0x1a4c22989408ea7 0x1c6c1ba837b0702 0x2543ec87530c8a 0x2d1c011872d0c8a) (w 0xe041ba837b08ae 0x256322871b0a9e 0x25432c854d1781 0x115c5a387e30e5e)) (q (w 0x19161c0837506f6 0x9fc142872111d5 0x2e1423cc48b08f2 0x160c40e846f085a) (w 0x1efc3e387231366 0x1c6433183b50c8a 0x1cb417682e905be 0x1f8c397854d0046))) (q (q (w 0xdec22b8b470cb2 0xed604a838106ea 0x1f641da8a4d0e69 0x1d9c132871b16ba) (w 0x14940c4856e876b 0x194c490448b8a5a 0x8c3968767076a 0xdec22b8b470a9a)) (q (w 0xed604a838106ea 0x11cc1ee84a309ad 0x2d1c3f1872f0adf 0xe041ba837b08ae) (w 0xdfc3ec4645812a 0x19d40f381c502d2 0x8ac134863105ce 0x27c3df861b0ab2))))) (q (q (q (q (w 0x1c1418283250866 0x319432789430a16 0x16042c487350952 0x19f466084d713ee) (w 0xbbc2f189b30d02 0xbb417482df0e32 0x1534011872d0c6a 0x2d1c32c87e30e5e)) (q (w 0xe041ba837b08ae 0x27e04a83dd0c8a 0x16c425a848b0f7d 0x1c8c2c185eb191e) (w 0x1b44047842d0c9e 0x2f424287d90fba 0xf7404f846f0902 0xba416f82ef0bc6))) (q (q (w 0x18d41a582ed05d6 0x1cbc2a680230e5a 0xdec22b8b470fc6 0xed404a838106ea) (w 0x25a404a408f8c8a 0x2f632982a4813f 0xf7427a81551031 0x1c64216864f0e46)) (q (w 0x199c309863505be 0x1f8c397808f0cf6 0x27c23780bd0fb2 0x1534011872d076a) (w 0xdec22b8b47012a 0xba4176838106ea 0x374242801a811f 0x1cb41da809f011e)))) (q (q (q (w 0x1f8c2a6872f0046 0xdd422b8b47012a 0x10f2047c38106f6 0x10aa04ac60d0c2a) (w 0x11e440e409f81c2 0x160c33185cb18be 0x8ae22a8106817b 0x912134c0e317e5)) (q (w 0x27a2122c63f0c2e 0x4e421882a596c2 0xed623e888285cf 0xb6e32182db0821) (w 0x17402a865f05f5 0xf5424084e085f7 0x115619f86be8867 0x6e40eb81df0f79))) (q (q (w 0x185e1cb83f288f3 0x18fe27d82350389 0x6240e2827504bd 0x9d65a282371372) (w 0x10042d68b4d0e69 0x1fb2322c84d089a 0x98c132880502c6 0xcc32286678ef6)) (q (w 0x220a322c84d149e 0xb3c230869113d2 0x9743dc84d30c52 0x12841a0813913ae) (w 0x193c3088bf71966 0x1cd43cd8401089e 0xcc33380d101ba 0x26243ac4341909a)))))) (q (q (q (q (q (w 0x10a42378143107a 0xd043278401089e 0xc4a1a0c84d0c8a 0xc2c22384610786) (w 0xf2422146458802 0x18a4058467b8a4a 0xd061a086668163 0x199e24b84910025)) (q (w 0x2304349c91f10e1 0x113c5138b5f05e2 0x194c132812d0ef6 0x10040a781730476) (w 0x2bbc3f688670c6e 0x1dea35fc84d0682 0x201238dc265144e 0x1afc01b871b06fe))) (q (q (w 0x247a35fc84d0fda 0x53c46088710fa6 0xbc443386370802 0x1c864f4879a8e37) (w 0x128426981dd023e 0xe7c22281751106 0x192c210837306ee 0x1c6c5af831b0ca6)) (q (w 0x28a08fc0370802 0x18dc349412b8256 0x98c1a6880486ef 0x47c227841d0ef6) (w 0x1cd4056800a823f 0xdc20084470686 0xdda01bc11f083e 0x219c0a780370fa6)))) (q (q (q (w 0x21341a086bf05e2 0x47e3298b96806f 0x109424a8c411581 0xd06200864b09a2) (w 0x1284441813f0e41 0xd0622786110682 0x98c40286531151 0x1afc01b83410ef6)) (q (w 0x61c39a4037909a 0x13a4294434191e2 0x321c11a857a86ef 0x9943f6441d8312) (w 0x97445583408843 0x56c0b08ad11232 0x213437c86530842 0x47e202811e8683))) (q (q (w 0x220c09f82e70f35 0xdc42d884d0116 0x2eea01bc3410ef6 0xa943cd42e7890a) (w 0x27e187809e854b 0xd0601980ad05d5 0x1f62210c5a117d1 0xa461f80d100de)) (q (w 0xdcc1be849e89a3 0x2a2c19a80128d27 0x1f644a989828d7f 0x6440c585770ae2) (w 0x3244494864909d2 0xbfa0c8c52f14e6 0x15c623083bf072e 0xeea2bbc4950849))))) (q (q (q (q (w 0x1c2c3748b710cd2 0x247412f46f98e12 0x145c28a8177063e 0x1c860bb87f08e37) (w 0x1d4e54a8afb13c1 0x1e823dec00f01d9 0xc7c45247c78966 0x29040e48c0c8fbb)) (q (w 0x2fda2c3c6370b0e 0x14c43fd46378686 0xb723f1c31f0672 0x25ba053c6a9014e) (w 0x180c17f85cf0842 0x19d43398a551786 0x1fc643982dc8ceb 0x19c240cc3dd0bd5))) (q (q (w 0x128425987a1057a 0x207637c892c8ce3 0x2012439c9b30ff1 0x171c2b6491989fa) (w 0x2d04401456d8c0a 0x188c35585f70942 0x201415f82590c52 0x247e1f48bc4923b)) (q (w 0x90610c89c90481 0x2b422284670c61 0x10a4322842a815b 0x13a43278401015a) (w 0x18c62cc891688cf 0x119c22a82ff0626 0x20040c589b10fb2 0x154c2a684e90faa)))) (q (q (q (w 0x193c29787f307a6 0xce42b8836288ab 0x15c422446458e3a 0x11bc4bb457186c6) (w 0x1f62490c4230e3b 0x24841b6807d185e 0xc3421185710676 0x1fec2a087d5135a)) (q (w 0xc34211846f0c8a 0x230222ac52f08aa 0x115454388a10802 0x454058846c88ab) (w 0x107c20c8313098a 0x81c13a40b18802 0x4560c589b10fb2 0x14bc27488010c9e))) (q (q (w 0x1fcc2a685530faa 0x11542268a8707a6 0xd64c58034840f 0x1f5213ac01108cd) (w 0x1d8c37b841984ca 0xc5c21580e10066 0x100413a86370fb2 0x2e0c3ec42758c9e)) (q (w 0x107c0688a60883f 0x142c2ac80330faa 0x311421283a10a06 0x100413a82ff0626) (w 0x100462084e90c9e 0xcc2278c3e8067 0x10ae004880084eb 0x142418986731371)))))))) (q (q (q (q (q (q (w 0x13a4327803502be 0x2fbc40240358ab2 0x1a0c01a44559002 0xd62ac84e90802) (w 0x8e41c3867705fd 0x149c3818983060a 0x17402a85b10d76 0x10343f7835313f2)) (q (w 0x20041ee84ed040e 0x1bdc0af831f014a 0xcfc05885030b02 0x11543d084010896) (w 0x113c3b1842b006a 0x26c43ec844d0fe6 0x193c27480330316 0x452019c2750ab2))) (q (q (w 0x13a4019864f0aaa 0x233422240338832 0x2c659b8744806b 0x15602e80550d81) (w 0x1763fb80230fe9 0xd1208ac4510889 0x309a0c5c093104e 0x225c34b42398d6a)) (q (w 0x245a13ac3c1077a 0x1c1418244198b36 0x119e272880888ab 0x13cc27b85e517f5) (w 0xebc237842505e2 0x81c26f84db16ae 0x1fbc227864b0802 0x200c3f08a830ff2)))) (q (q (q (w 0x1e8408787828ae3 0x1284259847f08da 0x309a087c4df09c2 0x27240ec446d919a) (w 0x17ec23646378d6e 0x14bc33686b10b8e 0x43a236c7e10322 0x1c740fc84070cde)) (q (w 0x20c1b589090796 0x1fd40c8852f08a2 0x1f8419c8123040e 0x43e450846d100a) (w 0x6245708bb30f89 0x1adc4e4858b117a 0x228419c8185021e 0x1f840c8852f0246))) (q (q (w 0x1c7443c82fe821f 0x18dc48f860506be 0x165c29786b70482 0x43e3f08191021e) (w 0x61626284cb05fd 0x217a0c8c6b70481 0x1c7447e4241804e 0x247c302835f05fe)) (q (w 0x15840c886b70c6e 0x1a321afc6490b2e 0x1c74337869505b2 0x272c51f880488db) (w 0x11fc3c18a450997 0x2ce4270847b08e2 0x1fbc17f83a90782 0xd7c40084ed021e))))) (q (q (q (q (w 0x1c7421187f50796 0xac22cbc6790fc2 0x3cc3128695112a 0xf2c324846d0b2e) (w 0x1f8438e84230fea 0x1e0c62d84ca88db 0x138423d847108fe 0xbfc1d483c11672)) (q (w 0x1924276810f0fde 0x1fd41e5835f1002 0x19e43f0871d0846 0x16c459c8a3e8783) (w 0x19542598abf08e3 0x316c4a788050f42 0x192408787830562 0x132e1af88010fc2))) (q (q (w 0x195c40282d30ff5 0x225426545978caa 0x1f8421187f50997 0x11b41cc83c10bf7) (w 0x318a236c3cb0e3a 0x4ec3d046379892 0x198434d84b30c8b 0x136a33bc5970d22)) (q (w 0xac423f813b0f8e 0x83c2ca46778cee 0x17bc2f58a95156a 0x19dc3a2820f87c6) (w 0x1fbc31b880508e2 0x1fd41af880109da 0x19e43f08423021e 0x83a341c3a90c92)))) (q (q (q (w 0x2004276810f0fde 0x19e43f0835f08e2 0x6cc10687d4841f 0x23ac2c087fb0bda) (w 0xab415886950ea6 0x1a844d486610c26 0x1e8425987ff0d36 0x1fbc54a8ab50276)) (q (w 0x11c41a584310ffa 0x1acc402820f0e8a 0xd7c40083a90d06 0x1fd43248597021e) (w 0x1a0e17f87e10846 0x2340bb8081190d 0xa7414685b30a2e 0x1fec0b7815f100a))) (q (q (w 0x141c359802f0d2a 0xe9c31284e309d2 0x168c0798309115e 0x165c087835f1002) (w 0xb4c5cd402f8c92 0x26a425084b3100a 0xac416c813b0f42 0x1f8421187f506be)) (q (w 0x6cc3ea408d8c92 0x23ac496820d0ff6 0x1a6c3ff81eb0c26 0x1c241a584310966) (w 0x19143f787fd0dd2 0x17ec2f683d907a2 0x1a54402858108e2 0xd7c400808d114e)))))) (q (q (q (q (q (w 0xdf43248597021e 0x23633787e108ba 0x2343a283e30995 0x108c3fa802f0d06) (w 0x11b41af88010fc2 0x1042046cb21005f 0x27120b7c6bd0482 0x24b43fd833909d2)) (q (w 0x48455c84c108e2 0x43c1a587e10862 0x1ba4384837d06be 0x7ae3f787fd08ba) (w 0x26a2106c6b3189d 0xf440b7861903d6 0x2dac04687a107b2 0x209410688050caa))) (q (q (w 0x123c23087830fea 0x1ff422e866f0926 0xbc23784ed0696 0x1fea046c35f1002) (w 0x3cc27184e9103a 0x1ff43f7840d093a 0x1924087834b0862 0xf643f084710caa)) (q (w 0x3ce1af880107a2 0x313418686bf06c5 0x3cc270416f889a 0x5bc3fa846f0236) (w 0x83c50c40f38fc2 0x1e0c24d82ff0752 0x1f840b787f501e6 0x1044120841281e7)))) (q (q (q (w 0x233424d8b3a83d7 0x2014336820d0942 0x2340b787f501e6 0xbe017846d0fc2) (w 0x127426d81350f8d 0x11bc1be8373081a 0xc342688364811b 0x159404687f5149e)) (q (w 0xdf41e08335005e 0x1d12046c7e106e6 0x108c3fa820f0cee 0x18dc4028471011a) (w 0x1f841d4835f0c92 0x2ad4309875281e7 0x108c3fa86710d36 0x1acc4028471011a))) (q (q (w 0x10c43fe87ef01e6 0x1fec32b810f0696 0xd7c400802f0aae 0x1acc31b408d8fc2) (w 0x5be59d87f481e7 0x12844668c4d066e 0x1f84359866d041a 0x184c154871a841f)) (q (w 0x43c3f083bb0d42 0x292c21142418cae 0x13540f5428d8fc2 0x2a543a989cb0c32) (w 0x90425284af05a7 0x23414687f5104a 0xd2c21887fd0fde 0x1fec32b84ed021e))))) (q (q (q (q (w 0x11c4400802f0aae 0x1f841af820f100a 0x25543d0408d8cf2 0x17bc10887450276) (w 0x129416942418faa 0x1be449686130d36 0x209412083d907a2 0x11c4046844d0fea)) (q (w 0x1fec32b820f100a 0x1fbc01785570aca 0x19e43f084310ffa 0x2004276810f0696) (w 0x18bc225402f86be 0x155c0ff8528811b 0x176c2ef833909d2 0x11346268034841f))) (q (q (w 0x1af2120c7e10802 0x2f4a146c7830dfe 0x50c3c942d380f6 0x1fd409f878308fe) (w 0xa3216cc7e10802 0x1f8420087f507ea 0xe9e1f18a1886bf 0xf0616c835f09c2)) (q (w 0x18bc25987290f41 0xf042378c5b100a 0x290c31082d906be 0x1d4a16cc2d906be) (w 0x26a418143c1956a 0x11bc3a28c710fea 0x23c1df84db12e2 0x2d344e68b2f0886)))) (q (q (q (w 0xb643f082ff0d7e 0x104622387e0877f 0x1f8c40288cd1731 0x1f8420885e30672) (w 0x19bc1be82d90ff2 0x300a1dfc02f077e 0x1284208c29b0b52 0x16c44d78b9b01f6)) (q (w 0x195c3f188a5100a 0x43c18f83390ff6 0xdcc2f1802f0ff2 0x1dc157446d8fc2) (w 0x12845a689cd011e 0x1f841df846d0886 0x1f8c223407785b2 0xb6401787f90fc2))) (q (q (w 0x1de03b86b3100a 0x19ac0db86fb0331 0xf4425787611296 0x161c28b886d103a) (w 0x48455c8805147e 0xd2c21887fd0fde 0x195c27287e10bc6 0xbc3fc810f0ff6)) (w 0x333 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,548888),(4,14966202441),(5,15503605929),(6,1106912743459221716996),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,6980034645),(23,1139536613296472116),(24,108313439338637),(25,69823915659921623766958105),(26,77076990962261834711072820),(27,139649050722388),(30,1135026966690889852),(32,6678387956154769383516),(40,7305671852796144656519),(42,14647043593583743614985),(43,999898081779482676),(46,963886880570277940),(49,959366238378950809),(59,9335025389329544257588),(69,16980287575),(70,122060220711091),(71,80273342496881),(73,1148550411634647238),(74,67625804152854),(79,73752444949314405024342149),(83,633902378359568160581247025340),(84,274855635860932423614562992156),(86,604183051560720600715033223315),(88,6641476453606156042269),(90,15089819494548301324294),(91,76775645027646455489609894),(93,40546159957511018193840255936633307289),(94,2576175540341064609140986591330333),(96,1080990365681262694),(98,10884056434532395089986),(100,70126220964851972092272793),(102,140202431144134),(108,139105066647721),(116,1144046260170244201),(119,8154415727273508487300),(121,140204712960207),(123,463922444504342535),(124,76775681952659249403863214),(125,17114325164),(134,117108659953811),(135,1139521218723782708),(136,9224371956933029240979),(138,999917328870744217),(139,117110136447129),(140,1139548704904274066),(143,972894630655205523),(145,1026919682362122292),(147,468425493705203782),(148,9445872510601608790190),(149,67405289081771194986889352),(150,9371617095063800545304),(163,56631627399206),(164,138554573168781),(165,125359158239381),(166,5704802357),(169,1144036914724708510),(172,10773132750418941878276),(182,1085494518957596873),(183,954862087518797876),(188,1153061708514443436),(189,1085493417432424617),(190,9335151512109410754719),(191,1324083581899038726),(193,495452590638293065),(194,8228216242956611608628),(197,77077913371533560258347208),(200,139104396026033),(204,76473044498221693513113652),(207,64381978300462753186365464),(208,132506654916777),(210,8449568167941815607444),(211,5111761501465224958596606862622853),(217,1040457422434017449),(218,103915996913831),(219,1769972931565568044),(221,9003038032051945513128),(222,140203907678439),(224,313080715180081920597080500675855549800514),(225,1012666085185398941849200246788),(226,12483674284),(229,563007134804353069),(234,572017632124198943),(236,9445872508951535886524),(237,77380661434358717948068013),(240,77380587633871626241040558),(245,19275956121915083705894116554802036808),(247,572014334193623113),(250,87421375184920),(251,11946786982),(252,1085487370991116421),(253,3837377671030823395333),(254,7379454318343053426820),(259,968391029953470516),(260,98966314582046),(261,131948576833609),(262,1148557009979482334),(263,76775645059170552631640265),(270,77380661380311127124451497),(272,77380587593332631719485585),(277,7896161336630122283144),(278,1144000075715551317),(280,77077913376036608451936413),(284,1148555360108077278),(288,9408979005409074774068),(290,37782326446705681499455508),(291,7342335626572550955046),(292,1433769),(293,103366241058964),(295,454910297112125460),(297,68916889244803528857551001),(298,1556661),(308,959370086871089305),(309,7423676388583081296061343298338879),(310,9002857884217955950761),(311,12752232635),(312,1148545463832322223),(313,1153061707239088283),(314,77380661294731738014687439),(315,5192923331761572794913563709317252),(316,75564800503421341225181338),(323,1080990364607520792),(324,77077544414117043620905126),(325,12685000861),(326,6641530511645897015348),(327,139100905971886),(328,1148557009375174813),(332,77380587633871624093409445),(335,5132024103423785234220576025157785),(337,153825243944818340661019213899207897399302),(338,9371909846636598116477),(339,1135011022027219100),(344,139100904914972),(345,6107602975),(347,139104395632809),(348,85770363109404),(354,8043730788922128744582),(355,1080933736537448515),(358,8560320667435773526149),(361,950370032562618505),(364,1139526716281987124),(365,31435797966661147733557284),(367,80273342496835),(369,262474421489161483201370275844),(370,32039670540121858879045636),(371,68725315461149),(372,108311694327940),(373,109411205955716),(374,116008275722372),(375,124804368744580),(378,10597091255186772397815503801025967503148503646252),(380,531476438914899987),(381,2109625644049759155253442961940489),(382,139101040189609),(383,981897982156111924),(384,3431418694817707868166),(385,98965777711132),(386,802216581217963559589350285382),(389,1040453574210543748),(393,1031444175731146949),(394,73752924623204365970473093),(396,77380661434356521609183406),(397,1026932878649892996),(398,1026937276964839556),(400,16040575151),(403,1144040762612105321),(406,1004359347591594057),(407,12027664488512367419398),(408,17114833118),(409,12027736550504854511622),(411,9445872513899338244253),(416,896314743211597958),(418,963883583378350214),(419,1035941177416278150),(420,1035945575865442438),(422,16376045716),(429,139102516584601),(431,9335002859784925020212),(432,16845881510),(439,9335034403677772824780),(440,15053020595190753755202),(442,112709740839044),(443,1044962122512515238),(444,3837377684775725842509),(445,113809252466820),(447,1376309),(448,120406322233476),(449,4612235521360380002349),(450,1148557009375518910),(452,3136185199805092503558),(453,12685058217),(461,633901773675279400087896686748),(466,815235655193903188),(467,810734252173434932),(470,35667149065317488052002886),(472,2150170653798176453410861072367660),(474,1144052852273684565),(476,1153054008510218409),(477,572024230469492830),(480,1416257952161458020435335411922065543838367810),(487,140204713058485),(489,1035937877538447412),(491,77380661434362020106969276),(493,8389238801),(496,4169432575156343152648),(498,2271892346101135253292025345753104),(501,9445881522748665798861),(517,9002984002601856041054),(520,1153060606586495070),(523,50583239688212),(524,9003096602489420021933),(526,1044962119895031944),(527,571993588077150683561529999412),(528,77380144830927622167199917),(529,1031445275377049801),(531,990910679573102740),(533,1080986518195609652),(535,9445881522748330311893),(537,8389238857),(538,9003096601389706879145),(540,51682885550102),(541,1035937875659399192),(543,1153060608667254972),(554,982955826953629079724622422086),(555,968354193227153521),(561,131954817769489),(562,9371918885175290282142),(563,563012082741321796),(564,127006345175209),(565,137997232881726),(570,1144046262788145343),(571,563005484866117705),(572,77380624486820780614983845),(579,1148555358832672957),(581,72544330867513709645332678),(588,32038674262801896899411984),(602,279808000370424893023302664236),(605,137997233078366),(606,572019281996046430),(611,140204713058493),(615,10537345054),(622,1376296),(627,633901773564567414846898421929),(629,15436906723),(631,1085493418036633764),(632,534854477731978009061391564837),(637,1458348),(638,69827377684565),(639,968391031363379333),(640,7379508363184359145493),(643,1062977070777794724),(646,1071984270166614182),(648,35667407328750516205969490),(649,8449568166842304110745),(653,1416257952659979366083489745467263343189590047),(654,5172633489378938963554257136500870),(661,8560329672983143432279),(664,572019281996062790),(667,968391028141875336),(669,4169428079254102941764),(680,126459139391593),(694,42540468476325580070045336941196869800),(695,563012081935900745),(696,37887318478820340314188444233116631092),(698,131952670482535),(699,76473561074627897156280516),(700,140203706269886),(701,127006345150633),(702,1035941177416278206),(703,1376281),(709,1139543212782223529),(713,901257829432703996034072281156),(714,307042076661112988414421516332),(725,1144040760464621673),(726,1031441426146336915),(727,6641476425017444212745),(736,69827377872990),(737,972894630990520453),(738,13503584177088541343790),(741,69827377856604),(747,1859774),(748,134154714259609),(750,1080995317645164718),(752,1144045712428351662),(756,53836269410296945255788731606604759089),(761,2089126),(763,1148557009576927422),(771,68726725247036),(772,7969898772232433369169),(773,9335043411426850447508),(775,47833453682713),(776,122060220833945),(779,1080985420631228560),(783,1022438075987951764),(792,9003096602489420095684),(799,1425580),(819,995412629462950021),(824,7969961812726981058612),(826,5192928283823850728881679848865844),(829,574474002033400409435856822470),(835,972895728153124974),(836,10267901980),(837,131956832010345),(841,138553297854620),(848,69826371108926),(849,11745435807),(850,990910129817165977),(860,563017029469773901),(863,981902929958609095),(865,8412616116498780954676),(866,122060220710995),(867,1842008532686258180),(868,139652339318876),(869,1148550411634647206),(871,3252501),(872,563017031214342189),(873,1040449724912705683),(874,140754603163870),(876,3350811),(878,727944410248868925175312482327),(880,3252519),(881,4353900032388126728239),(882,3350823),(883,14352044320389790793794),(884,14499618272979467206722),(885,32038674249289998237229062),(886,1819512527466643500),(887,1842030525603495980),(888,116558433779765),(889,3350833),(890,14794766178158820032578),(896,99514326163550),(898,3252549),(899,122060220833993),(901,3252551),(902,3318087),(903,131956832239721),(904,14942340130748496445506),(905,1144046262788145329),(906,14610298737421724516418),(907,139104395829405),(908,80273342496875),(912,752170964343382117),(913,1026900988382969956),(914,900800198816596040),(916,1458335),(918,954843394345042004),(919,1134987379439861884),(922,1143994578694602878),(923,1080944183911415920),(924,963850593599782998),(928,532373460936253588940776251485),(929,572019281995948105),(931,12483698857),(932,657604719426961424),(937,1315897792622190164519334780082481554082299970),(943,60480052568102),(944,69827176489039),(946,117657945423925),(947,684627416702812184),(954,109414159106183),(959,73752334214799069785006233),(962,15053034108739421585474),(963,15571148975),(967,4612194982366663966756),(970,1153060609002799277),(974,77380587593325485431103688),(975,73752924596187168736092313),(978,711649014467035166),(984,96114288695372572531335198),(988,2105510),(989,16443564201),(990,6641530511650192507015),(991,1035908187637710950),(992,68726255427661),(993,69827377405981),(995,810734802868887604),(996,468429892288651341),(997,563017030409265229),(998,68725651431484),(999,77380587534779238151790760),(1000,1148557009375191221),(1001,1144040764491153513),(1003,69826571919377),(1004,810728206269186100),(1006,7342335626572550955109),(1008,139102583685172),(1010,68725181546556),(1011,3837314620635906121735),(1016,1153054008510218419),(1023,572022030170808351),(1027,35062833733975160203681865),(1030,508946894631018513),(1031,727944410248868925175312482310),(1032,4949474988140540958171542181544028),(1033,139652338999382),(1034,1892524),(1035,1139543212715376797),(1036,508967238281003081),(1037,1004424227301474462),(1039,98966314582044),(1040,8781690636507039613100),(1041,9445881522747256512685),(1042,14228553845),(1043,1148550411634647175),(1045,574473093641759578005508784260),(1051,17114169513),(1059,572022030170824763),(1066,684616420914790424),(1070,126459139653737),(1072,118207835963539),(1076,8191327264453851922564),(1077,1031423832416821401),(1081,68915413108917429611495476),(1082,1139532763596046388),(1083,68725315903508),(1086,85772174852112),(1090,2535588436701749156855584720797725),(1091,846776247090651269),(1092,572025880072405054),(1093,1044962118485704857),(1094,68725181653069),(1095,69825297276990),(1096,463922444504735766),(1097,8389378125),(1098,5704908829),(1100,309520072839564499570345345060),(1101,563013730934890516),(1102,51682885648406),(1103,73752444949314405024301189),(1104,1035953270701236276),(1105,4685981958661636603942),(1106,4353927054535982620742),(1107,1148557009576755388),(1108,16376045737),(1109,12685058222),(1110,140204712886453),(1112,4685981958661636603991),(1113,17114120351),(1114,1098977826559041684),(1115,17114218655),(1116,981897982155882520),(1117,73753182891143743537709225),(1119,5172564151737207253092909745405990),(1121,572025880072536158),(1122,968384434159108228),(1123,1139537711398584407),(1124,46733807820820),(1125,17114833134),(1126,9408843898519966613556),(1127,35667149065323535231688772),(1128,999917878962102407),(1129,572025879736934462),(1130,8486470664937689784454),(1131,69827377872983),(1132,689132662241525788),(1133,69521425950599287018160262),(1134,7379386762146062336052),(1135,9445872508951536042172),(1136,1153060608666992819),(1137,139104663273524),(1138,5192928280801130306443337251930246),(1139,13503584177088541343783),(1140,4612208486567402504212),(1141,262470492037476332793191841836),(1142,11946762375),(1143,72846340826350253208010905),(1144,1098995419684708499),(1145,1035953268822188056),(1146,1153060609606779061),(1147,1148550411634450633),(1148,12752068743),(1149,11342700679),(1151,972895730300952708),(1152,1556627),(1153,139100369035433),(1154,1139529467276009619),(1155,134153036538004),(1156,574473094970082794893887996036),(1157,118761685925968),(1158,105015844151461),(1159,9445872508949925167261),(1160,7969952819276588228755),(1161,1080989265095893016),(1162,9372026980363983642793),(1164,9371756706102694813748),(1165,1085495064887853192),(1166,9445818432213989630004),(1169,1728678),(1170,9335052421375286984858),(1171,572019281996005438),(1172,1080990366486569012),(1173,1144045712428294318),(1175,15053020596840490975298),(1176,140754603188431),(1177,1044934630963486856),(1178,68727262249051),(1179,1085478022457639048),(1180,563017031415668765),(1181,1040457422299799716),(1182,2271904730338006202848682145497134),(1183,1153061709319880926),(1185,623995533130310267332200071364),(1186,9002984003701568995476),(1187,623994323909329235074650570885),(1188,11990861078954968186946),(1189,508963937866604583),(1190,563000536660934676),(1191,1139531116677685405),(1192,123314603042284977919639583),(1194,8523481119),(1195,4280131071041755308100),(1196,11879653542),(1197,1126034062429536443),(1199,15369412777),(1200,15235268774),(1201,69824827531334),(1202,571996608583544968053508464702),(1203,5132009245120630334746427953217688),(1204,7584055369),(1205,17114218668),(1206,1040449725517078681),(1207,140204578291884),(1208,7584071697),(1209,454914145604223049),(1210,968354193227153503),(1212,1067421839351775324),(1213,4612235521359776161861),(1214,626467786025566774630070681732),(1215,134153036538020),(1216,126457260343401),(1218,508946894765236249),(1219,1099004215777730733),(1220,6174613521),(1222,508963937397030980),(1223,563015381611675733),(1224,1040441476293132328),(1225,37783101295547712356819004),(1226,9445818464106941358256),(1227,792726454291046533),(1228,1148548759614873695),(1229,4169419070955336572998),(1230,71637415128336662732808358),(1231,109960827379793),(1232,12483657775),(1233,1044931881915850887),(1234,522464291522715716),(1235,76168082578382766559870996),(1236,6308929565),(1237,77380587593332631719608489),(1238,1826908),(1241,563017031214735452),(1242,1148555359906676895),(1243,572025879736918108),(1244,1126034062429560979),(1245,972895726811005060),(1246,122060287959253),(1247,98967186997278),(1248,4353927054535982473286),(1249,2007230),(1251,7584071753),(1252,16980091054),(1253,20605326119329653072614739004164243522),(1254,118761685827731),(1255,73752924596188818204934349),(1256,37783433390990833404936269),(1257,16980091049),(1258,4353927054535982620710),(1260,140200283308198),(1261,38387933203293494263472198),(1262,314470321470415540720478142508),(1263,572025879065714761),(1265,1098994319703179412),(1266,8486475169637500076200),(1267,463918595274121235),(1268,8389378077),(1269,8597223168829962453044),(1270,64381941429492603098791988),(1271,131404995559591),(1272,277332120402588641210264829996),(1273,896273505350877192),(1274,572025879736918101),(1276,508967238280806473),(1277,127006345150639),(1279,463926292795432998),(1280,69827377725500),(1281,1482927),(1282,1031407887350546564),(1283,69827377741886),(1284,1482918),(1285,103366240837765),(1286,103366240018453),(1287,5167980573),(1288,4538430527368699109414),(1290,14315123807345938309124),(1291,8855473099851636269140),(1292,98966583017488),(1293,562996688168656921),(1294,51682885672982),(1295,7969952822025031950489),(1296,572025879736934494),(1297,109413353537668),(1298,76473782561666368001245357),(1300,1085494519158849702),(1301,468414497984684049),(1302,127554691580040),(1303,15503605895),(1304,35667370430758768689618982),(1306,1153061709118161007),(1307,1044962122311188615),(1308,105011884302430),(1310,516135),(1311,8855473082259450224692),(1317,9335047913926496256052),(1318,2089141),(1321,140203907596460),(1322,16174760113),(1323,2089138),(1324,1153061708312854694),(1326,73752444949314401467441285),(1327,1360031),(1329,12080840745),(1331,16980091015),(1332,131954817966121),(1333,125906699329705),(1334,9298185943824139460677),(1335,463922444504809545),(1337,1080989266974941236),(1339,1144039663100477545),(1340,1026930676807311390),(1341,131956697792617),(1342,1026937276695650388),(1343,131951596798005),(1344,999917878961578119),(1345,15302295669),(1346,348491185633614272747359012979740235178194),(1347,1026930678283706420),(1348,15503532179),(1351,1098981675319574661),(1352,14315051745353585434628),(1353,4612172464368527310884),(1354,7583998029),(1355,815220258809487433),(1356,1080994217999442085),(1357,118211593625671),(1358,1153061709319749822),(1360,69826907955262),(1361,15053052129185043718210),(1362,64079746868077093224218708),(1364,138003206561990),(1366,140204713033918),(1367,1482911),(1368,63777782014020),(1369,8523571229),(1370,8523571285),(1371,1085478022457639065),(1372,140204712845471),(1374,9408812373322977894601),(1378,9408924972660920434886),(1379,1044928033289609351),(1380,17614096554156082120596519043035627536),(1381,1148538315999994054),(1382,8389304400),(1383,138546250604604),(1384,1564844),(1386,140204511707358),(1387,68725181661204),(1388,98966314582032),(1389,563013731270230075),(1390,563013731270221853),(1391,572024230804594735),(1393,1148557009576886460),(1394,307042983687519092713074475052),(1395,1148557009375576286),(1396,522476387627212836),(1397,1148557009375445182),(1398,140203907596469),(1399,1144039660952993897),(1400,563013731270139949),(1401,954862087519248519),(1403,4353900032388327940143),(1405,531481937547378767),(1406,103915996545052),(1407,16980025492),(1408,77380661380308928101482672),(1409,4280131071041889673284),(1410,16980025508),(1412,140754602655920),(1413,69826908086366),(1415,815241702440665116),(1416,262470492295739760873408970758),(1417,9445881516150925017278),(1418,8781695141208057897161),(1419,4353900032388327727111),(1420,9003002018100078477460),(1421,69827176611919),(1422,108312969494662),(1423,468414497984487432),(1424,1810512),(1425,127008023158985),(1426,122060489285830),(1427,69827377479711),(1428,76170185763930494244798588),(1429,1031434827734524040),(1431,118761685827679),(1432,1085478022457393287),(1433,623995532318581461697774715028),(1434,77380661434358721370620077),(1435,68724375920657),(1439,5192925804921273132636621099106478),(1440,8389378133),(1441,1044962118485549192),(1443,981902380337037398),(1444,140750106263727),(1445,140750106263711),(1446,972895731106521223),(1447,122060220833990),(1448,35062686155517870314504269),(1450,14295670941),(1451,770125),(1453,549710667369599468961901895718),(1454,684627416702812213),(1456,139652339318879),(1458,1144052854421422175),(1459,125906632220841),(1460,77380587633871627650302125),(1461,8523579423),(1462,2150158271677700514482395692777516),(1463,14942434715137905098818),(1464,14610393321811133169730),(1465,4612194982366664065072),(1467,9408965499558397796542),(1469,6308831249),(1470,954842291477553225),(1471,1144036915731349662),(1472,8560329703775375245478),(1474,959366236432547868),(1477,35062833733974060490694733),(1478,1004424227167240348),(1479,70125667467949770584162437),(1481,8560262142083443769477),(1482,574473094970082798742581878982),(1484,77380661420845722727334094),(1486,5152358504393171567393588203110558),(1487,468414497984552977),(1488,4612154448320548937801),(1489,109961431023644),(1493,88859848099756237056704551),(1494,73752924623204367514050724),(1495,5369356319),(1497,1153060608667312285),(1498,9408924972110828871878),(1499,1076477972109123721),(1500,130857454854310),(1501,6174728223),(1502,1004367593928802374),(1505,77380661380308926490812592),(1507,8560104498502420471974),(1508,130857387729065),(1509,972875386315767943),(1510,508966138500481041),(1511,1067422938259316784),(1512,69827377668127),(1514,1135017066924834897),(1515,7584055313),(1516,127558852354184),(1517,1728702),(1518,69824692871197),(1519,69827377225757),(1522,69521204589670402100879494),(1523,14965973021),(1526,5839126559),(1527,69826572263455),(1528,68727060635677),(1530,572025878461734974),(1531,118761685950662),(1532,8892402627796626940069),(1534,508967238012313648),(1535,140204712829085),(1536,1382804111938552931379938955723127713404846146),(1537,1153060608666992734),(1538,35062686146509021792247844),(1539,67103426624814251013980302),(1540,1144013822429487144),(1541,454914145604149268),(1542,4280153591239049781284),(1543,8389353559),(1545,9003002018649834406021),(1546,12027736547755672788998),(1547,9002898420463094104198),(1548,17614319690372888063741565640496234533),(1550,8117540287063193264261),(1551,11946811561),(1552,9408884439714182586569),(1553,8449599694789079015572),(1555,9445881521099398504670),(1557,1040457421494231175),(1559,122060287959187),(1560,968384432145899668),(1561,9371648620261259255829),(1565,1044931881915957381),(1566,9445872513900345131181),(1567,12080971928),(1568,118761685926095),(1569,17047535735),(1570,9002984002601856114836),(1571,309522188201359284755134529580),(1572,140204712960191),(1574,1139528917520589001),(1576,138003609223383),(1578,8449599694788474871961),(1579,77380144857966262831538351),(1580,67103352950438944727679108),(1582,140750240481341),(1584,122060489294039),(1588,534855084371945943980223701127),(1590,990909029500002437),(1595,1360019),(1600,563013730800648212),(1602,963883583378350217),(1607,563013732343963701),(1608,1080962877890568244),(1610,21103969179242167418100723351493754924),(1611,134705074331846),(1620,896324638145159302),(1622,4280113054993776877613),(1623,16443228326),(1625,972895731106242695),(1626,1035941177416278183),(1628,572025879938302012),(1632,572019281257750601),(1633,508967238012370989),(1634,5704908877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec25084111199 0x20143598aad127e 0xacc3a985b1147e 0x195c27281990f42) (w 0x10c43fe87ef0ff6 0xbc3fc810f0696 0x1dc22687f50bc6 0xe9c3c141998fc2)) (q (w 0x11343fa89a909be 0x21d2157c7e100ee 0x54a157c2af0942 0x2045a1415386e6) (w 0x1f5c3a28c3f0abe 0x1f8403b8451055e 0x4ec3a240778332 0x1e8422584a112e2))) (q (q (w 0xce43f082d900ee 0x249203bc7e10332 0x313421286bf1952 0xcec3fa88e30802) (w 0x274c2c541998fc2 0x30fc2b382250bfa 0x4e403b88010d6e 0x1fe408788a50b62)) (q (w 0x1fec32b831f005e 0x182a157c7e10672 0x1fd4237844d0332 0x259a0ccc9a909b6) (w 0x1e0c4d487f50ae2 0x1fec27284eb0cf2 0x49216cc45d0ff2 0x1b7400280910216)))) (q (q (q (w 0x205a1d3c51902fe 0xe9c0a884f50b02 0x1b5c37082d90236 0x16fc4ee86f50e2a) (w 0x229457d87ff16ae 0x1fbc269845d08c2 0x2004541810f0ffa 0x195c19a831f00ee)) (q (w 0x1fe419c87fb09ca 0xabc3d08745005e 0x1a643f084410942 0x1e0c148890e82a3) (w 0x233412087f51352 0x12840a888050d62 0x54603b88010fc2 0x16c40bb8ad10405))) (q (q (w 0x29540e288a50a32 0x249421f81130b3e 0x1c5c35f84070926 0xc7c087811b0562) (w 0xce43fd84e50cae 0xabc04d802f0ff2 0x1f8419a81510676 0x26e03b88010d6e)) (q (w 0x2b9c40284b30331 0x1fe408788a50b62 0xc7c03b8801005e 0x54419c87fb0cae) (w 0x1e0c15787a10fc2 0x50c61f409b8136 0x1adc11486030ace 0x20042d8809b07de))))) (q (q (q (q (w 0xbc3fc88a500ee 0x1fec0878657063e 0x30fa04dc7e10672 0x1ac448e41138ace) (w 0x1fd403b8801100a 0x201443a88cd189a 0x114459741518fc2 0xbc42c984148333)) (q (w 0xec03880b506ce 0xa4626284488483 0x1192157c1131725 0x1a6404d87e10242) (w 0x1c5c0b7415182a2 0x1e8414882ff189a 0x200404d87e102a2 0x162c61f415180ee))) (q (q (w 0x5be3c182b1102e 0x1fd426d89a908de 0x1f840a8844d08a2 0x2c920a8c0771002) (w 0x1f8404d81510942 0x1c5c1af844a8523 0x12840cc829105fe 0x1dc40087e102a2)) (q (w 0x173457341518136 0x1f8404d844a8333 0x1fd44d4816e8523 0x3f403b8801089a) (w 0x12843f084db08de 0x2d3415787d882df 0x26c07e816f139a 0xa4403b880107ce)))) (q (q (q (w 0x3102148c1510fc2 0x1f84148876308a2 0x3004581429182a2 0x1f41b382f1055f) (w 0xdc439382410fb2 0x13943fe87ef0dce 0x20145a88ab5187e 0x43c5ca816f0332)) (q (w 0xea41b9809b1506 0x1fd420483f507ce 0x1fec33c87e10802 0x1dc400862b02da) (w 0xbc3fc829102a2 0x1dc40081130ec6 0x17342648ae682df 0xbc455882ae8333))) (q (q (w 0x5bc22882d306ca 0x1fd43fd84e516a2 0x18ac204840102da 0xea41f3829107ea) (w 0x1dc400809b02a2 0x43c01787f91506 0xbe33c87e10fde 0x1e0a03bc2f31349)) (q (w 0x135c237847f102e 0x1fbc57284af079a 0x19e401787f30bc6 0xc7c225409b8b02) (w 0x135c54d834e821f 0xde423d87c907ea 0x301427981d10136 0x1fcc2a48ab10fc2)))))) (q (q (q (q (q (w 0x9ac34f409b805e 0xccc1a784d502a3 0x1c2c39580c7000a 0x1b9c38a86e90d9a) (w 0x1a6c1d9834e800b 0xd42063c4af079a 0x1c2c000801f0666 0x11fc0638715000a)) (q (w 0x139403b8973049e 0x2ac404d86130c32 0x10c43fe87ef0d86 0x152432a85e30fc2) (w 0xbc3f98a830ff2 0x7445598ae48003 0x139458188cf09ee 0xc6c20f83870ff6))) (q (q (w 0x304c06888d905e2 0x113c5258429084a 0x43fa88e30802 0xbc3f985490fde) (w 0x178c54187e10ff2 0x1633c865501fa 0x10fa03bc00b1969 0x5be2ce809b898e)) (q (w 0x9cc0e2859f0135 0x2bac0f08621124a 0x1ac43368ae70b9e 0x26c0b782fe8137) (w 0x5bc466409b8d62 0x201435887e10136 0x11bc4d6409b800a 0x18843ee844a82df)))) (q (q (q (w 0x15242638a53166a 0x2b9c2d8802f0fe6 0x309c3fd86570fc2 0x5bc40286b10cda) (w 0x163fc80050136 0xd3c1aa803f0665 0x12bc1e684d68137 0x19f405485c083a3)) (q (w 0x198c5038a0104ce 0x90659b87f28153 0x2012133c82b035d 0x2cdc401426b8be6) (w 0xf8c40042738fc2 0x1fcc242893709c2 0xa463f082731006 0xc4c13b42af8862))) (q (q (w 0x13242618a4b084a 0x19b420688e30802 0x90440186b3088a 0x3c420084470676) (w 0x1b40078015020e 0x50c3a2881f0236 0x207c0c3806d0522 0x15a2120c1430e8a)) (q (w 0x23e45a68ad102be 0x178c51689590352 0x46c0788401083e 0x1fdc0838015001e) (w 0x207c0a18745055e 0x1fca078c06d030e 0x200449b829196f6 0x90440284b301e2))))) (q (q (q (q (w 0x50c3a2818700da 0x2622078c1390f42 0x11443fa87f308fe 0x3c415787f7089e) (w 0x61c40f81430e8a 0x30ac3f940f180da 0x89440089290a9a 0x14bc0078267035e)) (q (w 0x28a42158b808483 0x1fcc1e98a8708b2 0x9042978071009a 0x1c449b424181e2) (w 0xabe078845904cf 0x17fc30286b50bc1 0x3b40188b1885b3 0x6e404b80a30282))) (q (q (w 0x136c1e5846f0252 0x1adc007801509be 0x131c59a40318c96 0x9aa04bc6b714a6) (w 0x28e09d87a10966 0x17cc12e8a391009 0x11343fa426b8146 0xbce5bd8b410fe6)) (q (w 0xf7c030810f06a5 0x43e200844d0fe6 0x99c179845b0942 0x3c43b1826b0e8a) (w 0x9da133c2af0482 0x2c642e8811909ce 0xb040768203025e 0x12cc3d081350132)))) (q (q (q (w 0x11bc04b8129100a 0xf7c5bd84e10942 0x894078800f002a 0x192c01787f30d6e) (w 0x1a405180308133 0xabc11280990e8a 0x99c401802f08b6 0x233454e409981e2)) (q (w 0x10bc58c80fb073a 0x2c8432587e11046 0x1e82051cbff01da 0x271c08cc4b311f6) (w 0xbc3f9812f9002 0x201435980a28407 0xbc3f983dd0406 0x2004078800f002a))) (q (q (w 0x43c50c87828147 0x271c27084a1090a 0x113440187f307ba 0x90407887630146) (w 0x2542051c0991002 0xfd43d08413016a 0x1d14250844b00a2 0x200c23e8bd71682)) (q (w 0x209422d802f0676 0x26440080a30fea 0x1d8c01d87fd0fde 0xc4401405181e2) (w 0x1e0c23f84850fea 0x2dec3a284db0282 0x13407e82250232 0xc607e8c3f025e))))))) (q (q (q (q (q (q (w 0x30fc47f81870131 0x200407e800f0062 0x1fd204cc95507ba 0x1e0c657847f1632) (w 0x57458e814115a2 0x1f6403a89970352 0x4a2051c46f18ee 0x121440186b711c6)) (q (w 0x604181846f08fe 0x8a407e8c3f0146 0x308c27b87f88147 0x3541808025016b) (w 0x7402c87d901fe 0x6243fd80f705c6 0x1ff401187f5030e 0x963f9846f0872))) (q (q (w 0x35406580270169 0x1c40a787d901fe 0x24dc0d58c3b00a6 0x1c542b386cf004a) (w 0x2dec1d5846f0fe6 0x10e426f84db16ae 0x1fd41fa861907fe 0x1ff43f78023113a)) (q (w 0x9607a811b044a 0x26742bd82d50c09 0x101406a8c231142 0x1fcc03887d9046e) (w 0x136c5bd83cb08de 0x89461d81af09be 0x128c0f540278a5e 0x1f4166405987ee)))) (q (q (q (w 0x2d463b87d8816b 0x9c3fa40b58a5e 0x6f440284b31682 0x4d43d088a114e6) (w 0x107449440278a5e 0x1c40d7893705a2 0x200c2978027016a 0x8dc27d4027805e)) (q (w 0x5940af87d9016b 0xd7430240cb830e 0x9640bd859b05aa 0x1f43ec823709f6) (w 0x24a411280cb0362 0x9c0c381891142 0x2643f940278a5e 0x281c401802f0fc2))) (q (q (w 0x17cc15488050966 0x32e09a87a104ba 0x303c01289711001 0x1f8425688030c6a) (w 0x12cc02b40258fee 0x11345a640578942 0x2972078c7f30802 0x8dc4f240f781c2)) (q (w 0x20c03d896d0fb2 0x113c20087f301e2 0x118452b84d281ff 0x184411b89cd067e) (w 0xd2c090844f11aa 0x27cc223410f81fe 0x43c08cc42705e2 0x113c20087d901a2))))) (q (q (q (q (w 0x43e07f820700a6 0x2a043a284a116f5 0x19e07f844f00ce 0x1cc3a283df1215) (w 0x100407f8067021e 0x100408c4067889e 0x19e033820880e7 0x23aa058c1430161)) (q (w 0x311c4d940ff894e 0x13c42138cad08de 0x271c078410f85e2 0x128407080d108ae) (w 0x466200844f088a 0x160c581810f1819 0x464622864b1006 0x81c3fe87ef0b6a))) (q (q (w 0x113c2008035070e 0x2b7440f410f89ca 0x1a0433e81d3036e 0x1cac374866508e6) (w 0x2bec3fe87ef0b8a 0x144018657070e 0x51c0f8810f1002 0x81c32b84e5114a)) (q (w 0xc7c6208699006a 0x13b4200844f088e 0x200c0028800821f 0x136c26f848507ba) (w 0x2dec3a2813d0f06 0x43c3fd83390fe6 0x1284620844709da 0x43e200844f088a)))) (q (q (q (w 0x1fe432783130815 0x130c2508c41021e 0x43e200844f088a 0x2a0c40183130aed) (w 0x130c08786330c6a 0x100422280351882 0x273c0024035889e 0x1e72002c64b092a)) (q (w 0xbc00282ff0d6e 0x3c2002c44f0802 0x38446c82eb0162 0x19c2068537020e) (w 0x19e200844f088e 0x100462080051006 0x2fbc1044005889e 0x144008035100a))) (q (q (w 0x19c401802f0fe6 0xd607389ec800b 0x1f541ee82271001 0x14c032834f0256) (w 0x1d142238073063e 0xe7c18387f3173e 0x109c1788153072a 0x81c20080050ec6)) (q (w 0x19fc0e784f880cf 0x2c6c23988eb0b1e 0x1e8415584db1126 0x230c0f98067030a) (w 0x200c3fc8663140e 0x18cc325864f05e2 0x12840b78429084e 0x1a6420087fd0fde)))))) (q (q (q (q (q (w 0x19e4de8655040e 0x1112039c6e30d39 0x100423784db0942 0x1c4437e87b0821f) (w 0xd401880f08233 0x128426d84850f06 0x19c2008445088e 0x1e82018c0050ec6)) (q (w 0x1d8c01a80990266 0x2002095c067000a 0x136c4e380a38146 0x3b400a8c590942) (w 0xbc45cf87450256 0x192c3f984251826 0x10040188803005e 0x19c10380050ec6))) (q (q (w 0x96a018c10f06e6 0x292c4b3862d00ee 0xbc620844705fe 0x100408d89e91006) (w 0x143388c3f0062 0xd40c380ca8063 0x19c61f80310f06 0x1ef2018c0050ec6)) (q (w 0x24ac3004067802a 0xb742c5855d0576 0x200c35b89d31356 0x20040a0878313d2) (w 0x88c34c83cb07ba 0x12cc22687f312aa 0x1de0028031187e 0x25545b583dd0145)))) (q (q (q (w 0x100403b844a8147 0x2dec3a240778f42 0x1fcc3d084b300ee 0x301a03bc031089a) (w 0x8dc1a3837d078e 0x23ec3948189046a 0x1dc2258a5f057a 0x11340028401187e)) (q (w 0x28f445140778062 0x28c3d040cb924e 0x43e12e81870276 0xaf43d080990145) (w 0x2dec3a28c3f021e 0x1fcc03b84a10ec6 0xc60028031089a 0x2a7203bc6351971))) (q (q (w 0xa6c40080fb0012 0x229c35987f3098e 0x1214401802f0c96 0x1e0c2378031100a) (w 0x28e3398b988133 0x43e32783171631 0x200430e86b50d4d 0xd4c17883dd1632)) (q (w 0xf1438a805506a2 0x20143fe87ef0752 0x143b182070062 0x19cc0884055863e) (w 0x1fcc052805505fe 0x201422580350e0e 0x16ba02ac4010062 0x20041ee83530282))))) (q (q (q (q (w 0xdf433983470472 0x20140028763040e 0xc7c38387f30062 0x17c40e481588257) (w 0xf742c1898509ea 0x22940a381f10b8a 0x1b6c398865709ca 0xcfc37387110ff6)) (q (w 0x1fe409582ff0752 0x1543ec801d021e 0x1fbc01a844b063e 0x1d8c10384010ffa) (w 0x2ffc4018635000a 0x1c1c3f98031100a 0x13c0288c3e803b 0x74028c4450896))) (q (q (w 0x14200ec0050802 0x298a028c0050802 0x168410e4055800a 0x2b22087c6b514a6) (w 0x1840f681cb076e 0x271c1a985f10bd6 0x43c40083dd0b06 0x1ff43f780550faa)) (q (w 0x1fe41038031100a 0xce00287630066 0xd1a02ac6b51625 0xdcc3f9831f0066) (w 0x1c1c00e80510896 0x20145ff88030802 0x2dec50c401d8062 0xd421340338942)))) (q (q (q (w 0x1fcc078844d060e 0x11cc00e88cd0066 0x2645ff88030902 0x762378031100a) (w 0x24fa019c6b107d5 0x19b435581e10402 0x1461e68bae806b 0xd632586b10069)) (q (w 0x93a030c4410d5d 0x26617b858312ae 0xeb2078c3610d5d 0xffc151410f8756) (w 0x1964409412b87fa 0x4ce28781c0825f 0x1b720acc63d1269 0x5be21c84370c32))) (q (q (w 0x7061a283c316ed 0x1cda0e4c33d146d 0xd0c51b41cf811e 0x786132877683a7) (w 0x7ae3ef82650ed9 0x194456888ab130d 0x80612a81f19406 0x80e06980e5039d)) (q (w 0x81e0e781930be5 0x87632783130a05 0x89e06880e106f5 0x67a11cc2351219) (w 0x194c2ec419f81ae 0x99e22985c28483 0x9ae327830d0831 0x9de18383e906d9)))))))) (q (q (q (q (q (q (q (w 0x195c0a388e71149 0x137c2398b6c855f 0x230a160cb5709b6 0x302166cbf503e6) (w 0x1acc49840c18aea 0xbce32988f085c7 0x9b20cfc0e3033d 0x193c3cf426d8526)) (q (w 0x3262b280c88603 0x9d2181c641191d 0x1adc0ec42758992 0x4a635b812883b3) (w 0x1dfa129cc5504a5 0x190c40343338ca6 0xd7619f867a867b 0xa7a1afc57313e1))) (q (q (w 0x197c08740c98192 0xa7e17b82da821f 0x2ea16dc6b71355 0x197429540bb8c9e) (w 0x2f62a180bc86c3 0x17a2032c06505f5 0x2c2c08c42fb8bce 0xe56574851a8233)) (q (w 0xe7641d853f10dd 0xe7e437853310c9 0xad45688747178d 0x1f4a1d3c18908d2) (w 0x14bc1d382bf03e2 0x1fac2a7887e8757 0x21fc29c886e875b 0xefe1848630876f)))) (q (q (q (w 0x230a1e3c58100ed 0x152c3f543d38a22 0x14fc3c843eb90ca 0x4c0e743ff8f12) (w 0x20ec2a987ea8817 0x105610087f28823 0x10542a982010fa9 0x10661ea8cc4882b)) (q (w 0x7cc2f283af06bd 0x281c2e084d713ba 0xebe06f824a83e7 0x2144001808b1085) (w 0x8d421a81c4883b 0xf8c5f6441f8c5a 0x19cc1df803c87c7 0x1d1c0d543bf8c3a))) (q (q (w 0xe7a213c16316ce 0x200c4af852f074e 0x8c132826309ba 0x4fc4d487988853) (w 0x220c25584290ef2 0x37c067872e8857 0x268c0eb8836886b 0xeda0ebc72f158e)) (q (w 0x14bc445839d11de 0x75c544839e8873 0x14bc21c815d02be 0x10a43bc8023106e) (w 0xefc4da41d78856 0x10dc25084ad0f6a 0x13a40498c21063e 0x10442a0886f0b8e))))) (q (q (q (q (w 0x75c3f583ad07d6 0x1964011852f0856 0x36c4d341d787ee 0x12c12e43ad8166) (w 0xfae5ea84d8877f 0x1de2208c6b51601 0x212214c7eb04ca 0xd9c1b1802b08a2)) (q (w 0x21618483e909de 0x288a184cbd509c1 0x10ae11780df019e 0x2c4221cc62113c5) (w 0x105c20983f907f6 0x10e4015872e87f7 0x2f9c2228a810812 0x216409f8799020e))) (q (q (w 0x104e120884b03ae 0x111c250833b07d5 0x10d41d683f5088a 0x4fc3cc847f0286) (w 0x212c31c81d710b2 0xc221d6c4130482 0x75c42c83ad08a2 0x4fc3cc847f0286)) (q (w 0x76a184c2411096 0xe4c17241db8536 0xb9617b8417049e 0x136a030c9ef00c1) (w 0xb321c9c4ab08e6 0x317434042cd8956 0x18d415f86ab0cc2 0x8a640082290d6a)))) (q (q (q (w 0x26b44b483df0e8a 0x742708031100a 0xeb438387f2875b 0x25a1d6c01d135a) (w 0x13841ee8801135a 0x238c0188805003a 0x200c01787f3081a 0x4f43c1401d875a)) (q (w 0x8445498745090a 0x65c61f8583033a 0x2f3456c40978a8e 0x65c61f8547012e) (w 0x20343f940978b06 0x1fd417b8ad9005e 0x1f84017801d0fe6 0x65c61f80971006))) (q (q (w 0x6763738a90812f 0x21ca108c6210889 0x25c40043ad8cc6 0x1f641f48b8e87d7) (w 0x1024169833b0d7e 0x104e222844918c2 0x1da1e6c3cd09bd 0x235c08c81510bca)) (q (w 0x11cc25586630caa 0x2c6c38887310902 0x143c3f787fd09be 0x11cc25586630caa) (w 0x46646388030902 0x4941ee80431829 0x1c2c398810b02a2 0xdc438a87110db2)))))) (q (q (q (q (q (w 0xbe43078b1b12aa 0x46415580f50956 0x1fbc33186550a1e 0x121424084730ffa) (w 0x1a7c07e88c71006 0x200c25586630caa 0x12ac26d80fd118e 0x27d43fc4043900a)) (q (w 0x1fd401781b31006 0xc640087f70062 0xc43f98bef1001 0x6244df88050086) (w 0x1f641a181a08063 0x6241128c771876 0x188c20f410b8aba 0x1fdc08580308233))) (q (q (w 0xc607e8c3f0086 0xfaa021c1930fb1 0x542085c7f90002 0x1d14395813b0f8e) (w 0x11dc0e88a2b0dd2 0x1fbc3fe87f30d86 0x1f0433180970a1e 0x200c23e86550ff2)) (q (w 0x201401887f50216 0x136a0a8c1970246 0x11f40a884510ce2 0x48c085805d1006) (w 0x1d8c3fa8805032e 0xaa45ed410b8062 0x201402e8a0712da 0xbc40180310ec6)))) (q (q (q (w 0x2140c2846482a3 0x114419c81430826 0x7240188763032e 0x42c274816d0aae) (w 0x21448c87f6810b 0x21601788030fea 0x5442288339165d 0x1d8c0428c9100ba)) (q (w 0x2892042c1970062 0x11fc40182b10c92 0x12ec26b846f08fa 0x12cc10441518caa) (w 0x5b60188763100a 0x5b40a883df15b1 0x42c04287f3102a 0x201401887630fea))) (q (q (w 0x166c6608800810b 0x1fcc216850b08de 0x99c070831702d6 0x97431781930fb2) (w 0x12ec15489b904b2 0x1fdc255865517ea 0x143f08803100a 0x193c27480310ec6)) (q (w 0x211c1af410b810a 0x54632a81d11402 0x10b449e82f1018d 0x1fcc0a8846f0902) (w 0x64c3ec826701c2 0xb34311862f046e 0xaa412c825d11ae 0x48c04b8393140e))))) (q (q (q (q (w 0x20540e3810b0ff2 0x195428787ef0ffa 0x198c3fb84ab032e 0x21400287e11006) (w 0x2160188763100a 0x12ac12e82a917e9 0x2ee41d689ea818f 0xaa434e85b11792)) (q (w 0x143fa825d08fa 0x195433180c70fee 0x1f540c480310ec6 0x107a063c805010a) (w 0x20142ae80010f0e 0x2c3dd80050fea 0x1f5401887630fc2 0xf2423a4001810a))) (q (q (w 0x266c18f848b0896 0x200448a83dd0ff2 0x974491862d0002 0x1fcc00287f50016) (w 0x31c401802f0fc2 0x1f540c480310ec6 0x6242f98001810a 0xfd45de86ae8017)) (q (w 0x2c43c140318c4e 0x30fc3f08803027e 0x20040de855b0fe6 0x2c3ea8001012e) (w 0xc4c5d682fe810b 0x25bc4ad40b18c9e 0x2c61f40c7838a 0x140c1d089428217)))) (q (q (q (w 0x193c229830d0176 0x2ee3f08c9100ba 0x13a4327826b018d 0x1ae2091c55704e2) (w 0x12a435780590cc2 0xfdc23e84370942 0xc7c01881230fea 0x155c05d85c70126)) (q (w 0x2c00087fd0696 0x200c31a87f70cb2 0x2143fc84e90fc2 0x2fe428240318216) (w 0x7041de896f0b36 0x1554049818b031e 0x16627486cb104e 0x10dc02f84b70019))) (q (q (w 0x4ac1a882a3087a 0x1f6417880a50fce 0xdcc1d489471286 0x149c18f8193068a) (w 0x1f543f787fd0a4a 0x105402e864f09d2 0x19643f088010016 0x3c2006c7f70fe6)) (q (w 0x3f400685210786 0x17432780590216 0x2143fc800b082a 0x81a006c0010062) (w 0x341a28015001e 0x105402e864f00b2 0x1fe401880010016 0x24043ec400d810a))))))) (q (q (q (q (q (q (w 0x34296819300bf 0x24e04287f909d2 0x25bc052c16b0161 0x8d452b40b18ce6) (w 0x3404980a51042 0x2c018841500ba 0x404287f909d2 0x100c230842c814b)) (q (w 0xc5c05886af014a 0x42c000809301c2 0xc420a805d0c9e 0x34296818f0016) (w 0x24e04287f909d2 0x10b40b5846f1021 0x1abc313866112de 0x193c31a83170012))) (q (q (w 0x64c049822700be 0x2004006852d031e 0x1f84401800100b2 0x193c3f9810b09d2) (w 0x2c018841500ba 0x872006c0850ff2 0x26e433982ff0b4e 0x13a40c9851f0fb2)) (q (w 0x17cc00085d30c9e 0x17432784e9018e 0x2143fc800b082a 0xc4000800d0baa) (w 0x1014021825e80b3 0x105402e80590c5e 0x2c04287f90062 0x17e2c0881880b3)))) (q (q (q (w 0x24e18b864f0a06 0x18bc049851f04ad 0x171c40085b109d2 0x1fe420a805d0fe6) (w 0x3402c800b010a 0x142a049c0310002 0x24c063816b00be 0x171c4008059062e)) (q (w 0x193c00685b10baa 0xc43f9841500ba 0x404287f909d2 0x1461f400d8016) (w 0x112c29186ae800b 0xc418a88cc8063 0x2054314862302d6 0x452b8bdb0be6))) (q (q (w 0x200404b87f909d2 0x166006800b0faa 0x17634c86b51239 0x400287f500b2) (w 0x10a002c00d0016 0x452b85f3046e 0x600082bf000a 0x120426b838d0cf9)) (q (w 0x200c242881e800b 0x12b426d84310fc2 0x1d1401380248017 0x12143f987830282) (w 0x30fc07a8bbb1122 0x43fd800b0ec6 0x10c43f08803095a 0x12cc02e88048017))))) (q (q (q (q (w 0x365eb84db1002 0x200c02b802f0521 0x11143148060804b 0x2f6c52b85f30896) (w 0x15c26d4027857e 0x14e42f287528087 0x1864446867d07ca 0x1ff414684e10c2a)) (q (w 0x43fd86570fde 0x11fc0218143104a 0x1fd43a281410f06 0x12c400587f7003a) (w 0xf741144057894e 0x12cc402805709c2 0x1e0c23f80430942 0x743fa87450282))) (q (q (w 0x11fc26d800b0fee 0x1fd43a281410f06 0x10e00587f7003a 0x15e35a86750da9) (w 0x10c012847d0019 0x2c3fb801d0fea 0x160419a82d88017 0x19f422586a3044a)) (q (w 0xa3430a83f5187e 0x18d4000801d0fea 0x136c27083cb0942 0x200c2428bd71002) (w 0x4e409a8783005e 0x2c3d0813b0e8a 0x12ac02b88048003 0x136c25080010fee)))) (q (q (q (w 0x2f5c40084e10796 0x1e0c0178803090a 0x1e8409d8745026a 0x2f5c40081130016) (w 0x4e40178803090a 0x4d43c1813b0e8a 0x1fd2000c00b0f42 0x9cc270801d08fe)) (q (w 0x1e0c00087f307be 0x1e8409d81350e8a 0x2f6c08a40018016 0x92408c82588017) (w 0xafc52c400d95a2 0xf4425484d6803b 0x93c18f86c4804b 0xdf4051402f9336))) (q (q (w 0x17bc0e684988087 0x26a43c640578bd6 0x6440dd8a5480b3 0x17611282970c9a) (w 0xb743e881390d91 0x17e35b829700ba 0x17a030c8df0f9d 0xa5c35b806108de)) (q (w 0x45c4d4883e80bf 0x1f4409c8b6100be 0x17409f82dd0f1a 0x202fc2970d6e) (w 0xa5c00040859156 0x25e1c7897a8127 0x22ac45a82f31651 0x2b4412e40a38ca6)))))) (q (q (q (q (q (w 0x194c117826d014b 0x6040c380a28163 0x206a058c08b0162 0xc2421440bb8d26) (w 0x42e23f884a81eb 0xeea089c08b105d 0x8bc031411993b6 0x21640eb884a80c7)) (q (w 0x10e26180428247 0x4ae07380d5039d 0x226a0a8c0e7113d 0x17f205fc647017e) (w 0x212207cc60501f2 0x23120b6c08b0006 0x44633984c30222 0x61622583f51901))) (q (q (w 0x21fa0c5c4c318c1 0x305c4a2418f93d2 0x33c61841918ca6 0x6ce4d488488343) (w 0x2b8c4568a990495 0x9a40d941bb852e 0x95444082cf0966 0x1e5c000822f14ae)) (q (w 0x12b40c741b3827e 0x2caa0c7c85702da 0x7843f441cd8106 0x6d60da842683c3) (w 0xbf44408b2710fd 0x412a8a4d0552 0x73a0d9c1b303c2 0xdfc0d941e1846e)))) (q (q (q (w 0x1e5c5f38114840f 0x2dac4404209827e 0x11fc104862f14ae 0x75a104c13f0f2e) (w 0x215c0b684ad1682 0x2d340e7416d8412 0x63c200853704ce 0x1e5c0b6884908a6)) (q (w 0x81c53f813f0106 0x8a0b6c8390366 0x2abc000418f8182 0x1ddc3d982630367) (w 0x5b60b687b30272 0x81e027804b06c9 0x962104c55f17b1 0xa0c03b421d8fe2))) (q (q (w 0x196432b8850844f 0x93e10f84208453 0xaec52a85a1167d 0x9ae1b982b515a2) (w 0x1da2139caed0001 0x954000428d84c6 0xafc5b5883c8523 0x11fc09c82dd0f4e)) (q (w 0x14044a642a38f12 0xa6c149883b0563 0x11fc10f82a304f6 0x11fc15842a38f12) (w 0x295c41e42b18f12 0x4e43d38b6b059b 0x1e2423f82b1045e 0x2f7441e42b184f6))))) (q (q (q (q (w 0x20ec09c87a7098e 0x2b4410e87890562 0x2c9c3d342a38546 0xac612c87290552) (w 0x140416cc2831299 0xac43c4822f0002 0x20ec41e878908fe 0x4fc15186b70d6a)) (q (w 0x2da441d42a382da 0x188c15482cf1112 0x64c517825d0c52 0x1e9c2598725102a) (w 0x3dc08342b18272 0x192c089844f0802 0x2f7c41d40f781c2 0x64c3dc40f781ee))) (q (q (w 0x195407b87250562 0x4fc3c481390f4e 0xac625089e88327 0xafc1c280551076) (w 0x4fc3c48193107a 0x2d84444883a80ab 0x20f41548113025e 0x22452b82590a6e)) (q (w 0x4400a82371512 0x5b409c814300aa 0x1842008c2a3105a 0x4a42278401173a) (w 0x222441d864b0226 0xafc15d883d0966 0x5609c87a70552 0x20ec35b8a6716d1)))) (q (q (q (w 0x1c940c6863f0f86 0x9743148623046e 0x4e43d380f704b2 0x20ba02ac13f0f12) (w 0x32cc2f940f785ce 0x113c20088d50253 0x44c07b883a831b 0x5402a883d031a)) (q (w 0x4e43d388330cae 0x200ac13f0f12 0x4441680150482 0x2008c16d0546) (w 0xa6c601401596aa 0x202ac6b70b3e 0x98c3ed80f7856e 0x182089c76904ca))) (q (q (w 0x18635b82b7052e 0x1e9a0c6c0110519 0x11f40c9cb6b155e 0x8bc5aa882d059a) (w 0xa364d68aec8483 0xa3441e84850325 0x41208789090a 0x44089883b031a)) (q (w 0x6d4535401182da 0x9fc1548c948227 0x280412a87cb050a 0x1e8c3d787ad09c2) (w 0x159c1d38113155e 0x129425986630caa 0x64e1328c08831b 0x440b684db031a))))))))) (q (q (q (q (q (q (q (q (w 0x64a0c6c6990002 0xd6422541938d32 0x2b4461784091266 0xa5444382550f4a) (w 0x8bc5b0877d11da 0x64c2b38aaf0942 0x1a64008816d0966 0x636000818d09b6)) (q (w 0x63424282650f01 0x92445a4193826a 0x4d43c58653170a 0x11f4242819311f6) (w 0x23aa0c9c001031a 0x1c020dac2ab055a 0x9065aa87a90966 0x12145c286530699))) (q (q (w 0x1e040388b308493 0x9043c5824904ca 0x63423e84850326 0x636000801102da) (w 0x216409180b101e9 0x28c4d4884a8163 0x3d411788ed183e 0x18fc0ad8b0e8147)) (q (w 0x307c443872f01a6 0x2bf413287eb11da 0x2abc5b280a30f32 0x1a64000822f031a) (w 0x3d618487788147 0x6362598aaf0eb9 0x11f43b986350152 0x43ad8b550ed6)))) (q (q (q (w 0x172c00281f28153 0x2804142827f0726 0x64e24286630c6a 0x11345a6819f0699) (w 0x26a43b586530802 0x2a40c681930eda 0x652054c0070002 0x26ec618818d8da6)) (q (w 0xc720c9c451074a 0x64c468820702a6 0x8bc12d8a0308a2 0x59e0b383ae833f) (w 0x67c19d83e708c9 0x96c50184510326 0x23444344193845e 0x11f426d84a1185e))) (q (q (w 0x7c413481670326 0x280c12a863f1156 0x1a641178451155e 0x4fc129878a833f) (w 0x121446c81070106 0x2d8426d846f08fa 0x1a6400080a9033e 0x81e09f878a83e7)) (q (w 0x114c26d847d090a 0x67c34c8b6103e6 0x2a409c80010152 0x1e2a054c01102da) (w 0x3d20cfc47d090a 0x28e00080a30152 0x6da054c18d1375 0x171439586e90b22))))) (q (q (q (q (w 0x199428b85190766 0x181c3408add0c26 0x21c46218635090a 0x20a42d588830f36) (w 0x27ec0c08a4d10f6 0x5dc4558ad103ce 0xa4c14a827b045e 0x2bba052c293014a)) (q (w 0x23420c6c1f10756 0x64c054847d135a 0x9943bd826908a2 0xaec15e822f0fda) (w 0x2a6c5a0419383e2 0x18843298147109a 0x159c1d3826d10e2 0x59c3bd4147845e))) (q (q (w 0x51c3f6819304ca 0x7c44338ad102ee 0xdc329897e828f 0x44c2d54193909a) (w 0x2bba089c52f0fa6 0x63408984690402 0x216c0a382548227 0x28240c981130046)) (q (w 0x5b400880a51106 0x28e00080a3149a 0xfa4210855b04d5 0xdec2f040a5857e) (w 0x8841b2855b00d6 0x51451183ef0c02 0xe6c1ad82f30836 0x5c415f859f014a)))) (q (q (q (w 0x2d245a5811d0296 0x18454781d905ba 0xa5c5828aff00ba 0x28c35b864d056e) (w 0x440b68001045e 0x512035c37f00bb 0x20c1ab85291766 0x3e41f78bd90312)) (q (w 0x167c035856705b6 0x1adc0088ad114aa 0xaec15e82b502da 0xdfa008c2bb1392) (w 0x5b435b805d0772 0x274c03540118022 0x28bc04740118022 0x1ae11780df019e))) (q (q (w 0x28e3c580030f19 0x76a052c2bb13f5 0x7d43ae40f9857e 0x138425684850227) (w 0x18f444c411d89be 0x2dec3a641478b06 0x1e2c0728aa48297 0x11e023838882e3)) (q (w 0x636001887703ad 0xbd20c9c4850d09 0x64400041d9995a 0x6400b840a8323) (w 0x1e3c13d8a0c83b7 0xbdc32189930132 0x118c3aa40998a8a 0x886239868083e7)))))) (q (q (q (q (q (w 0x76a120c0170589 0x2852124c48f092a 0x196c1e942558dce 0x9b614a800084d7) (w 0xa362c185890609 0xa5618684870665 0xa5e31386731665 0x1a9c300866112f1)) (q (w 0xa8e54780008537 0x1aa215ac33518d1 0x215bc5cf18ae 0x8cc00040db81b6) (w 0x16ec56f85ee8467 0xb3635b8794858b 0x210c16dc5391161 0x25c43a680810412))) (q (q (w 0x2104c08b0006 0x934000415b82b6 0x9461288000849b 0x2149c2930001) (w 0x92c00040e381c6 0x3b611d80ec8497 0x2072c0e50001 0x33c00040d381a6)) (q (w 0x35e06b8000819f 0x206fc0df0001 0x193400040eb81d6 0xbd6329800085cf) (w 0x217cc6510001 0x8bc000416182c2 0x58e0b18000845f 0x5ca0b4c1690001)))) (q (q (q (w 0x8ec0ba41738476 0xa86150800082eb 0x217ec97f0001 0x282c00042ff949a) (w 0xc4e50f8000860b 0xa9a147c28f0001 0x2bfc00042a78476 0xc765828000862b)) (q (w 0x218fc9070001 0x2e140004333915a 0xd161e780008673 0x21a6cc550001) (w 0xe94000435191ea 0xd6627f800086af 0x21adc6a50001 0x45c000435f9206))) (q (q (w 0xe1611d8af2822f 0x21c4c23b187d 0x104000438d952e 0xe2e1c580008083) (w 0x21c7c86b0001 0x8ec4be439394d6 0x9a61348000874b 0x2129c2530001)) (q (w 0x22a4000417d82fa 0xea63a08000874f 0x208fc11f0001 0x7c400042f385e6) (w 0x80e101800083e3 0x2033c23b00cd 0x282400042018402 0xc2618480008477))))) (q (q (q (q (w 0x21d5c42b0001 0x1ac000406380c6 0x3d607a800080d7 0x202fc05f0001) (w 0x59c00040b18162 0x5c60b8800082cf 0x2030c0610001 0x73400041a18342)) (q (w 0x6ee0dd8000839b 0x204cc0990001 0xde460c4001852a 0x223c31c8543072a) (w 0x16ec2dc869f0c26 0x122416c42958d42 0x12fc25c81b485b3 0xde6500885a836b))) (q (q (w 0xeb6248849703b5 0x28421d7c6190a2d 0x113455e43b38c1a 0x29bc41643b98802) (w 0x11bc199884c879f 0x12b44248bbb0412 0x36413c4209907e 0x23ec15181cf0156)) (q (w 0xb9c117831f06be 0x3dc10487a90126 0x19cc26186a68157 0x3de131877881b3) (w 0x3e20ebc00303ad 0x1ad458440f98d66 0x2ec0004209844a 0x38c3278297069a)))) (q (q (q (w 0x459b882e8003 0xb0c09c81430e9e 0x24c42c826d0f1a 0x50c3a74001810a) (w 0x20bc13ccb370177 0x1e3442c800108a6 0xb72000c26d0126 0xc7a10cc6b50432)) (q (w 0x6071864f0002 0xa5e09f8b370f19 0xd7e071864f063d 0x9ec000848506f1) (w 0x24c42c826d0f1a 0x9843ef400186be 0x93c5a3435f8ace 0x26b436a81790ce6))) (q (q (w 0x20bc02e835f1786 0x131c42c8297090a 0x1e3442b86b505ae 0x8740a1874f027e) (w 0x5e642b86b5057e 0x64a127c6611271 0x5e40f541938506 0x824131838a83d7)) (q (w 0x5e43b6885703d6 0x37606e81a482f3 0x5ac28581e30071 0x114c071810682d7) (w 0x144c1bf85ad05a6 0x78e1cb849e834b 0x21fc3ab83e30f69 0xef412041eb90b2))))))) (q (q (q (q (q (q (w 0x159445d83690732 0x18ac229830d0c9e 0x6942d682d30806 0xe3c0f1420986fe) (w 0x8241a680010116 0x18bc2018401034a 0x92423081e28003 0xcec15a844906ca)) (q (w 0x6ba0d2c06f08a6 0xe5c02783f30142 0x32428983690d26 0x1bc189837f0aca) (w 0x27c2d681cf034a 0x374180864f08a6 0xbaa050c30d0002 0x3261b6836300de))) (q (q (w 0x15841b4804f156d 0xc34229806f0142 0x114c000831306fe 0x20c1d2404f861a) (w 0xe041778369093e 0x3241cb804f05d6 0xc0404f80a10ac2 0x114c000831301ba)) (q (w 0x6186864f0b5a 0xc341c4817b0019 0x18d433e400d8002 0xd2c2f1805c809f) (w 0x1aa2006c00d013f 0x12ac51040a181f6 0xcac4e084368193 0x260206ec4a90b6a)))) (q (q (q (w 0x1b1a0bdc551001a 0x12cc3ff403f807e 0x82602486ea834b 0xeca120c3dd13f1) (w 0x16cc32d82c51296 0x2b7c0f483b2852f 0x16cc1e041e98cb6 0x168c0ed42b58cb6)) (q (w 0x2dbc1e68370858b 0x1bb43778ab3141e 0xb5e5f7876885a7 0xaa416a846b0d1d) (w 0x1dec25982bb1392 0x192415e875d057e 0x3102180cad10b4a 0x9245f78769089a))) (q (q (w 0x22c3b684010eee 0x31dc39087708657 0x109460982e91646 0xb5c200844d169a) (w 0x192c045876d0656 0x53c18e42d78eee 0x6945508395052a 0x1dcc00387771226)) (q (w 0x19543b786430966 0x1dac3bd84b300aa 0x12cc02a82d6852b 0xc0414a877b0ede) (w 0x1d7456882bf0552 0xaa45934055857a 0xaf43ae82bf0ef6 0x1daa02ac0550ef2))))) (q (q (q (q (w 0xe4c26e429597a2 0xb0402880fe85af 0xb0629a833c81ff 0xd541a7801f007d) (w 0x138423f875a803f 0x83c58a403f8282 0x42c3cc420f86ba 0xc0c376410b833e)) (q (w 0x2134001885a8603 0x1d34001874e8657 0xdcc1be849c8007 0x11f44db805c8677) (w 0xcf6100884f071a 0xc7a1a6c2ff10b5 0x38c17a8a0104f6 0xcf61a6833d107e))) (q (q (w 0x12141aac13f0f19 0x25c43a7433d867a 0x1a6409c814316c2 0xcf442c805f10ae) (w 0x1345fb405f869a 0x13622780e3020e 0x6ee17383450375 0x13720fcc1f906c9)) (q (w 0x2e341a841b18362 0xcf62248aa902a6 0x24c19983a115c5 0x58c26e434d85ce) (w 0x1d6459b879a86a3 0x154c02e435d907a 0xa4c18281fc86bf 0x8ea0fec29115a2)))) (q (q (q (w 0x2a2025c1fd0096 0x1bc11d82910576 0x17c025807b08a2 0x1ac2b589088097) (w 0x178c06f80e30756 0xa4402e810703e2 0x1ae02f84510696 0x59a054c9ad0891)) (q (w 0x12c03541678526 0x1ae46280a88097 0x36c071819f09b5 0xeac0c240a98942) (w 0x61602f80b30c6a 0xafc3d48b6b0259 0x2a40c281b30522 0x3f406d80e3033e))) (q (q (w 0xaa4593884c8153 0x6cc14882bf0f52 0x2ccc230861081b7 0xd6c2278401027e) (w 0x36e33c80db05ea 0x4b60a18b7d09c1 0x15b20c2c99f03e5 0x92c14d816903be)) (q (w 0x294c35a8293043e 0x136c27084a10796 0x77e0a1818482d3 0x77c26b84a1004d) (w 0x36c31a847d02d2 0x2f441c687ac804f 0x2f4441e416986ba 0x4fc0a181690f4e)))))) (q (q (q (q (q (w 0x9c09c829103e2 0x17c02580a901b6 0x40c16a833c804f 0x24c18f83ab0522) (w 0x1e9a025c13905ce 0x1340c840a996d6 0x12c026c0e3089e 0xc2402f813f0126)) (q (w 0x40c185404b804e 0x83407d81bb02ce 0x76c5c68043153a 0x19b41a6813f0676) (w 0x12c1a286b30666 0x9c1848093009a 0x37c035402780be 0x1cfa025c4510342))) (q (q (w 0x2dac3d3877d166e 0x1ae09f810a809b 0x36e416847f0f11 0x1ac081c2e7074d) (w 0x285c5fe406b822e 0xd720b3c84d1092 0x4e409f8143009a 0x136081830900d6)) (q (w 0x1ac026804b1861 0x9e02f802705fe 0x2104424810b0081 0x5b402087ac8097) (w 0x29ec085834b1776 0x1ea2020c04b0046 0xc54184404b895a 0x9a417c8040809b)))) (q (q (q (w 0x19e4013822f063e 0x10609c813f009a 0x10c411782690455 0x56c044404d804e) (w 0xac1178bcb09f6 0x50c02681050496 0x17e08584da809b 0x106020809f0099)) (q (w 0x2212026c54f0045 0x18d42428607004a 0x1ae1a5805c804b 0x172044c38b0081) (w 0x2140f38025025a 0x9ec07e80070f16 0x24c184819f004e 0xd7a012c04104da))) (q (q (w 0x13740128023009a 0x302012c0270112 0xbfc01b404d82f6 0x115438a40899402) (w 0x51c06e83dd064a 0x94c3c887970f12 0x11bc242848108e6 0x3f40038acf0112)) (q (w 0x53c206826d04f6 0x18d4013865900c6 0x45c02680930612 0x1040128085014a) (w 0x7bc15c40c1845e 0x17404484850f22 0x9c02680c10bc6 0x24c184826d04f6))))) (q (q (q (q (w 0x2940318117081a 0x8bc0208025010a 0x1060c7884c804b 0xbfc02084ab1161) (w 0x9407185e30a7a 0x17426e80270a1e 0x14e401140418696 0x18e0358027009b)) (q (w 0xc2405e82ff1099 0x236442280ab1082 0x1040e6806b00c6 0x940718431000e) (w 0x106013865f01fa 0x12ac031c1430295 0x10446e82ff109a 0x1ae013802501c6))) (q (q (w 0x246a044c3270045 0x21744c0806d02c6 0x1c94011852f0d16 0x9406780df004e) (w 0x14fc03580410a1e 0x106013806b0046 0x9c01280b30319 0x1ae03684dc804f)) (q (w 0xd5c421822f145d 0x10401280e3004e 0x9e542868c804b 0x10614184850c0d) (w 0x6a2036c1291375 0x2b44168837f02be 0x109418d802504ba 0x31040a988c516fe)))) (q (q (q (w 0x1b42228cb317ee 0x1b609c85371376 0x1b43118a2317ed 0x2dec39e406d8a6e) (w 0x2960d684dc8127 0x30f2055c21f03c9 0x19b41eb40bd8b3e 0x33e17282c08183)) (q (w 0x19b405e80fb0bed 0x1cbc0e786b70c96 0x37e0be857e817b 0xc54030841b10d1) (w 0x73c13180df09a6 0x2f4325838106f6 0x2f6397808b0e72 0x22c39c844f1375))) (q (q (w 0xe041bd80bd1172 0x137205ec72f06ea 0x2f9c00d40df8ace 0xbb4175813f0896) (w 0xe0405e836f0e5a 0x40e1bd83750e5e 0xdd41c082631172 0xce40b8411786f6)) (q (w 0x2fe05f81d68253 0x8620a3c4fd03ad 0x19b4106414b8586 0x58e11781f682a7) (w 0x2b20b4c2e90751 0xb840ce40ad815e 0x37632f80dc815f 0xaba0b8c1ed03d1)))))))) (q (q (q (q (q (q (w 0x196c08c417b8a66 0x9e32580268233 0x5ba0bec58905f5 0x86c26e416f8cbe) (w 0x5760ae84dc831f 0x13720adc15b09b9 0x88c26e4191842a 0x68611284dc833b)) (q (w 0x13720d6c56309b9 0x159426e41bb8ab2 0x77e2ae84dc839b 0x13720f2c55f09b9) (w 0x1fc26e41e9842e 0x20604084dc80ff 0x1372041c08309b9 0x1d426e407980f2))) (q (q (w 0x1a603484dc80eb 0x1372038c07109b9 0x60426e416182c2 0x6260c484dc8303) (w 0x13720afc15f09b9 0x1f426e416582ca 0x68e0d184dc80fb 0x13720c3c18709b9)) (q (w 0x6a426e41ab8356 0x6be0d784dc8353 0x5ca0cac1970329 0x3bc0304173832e) (w 0x1cbc0e78103062a 0x1422030c117017a 0x6ba05ec2f906a2 0x62429440ef8342)))) (q (q (q (w 0x1cb42508b408207 0x1844dd844f0896 0x45e50282ed05d6 0xda20cbc2610049) (w 0x1720f6c4510106 0x1d9c0f8c08f04c6 0xba439280df03da 0x2c7a0f6c2eb039e)) (q (w 0x26ec227872d05ee 0x15241a5809d010e 0x14c08b872303da 0x19542df807280a7) (w 0x20c06f836880e7 0x27608081b0810f 0x2b32080c13f0035 0x1c9404183670796))) (q (q (w 0xba4030852f0a7e 0x21a0f9c72d05d6 0x4229831302e6 0x7b4011873883ef) (w 0x5ce39181730a66 0x1ce4011854103e5 0x1cb41a58173022e 0xba417682eb03ee)) (q (w 0x2ed43df8025039e 0x5ce0e782ef05d6 0x166c2fc85f50141 0x142428383670c3a) (w 0x14cc2a087230106 0x2ed43df82e90a5e 0x5cc0e782ef05d6 0x1ce422889ba8143))))) (q (q (q (q (w 0x21a050c0a10046 0x1cb4229831304c2 0xbb417481cf0142 0xafc10e40a185d6) (w 0x5dc35a801c82e7 0x1ce40c189ff0b62 0x1c9428781cf11aa 0x64c080401d8142)) (q (w 0x193c0d685030b02 0x18d417782e9039e 0x2b143df40a180c2 0xbac17781cf003a) (w 0x1a6c4ba87388203 0xbbc29285b111ae 0x64e030866305d6 0x1ce40ba80530361))) (q (q (w 0x17840c181b903d2 0xdec39181cf0b62 0x76403b40538f7e 0x17fc2c081590606) (w 0x1d8403980530342 0x198c0c987bf09ca 0xb7c08087350caa 0x18431a81cf0e32)) (q (w 0xfc405087230a92 0x1d241a5837b06ea 0x277c46a873880a7 0x1843df801d0e6a) (w 0x7605087230696 0x1cd43e1813d0035 0x740ef810100a6 0x1840508723039e)))) (q (q (q (w 0x7622980868037 0xbac00e801b0e49 0x9413082e9039e 0x760d680bc8037) (w 0xa7c3f282431815 0x1c8c2a482f708fa 0x14e03081ed022e 0x14bc0f981030f7d)) (q (w 0xbbc02987390046 0xbac012801b0e5a 0x14e5ae801b832e 0x1492039c3c70a0d) (w 0xbbc0e785c705d6 0x62412e40878e6a 0x73c0ef80868143 0x2f6327850a810f))) (q (q (w 0x9ca080c0530365 0x2dac26d87350942 0x5a40e781010f4a 0x40a080c06100a6) (w 0x73c0ef82ef05d6 0xff40e18732822f 0x279c192813302f6 0xd4c0fd810f13be)) (q (w 0x23c16f80651742 0x1c8c272854900c2 0x99408b87bf064a 0x1ce400d876703e2) (w 0x99400e40618202 0xba4177805300c2 0x7600d8767039e 0xac030cc770201)))))) (q (q (q (q (q (w 0x18603c80608057 0x29412b815d15a1 0x23e19180ce80cb 0x69a067c1870039) (w 0xdaa080c1650622 0x96a087c08301be 0x22c3b541698312 0x18b44b2417b8ef2)) (q (w 0x62412e825b0552 0x6aa0c9c6550307 0x5740d4419782ca 0x1b6035806c8387) (w 0x15f20ecc18704b9 0x7a62008bf71882 0x26442748787016d 0x29a43458a7b0a9a))) (q (q (w 0x30720f8c5e30a5e 0x124408841f38cce 0x4461dc81f31596 0x31dc12c82c90329) (w 0x1bc00e86d3046e 0x1be083807b0106 0x5dc3148a350ebd 0x1ee15f85f314ae)) (q (w 0x2fda0cac1870be5 0x160c11341f797ca 0x12840bb8b5a83f7 0x7f62d980cb0d0e) (w 0x3e007840100d9 0x5d40e2823500c9 0x6bc052818f0322 0x248a032c1e50312)))) (q (q (q (w 0x32d2036c96d0312 0x10040fb41758786 0x8360c4806083ef 0x97412d8239035d) (w 0x9740c081c4842b 0x85e4b580fb046a 0x8660c481df035d 0x70a10dc23714ad)) (q (w 0x31c00e818f00f2 0x188c316862f046e 0x70e0b481950312 0xa2429381e50381) (w 0x6fc2ea86290c5a 0x5a40ca81890372 0x13a0dcc2bf0386 0x2ee2093c589024e))) (q (q (w 0x6fe0ef85c70312 0x7060c481bb06ed 0x1c4052c2150149 0x1b8c1d841c3830e) (w 0x277434e88a51186 0x87e331865b09ca 0x19042c7815509e9 0x68e0d1847882ab)) (q (w 0xe6c5c68347192d 0x61c0c488d50676 0x2ac47083a304b6 0xb7456882cd0b3e) (w 0x6040b140ab8342 0xada0b1c293010a 0x304346828f072e 0x306173866d0b3a))))) (q (q (w 0x1122111c0c31191 0x8961a38b4f08b6 0x101c08a83470199 0x99407a40cd8986) (w 0x3ba07ac19504c2 0x45603880df030e 0x171c47b80d90079 0x2f0c22d8274844f)) (w 0x104406c8995007a 0x48c0d085c703be 0x1b3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,125908377215129),(1,1139528367697166352),(2,563017031416004685),(3,548888),(4,14966202441),(5,999917328266674329),(6,132506520821961),(7,7969961830870668075048),(8,139654956187720),(9,119860593524869),(10,14295474228),(11,119860593524871),(12,119860593524883),(13,84122438516868),(14,9798992004),(15,1012666387158558897180176982034),(17,6980034645),(18,1253428),(19,5192923331761425220960975106777298),(21,968365190423847046),(23,549710361374932199328688185364),(24,631424986422665533904655990951),(25,1148557009375371469),(26,9408979020803647176917),(27,139649050722388),(30,1135026966690889852),(31,684626863658237976),(32,68726724927517),(33,9445881515601102069975),(35,3136266277243238670357),(37,954849988797194324),(38,62129319895125),(39,68727664902236),(40,5302198303),(41,80273342496821),(42,12819038232),(43,2292184664061653044441381033279504),(44,963856088473190485),(46,7516782644),(47,138552693456990),(48,7932847633355085234216),(49,954847239950991433),(50,8523422693278899150888),(51,702645114753835061),(52,79723788034088),(53,84121834545192),(54,1040449724912705576),(55,9408812373322373472404),(56,110510113611816),(57,70126147029229946549542972),(58,79723788017704),(59,69827377856572),(60,84121834528808),(61,140754601959525),(62,110510113595432),(63,84122371432488),(64,110510650499112),(65,110511187370024),(66,12685000756),(67,8523053361275547402280),(68,9371981927318366642261),(69,16980287575),(70,122060220711091),(71,2150190464163683073838761944072196),(73,702640713015828508),(74,67625804152854),(75,563017031415865413),(76,4612194980716322824244),(77,807168341448901064183173947460),(78,8560081973905871511592),(79,16174882868),(80,15503704104),(81,1139528367697264668),(82,127554490007592),(83,633902378359568160581247025340),(84,900806795416272968),(85,42540427911499117883441059787254734888),(86,73752813911220776453972115),(87,262470492258846274375459053572),(88,138552827412532),(90,1409171),(91,76775645027646455489609894),(93,117658012532752),(94,8707894651364685938852),(95,47834460495897),(96,9445881522748665733172),(98,10884056434532395089986),(99,9408938480159857950892),(100,572025879736934487),(101,572019282063188062),(102,77077507489113046001066118),(103,91819019894824),(105,86321663205428),(107,117107988783156),(108,5192928284126082179283933249634344),(109,954873082635067464),(110,508963939410436175),(111,132506789158952),(113,117108257234996),(114,86321663090740),(116,1144046260170244201),(117,117107988668468),(118,5756068780064155664437),(119,1085495064686297128),(120,1148548761762906278),(121,140204712960207),(122,140204645081212),(123,138548666662965),(124,140204713083053),(125,17114325164),(127,2535563666717071398193865270067231),(128,5111761501465224981105808101122088),(129,1044962122311188520),(133,138552693456989),(134,117108659953811),(135,72845750562080487002808360),(136,77077101647232625978974365),(137,83564897206296),(138,132504641134632),(139,1040411787265081384),(140,4685981958661636603974),(142,684615868676177944),(143,972894630654926900),(145,138552828133500),(147,37783433377475084505653318),(148,671110017394835484),(149,1080981019094589574),(150,954847239816773705),(151,17047404663),(153,20937612818534210775861838628795260994),(163,8523538517),(164,138554573168781),(165,140203907317935),(166,5704802357),(168,73752444949314405024374917),(169,140204712960222),(170,4612154448320548741165),(172,68726725320795),(173,95118829191208),(174,95118829854760),(175,125905692565544),(176,90718635196456),(177,12684001320),(178,125905155432488),(179,628946083992607151606876151856),(180,15503605800),(181,604183958513249633632395526277),(182,16107044936),(183,88859885128365020432351272),(184,572014334193311791),(185,140754603090108),(186,1035950523265114279),(188,140202094755926),(189,684615318920396824),(190,802222928558244474498472001585),(191,1324083581899038726),(192,11745419304),(193,8522967784083983884328),(194,131954818285649),(195,11208286248),(196,15503515688),(197,140202431152343),(198,5839167508),(199,11879686184),(200,11879702568),(201,1040401339219894312),(202,17113866280),(203,8560320671284064198696),(204,1148557009375387855),(206,11879456808),(207,116558702551133),(208,16174686248),(209,633902075796026796262208872488),(210,69826907693087),(211,5111761501465224958596606862622853),(212,792724804889280552),(213,1044931881714614312),(214,132506789388328),(215,1044931881714384936),(216,1044931881580167208),(217,1302580),(218,314468810017930061362114166815),(219,1769972931565568044),(220,1148544912935034920),(221,128108608659496),(222,140203907678439),(223,140203907670056),(224,127008962560040),(225,127556838809640),(226,12483674284),(228,1044962122311213191),(229,563007134804353069),(230,128108474212392),(231,131951194325124),(232,69825163026505),(233,1044962122311327879),(234,572017632124198943),(235,8322211925),(236,12751790120),(237,131956026753228),(239,132506789404712),(240,131953408917636),(241,1135028616763678876),(242,128108608430120),(244,8486475169637701583038),(245,9298239994718531485820),(246,7932757550916841308200),(247,572014334193623113),(248,139651399426153),(249,7969952819826344042629),(250,87421375184920),(251,8486475169637701582982),(252,596752993362621062023832731781),(253,4686036006804832821277),(254,65289926931163701987573863),(256,1876020),(257,1080950232232017972),(259,116558500888604),(260,32039153918680209994088487),(261,131948576833609),(262,8523364120095532040232),(263,42207857218949957509723531928688804041),(264,134705074340055),(266,1044926384089137192),(267,17114169384),(268,1085494515601571880),(269,2089107),(270,140753663148220),(271,172884213733463819398723349341585698930732),(272,563017031415980092),(273,46733808017437),(274,69521425950597087591858310),(275,5192928284126082179285586141585532),(276,15436791927),(278,1144000075715551317),(279,1466420),(280,77077913376036608451936413),(281,12013690932),(285,1359924),(288,62129789829193),(290,37782326446705681499455508),(291,7342335626572550955046),(292,1139542661952872654),(293,103365100077108),(294,1098981675118133300),(295,1130472233731792925),(296,1098976176620339252),(298,2150183033198864486649485104529412),(307,117111478493317),(309,38388006931717495716503634),(310,12684861492),(311,12752232635),(312,1148545463832322223),(313,140203907596340),(314,9445881502405955821775),(315,72846340893926240267346056),(316,7895895583015924473885),(323,1080990364607520792),(325,12685000861),(326,6571810230749138825169523169632326),(329,12684992564),(330,7822104104223587426328),(331,4685981958661636489263),(332,77380587633871624093409445),(336,139100905906228),(337,1098981675117879348),(338,9371909846636598116477),(339,1135011021691519029),(344,14966300701),(345,6107602975),(346,21103786607845476321387120990857265218),(352,486445391383535689),(354,9335133495515099644110),(355,1080933736537448515),(361,314468809206228281723432828957),(363,125906698272808),(364,562996686222499860),(365,572019281996005463),(369,17114833103),(371,16980549684),(377,117110606028852),(378,16443416628),(380,16443547700),(382,134153036398644),(383,2089012),(384,122106119953543011462660140),(385,68726724976693),(396,77380661434356521609183406),(398,16979886132),(400,16040575151),(403,1144040762612105321),(405,1144053407936053374),(406,1004359347591594057),(407,12027664488512367419398),(408,17114833118),(411,9445872513899338244253),(416,896314743211597958),(420,1035945575865442438),(426,117658012532764),(428,968391031362986036),(430,9371846795141497995389),(432,1044962118284075095),(449,4612235521360380002349),(450,954848892909838389),(454,563005484463366196),(462,1135033563357347945),(463,1135033565236396137),(470,1080985420899664029),(471,4353927054535982473254),(474,1144052852273684565),(475,1135039062928752745),(476,1148536116775346377),(477,572024230469492830),(479,12751806599),(487,64080447601127274584899666),(493,8389238801),(496,4169432575156343152648),(497,62128245694481),(509,287234129043011769866463117318),(511,1035937875927834652),(523,50583239688212),(524,5704884297),(526,139103657705574),(528,77380144830927622167199917),(529,1031445275377049801),(535,9445881522748330311893),(537,8389238857),(541,1035937875659399192),(562,9371918885175290282142),(563,563012082741321796),(570,1144046262788145343),(572,77380624486820780614983845),(581,72544330867513709645332678),(602,279808000370424893023302664236),(606,572019281996046430),(611,140204713058493),(615,10537345054),(629,15436906723),(637,1458348),(643,1062977070777794724),(646,1071984270166614182),(654,5172633489378938963554257136500870),(664,572019281996062790),(667,968391028141875336),(669,4169428079254102941764),(695,563012081935900745),(700,140203706269886),(714,307042076661112988414421516332),(747,1859774),(750,1080995317645164718),(761,2089126),(771,68726725247036),(772,7969898772232433369169),(773,9335043411426850447508),(776,122060220833945),(779,1080985420631228560),(783,1022438075987951764),(799,1425580),(836,10267901980),(837,131956832010345),(841,138553297854620),(863,981902929958609095),(868,139652339318876),(872,563017031214342189),(874,140754603163870),(882,3350823),(883,14352044320389790793794),(885,32038674249289998237229062),(886,1819512527466643500),(888,116558433779765),(889,3350833),(898,3252549),(899,122060220833993),(901,3252551),(902,3318087),(903,131956832239721),(904,14942340130748496445506),(905,1144046262788145329),(906,14610298737421724516418),(916,1458335),(924,963850593599782998),(929,572019281995948105),(946,117657945423925),(954,109414159106183),(962,15053034108739421585474),(991,1035908187637710950),(993,69827377405981),(998,68725651431484),(1003,69826571919377),(1031,727944410248868925175312482310),(1034,1892524),(1066,684616420914790424),(1070,126459139653737),(1072,118207835963539),(1086,85772174852112),(1098,5704908829),(1105,4685981958661636603942),(1113,17114120351),(1115,17114218655),(1119,5172564151737207253092909745405990),(1122,968384434159108228),(1125,17114833134),(1129,572025879736934462),(1130,8486470664937689784454),(1131,69827377872983),(1133,69521425950599287018160262),(1138,5192928280801130306443337251930246),(1140,4612208486567402504212),(1145,1035953268822188056),(1152,1556627),(1154,1139529467276009619),(1160,7969952819276588228755),(1161,1080989265095893016),(1169,1728678),(1175,15053020596840490975298),(1181,1040457422299799716),(1188,11990861078954968186946),(1190,563000536660934676),(1191,1139531116677685405),(1200,15235268774),(1201,69824827531334),(1204,7584055369),(1208,7584071697),(1220,6174613521),(1222,508963937397030980),(1223,563015381611675733),(1226,9445818464106941358256),(1228,1148548759614873695),(1232,12483657775),(1236,6308929565),(1238,1826908),(1242,1148555359906676895),(1243,572025879736918108),(1249,2007230),(1251,7584071753),(1252,16980091054),(1253,20605326119329653072614739004164243522),(1254,118761685827731),(1256,37783433390990833404936269),(1258,4353927054535982620710),(1260,140200283308198),(1262,314470321470415540720478142508),(1263,572025879065714761),(1268,8389378077),(1277,127006345150639),(1279,463926292795432998),(1280,69827377725500),(1283,69827377741886),(1291,8855473099851636269140),(1293,562996688168656921),(1294,51682885672982),(1296,572025879736934494),(1303,15503605895),(1304,35667370430758768689618982),(1321,140203907596460),(1323,2089138),(1324,1153061708312854694),(1327,1360031),(1334,9298185943824139460677),(1335,463922444504809545),(1339,1144039663100477545),(1340,1026930676807311390),(1341,131956697792617),(1342,1026937276695650388),(1353,4612172464368527310884),(1354,7583998029),(1361,15053052129185043718210),(1372,140204712845471),(1384,1564844),(1386,140204511707358),(1387,68725181661204),(1389,563013731270230075),(1400,563013731270139949),(1403,4353900032388327940143),(1419,4353900032388327727111),(1420,9003002018100078477460),(1425,127008023158985),(1427,69827377479711),(1435,68724375920657),(1440,8389378133),(1446,972895731106521223),(1451,770125),(1456,139652339318879),(1461,8523579423),(1464,14610393321811133169730),(1465,4612194982366664065072),(1469,6308831249),(1477,35062833733974060490694733),(1487,468414497984552977),(1489,109961431023644),(1493,88859848099756237056704551),(1499,1076477972109123721),(1505,77380661380308926490812592),(1511,1067422938259316784),(1512,69827377668127),(1515,7584055313),(1517,1728702),(1519,69827377225757),(1523,14965973021),(1528,68727060635677),(1531,118761685950662),(1534,508967238012313648),(1541,454914145604149268),(1545,9003002018649834406021),(1559,122060287959187),(1561,9371648620261259255829),(1568,118761685926095),(1569,17047535735),(1570,9002984002601856114836),(1572,140204712960191),(1574,1139528917520589001),(1576,138003609223383),(1590,990909029500002437),(1595,1360019),(1602,963883583378350217),(1623,16443228326),(1633,508967238012370989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8ae2e682750c05 0x16042cc82c110c9 0x2140b942359076 0x26542e782630473) (w 0x116c0c5822b007a 0x3f420681230342 0x684210863e8457 0x130c33986d48487)) (q (w 0x90a129c40d0246 0x94c01e89950b9e 0x8ae11581a11786 0x18a4149815b0499) (w 0x132456a8a530422 0x173c11c42118b9a 0x2e7c3ab83ed0c02 0x684108803d046a))) (q (q (w 0x48c0c5883b10de 0x29b422d8263081a 0x8ac29781ad01be 0x36607e840d01b2) (w 0x8462e7818114b1 0x8ae1cf800d0739 0xb720a5c2a70295 0x52c07d81c504de)) (q (w 0xf207dc1a1027e 0x2f0c1138421019a 0x88a01ec1a101be 0x7740d881ad14da) (w 0xf43cc82bf05ba 0x7201ec1a1027e 0xf601e80790436 0x68410c806b0419)))) (q (q (q (w 0x27340ba8c2e819b 0x1e40828061003a 0x68c055406180d6 0x4fc0c089c90c7e) (w 0x2b4416782988157 0x9740d486290c46 0xd2c03080ab04b6 0x334030c1a10022)) (q (w 0x130c162842e8157 0x33607981530492 0x3e632580f9042d 0x72082c2bf0141) (w 0x4e00c80170026 0xb7417e815b15a1 0x6a200bc1a102c6 0x1e40294019877e))) (q (q (w 0x574067406b80d6 0x8dc0354079842a 0x54e0ad82fc819f 0x18bc1e287750449) (w 0xb2c22289b50892 0x82c41a4175899a 0x8560c3823a8347 0x54e17382a102a5)) (q (w 0x7e05c840f003d 0x4a05ccc510d55 0x1ac40cc818b0182 0x4a6094824a8183) (w 0x232c15f83210bb9 0x128428e418b85c6 0x6c40a1875716f6 0x9640ae818f0c52))))) (q (q (q (q (w 0x2f6c029806b042e 0x62c15f81950436 0x62c41d4223804a 0x11f45eb42238446) (w 0x89e3cb873d044b 0x89a11ac0c305b1 0x9411a813f0286 0x8e609c877c844f)) (q (w 0x29a111c2270445 0x1acc33682e3053a 0xfc0a240a7857e 0xf741318779014e) (w 0xfe13187770242 0x48605381350f69 0x1df4113cbe70661 0x18a40ba42438f6a))) (q (q (w 0x48412141758e52 0x1e2201fc2ff007e 0xcc405384a11352 0x116c0ba803f1076) (w 0x50439d403f8446 0x1ddc3ad8bd70243 0xbfc11a847d04c6 0x5ca01fc03f0446)) (q (w 0x1ad40b94175898e 0x3d401e80fa8447 0x1ad40128223098e 0x1e40d8403d807e) (w 0x128447240f5842e 0x1ad415f81951682 0x1de201ec03d007e 0x36207dc6b502ea)))) (q (q (q (w 0x3ec13186b50182 0x5cc108828a8183 0x36635a875b057e 0x2d0425082bf0171) (w 0xf422d80c10d6a 0x16c1f0403d807e 0x3ec11a80d8807f 0xa0c4d688be80b7)) (q (w 0x212c3c5810b02ee 0x62c15f813f04ba 0xf441688430a7e 0x1daa05cc03d0de2) (w 0xa2c0858263025a 0xafc0b98211098e 0xf441680b90d6a 0x22543c6403d85fe))) (q (q (w 0x215c1ee8765027e 0xf43458023105e 0x53c03581b08173 0x30c14182450436) (w 0x68409f847d07fe 0x306011852f03ae 0x8c06080bf0875 0xf405c85e302f2)) (q (w 0x2d5c1fe80c48173 0x12c02883cf02de 0x202c42281390f52 0x1bc4416853f064a) (w 0xf405c8843107e 0x16c446580b08097 0x5dc42789d50132 0x8bc0b1825b05ae)))))) (q (q (q (q (q (w 0x215c428882f0046 0xf4114868b0046 0xbe400b40518096 0x1ad40bc802310ba) (w 0x12c01e80510bc6 0x5dc4ff8840802f 0x8bc0b1825b05ae 0x5c4168843107e)) (q (w 0x23a200bc04b007a 0x7fc0d7403d88fa 0x312418c86a90322 0x1cea025c6b30cda) (w 0x4a028c779044a 0x19b40798043066e 0x73428140438d66 0x1e40c7809c8133))) (q (q (w 0x86c228806f042e 0x27644d0406f8106 0x141c0bb820902be 0x12d42c085170a2a) (w 0x18641fc8097009e 0x9f414082f10c2a 0x11f401e841715ae 0x14201ec6390cae)) (q (w 0x10c131816d0282 0x10e0e6806f0696 0x2ae402580810289 0x1de2027c1cd00de) (w 0x98c028c75b046a 0x7340378043009e 0x232c02f4043802e 0x31040c084a10bba)))) (q (q (q (w 0x11445ed825d0016 0x2e15f8017027e 0x160c549823f0c0d 0x1dbc3bc804f88fa) (w 0x17e053870f04c6 0x98c3ad822700a1 0x10c005805f00a3 0x2e00b834b02da)) (q (w 0x48c08080b30079 0x86c0ca804b00a6 0xd2c0b6814d0106 0x2c011885110a6) (w 0x8c3b28017039a 0x2f9c051403d8016 0x29c028813f0662 0xf4427804f0246))) (q (q (w 0xd2c0b6800b0046 0x63c10b403d802e 0x1efc021c1650362 0x12e041821b032a) (w 0x214402580bf050d 0xf429785390e1e 0x2c00b834b02da 0x10c029400b85fe)) (q (w 0x734041821b032a 0xf600b800b0de2 0x102021c6b300f5 0x10c425804b8b06) (w 0xd2c0b6813f0f16 0xf44208843002e 0xbfc00586f10016 0x20c10d80f48017))))) (q (q (q (q (w 0xf60d080df00b6 0x20c0d881dd042d 0x5a021c1a101be 0xf6131800b007a) (w 0x5cc13180430ed5 0x2c35a8017007a 0x2e00b800b013e 0x74c0c4820d0149)) (q (w 0x1da200bc1bb09d2 0x21a01ec7770a9a 0x2a021c07100fa 0xc2027c261020a) (w 0x22dc31488b30c5e 0x1a6413288548063 0x13e02782fe80a3 0x2b6a02dc43301fd))) (q (q (w 0x14dc462405f84fa 0x1a403a81ce80df 0x1c622781e880d3 0x20c133806f088d) (w 0x4a037c44d0802 0x66401a8075891e 0x100446d40358066 0x15e203cc04f032a)) (q (w 0x100403c844b078a 0x13c383804f057e 0x21e0b281b080f3 0x1dba04ec07d039a) (w 0x8dc08b404b8096 0x624225825f0686 0x2c641d68144813f 0x6a40348029005a)))) (q (q (q (w 0x1754063818f02ba 0xc4657862d0ba6 0x5a404f8c7701e2 0x1e40c48401057e) (w 0x1afa014c04f0c22 0x7cc08888c51222 0x3da018c3b9089a 0x13c3088029006a)) (q (w 0x36412786d4806b 0xd4131863b0d6a 0x9cc02786110052 0xd613080298052) (w 0xa4027861100a1 0x9943b44051806a 0x1ddc5f8875a80d3 0x1443088273002a))) (q (q (w 0xa4132804f006a 0x13c383861100d2 0x33401340158052 0x19b401984950d66) (w 0x38400d40278802 0xa607c804e8037 0x1de415f810500e1 0xa602782630052)) (q (w 0xa2019c0a100e1 0x52014c2ff0696 0xafc01987770012 0xce131834b009e) (w 0x14a01ac9c31631 0x4ac01a40519202 0x6fc46a4035875a 0x98c4f480d880d3))))))) (q (q (q (q (q (q (w 0x13c019819500d2 0xa41a580150942 0x113c0718c448053 0xbfa019c2f50802) (w 0xa617f82610052 0x1c63bc8c4d0ed1 0x1e606f808304ed 0x113c013806f1075)) (q (w 0x130c009804f00e2 0x9e01480150992 0x5409f82b10f11 0x99c02940718052) (w 0x3c03880830a6e 0xdb2029c04f089e 0x113421181cd03c6 0x1443ad807d0096))) (q (q (w 0x19e40ca82bf006a 0x14c3b4830702da 0x130c0098029004e 0x9e02780150992) (w 0x113c007807900d1 0x13242618013009e 0xc40a24035802a 0xfa413b83630102)) (q (w 0x1da406f844d060e 0x13340278027006a 0x5426484c30026 0x2fda013c2610052) (w 0xd64183811f118a 0x9c0198769089a 0x13242618013009e 0xbfc1318029002a)))) (q (q (q (w 0x12cc09a87a8802b 0x271c270847d109a 0x5c3d6402787ba 0x2dc4385809b05ee) (w 0x143c21887a908f6 0xa625984af07ba 0x23a018c22d1099 0xbdc298803f0652)) (q (w 0x2ff466189cb0426 0x1bcc00f85b3052e 0x106423f892f0f22 0x2eac4ea403387ba) (w 0x1e142ca86e50a62 0x5c41208cc30906 0x59c4218a170f16 0x138401884af0066))) (q (q (w 0x310c10583dd138e 0x128401d88da8067 0x30c4d481d107f6 0x2124440879708fe) (w 0x54105840706fa 0x67c27040358c76 0x5401a83dd0066 0xc4270403588ba)) (q (w 0x62452f403b802a 0x13841058029007f 0xd41ee803b138e 0x302c00b88628077) (w 0x21243cb847f0186 0xd609f80350076 0x1d743bc894f0eb5 0x1384259847d08fe))))) (q (q (q (q (w 0x1dec3bb83dd138e 0x1c00a80350ed6 0x16cc01789ca806b 0x12cc22f84a10f5e) (w 0x7c4e3847b08fa 0x7e1ee84e1125e 0x14b2017c4b3099d 0x248c316844b0792)) (q (w 0xee19f818904b6 0x12cc025c1350eb9 0x5409f877b138e 0x12cc09887b280a7) (w 0x612034c0151102 0x1e626f8071827a 0x14c034c77700d2 0x2204018896880a7))) (q (q (w 0xec0194081802a 0x271c270845f033e 0x23e003801507ba 0x2dac0c281370f65) (w 0x1ddc3cb847f09c2 0x204047809b9092 0xd601a801300a6 0x12cc41d894f0f4d)) (q (w 0x20f427084df08fa 0x14e0ed8071002a 0x137c25981390f4d 0x1e9a038c015107a) (w 0x20f4259808f826e 0x12f415a409f802a 0x28c01d88328147 0x14c0388185013e)))) (q (q (q (w 0x20f441c88350862 0x4dc3a54053802a 0x14c06d8bd70152 0x20b441e88390ed2) (w 0x98c00a8007006a 0x5409f877a806b 0x12bc014801e80a7 0x7e1ee84e1138e)) (q (w 0x7a014c2bd03b1 0x12cc02580070272 0x7e02989c70346 0x1c7c00f80270919) (w 0x12bc25281a30dce 0xf7402989c709c2 0x46c01a8387002a 0x7e1318069000e))) (q (q (w 0x1e400a802f1079 0x7e00f82630ed2 0x138423f803f0ef9 0x9e4e383dd0966) (w 0xcc013803f0f51 0x138425284b3033e 0x1c00a83dd138e 0x98c00f80810136)) (q (w 0x12cc0478184804f 0x36c3b489a909c2 0x20b441e82630f12 0x7e00a801f004e) (w 0x3bc013cc7700d5 0x12a019c1df0312 0xbe02984b3005e 0x137c1ef813f0241)))))) (q (q (q (q (q (w 0x1da2017c263005e 0xbe0178263027e 0x8d444186b70155 0x178c00a877b0f36) (w 0x11fc11c875a806b 0x1cfa029c4b309c2 0x1a625981390286 0x1a43ae813b0e75)) (q (w 0xd4259805307be 0x1d6a01ac01f005e 0x137c4d483df10fa 0xd6131802f006a) (w 0x213425981390f51 0xd43788063002a 0x8d4008883a806b 0xbc01a882d0f12))) (q (q (w 0x7e00a801f0bc6 0x2722017c15f0361 0x5c53b40358302 0x14e00a83270ef6) (w 0x14fc53c80170f5d 0xac0d540638f4e 0x7640d081890432 0x1a602a803d0876)) (q (w 0x98c00f852f027e 0x1a2c00b8a7a80e3 0x5435b806080f3 0x1ca406781b080c3) (w 0xa0c1228063029e 0x30c030839d17be 0x7c429783ff08fe 0x18603c81a1002a)))) (q (q (q (w 0x1840c480270431 0x14c03480790342 0x98c00f80710a5e 0x210c00b86f0804f) (w 0x9c4168a7d0a7e 0x13ac0564017803e 0x310462684230026 0x100403380ed03ee)) (q (w 0x7e1da884c8027 0x182c6098b230025 0x4e3258401089a 0x65a013c1090249) (w 0x149c19f801d0e26 0x62408181d318ee 0x1860dd805389d2 0xd612e803505b9))) (q (q (w 0xcd40fc4063857a 0x7cc03e830f06fa 0x1a60b281a680cf 0xba038c65b03f9) (w 0xcd4087402f839a 0x78203cc45107ce 0xaec0c889fb013a 0x79427481c9016e)) (q (w 0x10c03240818312 0x10e34c8169046e 0x13a40c481bb0a4d 0x77c4b08102811f) (w 0xa041c1409b8312 0x198c46b81a513ba 0x16d44a4409f8c82 0x28e2f885ef051a))))) (q (q (q (q (w 0x70c00dc0d10035 0x52405e40a7820e 0x434014801c8153 0x128c25481328053) (w 0x1da4006876e8157 0x5dc123808c815b 0x1ca4065825d0942 0x282046c5b3057a)) (q (w 0x1dc4058c26300aa 0x69402b40b784c6 0x1dcc046875d0fae 0x1d0c14b876d0b66) (w 0x1dec1ee8655016e 0xd2c131803d0eee 0x107443740b984c2 0x2de13080b6817b))) (q (q (w 0x2bdc0be81cb0601 0x1c4405182550e0a 0x861a980210e2a 0x1464022819b0dd5) (w 0x184c04a85b715e2 0x49c02f85eb0be2 0xd4c01084810b12 0x2dc06e83250a76)) (q (w 0xf7432c817b0ade 0xf43bb87730eda 0x542068263000e 0xd2c31d80b9009e) (w 0x14541048516807b 0x17e0bc885a808b 0xac0e9862d145d 0x77c0d080ef0356)))) (q (q (q (w 0x54428402b8312 0x6241b0409590e2 0x6f4015885a8147 0x2b4401a40b783be) (w 0x1dc4015876c806b 0x143205cc03d04c6 0x86412b809b176e 0x6840ef818900aa)) (q (w 0xf413187710862 0xb4a04dc0b90696 0x27240d2875b03ce 0x18c16e875d053a) (w 0x1c3bc86b700aa 0x1dec04d86570ee6 0x98c0d0876d002a 0xab402d4063807a))) (q (q (w 0x4d43ae81a5164e 0x1dcc00387c30eb6 0x195c13180150ef6 0x98c3b680630136) (w 0x1de435b803480b7 0x98c0d0805b038e 0x13940aa4035807a 0x6c4016807280c7)) (q (w 0x18c3b781ad02ca 0x1540ec80b5003a 0xf40d080350502 0x543bd809b0a7e) (w 0x16c0e382630eda 0x26c29f81ef005b 0x1aa42d88a30806b 0x96412e862902ee)))))))) (q (q (q (q (q (q (q (w 0xd43bd86b500aa 0x14fc0168657007a 0x181a016c2630136 0xf54240834f0722) (w 0xf624a8074806b 0x16c430c832d0d59 0x16e1928a310a32 0x752016c2610059)) (q (w 0x2e2c2f540738966 0x213a03ac63b0b0a 0x220204dc867002a 0x71205cc857002a) (w 0x79402189d904e2 0x24140f640bf8312 0x10042268151169a 0x13c19540c18c96))) (q (q (w 0x203c2de832e8187 0x1b7c376870d008a 0x8ac1db4045836e 0x20bc00a883c818b) (w 0x3360af893a818f 0xeea067c04f1099 0x274436882c7036a 0x178c2d9853911a6)) (q (w 0x1d6a068c6630c76 0x98c00a877b0f86 0x88410f40d9826a 0x1dc503858d0556) (w 0xac3b888f300c6 0x198c3b980070c76 0x543bd875d0966 0x98c3b4800d015a)))) (q (q (q (w 0x3641318777005a 0x1dec06c875d052a 0x7d2031c263002a 0x218203bc2630506) (w 0x2c5c04880d5004e 0x504022801d0e76 0x139450382ad022a 0x1dcc015877111e6)) (q (w 0x19c00680ad0caa 0x12cc0168769089a 0x1db400a877b0eba 0x9f4140807704c6) (w 0x9e13182830eb6 0x1db403182830225 0x9c3b58bd104c6 0x1db400a877b00c6))) (q (q (w 0x42013c2630eee 0x9c3bc802d002a 0x232013c2630eda 0x195401f8771050e) (w 0x98c3b680150ef6 0x83a015c0270bc6 0x1dbc3b881cd09d2 0x178c3b981fb01a2)) (q (w 0xb43b4844d004e 0x12cc4d4876b0802 0x543bd802b0eba 0xfe131876d0eb6) (w 0x11340098c410079 0xfc3bc84010ed2 0x1d7425989a90ed6 0x1d6c00a877b0056))))) (q (q (q (q (w 0x4e01682630eda 0x540f2805300c9 0x30415a876a807b 0x1c2728a210ef2) (w 0x543bd87690ee6 0x8145e7403f8eda 0xc440b2809d0a0e 0xa1c01f876f039a)) (q (w 0x1f4259803d0ee2 0x1d7402a81d900a2 0x9c2f180130056 0x1da43b680150ef6) (w 0x9aa009c02d04c6 0x102013c02307ee 0xf2c3ad86050b02 0xae0b9811d0462))) (q (q (w 0x25c26b85b11331 0x2bc24083d900ea 0x119c27a815902ae 0xb431d84e50b06) (w 0xf613180550ee6 0xa403e80e700d1 0x50439d83e30eba 0xfe0eb817a8053)) (q (w 0x98c02a80a111e5 0x1dac0a3877a808b 0x1da4022800d009e 0x1161318013005a) (w 0x37c02180a30ef5 0x114011876b001a 0xb413187690026 0x11cc04f804a8087)))) (q (q (q (w 0x1f0c50080050eb6 0xfc00384ab0cc6 0xb4011876b015a 0x4c32c863b008a) (w 0x12e13180430ee2 0x68406f86b50055 0x8c3b5800d007e 0x11401682630ed2)) (q (w 0xff410f400d8026 0x1411e827d0c36 0x1dec25586630096 0x1dc42728155001a) (w 0x8c3b580ad0086 0x1c016863b008a 0x98c01f86590ee6 0x33405f40058026))) (q (q (w 0xa1c4898081009e 0x14131802d0ed2 0x16042eb8098801b 0xc3402a875b0082) (w 0x1dbc327802d0ed2 0x374064877b007a 0x1ddc01f80b10ee2 0x34011876b000a)) (q (w 0xa2015c2630026 0x1dbc18681cd0cf2 0x374064877b007a 0x1ddc01f80b10ee2) (w 0x34011876b000a 0xb413187690026 0x72002c2610056 0x122c0d4834302ba)))))) (q (q (q (q (q (w 0x18b423a806b031e 0x96c12e8c77102a 0x540c4806d0076 0xcc002400d800a) (w 0xa604180648027 0xae00d820d020d 0xb603f819d0361 0x4fc0a184ad0125)) (q (w 0x1e6a019c0050d12 0x4fc002403b8372 0x62452f86c8807b 0xf401d84850372) (w 0xa201dc431000a 0x6e444140298002 0x14218808b0076 0x216c030800c8077))) (q (q (w 0x3601d8105016e 0xee00684ab0325 0x2d8400989c710ad 0x1a64417818914be) (w 0xaa006c03b001a 0x14006844f001e 0x60a006c0050052 0x3212009c04f025e)) (q (w 0x70404780ef0b92 0x14bc0c48a7701d2 0x19407780808053 0x62429780290106) (w 0x13c426885b0046 0x4a014c005001a 0x4e00680290956 0x2f440c680471439)))) (q (q (q (w 0xf402c40298956 0x20fc0c48a5f16c2 0x4e006804f0026 0x34009806d002d) (w 0x6c083400d800a 0x20c22980a68027 0x1e4459b87508057 0x6b4418403b9066)) (q (w 0x5dc0ee805b0362 0x6842f9863f00f6 0xafc10e821b00d6 0xec01fc6b5000a) (w 0x3409f814b0286 0x2ac433403b800a 0xd43e681ad14de 0xd742428283005a))) (q (q (w 0x1407e80070f36 0x21c441e83250bc6 0xec01b813f001a 0x34114808b081a) (w 0xc5c0b5402d800a 0x63c0ae81b10ad2 0x295c10b85d70c46 0xafc00d806b003a)) (q (w 0x1400681950436 0x26342198020806b 0xc942b783dd01ba 0xd4438883d1102) (w 0x3f4003802d0346 0x14206800d0452 0x1ac043801c8043 0xc9c0d081950436))))) (q (q (q (q (w 0x84297885d0d16 0x7aa010c005001a 0x60409c8143007e 0xe7405e88830be6) (w 0x22c00682290042 0xd243044021800a 0x31b4237869309c2 0x65410d801d061e)) (q (w 0x114c041813f001a 0x4fc04582a5000a 0xb600280210272 0x50c01580df03d5) (w 0x22c0108139005a 0x187c0544021800a 0xae0b283170072 0x2bdc181815501fd))) (q (q (w 0x26c2728b730b06 0x26241ed846f0056 0x4c43d5813d0e9e 0x6c42980fd000e) (w 0x86c03581950e72 0x31c1ee85e310b6 0x17c29c8229000a 0x19e40068021012a)) (q (w 0x6c13c878c8037 0x6e0108005018e 0x6c42c80090661 0x8402f885b018e) (w 0xd2430b83648013 0x6c17186928037 0x4fc1878c6d0286 0x1ac2f1800908a6)))) (q (q (q (w 0x65410d805f0e72 0x34002802110b6 0x20cc3e180328013 0x4e4002401b801a) (w 0x277c3e18ba28043 0x4a00dc0050036 0xb6c0b68013822a 0x20c09f89e90f22)) (q (w 0x12ac00d834b08a6 0x6e0028009001a 0x20ec22980830025 0x12ac16d887f03de) (w 0x22c00d80bd018a 0x4e004800d000a 0x1400487c306a9 0x2dec05d401b8026))) (q (q (w 0x1a64417802116c2 0xae00280130012 0x4409c8b610195 0xd2c000884f0a66) (w 0x214400d88590056 0x1400486990026 0x2244264001801a 0x1e6c14182448013)) (q (w 0x6c409f814f1866 0x14bc440801f0342 0x8c0eb804d0106 0x213406188710012) (w 0x1400680010016 0x210c01489628013 0x6e29f81ee8027 0x24000800d0025))))))) (q (q (q (q (q (w 0x43e182068027 0x12ac0138009000a 0x42009c0130012 0x2f425582db0036) (w 0x2c00480130246 0x1eaa004c00d0002 0x1442d8bd10272 0x24000883f0016)) (q (w 0x2dec0014013801a 0xe00280110286 0x1240bf86e51545 0x228c03980570cd2) (w 0x16cc4b883bb0232 0x1eac5b081a50006 0x1407e80070042 0x214c005885b0452))) (q (q (w 0x24091800d10a2 0x42001c0130002 0x48c001853f0a72 0x2c00488510026) (w 0x12000c00d0002 0xb5423c40038d12 0x6041a0863f04b2 0x1e407781b108ca)) (q (w 0x41c09c81a101be 0x1c43c840078106 0x26a403888428013 0x1c0b684b30012) (w 0x1bc0418107070a 0x340008015007a 0x2f5a004c34b000a 0xc3d4873f08fe)))) (q (q (q (w 0xe14003816d0012 0x1bc0a18139020e 0x3400a834b0106 0xe000803d000a) (w 0x5c004c00f11a9 0x3400280030017 0x45400340038002 0x1d645eb80b8800f)) (q (w 0x1bc0a180070062 0x10c401e8005001a 0x2c00080150006 0xe000800d000a) (w 0xc2278451002d 0xba001c0050002 0x1c3c0c0863f031e 0x11440418007014a))) (q (q (w 0x40028015001a 0x22001c0030a5e 0x140018017089e 0x61308001001a) (w 0x35c12840038402 0x92002c0010466 0x9b409440078002 0x26000819f090a)) (q (w 0x92a005c00104a1 0x4075400d8002 0x4600082f4801f 0xbf2009c001045d) (w 0x404240158002 0x6e000831c802f 0xe32010c0010545 0x417940258002))))) (q (q (q (q (w 0xa600082fe804f 0x172015c0010475 0x4069402d8002 0xc600081b2805f) (w 0x80a019c00104d9 0x407240358002 0xee00081608073 0x54a01ec00102b5)) (q (w 0x410a403f8002 0x600081628083 0x286a01cc0390039 0x8400e4043875e) (w 0x2a010c011004e 0x2e008800f0076 0x4c02080010041 0x4c01f84fa801f))) (q (q (w 0x9e007884b0043 0xf401d80b50039 0x245b5403b8082 0x1ea2004c0410076) (w 0x9c00780090062 0x4c02a82588013 0x24007c00704ca 0x342f180348013)) (q (w 0xcc020803b005a 0x1eb44db87b4804f 0x42c016800316d6 0xe2013c40d004e) (w 0xec006802f805e 0x1ed2019c0330082 0x2dac00187ad004a 0x103401380330216)))) (q (q (q (w 0x3c00480310042 0x862a180228013 0x61c0c882bb0031 0x54002801d002e) (w 0x33c01b80110016 0x10a002c0090026 0xa1413f8095096a 0x5dc0c4879b0566)) (q (w 0x2a542c1894d131e 0x7c059802b005e 0x1edc00d800d1106 0xc4020803b0002) (w 0x219c41485430042 0x1c3bd8005081a 0x220a000c0030012 0xb401d801b004a))) (q (w 0x2400288670002 0x780290006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2435 48)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),(R u121 Z2093 121),Z2909⟩,⟨⟨Z186,Z4164,Z186,Z186⟩,Z1518,(R u48 Z2343 48),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u80 Z602 80),Z1734,Z2586,Z3613⟩,⟨(R u91 Z967 91),(R u101 Z1898 101),Z2753,Z3943⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1224,Z2160,(R u121 Z2933 121)⟩,⟨(R u80 Z399 80),Z1544,Z2382,(R (R Z3235 u64 64) u191 191)⟩,⟨Z724,Z1770,Z2630,Z3752⟩,⟨Z1018,(R u101 Z1939 101),Z2795,Z3964⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u28 Z1302 28),Z2201,(R u57 Z2953 57)⟩,⟨Z477,(R u96 Z1587 96),Z2408,Z3321⟩,⟨(R u96 (R u80 Z817 80) 96),Z1809,(R u60 Z2656 60),Z3898⟩,⟨(R u85 Z1068 85),(R u101 Z1987 101),Z2827,Z3993⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,(R u60 (R u28 Z1409 28) 60),(R u101 Z2304 101),Z3105⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z3501⟩,⟨Z923,Z1859,Z2685,Z3922⟩,⟨(R u85 Z1111 85),Z2030,Z2858,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1189,(R u121 Z2106 121),(R u57 Z2916 57)⟩,⟨Z190,(R u96 Z1527 96),Z2348,Z3200⟩,⟨Z618,Z1750,Z2591,Z3644⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),Z2767,Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4101,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1228 96),Z2166,(R u121 Z2941 121)⟩,⟨(R u1 Z414 1),Z1553,(R u48 Z2387 48),(R Z3259 u123 123)⟩,⟨(R u80 Z754 80),Z1775,(R Z2644 u123 123),Z3816⟩,⟨(R Z1036 u92 92),Z1958,Z2799,Z3970⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1334,(R (R Z2221 u75 75) u123 123),(R u121 Z2977 121)⟩,⟨Z481,(R u91 Z1597 91),Z2425,Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R u60 Z2661 60),Z3905⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),Z2838,Z4003⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,(R u21 Z1452 21),(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨Z504,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3519⟩,⟨Z927,Z1868,(R Z2694 u124 124),Z3928⟩,⟨(R u21 Z1130 21),Z2049,Z2875,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1201,(R (R Z2138 u44 44) u170 170),(R u57 Z2922 57)⟩,⟨Z305,Z1536,Z2362,Z3207⟩,⟨Z651,Z1754,Z2600,Z3661⟩,⟨Z981,(R u37 Z1911 37),Z2773,Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1268 121),Z2170,(R (R u121 Z2945 121) u123 123)⟩,⟨(R Z455 u75 75),(R (R Z1576 u27 27) u32 32),(R u48 Z2391 48),Z3292⟩,⟨(R u80 Z804 80),Z1788,Z2648,Z3824⟩,⟨(R Z1041 u92 92),(R u37 Z1969 37),Z2806,Z3976⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4126,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1338 u92 92),Z2258,(R u121 Z2981 121)⟩,⟨Z489,(R u96 (R u80 Z1640 80) 96),(R Z2430 u112 112),Z3424⟩,⟨Z896,(R (R Z1842 u44 44) u164 164),Z2666,Z3911⟩,⟨(R u21 Z1083 21),(R u48 Z2019 48),Z2842,Z4013⟩⟩,⟨⟨⟨Z177,Z4153,Z177,Z177⟩,(R u85 Z1482 85),(R u48 Z2330 48),(R u121 Z3138 121)⟩,⟨Z510,Z1712,Z2560,Z3545⟩,⟨(R Z932 u81 81),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z3933⟩,⟨(R u21 Z1142 21),(R Z2059 u112 112),(R (R Z2885 u64 64) u184 184),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1217 96),Z2154,(R u57 Z2926 57)⟩,⟨Z343,(R u96 Z1540 96),Z2374,Z3211⟩,⟨(R Z669 u69 69),Z1760,(R Z2618 u179 179),Z3668⟩,⟨Z990,(R u101 Z1934 101),Z2791,Z3959⟩⟩,⟨⟨⟨Z87,Z4110,Z87,Z87⟩,(R u121 Z1280 121),(R (R Z2192 u44 44) u171 171),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z469,(R u96 Z1583 96),Z2398,(R (R Z3311 u112 112) u124 124)⟩,⟨(R u96 (R u80 Z809 80) 96),Z1799,(R u60 Z2652 60),Z3868⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),Z2814,Z3981⟩⟩,⟨⟨⟨Z152,Z4131,Z152,Z152⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R Z2274 u112 112) u124 124),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z496,(R u96 (R u80 Z1648 80) 96),(R (R u48 (R (R Z2457 u16 16) u44 44) 48) u176 176),Z3449⟩,⟨Z904,Z1853,Z2677,Z3917⟩,⟨(R u85 Z1104 85),(R u48 Z2025 48),Z2852,Z4021⟩⟩,⟨⟨⟨Z181,Z4159,Z181,Z181⟩,Z1496,Z2339,Z3158⟩,⟨Z525,Z1727,(R Z2567 u178 178),Z3604⟩,⟨Z942,(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101),Z3938⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),Z2899,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4048,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1180,(R u121 Z2096 121),Z2910⟩,⟨⟨Z187,Z4167,Z187,Z187⟩,Z1519,(R u48 Z2344 48),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u80 Z604 80),Z1735,Z2588,Z3632⟩,⟨Z968,(R u101 Z1901 101),Z2764,Z3944⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4096,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1225 96),Z2161,(R u121 Z2934 121)⟩,⟨Z402,Z1545,(R u48 Z2383 48),(R (R Z3236 u64 64) u191 191)⟩,⟨Z741,Z1771,Z2639,Z3756⟩,⟨Z1019,(R u101 Z1940 101),Z2796,Z3967⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1305,(R Z2217 u123 123),(R u57 Z2954 57)⟩,⟨Z478,(R u96 Z1588 96),Z2420,Z3322⟩,⟨(R u96 (R u80 Z820 80) 96),Z1811,(R u60 Z2658 60),Z3900⟩,⟨(R u85 Z1073 85),(R u101 Z1995 101),Z2829,Z3995⟩⟩,⟨⟨⟨Z160,Z4144,Z160,Z160⟩,(R u60 (R u28 Z1410 28) 60),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨Z501,(R u37 (R u1 Z1672 1) 37),Z2488,Z3505⟩,⟨Z924,Z1865,Z2686,Z3923⟩,⟨(R u85 Z1112 85),(R u48 Z2031 48),Z2859,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4081,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1194,(R u121 Z2109 121),(R u57 Z2917 57)⟩,⟨Z261,(R u96 Z1529 96),Z2349,Z3204⟩,⟨(R Z643 u5 5),Z1751,Z2592,Z3645⟩,⟨Z972,(R u37 Z1907 37),Z2768,Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1235,Z2167,(R u121 Z2942 121)⟩,⟨(R u65 Z437 65),Z1569,(R u48 Z2388 48),(R Z3260 u123 123)⟩,⟨(R u80 Z759 80),Z1782,(R Z2645 u123 123),Z3820⟩,⟨(R Z1037 u92 92),(R u37 Z1959 37),Z2802,Z3971⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1335 u92 92),(R (R Z2222 u75 75) u123 123),(R u121 Z2978 121)⟩,⟨Z484,(R u91 Z1598 91),Z2426,Z3390⟩,⟨(R u21 (R u1 Z847 1) 21),Z1818,(R u60 Z2662 60),Z3906⟩,⟨(R u21 Z1078 21),Z2011,Z2839,Z4005⟩⟩,⟨⟨⟨Z174,Z4149,Z174,Z174⟩,(R u21 Z1462 21),(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),(R Z2537 u81 81),Z3521⟩,⟨Z928,Z1869,(R Z2695 u124 124),Z3929⟩,⟨(R u21 Z1131 21),Z2050,(R (R Z2880 u64 64) u184 184),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1203 u32 32),(R (R Z2140 u44 44) u170 170),(R u57 Z2923 57)⟩,⟨(R Z323 u5 5),(R u96 Z1537 96),Z2365,Z3208⟩,⟨Z654,Z1755,Z2613,Z3663⟩,⟨(R u91 Z982 91),(R u37 Z1913 37),Z2777,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4107,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1271 121),Z2181,Z2946⟩,⟨Z459,(R (R Z1578 u27 27) u32 32),(R u48 Z2392 48),(R u96 Z3294 96)⟩,⟨(R u80 Z805 80),Z1791,(R u60 Z2649 60),Z3825⟩,⟨(R u21 Z1045 21),(R u37 Z1970 37),Z2811,Z3977⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,Z1339,Z2264,(R u121 Z2982 121)⟩,⟨Z491,(R u96 Z1641 96),(R Z2432 u112 112),Z3427⟩,⟨Z898,(R (R Z1843 u44 44) u164 164),(R u60 Z2667 60),Z3913⟩,⟨(R u21 Z1085 21),(R u48 Z2020 48),Z2849,Z4015⟩⟩,⟨⟨⟨Z178,Z4154,Z178,Z178⟩,(R u85 Z1487 85),(R u48 Z2332 48),(R u121 Z3143 121)⟩,⟨Z516,Z1723,(R Z2562 u178 178),Z3551⟩,⟨(R Z933 u81 81),(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3934⟩,⟨(R u21 Z1144 21),(R Z2061 u112 112),Z2887,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4092,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z1219 96),Z2156,(R (R u57 Z2929 57) u185 185)⟩,⟨(R Z348 u69 69),(R u96 Z1541 96),Z2375,(R (R Z3232 u64 64) u191 191)⟩,⟨Z671,Z1761,(R Z2619 u179 179),Z3670⟩,⟨Z995,(R u101 Z1936 101),Z2792,Z3960⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,Z1288,(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z472,(R u96 (R u91 Z1584 91) 96),Z2399,Z3317⟩,⟨(R u96 (R u80 Z811 80) 96),Z1800,Z2653,Z3895⟩,⟨(R u85 Z1062 85),(R Z1983 u167 167),Z2815,Z3983⟩⟩,⟨⟨⟨Z154,Z4132,Z154,Z154⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R Z2275 u112 112) u124 124),(R u57 Z3010 57)⟩,⟨Z497,(R u96 (R u80 Z1652 80) 96),(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),Z3488⟩,⟨Z920,Z1854,Z2679,Z3918⟩,⟨(R u85 Z1106 85),(R u48 Z2026 48),Z2853,Z4022⟩⟩,⟨⟨⟨Z182,Z4160,Z182,Z182⟩,Z1500,(R u48 Z2340 48),Z3166⟩,⟨(R Z533 u27 27),Z1728,Z2574,Z3608⟩,⟨Z943,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3939⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),Z2906,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R u121 Z2100 121),Z2911⟩,⟨Z188,Z1520,(R u48 Z2345 48),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u80 Z609 80),Z1737,Z2589,Z3635⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),Z2765,Z3947⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1226 96),Z2164,(R u121 Z2939 121)⟩,⟨Z406,Z1546,(R u48 Z2385 48),Z3247⟩,⟨(R (R Z746 u16 16) u143 143),Z1773,(R Z2641 u123 123),Z3773⟩,⟨Z1022,(R u101 Z1941 101),Z2797,Z3968⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1313 u154 154),(R (R Z2219 u75 75) u123 123),(R u57 Z2955 57)⟩,⟨Z479,(R u96 Z1589 96),Z2421,Z3325⟩,⟨(R (R u80 Z825 80) u112 112),Z1813,Z2659,Z3901⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1996 101),Z2830,Z3997⟩⟩,⟨⟨⟨Z161,Z4146,Z161,Z161⟩,(R u60 (R u28 Z1414 28) 60),(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨Z502,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3506⟩,⟨Z925,Z1866,Z2689,Z3926⟩,⟨Z1128,Z2034,Z2862,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4082,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1195,Z2117,(R u57 Z2919 57)⟩,⟨(R Z294 u69 69),(R u96 Z1530 96),Z2354,Z3205⟩,⟨Z645,Z1752,Z2593,Z3649⟩,⟨(R u91 Z979 91),(R u37 Z1908 37),Z2770,Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1256 u27 27),Z2168,(R u121 Z2943 121)⟩,⟨(R u65 Z440 65),Z1573,(R u48 Z2389 48),(R Z3262 u123 123)⟩,⟨(R u80 Z760 80),Z1785,(R Z2646 u123 123),Z3822⟩,⟨(R Z1039 u92 92),(R u37 Z1960 37),Z2803,Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1336 u92 92),Z2251,(R u121 Z2979 121)⟩,⟨Z486,Z1599,Z2427,Z3412⟩,⟨(R u21 (R u1 Z849 1) 21),Z1819,(R u60 Z2664 60),Z3907⟩,⟨(R u21 Z1080 21),(R u48 Z2016 48),Z2840,Z4006⟩⟩,⟨⟨⟨Z175,Z4150,Z175,Z175⟩,(R u85 Z1475 85),Z2325,(R u121 Z3132 121)⟩,⟨Z506,(R u101 (R u65 Z1703 65) 101),Z2541,Z3524⟩,⟨Z929,Z1870,(R Z2697 u124 124),Z3930⟩,⟨(R u21 Z1133 21),Z2053,(R (R Z2881 u64 64) u184 184),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1213 96),(R (R Z2141 u44 44) u170 170),(R u57 Z2924 57)⟩,⟨Z331,(R u96 Z1538 96),Z2372,Z3209⟩,⟨Z657,Z1757,(R Z2615 u179 179),Z3665⟩,⟨(R Z985 u81 81),(R u101 Z1932 101),Z2778,Z3956⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4108,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2188,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z463,(R u96 (R u91 Z1580 91) 96),Z2394,(R u96 Z3299 96)⟩,⟨(R u96 (R u80 Z806 80) 96),Z1796,Z2650,Z3854⟩,⟨(R u21 Z1050 21),(R u37 Z1971 37),Z2812,Z3979⟩⟩,⟨⟨⟨Z150,Z4128,Z150,Z150⟩,(R Z1340 u92 92),(R (R Z2270 u112 112) u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z492,(R u96 (R u80 Z1642 80) 96),(R u48 Z2437 48),Z3430⟩,⟨Z901,(R (R Z1844 u44 44) u164 164),Z2674,Z3914⟩,⟨(R Z1102 u150 150),(R u48 Z2022 48),Z2850,Z4017⟩⟩,⟨⟨⟨Z179,Z4155,Z179,Z179⟩,(R u85 Z1488 85),(R u48 Z2333 48),(R u121 Z3144 121)⟩,⟨Z519,Z1724,(R Z2563 u178 178),Z3561⟩,⟨(R Z934 u81 81),(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3935⟩,⟨(R Z1154 u151 151),Z2064,Z2888,Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,Z4093,Z35,Z35⟩,Z1221,Z2157,(R u121 Z2931 121)⟩,⟨Z353,(R u96 Z1542 96),(R Z2377 u112 112),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u80 Z710 80),Z1763,Z2626,Z3689⟩,⟨(R u28 Z1000 28),(R u101 Z1937 101),Z2793,Z3961⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4113,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u28 Z1289 28),(R (R Z2194 u44 44) u171 171),(R u57 Z2951 57)⟩,⟨Z474,(R u96 (R u91 Z1585 91) 96),Z2401,Z3318⟩,⟨(R u80 Z814 80),Z1801,Z2654,Z3896⟩,⟨(R u85 Z1064 85),(R u101 Z1985 101),Z2823,Z3989⟩⟩,⟨⟨⟨Z156,Z4141,Z156,Z156⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2276,(R u57 Z3011 57)⟩,⟨Z498,(R u96 (R Z1654 u92 92) 96),(R (R (R u48 (R Z2459 u16 16) 48) u64 64) u176 176),Z3491⟩,⟨Z921,Z1857,Z2680,Z3919⟩,⟨(R u85 Z1107 85),(R u48 Z2028 48),Z2855,Z4023⟩⟩,⟨⟨⟨Z183,Z4161,Z183,Z183⟩,Z1507,(R u48 Z2341 48),(R (R Z3179 u64 64) u190 190)⟩,⟨Z565,Z1729,Z2580,Z3611⟩,⟨Z946,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3940⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),Z2907,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4079,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1188,(R u121 Z2102 121),(R u57 Z2915 57)⟩,⟨Z189,(R Z1521 u32 32),Z2346,Z3199⟩,⟨(R (R Z615 u75 75) u92 92),Z1749,Z2590,Z3641⟩,⟨(R u91 Z970 91),Z1905,Z2766,Z3948⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,Z2165,(R u121 Z2940 121)⟩,⟨(R u1 Z408 1),Z1551,(R u48 Z2386 48),(R Z3258 u123 123)⟩,⟨(R (R Z748 u16 16) u143 143),Z1774,(R Z2642 u123 123),Z3810⟩,⟨Z1031,Z1957,Z2798,Z3969⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1322,(R (R Z2220 u75 75) u123 123),(R u57 Z2956 57)⟩,⟨Z480,Z1595,Z2424,Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),Z1814,Z2660,Z3904⟩,⟨Z1076,(R u101 Z1997 101),Z2837,Z4001⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,(R u21 Z1449 21),(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),Z2511,Z3517⟩,⟨Z926,Z1867,Z2692,Z3927⟩,⟨Z1129,Z2043,Z2872,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1198,Z2135,(R u57 Z2921 57)⟩,⟨(R Z298 u69 69),Z1533,Z2361,Z3206⟩,⟨Z648,Z1753,Z2594,Z3651⟩,⟨(R u91 Z980 91),(R u37 Z1910 37),Z2771,Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2169,(R u121 Z2944 121)⟩,⟨(R u65 Z441 65),(R (R Z1574 u27 27) u32 32),(R u48 Z2390 48),(R Z3263 u123 123)⟩,⟨(R Z776 u75 75),Z1787,Z2647,Z3823⟩,⟨(R Z1040 u92 92),(R u37 Z1961 37),Z2804,Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1337 u92 92),Z2253,(R u121 Z2980 121)⟩,⟨Z488,(R u96 (R u80 Z1635 80) 96),Z2428,Z3415⟩,⟨Z883,(R (R Z1839 u44 44) u164 164),(R u60 Z2665 60),Z3908⟩,⟨(R u21 Z1081 21),Z2017,Z2841,Z4009⟩⟩,⟨⟨⟨Z176,Z4152,Z176,Z176⟩,(R u85 Z1478 85),Z2329,(R u121 Z3137 121)⟩,⟨Z507,(R u101 (R u65 Z1704 65) 101),Z2547,Z3525⟩,⟨(R Z930 u81 81),(R u37 Z1878 37),(R Z2699 u124 124),Z3932⟩,⟨(R u21 Z1140 21),Z2056,(R (R Z2884 u64 64) u184 184),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4089,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1215,(R (R Z2143 u44 44) u170 170),(R u57 Z2925 57)⟩,⟨Z332,(R u96 Z1539 96),Z2373,Z3210⟩,⟨(R Z668 u69 69),Z1758,(R Z2616 u179 179),Z3666⟩,⟨Z989,(R u101 Z1933 101),Z2790,Z3957⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4109,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z466,(R u96 Z1582 96),Z2395,(R u96 Z3305 96)⟩,⟨(R u80 Z808 80),Z1797,Z2651,Z3866⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z2813,Z3980⟩⟩,⟨⟨⟨Z151,Z4129,Z151,Z151⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R Z2272 u112 112) u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z495,(R u96 (R u80 Z1646 80) 96),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3446⟩,⟨Z903,Z1851,Z2676,Z3916⟩,⟨(R u85 Z1103 85),Z2023,Z2851,Z4020⟩⟩,⟨⟨⟨Z180,Z4158,Z180,Z180⟩,(R u85 Z1493 85),Z2335,(R u121 Z3150 121)⟩,⟨Z521,Z1726,(R Z2565 u178 178),Z3598⟩,⟨Z936,(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3936⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),Z2889,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1223 96),Z2158,(R u121 Z2932 121)⟩,⟨(R (R Z374 u16 16) u136 136),Z1543,(R Z2379 u112 112),(R (R Z3234 u64 64) u191 191)⟩,⟨Z722,Z1765,Z2627,Z3742⟩,⟨(R Z1012 u148 148),(R u101 Z1938 101),Z2794,Z3963⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 Z1299 28),(R (R Z2195 u44 44) u171 171),(R u57 Z2952 57)⟩,⟨Z475,(R u96 (R u91 Z1586 91) 96),Z2402,Z3319⟩,⟨(R u96 (R u80 Z815 80) 96),Z1808,(R u60 Z2655 60),Z3897⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),Z2824,Z3990⟩⟩,⟨⟨⟨Z157,Z4142,Z157,Z157⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨Z499,Z1659,(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),Z3500⟩,⟨Z922,Z1858,Z2683,Z3920⟩,⟨(R u85 Z1109 85),(R u48 Z2029 48),Z2856,Z4024⟩⟩,⟨⟨⟨Z184,Z4163,Z184,Z184⟩,Z1510,(R u48 Z2342 48),(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z1732,Z2583,Z3612⟩,⟨(R Z957 u27 27),(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3941⟩,⟨(R u85 Z1168 85),(R u57 Z2080 57),Z2908,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
