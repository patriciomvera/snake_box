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
private def s2740289 : Store4 := (node (node (node (node (node (lf 286725) (lf 2105521) (lf 69826438291535) (lf 125358553464916)) (node (lf 46731190542357) (lf 7315529805) (lf 3162371) (lf 46731190542357)) (node (lf 55528357437477) (lf 123709622493337) (lf 92368640737296) (lf 55528357437477)) (node (lf 26941055115281) (lf 4280131071041755430948) (lf 14227767331) (lf 26941055115281))) (node (node (lf 4630683653) (lf 55531042021381) (lf 9445818464107209818288) (lf 15033221216)) (node (lf 99516071190661) (lf 7449862223) (lf 3211559) (lf 99516071190661)) (node (lf 11745435815) (lf 53332555767837) (lf 109961363914776) (lf 11745435815)) (node (lf 12617949348) (lf 62129454243941) (lf 123156577386536) (lf 12617949348))) (node (node (lf 13356032135) (lf 47833655336967) (lf 8389566517) (lf 1032294)) (node (lf 118757524668552) (lf 62128917192721) (lf 3326271) (lf 118757524668552)) (node (lf 1044931881915941000) (lf 121510330736797) (lf 13087506460) (lf 1044931881915941000)) (node (lf 68723570810925) (lf 128108474212521) (lf 12080472116) (lf 68723570810925))) (node (node (lf 110512261177481) (lf 8560262142083443769480) (lf 563013732344234044) (lf 110512261177481)) (node (lf 15100797081) (lf 51132995510293) (lf 3178845) (lf 15100797081)) (node (lf 15906218149) (lf 1843297) (lf 13087522846) (lf 15906218149)) (node (lf 1564735) (lf 68726792233005) (lf 16107724912) (lf 1564735)))) (node (node (node (lf 1106053) (lf 581699) (lf 110621361578709332567638062) (lf 131955623329876)) (node (lf 46732801187861) (lf 14027432133) (lf 3252619) (lf 46732801187861)) (node (lf 99517145063557) (lf 123159866572952) (lf 9664380944) (lf 99517145063557)) (node (lf 16174686383) (lf 129757943210180) (lf 835619) (lf 16174686383))) (node (node (lf 13221568645) (lf 117111747322053) (lf 958547) (lf 138553498501216)) (node (lf 117110136348821) (lf 16040730831) (lf 3162411) (lf 117110136348821)) (node (lf 95668787273862) (lf 51132995575837) (lf 125354526933016) (lf 95668787273862)) (node (lf 1556646) (lf 62129454243881) (lf 15771959336) (lf 1556646))) (node (node (lf 13745036271621) (lf 98531217785703672605851654) (lf 8523849851) (lf 1032299)) (node (lf 981871590655615122) (lf 132505178595529) (lf 3293509) (lf 981871590655615122)) (node (lf 1433773) (lf 1826911) (lf 123155772080156) (lf 1433773)) (node (lf 12685107381) (lf 909419) (lf 12080627764) (lf 12685107381))) (node (node (lf 24740957921293) (lf 1695949) (lf 140754468700348) (lf 24740957921293)) (node (lf 15100780697) (lf 522468140014665748) (lf 3342691) (lf 15100780697)) (node (lf 7449485359) (lf 6510329936) (lf 123155906297886) (lf 7449485359)) (node (lf 1432213954964701214) (lf 132507057823917) (lf 1597566) (lf 1432213954964701214)))) (node (node (node (lf 1597575) (lf 1630403) (lf 62129856946257) (lf 15301640278)) (node (lf 83418980840616371454885892) (lf 15906480325) (lf 3326223) (lf 83418980840616371454885892)) (node (lf 125906229436549) (lf 53332555817045) (lf 9664708624) (lf 125906229436549)) (node (lf 11879653521) (lf 61029942616135) (lf 16912449571) (lf 11879653521))) (node (node (lf 1543577607) (lf 125908377247941) (lf 811091) (lf 15772450916)) (node (lf 47830433718291) (lf 53331750412361) (lf 3326251) (lf 47830433718291)) (node (lf 92919941079177) (lf 105181121531399715726917660) (lf 131951596797976) (lf 92919941079177)) (node (lf 171527303921688) (lf 7047258185) (lf 12080144436) (lf 171527303921688))) (node (node (lf 40134926082057) (lf 468418346611163204) (lf 8523833403) (lf 16912466044)) (node (lf 14832345237) (lf 132506252353681) (lf 3227975) (lf 14832345237)) (node (lf 7315267629) (lf 69825498701911) (lf 15771861020) (lf 7315267629)) (node (lf 12685058221) (lf 1958123) (lf 704579) (lf 12685058221))) (node (node (lf 1543675923) (lf 1695939) (lf 69827176546366) (lf 1543675923)) (node (lf 1843353) (lf 118761551593620) (lf 3285391) (lf 1843353)) (node (lf 4058562945784431820814) (lf 9445746397716005191888) (lf 15771877406) (lf 4058562945784431820814)) (node (lf 1564847) (lf 9298240007368015970476) (lf 125357748158536) (lf 1564847)))) (node (node (node (lf 1409359877) (lf 55531042054213) (lf 508966138500743216) (lf 16107044950)) (node (lf 117108525670547) (lf 7449747535) (lf 3211543) (lf 117108525670547)) (node (lf 1368103) (lf 51133398294557) (lf 92369177608216) (lf 1368103)) (node (lf 4094074931) (lf 495453140528414758) (lf 13087604776) (lf 4094074931))) (node (node (lf 4764917767) (lf 8412670172895966150788) (lf 958549) (lf 876646)) (node (lf 10256524826167014998022) (lf 53331750395921) (lf 3178809) (lf 10256524826167014998022)) (node (lf 792726454291169416) (lf 123709890928845) (lf 10469269532) (lf 792726454291169416)) (node (lf 104466222637210) (lf 62129453998121) (lf 12080300084) (lf 104466222637210))) (node (node (lf 110512261111943) (lf 8560262142083443769540) (lf 563017031416119356) (lf 110512261111943)) (node (lf 423372451913875470) (lf 6107603027) (lf 3260747) (lf 423372451913875470)) (node (lf 3984766962290204639244) (lf 69825364451415) (lf 10603487262) (lf 3984766962290204639244)) (node (lf 16980091053) (lf 68727060930637) (lf 15301640259) (lf 16980091053))) (node (node (lf 1220629) (lf 1925339) (lf 17249050865) (lf 1220629)) (node (lf 319523) (lf 51682885648406) (lf 3187075) (lf 319523)) (node (lf 8781505959783715618958) (lf 59930162520133) (lf 11274616867) (lf 8781505959783715618958)) (node (lf 1564861) (lf 62129856897103) (lf 138551887888456) (lf 1564861))))) (node (node (node (node (lf 286727) (lf 140750240579760) (lf 69826438291503) (lf 14227914836)) (node (lf 46730922074117) (lf 6241755205) (lf 3187075) (lf 46730922074117)) (node (lf 55528894341157) (lf 119311307448473) (lf 98965710602256) (lf 55528894341157)) (node (lf 62125695639569) (lf 4280113054993776934948) (lf 704547) (lf 62125695639569))) (node (node (lf 4630814725) (lf 97926090784102505085681668) (lf 9445818464106941382832) (lf 15033262176)) (node (lf 117108257235077) (lf 7449731087) (lf 3227943) (lf 117108257235077)) (node (lf 96218610196615) (lf 68725987057741) (lf 116558433779736) (lf 96218610196615)) (node (lf 12617949332) (lf 7047274597) (lf 125355600674856) (lf 12617949332))) (node (node (lf 1122313) (lf 56630687948871) (lf 7852564565) (lf 16108052592)) (node (lf 50029859676187) (lf 101553901283135817486237712) (lf 3350935) (lf 50029859676187)) (node (lf 368675) (lf 8265136760400524181660) (lf 109961632350236) (lf 368675)) (node (lf 68723570810909) (lf 132506789159081) (lf 15772057652) (lf 68723570810909))) (node (node (lf 110512261243017) (lf 8560262142083443753096) (lf 139104127525053) (lf 110512261243017)) (node (lf 1302673) (lf 522468140014780484) (lf 3277149) (lf 1302673)) (node (lf 15906349229) (lf 53332622934096) (lf 109961766567966) (lf 15906349229)) (node (lf 69823216705567) (lf 110016382146554406048989228) (lf 16912449603) (lf 69823216705567)))) (node (node (node (lf 1204357) (lf 680003) (lf 132507191861423) (lf 138552693194836)) (node (lf 46732801122309) (lf 14832771277) (lf 3293443) (lf 46732801122309)) (node (lf 125906229469349) (lf 4501428942933745877018) (lf 9664512016) (lf 125906229469349)) (node (lf 11879686313) (lf 129757943210148) (lf 876579) (lf 11879686313))) (node (node (lf 11074183301) (lf 125908377215173) (lf 1007715) (lf 15033417824)) (node (lf 117110136283269) (lf 14027448463) (lf 3195179) (lf 117110136283269)) (node (lf 1384489) (lf 68725718556701) (lf 10201382936) (lf 1384489)) (node (lf 434217) (lf 7047274569) (lf 131952670539816) (lf 434217))) (node (node (lf 40133852209157) (lf 113812943986823) (lf 8389615707) (lf 1925246)) (node (lf 981886983952629915) (lf 123709085556937) (lf 3342661) (lf 981886983952629915)) (node (lf 1925295) (lf 53332690034775) (lf 125354795368476) (lf 1925295)) (node (lf 12685107357) (lf 876643) (lf 13423370312) (lf 12685107357))) (node (node (lf 9961593105863934074886) (lf 1679555) (lf 139104060407996) (lf 9961593105863934074886)) (node (lf 1286289) (lf 121510330671253) (lf 3178861) (lf 1286289)) (node (lf 4228243495) (lf 6510313552) (lf 125354929586206) (lf 4228243495)) (node (lf 1432213954964602910) (lf 139104396091565) (lf 116561655005256) (lf 1432213954964602910)))) (node (node (node (lf 1597587) (lf 1613893) (lf 508967238281003088) (lf 835670)) (node (lf 99516071190675) (lf 15906611405) (lf 3178773) (lf 99516071190675)) (node (lf 810742502202318980) (lf 68725987057755) (lf 85772107743256) (lf 810742502202318980)) (node (lf 16174686377) (lf 61029808365639) (lf 1032227) (lf 16174686377))) (node (node (lf 4764803079) (lf 125908377182341) (lf 549502932790951986) (lf 131956697071716)) (node (lf 47830836387863) (lf 62128917192783) (lf 3178801) (lf 47830836387863)) (node (lf 128104447402149) (lf 123709890978005) (lf 138548666662936) (lf 128104447402149)) (node (lf 4228358203) (lf 7047258153) (lf 13087703092) (lf 4228358203))) (node (node (lf 110510650499207) (lf 468414498119122952) (lf 2072701) (lf 110510650499207)) (node (lf 1302559) (lf 8265082710607389065360) (lf 3162443) (lf 1302559)) (node (lf 4094009381) (lf 53332690001951) (lf 131951865233436) (lf 4094009381)) (node (lf 12685058205) (lf 1941613) (lf 1597526) (lf 12685058205))) (node (node (lf 3422724115) (lf 1794255) (lf 69827176415294) (lf 3422724115)) (node (lf 1843345) (lf 120960574849172) (lf 3309935) (lf 1843345)) (node (lf 11879702695) (lf 6913040483) (lf 131951999451166) (lf 11879702695)) (node (lf 1564831) (lf 9298226494919463764140) (lf 13422608456) (lf 1564831)))) (node (node (node (lf 4630585349) (lf 46734143692805) (lf 132507057660081) (lf 16912449622)) (node (lf 117110136283283) (lf 6375989319) (lf 3326231) (lf 117110136283283)) (node (lf 25841275035655) (lf 68725718605853) (lf 98966247473176) (lf 25841275035655)) (node (lf 4094074917) (lf 468430992672604198) (lf 109962437656616) (lf 4094074917))) (node (node (lf 4765048839) (lf 1630279) (lf 958517) (lf 1925222)) (node (lf 1253401) (lf 62128917192777) (lf 3178813) (lf 1253401)) (node (lf 1044931881915957412) (lf 139103322218709) (lf 92369446043676) (lf 1044931881915957412)) (node (lf 1548349) (lf 7047028777) (lf 123157382692916) (lf 1548349))) (node (node (lf 92918464454789) (lf 7969930299079227113608) (lf 563017031415988284) (lf 92918464454789)) (node (lf 10671595673) (lf 6107619411) (lf 3293515) (lf 10671595673)) (node (lf 11879686309) (lf 52232909938719) (lf 92369580261406) (lf 11879686309)) (node (lf 16980091037) (lf 68727060930605) (lf 15302418532) (lf 16980091037))) (node (node (lf 46730922074131) (lf 1053962173398220994) (lf 17249050849) (lf 46730922074131)) (node (lf 417827) (lf 47834259308566) (lf 3219847) (lf 417827)) (node (lf 1450033) (lf 59930430971973) (lf 12080021539) (lf 1450033)) (node (lf 1564849) (lf 62129856897071) (lf 13422805064) (lf 1564849))))) (node (node (node (node (lf 286739) (lf 1597507) (lf 110621361578709332567834702) (lf 14227955796)) (node (lf 46732801155093) (lf 7315497029) (lf 3195139) (lf 46732801155093)) (node (lf 99517413531813) (lf 123709622395033) (lf 13087408144) (lf 99517413531813)) (node (lf 11215841098488869093392) (lf 130307766132901) (lf 15033172003) (lf 11215841098488869093392))) (node (node (lf 10000343173) (lf 97926681079912863791333380) (lf 9445818463007429755056) (lf 15772418144)) (node (lf 117110136316053) (lf 4058707078566841466894) (lf 3309863) (lf 117110136316053)) (node (lf 11342766215) (lf 68725987057693) (lf 10201251864) (lf 11342766215)) (node (lf 12148048020) (lf 57731273498697) (lf 11275124776) (lf 12148048020))) (node (node (lf 40133852209159) (lf 56630687883271) (lf 7852564533) (lf 16912449643)) (node (lf 10404369013426366930962) (lf 101553901350691461298487312) (lf 3178821) (lf 10404369013426366930962)) (node (lf 483375) (lf 9298167940976811278492) (lf 116558702215196) (lf 483375)) (node (lf 68723570745373) (lf 128108407095464) (lf 131953475846196) (lf 68723570745373))) (node (node (lf 6198790635083801870468) (lf 745549) (lf 140754468831452) (lf 6198790635083801870468)) (node (lf 1843359) (lf 522468140014780436) (lf 3318163) (lf 1843359)) (node (lf 1433647) (lf 6510329948) (lf 116558836432926) (lf 1433647)) (node (lf 69823216607263) (lf 110016824881924623630434348) (lf 16913031292) (lf 69823216607263)))) (node (node (node (lf 1597573) (lf 811075) (lf 131407344681134) (lf 14228111444)) (node (lf 83417800140907063963435012) (lf 15906513101) (lf 3326211) (lf 83417800140907063963435012)) (node (lf 125905424130181) (lf 14832853147) (lf 15771762704) (lf 125905424130181)) (node (lf 132503030833321) (lf 1062977070777794724) (lf 1925155) (lf 132503030833321))) (node (node (lf 13221666949) (lf 117111478853765) (lf 1007699) (lf 15301656676)) (node (lf 6641530511650192507012) (lf 16040714439) (lf 3244331) (lf 6641530511650192507012)) (node (lf 2751782949) (lf 68725718491165) (lf 10201423896) (lf 2751782949)) (node (lf 434201) (lf 7047274537) (lf 138549740404776) (lf 434201))) (node (node (lf 40133852274697) (lf 113263053914246) (lf 8389615675) (lf 138554572243056)) (node (lf 1286173) (lf 132505178579145) (lf 3162439) (lf 1286173)) (node (lf 128655344124076) (lf 69825498701915) (lf 10469818396) (lf 128655344124076)) (node (lf 16980091067) (lf 1007723) (lf 14227767363) (lf 16980091067))) (node (node (lf 216182128902242312) (lf 1794253) (lf 1153060608667254972) (lf 216182128902242312)) (node (lf 1843357) (lf 120960776315076) (lf 3309933) (lf 1843357)) (node (lf 7449468967) (lf 15101305049) (lf 10604036126) (lf 7449468967)) (node (lf 1564859) (lf 139104127590573) (lf 13422477384) (lf 1564859)))) (node (node (node (lf 106662426886276) (lf 46734412161093) (lf 508967238281003056) (lf 876630)) (node (lf 117108257235091) (lf 5436465223) (lf 3227925) (lf 117108257235091)) (node (lf 1026915284316102788) (lf 53332555816989) (lf 86871619387416) (lf 1026915284316102788)) (node (lf 11289668610479358230546) (lf 61029808136231) (lf 98967321215016) (lf 11289668610479358230546))) (node (node (lf 1543626759) (lf 7822338331541218279556) (lf 1024117) (lf 138553766936676)) (node (lf 47830433718279) (lf 53331750412305) (lf 3309875) (lf 47830433718279)) (node (lf 128104984289445) (lf 139103053766869) (lf 10201579544) (lf 128104984289445)) (node (lf 4228341811) (lf 7584161865) (lf 109963242962996) (lf 4228341811))) (node (node (lf 92919001325703) (lf 468418346611163144) (lf 68727732019293) (lf 92919001325703)) (node (lf 34636696870935) (lf 8855446076609906966672) (lf 3195211) (lf 34636696870935)) (node (lf 7315234853) (lf 69825498701903) (lf 138548935098396) (lf 7315234853)) (node (lf 16980091061) (lf 68727060930661) (lf 15033172035) (lf 16980091061))) (node (node (lf 10403094675) (lf 1925327) (lf 69826371108926) (lf 10403094675)) (node (lf 1008893188419813520) (lf 990910679573102740) (lf 3342703) (lf 1008893188419813520)) (node (lf 12819226791) (lf 106993846205060452603936802) (lf 138549069316126) (lf 12819226791)) (node (lf 12819226783) (lf 1957999) (lf 15772221512) (lf 12819226783)))) (node (node (node (lf 1409392645) (lf 55530236715013) (lf 9445818464107210014896) (lf 1032278)) (node (lf 99516339658901) (lf 7449731143) (lf 3326235) (lf 99516339658901)) (node (lf 56627600613383) (lf 53332555767885) (lf 10201096216) (lf 56627600613383)) (node (lf 4279914870218672078868) (lf 495453140528185382) (lf 116559507521576) (lf 4279914870218672078868))) (node (node (lf 11208302727) (lf 47834058006599) (lf 8389566565) (lf 16107044966)) (node (lf 13745371906056) (lf 53331750363153) (lf 3211583) (lf 13745371906056)) (node (lf 1044928033423917192) (lf 123709890928797) (lf 98966515908636) (lf 1044928033423917192)) (node (lf 68723570860085) (lf 132506789388489) (lf 125356405981236) (lf 68723570860085))) (node (node (lf 110511187370117) (lf 8560226109437932765320) (lf 563017030879117372) (lf 110511187370117)) (node (lf 1302685) (lf 5839151123) (lf 3342667) (lf 1302685)) (node (lf 15906250925) (lf 69825364418639) (lf 98966650126366) (lf 15906250925)) (node (lf 139100905971885) (lf 68726792429645) (lf 1597542) (lf 139100905971885))) (node (node (lf 46731190509587) (lf 5436448837) (lf 17248952545) (lf 46731190509587)) (node (lf 811043) (lf 51682885550102) (lf 83572547584016) (lf 811043)) (node (lf 26941189333009) (lf 59930162274341) (lf 548899) (lf 26941189333009)) (node (lf 2105535) (lf 69826572574799) (lf 14227783764) (lf 2105535))))) (node (node (node (node (lf 9518817198302440767492) (lf 565315) (lf 110620845065368920025317422) (lf 15772319828)) (node (lf 46731190509573) (lf 7315628109) (lf 3227907) (lf 46731190509573)) (node (lf 125905692598437) (lf 123159866671256) (lf 116557896908816) (lf 125905692598437)) (node (lf 11879702697) (lf 128108474179749) (lf 15301640227) (lf 11879702697))) (node (node (lf 11074084997) (lf 97926681115943859833552900) (lf 1007733) (lf 131956428636256)) (node (lf 99516339626117) (lf 14027448519) (lf 3326247) (lf 99516339626117)) (node (lf 11745419399) (lf 68725718556749) (lf 123155503644696) (lf 11745419399)) (node (lf 1564839) (lf 7584161895) (lf 11275165736) (lf 1564839))) (node (node (lf 40134925950983) (lf 98530627489893313900199942) (lf 7852433461) (lf 16913358972)) (node (lf 102814874558611) (lf 123709085573321) (lf 3227973) (lf 102814874558611)) (node (lf 10994736881380318609442) (lf 9298154428528259072156) (lf 10469687324) (lf 10994736881380318609442)) (node (lf 11658617006051033448476) (lf 893035) (lf 138550545711156) (lf 11658617006051033448476))) (node (node (lf 7379454313395251101828) (lf 12175328519692063703106) (lf 140754468831420) (lf 7379454313395251101828)) (node (lf 1286297) (lf 522464291522641940) (lf 3309923) (lf 1286297)) (node (lf 4228259887) (lf 53332622934096) (lf 10603905054) (lf 4228259887)) (node (lf 1432179320012783646) (lf 139104396091621) (lf 1032259) (lf 1432179320012783646)))) (node (node (node (lf 1204359) (lf 1614019) (lf 1974385) (lf 15033172054)) (node (lf 83418980732527781374738436) (lf 14832738501) (lf 3350935) (lf 83418980732527781374738436)) (node (lf 125906229502117) (lf 1810525) (lf 138548129792016) (lf 125906229502117)) (node (lf 16174686381) (lf 127558718357668) (lf 16107044899) (lf 16174686381))) (node (node (lf 1105927) (lf 125907571875973) (lf 1007667) (lf 15301697636)) (node (lf 7822122132367603810436) (lf 1712209) (lf 3309867) (lf 7822122132367603810436)) (node (lf 3837138962656239321096) (lf 105180088500219139439820828) (lf 15771828248) (lf 3837138962656239321096)) (node (lf 335897) (lf 7584161893) (lf 11275321384) (lf 335897))) (node (node (lf 40134926016521) (lf 1646665) (lf 8523833435) (lf 16107159664)) (node (lf 10537361557) (lf 132506252353737) (lf 3211591) (lf 10537361557)) (node (lf 1417261) (lf 53332690001999) (lf 10469859356) (lf 1417261)) (node (lf 139100906021045) (lf 1941739) (lf 14228676692) (lf 139100906021045))) (node (node (lf 14027202705) (lf 1925325) (lf 69827176546398) (lf 14027202705)) (node (lf 1253521) (lf 120960776315028) (lf 3211631) (lf 1253521)) (node (lf 7449600047) (lf 15101305041) (lf 10604077086) (lf 7449600047)) (node (lf 12819325087) (lf 8855504637150434525356) (lf 123158724870216) (lf 12819325087)))) (node (node (node (lf 1089541) (lf 55530505183301) (lf 508967238012370992) (lf 1925206)) (node (lf 99516339626131) (lf 6376005711) (lf 3326229) (lf 99516339626131)) (node (lf 1026919682631049348) (lf 68725718605909) (lf 10200834072) (lf 1026919682631049348)) (node (lf 1482805) (lf 495453140528414790) (lf 11274838056) (lf 1482805))) (node (node (lf 2617434119) (lf 8412634141899923931268) (lf 958565) (lf 15301853284)) (node (lf 47830836371475) (lf 62128917192781) (lf 3326259) (lf 47830836371475)) (node (lf 128104447385737) (lf 121510733455517) (lf 86871887822876) (lf 128104447385737)) (node (lf 12819341499) (lf 7584161833) (lf 116560312827956) (lf 12819341499))) (node (node (lf 110511187370119) (lf 119310502109321) (lf 563017031416119388) (lf 110511187370119)) (node (lf 34636696838159) (lf 5839167571) (lf 3244363) (lf 34636696838159)) (node (lf 7315365933) (lf 69825498701855) (lf 10470015004) (lf 7315365933)) (node (lf 12684992669) (lf 62129722662957) (lf 15033983072) (lf 12684992669))) (node (node (lf 10335977619) (lf 1794243) (lf 141304224686305) (lf 10335977619)) (node (lf 303139) (lf 51682885648454) (lf 3252619) (lf 303139)) (node (lf 16040452263) (lf 1876069) (lf 10604232734) (lf 16040452263)) (node (lf 12819226783) (lf 69826572574823) (lf 131954818023496) (lf 12819226783)))) (node (node (node (lf 2483200005) (lf 55531042086981) (lf 8892402629997261095088) (lf 125359358771296)) (node (lf 117108525703317) (lf 5302181903) (lf 3162407) (lf 117108525703317)) (node (lf 10846892702916925472774) (lf 68725987057749) (lf 13087473688) (lf 10846892702916925472774)) (node (lf 103366241058964) (lf 1908841) (lf 11274993704) (lf 103366241058964))) (node (node (lf 13355786375) (lf 56630687899719) (lf 8389566549) (lf 16912449638)) (node (lf 10268876937) (lf 62127843385361) (lf 3309887) (lf 10268876937)) (node (lf 1044931881915957384) (lf 139103053717709) (lf 10469531676) (lf 1044931881915957384)) (node (lf 68723570860061) (lf 132506789388457) (lf 12080431156) (lf 68723570860061))) (node (node (lf 110512261111941) (lf 8560262138234951729288) (lf 4612235521360850026556) (lf 110512261111941)) (node (lf 1302681) (lf 1744981) (lf 3178833) (lf 1302681)) (node (lf 12684992677) (lf 69825364418591) (lf 10603749406) (lf 12684992677)) (node (lf 139100905971869) (lf 68726792429613) (lf 16107044931) (lf 139100905971869))) (node (node (lf 46732801122323) (lf 6241787981) (lf 141304157569248) (lf 46732801122323)) (node (lf 1351717) (lf 123709622493385) (lf 85771570872336) (lf 1351717)) (node (lf 62125695688745) (lf 4280131071041755430980) (lf 13422362659) (lf 62125695688745)) (node (lf 1548465) (lf 69826572574767) (lf 123159530176596) (lf 1548465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67a329c23f05ed 0x11ca32ac0a70212 0xb5c17c46578892 0x196e21684728cb3) (w 0xbf232ec1d30345 0xb411b465f847e 0x119417682ef07ce 0x198e16b82e48cc3)) (q (w 0xbc2332c44908b5 0x16f2333c0ab045a 0x19a62e285c707ce 0x19ae31480e50ae9) (w 0x7be0f781f50299 0xbba0fac373072d 0x13ec26a466d814a 0x3c406f85688cdf))) (q (q (w 0x17bc18185fe8ce3 0xc1418085ea8ce7 0xe9c20b46738ce6 0x19de224846e8ceb) (w 0xbdc33cc42d08dd 0x19f61a883688cf7 0xbb2174c43905d1 0x112423842298452)) (q (w 0x1a061d1861e8cff 0x2e2341c0e70a6d 0x2942a244998932 0x62c0a646858a7a) (w 0x17ac05285b48317 0x1a261f3846c8d0f 0x1a2e2e480a50c19 0x99c25784e509b5)))) (q (q (q (w 0x26c0d1468d828e 0x1a4604d80148d1f 0xa7e14f82a30cf5 0x11a2151c1930405) (w 0x123c258467b83aa 0x4940d444b1828e 0x16da34ac1f30d27 0x1a16342809d013e)) (q (w 0xa2612f828904c1 0x14a224dc48f0935 0x68a34bc531075e 0x4840d441df83be) (w 0x1a6e07885ba8d33 0x50234ec0f10c1d 0xb1c13d469f8326 0x3a406d85688d43))) (q (q (w 0x1a8e227847281b7 0x11d2257c4af028d 0xfdc1cb46a587ee 0x63421246a786e6) (w 0x158400a46a987d6 0x5040b0841c8ac3 0x64c09f46ab8786 0x70c22d46ad8786)) (q (w 0x2ac34846af864a 0x1ac6187845a8d23 0x13ba359c22b071d 0x19be20382670cde) (w 0xfc235ac4f7090d 0xfc61c4838f02c2 0x73e0e781dd0299 0x99c00386b509ad))))) (q (q (q (q (w 0x1ade27b84d68d6b 0xbda35cc42b0701 0x16c0a046bb86a2 0x1af60dd81a280b7) (w 0x123235fc35706d1 0x10c41bf448d891e 0x25c0ef448f85c6 0x29e05381de8d83)) (q (w 0x115a361c2d705ed 0x22417246c58892 0xda2363c4470642 0x86417146c98582) (w 0x1b36040853c8d97 0x121e2448487000d 0x5d60ba81730405 0x1074211828d07e5))) (q (q (w 0x1b3e14284568913 0xee615d83b904a9 0xdaa087c10f0341 0x12b40a346d1857a) (w 0x135e26b8266895b 0x116a369c1c90299 0x68a36ac2e3085a 0x214366415f82be)) (q (w 0x1b5e21784728d9b 0x12062418481000d 0x1b0a241c32106c9 0xf5422b46c386a2) (w 0x10bc22d46d9887a 0x167c1a885ae8db7 0x111c19086628dbb 0x74436946df8112)))) (q (q (q (w 0x8fc1af82fc8da7 0x1b8e21883968dc3 0x11ba0aec15d08cd 0xcac17246e587ee) (w 0xce419986a08dcf 0xbfc11582ed04b6 0x68c07680ae8d43 0x3c00481270da6)) (q (w 0x75432386d28dd3 0x72c0eb814c8dd7 0x75e1b983988397 0x10fc224832b08b5) (w 0x1004201868c8ddb 0x1bbe218839a8807 0xe62378c3f703ad 0x10ac1cb46f387ee))) (q (q (w 0xf5409683808deb 0x4b61b986f1087a 0x11a237bc3d508b1 0x1bee17186f9861e) (w 0xdcc37ec23f0735 0x12241fa83968dff 0x8fc298847d0312 0x14ac1e2812d06e6)) (q (w 0x4ac12785250a6a 0x14cc29786d303a2 0xddc0d5851b03aa 0x10d4332412d8766) (w 0xe1c23e841c878b 0xfdc0d282f30a62 0x49c0b9839d0d22 0x6a428f811902ee)))))) (q (q (q (q (q (w 0x4b411f83d30a52 0x148c17f852108b2 0xeb41e2830f0656 0x14d4224852b0a4a) (w 0x7c40e985130376 0x14cc21a852f0da6 0x4b60d5851b03aa 0xf12244c1f10351)) (q (w 0x1a441778665861e 0x1bb42918489024e 0x14cc0d5851b0a3e 0x1b4c0e985130376) (w 0x6ac28d81d50a5e 0x11ba096c535025a 0xfdc224852506be 0x14cc29885350a2a))) (q (q (w 0x14ac23d847d01ca 0x12260f881a902ea 0x195a348c1ed0299 0x11ec233470186be) (w 0x5841af86570a66 0x14540a681a10a4a 0x6a40f081f303da 0x6ac28d852f0a6a)) (q (w 0x84c1c147038912 0x4b40d387028e0b 0x14c423e8202834f 0x14a408a86f102b6) (w 0x8fc37782f68de3 0x1bc435085210e0f 0x14d4292851506be 0x14ac1d686e901ca)))) (q (q (q (w 0xac094803d0082 0x4640d381a10346 0x146c09684890e06 0x4ac28f852f0356) (w 0x10d4172412d835e 0x17ca0d3c32b05ae 0x119a244c3bb075a 0x8fc17d46a187ce)) (q (w 0x1bc621c86e68dd3 0x19da381c0a505e1 0xd7c32c470987ee 0x123624680068e17) (w 0x692386c0270229 0x57c0d2470f8222 0x1c460f081a882bf 0xfdc20a47138232))) (q (q (w 0x1c5e1b9839a8e2b 0x14c238cc1e10e01 0x4b20c1c4fd0306 0x8ac08a412d81e2) (w 0x1c6e0d282f109fb 0x1c760ec81cd0299 0x1b9a38fc35f0ab9 0x6a2223c4470112)) (q (w 0x6bc28d46e783e6 0x1adc26347218356 0x17da35bc22504ce 0x1032391c3bb076e) (w 0x844126440d87a2 0x8e61078238849b 0x8da11ac20f0469 0xf3c1f74237841e))))) (q (q (q (q (w 0xfce1e783f287df 0xf92392c09d0cb9 0xf1c1f143e5878e 0x47e07c811e87c7) (w 0x89a0cac0fb0329 0x81c1124227840e 0x91e1048246844b 0x1022124c2090491)) (q (w 0x81c11144098792 0x10161e484048447 0xdd2203c3c9080d 0xe9437f43758796) (w 0x1b8605986e08dff 0x1aaa0aec1dd02b9 0x9dc330418d831a 0xa7e1ae829e8cc3))) (q (q (w 0x100a355c32506c9 0x122c00344038792 0x1e24280068917 0x51a242c4a9028d) (w 0x12d40ca41478956 0x65625b81948953 0x99a255c4d304cd 0x136413344b589aa)) (q (w 0x134e26d8266896f 0xdd2133c4dd04cd 0x139c1ba44d589d2 0x127e27c849e86eb) (w 0x1212266c4f90999 0x13e4255448589f2 0x1e27d80068957 0x12d20a3c4fb028d)))) (q (q (q (w 0x13dc24a44b589f6 0x128e27b84a2892b 0x1342263c4f7098d 0x13c425b44d189ee) (w 0x132627284c8896f 0x134a245c4e50915 0x130c26044d389ca 0x124626184908983)) (q (w 0x129a24ec4c30939 0x130c24b44a78986 0x6562618194892f 0x52138c2710029) (w 0x81400a420f841e 0x8461088014840b 0x52135c26b0029 0x166400a427784ee))) (q (q (w 0x13662ed80148987 0x5226dc5cb0029 0x179400a44dd8b9e 0x139e2f4801489cb) (w 0x52274c5e10029 0x177400a44f18ba6 0x13e628f801489ef 0x5227dc5d70029)) (q (w 0x141400a451f8b66 0x562a080148a0b 0x9ea009c01304f5 0x4413d400d801a) (w 0x9ee07e84d48023 0x19821bac0fd06e9 0x8ac13144d584da 0x1c322a0c2cf077a))))))) (q (q (q (q (q (q (w 0x1bda2ccc1a502be 0x42c0d245b3887a 0x25405184c28b97 0xb7412084868b9f) (w 0x16fa2e9c2f905fa 0x6922ebc5c507ee 0xebc31e45db8212 0x10dc31a45dd8746)) (q (w 0x84c17945e1886a 0x17a601581a08bcb 0x10f41c0842b08ad 0x67c07f83828cc3) (w 0xba417180790862 0x5841f742e98886 0x119c23481a10526 0x1bde1a686a28527))) (q (q (w 0x1c3615982b704cd 0xb8a393c3790865 0xd341b247298622 0x7aa396c3110e57) (w 0x1caa0a2c1e9028a 0x92c12d41e9862a 0x8a619f822883d7 0x161a395c1e308e5)) (q (w 0x1cbe07b80fd0702 0x17642f183d506fd 0xdaa398c207041a 0x11643224733863e) (w 0x16ca322c3c7079a 0x12ec0e347358892 0x12ee258870c838f 0x116a39bc3cd08ad)))) (q (q (q (w 0x11c239cc1bf089a 0x11d239dc16702d2 0xf920b3c16702d2 0x5a61e384ab09d6) (w 0xb0c1f2c4ab09bd 0x88c24684ca8587 0xe02265c2070042 0xf1c39b43cb8796)) (q (w 0xf7410f848e89bf 0x1cde01c839a891f 0xa8614d82a1072d 0x1cf60ea81d30aa9) (w 0x1cda39fc1d50345 0x7540d04037806e 0x11ba3a0c6510e6f 0x132a3a1c3cd0792))) (q (q (w 0xa1c1bf42e185c2 0xda414c846e8997 0xf1c1e5474586aa 0x1d1e1f581148797) (w 0x34009801109b1 0x1d2e05584e48e93 0x55c26984ed07c5 0x101e27a84068e9b)) (q (w 0x116a3a7c31f06c9 0x4427847518896 0x1d4e30b8013001a 0x80a3aac1f10405) (w 0x57c38d475783e6 0xb8a38dc6670136 0x874129475985b2 0x74c05481a2843b))))) (q (q (q (q (w 0x10f41ee84568eb7 0xbc414782368ebb 0x1d7e005809b05de 0x1d862ba83570ca1) (w 0x135a3b1c35706c9 0x1ca23b2c355069a 0xc3c1b242d985b2 0x63c0c4814c8e53)) (q (w 0x1d9e15e8368831f 0x2ba3b4c2bd0a0d 0x6ec36a40d181a2 0x2ac00a42e985d2) (w 0x112c22b46d58152 0xa2411c825e8ed7 0x1b5604d86d48513 0xa6130802904b1))) (q (q (w 0x68a130c09b05e1 0x1d1c0d045e98bd2 0xdfa3a3c4670bd2 0x85e21e821707ba) (w 0x91a150c2a106d1 0x1324276476d8076 0x841f182250993 0xe5a112c2e502ae)) (q (w 0xa84276c299052a 0x1dbe27784088543 0xd92174c43d05d1 0xd4c2cf477186a6) (w 0xe6408c81a88ee7 0x1dde1f384648eeb 0x11c2174c21905d1 0x11241fb839d0e26)))) (q (q (q (w 0xdfa3bdc23f0ef3 0x168c232837307a6 0x16ac109822b08f2 0xb0417685ad0b36) (w 0xda41878325057a 0xdfe3b985a506ca 0x39c29d843b073e 0x37c2ad80ef0a02)) (q (w 0x1dfe1ab86aa8efb 0x173c12f80410351 0x6a22e7c2f1017e 0x8ac2e74781824e) (w 0xeac1d1859b0b46 0x39c29d837f0b4a 0x37c2ad80ef0a02 0x173e3be843b06ff))) (q (q (w 0xb042d583eb0849 0x1be41b34783855e 0xd5c32b85ad0f06 0x7c40f6814d0b5e) (w 0x173c0f081f903f6 0x37c2ad877d0b52 0x3c42d080ef0a02 0xd9c0fe837e86cf)) (q (w 0x3c42d0843b0efa 0x37c3b9855a86cf 0x39c241853a86ff 0x167407885a106fe) (w 0xda21b3c3670b9f 0xd5c3a746f98576 0x1df6160836a8ee7 0x1e0e2cd83ab0b49)))))) (q (q (q (q (q (w 0x120a3c2c0df0ab5 0x1d1c149478786ae 0x1e26052873e8e8f 0x1e2e1b385950b9e) (w 0x16ba3c6c0a50345 0xc3c0dd878f878a 0x173c052866d0346 0x1e2c2d683670b2a)) (q (w 0x13f611684fc86cf 0x6942e7c15f0229 0x1e4603c86628f17 0x167c2d083530f09) (w 0x1e4621c87908f0b 0x1e162d0878506c9 0x1e1419080e70a75 0x3c42d083030b3a))) (q (q (w 0xd5c37c436786ce 0x3bc3b385008f0b 0x3c42d083670b36 0x464377865286cf) (w 0xeac32b81e10352 0x6ec1e24501847e 0x16841bf83668ddf 0xed42d5436781e2)) (q (w 0x1b2e22186ca86ff 0x1652174c3b105d1 0x1d6c2ca4793835a 0x14ec1b38519035a) (w 0x1e5618f83250b3a 0x11b23cbc72908d1 0x10ac3ba47998e52 0x16941d383f708de)))) (q (q (q (w 0xffc22884ba8eeb 0x11d437b847306d2 0x7c40f6814d029e 0x11e42d5877503c2) (w 0x165c2bc85a90f2e 0xd920a7c5af0b4e 0x53c25dc5ad0f2a 0x53c0ea84ba829f)) (q (w 0xd9c28c81ad0b2a 0x12ee04282e4829f 0x12322cbc3fd08dd 0x99c2e980b1016a) (w 0xa7c15245a789ae 0xa9610c8382853f 0x14ea0a7c6dd029d 0x1e3c2d645d381da))) (q (q (w 0xbb23bac1bb03aa 0x1e5617f878f8456 0x1b843cdc0e50ab5 0x16942cf814f0b42) (w 0x130a3cec3670a32 0xbfc38d86670f02 0x53c2d0879d0b36 0x16bc2d486d303e2)) (q (w 0x16b43ba832b0b3a 0x199e0e9853b03aa 0x167c385c0b30e15 0x167c0d385d28e37) (w 0x1e42ce847b0b5a 0x199c0a785a10346 0x1dd61af859e8ba7 0x1c6c28c47818cae))))) (q (q (q (q (w 0x7cc2ad85af06ce 0x5cc094471b8b3a 0x3b4057800f0352 0x68c2f4871b0406) (w 0x199c0a785a106ce 0xcec23641298ba6 0x1c6e16784248ba7 0x5842e987810b59)) (q (w 0x6840f881ed029a 0x16bc33385a903c2 0x1684072855b0252 0x5d40d445d3829e) (w 0xccc06481b9029a 0x2cc32f859b0f2a 0x4543ba859f0b4a 0x68c2f4815b0136))) (q (q (w 0xd9c28c85a90342 0x156c07681290b5e 0x80c0a785a101ca 0x1e6a064c6670ba6) (w 0x16941fb846f06be 0x112423e85ab0b3e 0x3242d7847b0b5a 0x14643c9814f0b42)) (q (w 0xe841c040c986ce 0xd2c1b2412986e6 0xebc398414f8626 0x78433f415b8bb2) (w 0x1754076853e82eb 0x10e4171831f0656 0xd9e2f182070416 0x82c21c808505cd)))) (q (q (q (w 0x1d54348455b840e 0x75437d45d38406 0x82c21c836708f2 0x177c2ad85b1040e) (w 0x177e180866c86cf 0x1aea2f1c10b033d 0x302333c20b0412 0x8ac178466d80c6)) (q (w 0x1a4602a813e8cff 0x109237dc3030e05 0x8ac17a47318326 0x11ec33d4755814a) (w 0x1d5618187548eeb 0x157a3c0c31f05c5 0xbdc2e8835301be 0x174410582090baa))) (q (q (w 0x25433f479381e2 0x1e7e0b684088f3b 0x6923d0c33b05d9 0xa4411c47a3814a) (w 0x682014c2590052 0x61c0c547a58216 0xab401f824c8317 0x8e2156c25904c6)) (q (w 0x47a11cc02d05d6 0xbae1cb839b02da 0x1e9e0ed847908d9 0x1ea603f808b0919) (w 0x34008801309f1 0x26c03b47ab8a5e 0xb1c165801080ef 0xeac1da863c8f5b)))))))) (q (q (q (q (q (q (q (w 0x58c0db814c8f5f 0x1aba0dbc46908ca 0x70422d46af8892 0x1ece05982f88f63) (w 0x3e437e47b585ae 0x1bcc2c446fd81fa 0x160a3dcc58f0f6f 0x1ef62c087bb85ae)) (q (w 0x3f422487bb0865 0xbca3ddc0fb086a 0xe1c332c1bb0cca 0x160405287a30346) (w 0x19940d143878f76 0x84c3de8665814a 0x10cc1c385870706 0xe7c07e80f701f6))) (q (q (w 0x1ee21c3c449086a 0x3e40d78579077e 0x15e23dcc39f01fa 0x15fc2c783c3035e) (w 0x1cbc1c1821907aa 0x3f407b87b90b0e 0x91a3ddc435073e 0xe6c20084ab05b6)) (q (w 0x131426685890732 0x1cbc1c183dd0446 0x3e43dc84330b0e 0x3dc001800101f6) (w 0xe7c2c5857d01fa 0x1eec1278449086a 0x176a001c3870a2e 0x1bf42c142238156)))) (q (q (q (w 0xe7c001857f0b12 0x3e43db40038b26 0x91e2c9839f01fa 0x91c2c784790ba5) (w 0x75439b8105026a 0x4d600185910b1a 0x14e419086630b05 0x10e439f872500f2)) (q (w 0x91e28b80030b22 0x164412387890b01 0x15e40d785170006 0x4b42bc4003826a) (w 0xe0018585026a 0xabc167867d0b09 0xfdc2c78193083e 0xe641e9857f07ea))) (q (q (w 0x3f407c872f0dfa 0x42c2c383a3086e 0x16242c185930006 0x4d60f886988007) (w 0x163400181a10da6 0x91e04081a68007 0xc3c19285df0b09 0x14e43768581078a)) (q (w 0x164c39f81d30b22 0x198a1c3c1a30376 0x160419084c58872 0x160c03c80a50a72) (w 0x6bc28b83870e4a 0xc2bc812d0b0a 0xe1e33c82f88007 0x8d2266c28504a1))))) (q (q (q (q (w 0x3e437942358522 0xd4423740f981fa 0xc7c33142918892 0x174e0e487a48b1f) (w 0x27c0ce81c30a71 0x110407b80fb00f2 0x19b42edc0030af6 0x6ac2bc45df8606)) (q (w 0xc2bd857f0bbe 0x1ac417745df8b02 0x176c001857b0882 0xac41a783688bb7) (w 0x23c24984ab0563 0x176c1808585064a 0x67422c845b050e 0x15f407b80050002))) (q (q (w 0x2ec16d85810b16 0x15ec22084330bbe 0x607d80fd0006 0x14e2002c3ab0df9) (w 0x40e1808f81ce 0xbca000c0030af6 0x6b42bd40fb8456 0x428b82878006)) (q (w 0xc060d685168003 0x600084490b25 0x15642c5c3530e9d 0x407880df0b0a) (w 0x6001857b0602 0xc0614380f10a2d 0xc042c286c7011d 0x15ec16b82870a2e)))) (q (q (q (w 0xd441b2408f8006 0xc062278432850f 0x1d1414a842d0d75 0x177e15783688bb7) (w 0x44331c33505d9 0x97c13182a7049a 0xc0c031822b0782 0x16042c680050afe)) (q (w 0x15e40008591011e 0x15ec0d685170356 0xc0c11445798006 0x15e4002857f0453) (w 0x164404785810b12 0x15ec0d685170002 0x3e42c940058006 0x142c383af0b12))) (q (q (w 0xa1418a8168811f 0x1cbc1c182a106ca 0x161c1a985890746 0x37c29c80050ab2) (w 0x3c42c2808f01ce 0x421d81ad0a2e 0x15f40a180fd01ee 0x1c5a000c0030af6)) (q (w 0x42c140038746 0x163c9851c8003 0x9ea047c20d06e9 0xa3c11c40f7841a) (w 0x3f62ad800481f3 0x15020a1c3030f39 0xe8c0eb416985fe 0x8e619a84d4841b)))))) (q (q (q (q (q (w 0x1213dc3a10d4d 0x1104357428f86ce 0xd9e21f848e8543 0x56a1bac27f0eb9) (w 0xc9c1b3415b8bc2 0xeb41d9862c86cf 0x123e08287368743 0x1356188831d04cd)) (q (w 0xbea244c4890f05 0x145e11f82dd0162 0x14761b9823f072d 0x14a229cc5e504a1) (w 0x1d222a0c1af0f12 0x77423645598c62 0x90c35a455b87d6 0x432c82f70162))) (q (q (w 0x15ee187836a8af3 0x15f619386cf05c5 0x424084930119 0x2942e787a28903) (w 0x15fe19286d08927 0x83c2c0c34505e5 0xbca2c1c26b04ee 0xd4c30e4585846e)) (q (w 0xd442bb458786ae 0x15422c3c5870ace 0x2942e545898d56 0x9e411b85808b1b) (w 0x75418180a504de 0x48c0d4423783a6 0x1b4c0e981d50b06 0x7e42c68223046e)))) (q (q (q (w 0xc342c24123814a 0x48c03b80cb04da 0xc0c11180a501be 0x1de2c681d30392) (w 0x68a065c0a50b05 0xd9203bc0a500ee 0x1ae42d941238b0e 0x88c34880ca8393)) (q (w 0x1d7a065c1d303aa 0x42c09f80cb00c6 0x302065c07703fe 0x1dc05287a30262) (w 0x32c09b80c0846f 0x1dc3d182370f1a 0x4c2824077814a 0x32e2868011001a))) (q (q (w 0x1a3211bc42d0b2d 0xe0c1c0828507ae 0xd64237426d8002 0xd7c1c3430d889e) (w 0xd6c17c43878166 0x9fc1b243d78166 0x4201450586d2 0x1e00080068807)) (q (w 0x121a246c0010919 0x424544878002 0x12be00084ae8917 0x12b2258c0010961) (w 0x424244ad8002 0x51e0008146890b 0xb822c0c0010d19 0x42d342e18002))))) (q (q (q (q (w 0x600087a88b07 0x143a2c2c48b095d 0x47a287c5f9057a 0xa92256c4ad0946) (w 0x4427d42a586e6 0x16363128013001a 0x10922c8c48d04cd 0x14ca2c9c2cf07ce)) (q (w 0x165e187831f08d6 0x9e09f80270275 0x104a2d3c7210191 0x173e1fe846f052e) (w 0x17861ae823d05ed 0x8fc120800101ed 0x1e003849881ef 0x135a24cc0710901))) (q (q (w 0x16422f2c34f0696 0xc0c17a4679842a 0xbca17ac22d0146 0xd7c3d9467d8156) (w 0x190c0c985a88d1b 0x1a9e1a886568d23 0x1892357c3cf08cd 0x134412446b1825a)) (q (w 0x69c2a846b589ae 0x2943038079013a 0x1b3e35786468d73 0x1a461d383ad0d21) (w 0x16a2368c1af0f55 0x6b42e146f3835e 0x1c5e11583888dfb 0xf6c2c04721879e)))) (q (q (q (w 0xd9419286ce87b7 0x7fc2b8855106ae 0x192c06f80e70402 0x9d413c85a90da2) (w 0x16a62d486b104de 0x52c23386eb0df9 0x19d2358c647079e 0x5ec23d858d0582)) (q (w 0x9e413a81910196 0x64c32183f704de 0x191c358864b0b52 0xb0407886248d63) (w 0x644065817b0cea 0xfdc137827904ea 0x192c2d481930c86 0x15c2358c6b10a5e))) (q (q (w 0x185c1c386cf81ca 0xb0431283050f56 0x9e413a826f0cea 0x3b41a346d187ee) (w 0x18941e0872106e2 0xf5415782c10c62 0x1b9438a86750692 0x114c1fb827904de)) (q (w 0x3c403b43478892 0x1a4436883468693 0x32c0c986430c96 0x9bc13c82750322) (w 0xd1e358817b0b52 0xd1c2fa82bf0ce9 0x9d40c880cb02f6 0x190c1fb826f04f2))))))) (q (q (q (q (q (q (w 0x80432585a90326 0x52c37586ae8197 0x32c31d417b8c8e 0x80609680c88197) (w 0x5ec23d834308d5 0xf3c13c826f0c8e 0xafe38282f284f3 0x54e0a981570701)) (q (w 0xd0e225831708ad 0x11621a3c3fb0b01 0xd4430b43718892 0x16a6110857887f7) (w 0x122e175848b0949 0x1542252c3250aa1 0xb4c1b5832501d6 0xabc13a826f0c4a))) (q (q (w 0xf0c379426f82f6 0xf3c1e8841d04eb 0x9bc37e46318196 0xf3c1e884210c62) (w 0x185a137c6430196 0x10741cf8255047e 0xb44286804d055e 0xf4421082cf0bea)) (q (w 0x9bc32180cb079e 0xda2026c52f0c76 0x32c20f82af07f6 0xba2137c3cf07a2) (w 0xd4428042d1863e 0x140631d8617083f 0x11f4312826f0c95 0x12941e2426f8c86)))) (q (q (q (w 0x191a252c1bb03a6 0x189432584790a02 0x11ba280c64308fa 0x17d2318c3550802) (w 0x134137850104ea 0xb12026c6430a5e 0x914001426f87ca 0x2d4246411d823a)) (q (w 0x6f422c40b18162 0x6b42974275889a 0x189423d817b0b86 0x1c2432542c58c8e) (w 0xb1602682c50c76 0x170c375872908d5 0xb141e7814b035a 0x16220a5c6470a5e))) (q (q (w 0x170c3a786070eb6 0x14bc162814b035a 0x192c1fd86248297 0x6b42e1817b08f6) (w 0x5ee323814b0a5e 0x52c325835f0d9d 0x1d5c2b842c58c2e 0x189423f8357094a)) (q (w 0x6b42e1864b058a 0x103c0a5817b08a6 0x136065852f009a 0x10d40a5c2d70af9) (w 0xb1635c804c82f7 0xf960d481190739 0xfee31280f10099 0x7543c4872504f1))))) (q (q (q (q (w 0xe6213cc04d08a6 0x11fe1fb86e50856 0x13407786c90a19 0x11e4323450187f6) (w 0x12940d1450d8842 0xfec13c8647058a 0xd4428042798c96 0x1432162c3fb0c96)) (q (w 0xda42a882af0542 0xf44162864301ce 0xd4402680cb079e 0xfec32582790b86) (w 0x5ac0b78398809b 0x9e605180c08197 0x1262026c04d0c2d 0x91417d42c58072))) (q (q (w 0xb8a1e7c0b1091a 0x19da10fc21f0996 0xd7417b83d1853a 0x12dc271833087f7) (w 0x10e418b87508663 0x12961ef84588933 0x2ba254c1b50951 0x2be39f87370056)) (q (w 0x116225bc1af0191 0x1b9c2ba444d889a 0x37407685688997 0x140639f863489c7) (w 0x195c0d9816f03cd 0x52c133450d8cee 0x14be1ac835d0892 0x77a2a8c29506d1)))) (q (q (q (w 0x8f42c841df813a 0x1c942ab45718436 0x16ec076853c8afb 0x77c2ab457d8afa) (w 0x4540b0846a8b13 0xddc39b80a70b87 0x146c29985130e7a 0x17d6190831f061e)) (q (w 0x155a303c0e70aa9 0x3bc27f461781ce 0x17a42e1462581ce 0x1c4c35245c38e6e) (w 0x11e4313863b88fe 0x18a431586210cf6 0x1c942a4830f0656 0x16ec29384c50c87))) (q (q (w 0x170c2aa4647896e 0xddc39e85f501ce 0x170e190831f061e 0x169c2fac0e70a79) (w 0xc8425b85c30c97 0x14d22e1c12d0c8e 0x170c26246178c2e 0xabc0c184188b87)) (q (w 0x14c412f825900a6 0x1484329852a80a7 0xf4c1f3838500a6 0x29c39b84f90b2e) (w 0xc1c29985130d82 0x1cf416b82df0a52 0x152a029c31f0642 0xfdc35a418381ce)))))) (q (q (q (q (q (w 0x9741578413053a 0x106611d854300ae 0x154c20c86530a99 0x11ac23c83d3070a) (w 0x17a404980150cf6 0x77e0ef873f0e6e 0x60c0ef87250aa9 0x84c11d803900a6)) (q (w 0x196417382f70e86 0x12dc00282d70872 0x1cf418e8311061e 0x12dc30b831f0642) (w 0x4b432383210b86 0x4b432383210c96 0xca42c84053898a 0x14d20c1c0870632))) (q (q (w 0xa7420941df8b12 0x190c2934329852a 0xf121c2c4b7025a 0x4b439f86290d7a) (w 0x65c0298079070a 0x1066228872a870b 0x11cc14e844f04cd 0x3dc180458988ea)) (q (w 0xb5c10c82150ae2 0xef412c40f780fe 0x16ea10cc305059e 0xc061c2812d0356) (w 0x134a1c2c73f0a35 0x1b5c23784a9053a 0x11ca254c743085e 0x13522cbc4510366)))) (q (q (q (w 0x190e3a185c38aa2 0x2e414e849b09a9 0x14228841908de 0x170a26ac0390e86) (w 0x14ca2e1c743000a 0x5b409746078c0e 0x1ac06c464782ce 0x9241ca812e80d7)) (q (w 0x12bc03587670302 0x1ae3a184750c8e 0x1b206cc6250709 0x79406b84af0302) (w 0x134c25a84cf00d6 0x154401c8743000a 0x31405c860701b2 0x170c248849d0936))) (q (q (w 0xb6418e831f09aa 0x8400e801f05c6 0x1e403884810032 0xe40d580530906) (w 0x10e4180865905ee 0x6625b800505ae 0x76193831709ad 0x64035c12d0c55)) (q (w 0xbdc01082c480db 0xb5c21c865905c6 0x1cfc2e440b9800a 0x2e624180b8818b) (w 0x194206bc3210c2d 0x35c05c40d9818a 0x14c0368019096e 0x9042b840198356))))) (q (q (q (q (w 0x38429b4053842a 0x35e23d862a80db 0x38631487370b75 0xc8432881df0b91) (w 0x6ac00c84b706a2 0x9261af86708483 0x12dc12085270c56 0x1314120c12d0032)) (q (w 0x60e03e8182858b 0xb66314873f0b75 0xb1403c81ab025a 0xc041a880d88603) (w 0x6ac00c82c500f2 0xc061f68112858b 0x7ba0a6c04d0299 0x1341f841ef809a))) (q (q (w 0xe5602686d2863b 0x1c720e5c04d0395 0x1340e743f1809a 0x36026800c839f) (w 0x4a008c04d0021 0x1340c74013809a 0x6de02681b6831f 0x1eb20c5c04d0315)) (q (w 0x9f41b5404d809a 0x124607785028903 0x4ac00c83510c81 0x127621c87808937) (w 0x1a257c12d0c41 0x12ba003c00500e2 0x1af422f449b8936 0x117e1e383cd0b82)))) (q (q (q (w 0x115c22d81c507c5 0x13ac01b83b90856 0x1234374823f008e 0x120413386b70956) (w 0xd3c25b800500fa 0xc7c09580190696 0x10e416b849d0042 0x1ba4038808c808f)) (q (w 0x1413386b7092e 0x117c02384810042 0xb5c162831f093a 0x1e40d584b70872) (w 0x641a5834f0936 0x1bb431540478256 0x68c39281bb0a92 0x12dc09685270b76))) (q (q (w 0x11c03c812b0356 0x149c0728514808f 0x3c42a440718ce2 0x19742a443b981ce) (w 0x4ac02382c488bf 0x120618f84c4808f 0x12dc0d3857d0a69 0x11c240812b0356)) (q (w 0x1c2023c12b058a 0x11c1af8351096e 0xb0a023c12b0032 0x15720bec17f02fa) (w 0x3fc0cf851b01be 0xc6018817f825e 0xc417d803302fd 0x16041b5811b02fa))))))))) (q (q (q (q (q (q (q (q (w 0x1e400281bb038a 0x5f60be836a8063 0x13040a2803502e2 0x134c279840504ce) (w 0x4ba01ac11b000a 0xd417d803302fa 0xf7c1ea85810236 0x14018846106fa)) (q (w 0x1794243811d0e72 0x141a9834f0696 0x6425b81ab00d6 0xd9c043807d0256) (w 0xb5c17180470d96 0x65439340318872 0xc4224852f0d8a 0x10e416b82e30e72))) (q (q (w 0x12dc00281ab0032 0xc603e80470256 0x6425b83510c2d 0xce03580310256) (w 0xde404680730865 0x112429786c5092e 0xb5c17182210066 0x140d580190872)) (q (w 0xc4023812b096e 0x39c2a44031898a 0x1c9a01ac5270067 0x12140e3406b88aa) (w 0xcac100803480e7 0x4ac25b8031063e 0x67c07f83ca8063 0x137a01ac09d03a6)))) (q (q (q (w 0x170401a854f0656 0x12dc21c80310a5a 0xc6023812b0356 0x194426280790189) (w 0x4ac00c81ab06a2 0x1e4416c40198062 0xc40d5812d0032 0xd61af80708033)) (q (w 0x64018812b0481 0xc60c182e68033 0x154a023c0190191 0x3942bb407d81ba) (w 0x23606e855c810f 0x10e42e484bb0a69 0x46e078862a818b 0x14da08ec3050cd9))) (q (q (w 0x4be271854901ca 0x144a0a2c1210729 0xfa41c5417181da 0x154a0bec3bf020e) (w 0x37c2c3417f81ce 0x155a08dc11b0307 0x161c262808101ba 0x2040768556832b)) (q (w 0x65431584c50a6a 0x37c34140818a6a 0x20608d8080832b 0xbaa0e3c10d0279) (w 0x2142dd4037806e 0x7dc0d442418a4e 0x144c044851a83ef 0x1b42a442c38d9a))))) (q (q (q (q (w 0xf0c38d406d81b6 0xb160d6852681b7 0x155c18f80ed0c55 0x139a16cc0810656) (w 0xc8434a85570d82 0xbae0ea85e90b0e 0x172417587750c55 0x2040d68651061e)) (q (w 0x14d416c80190b5e 0x10e425d40818236 0x1e04580068237 0xc2a05cc0b90989) (w 0xf0c21142d98896 0x14c01842eb859e 0xc6421c82d7047a 0x8f60f6814c8063))) (q (q (w 0x42c08482890bf5 0x1d0411f81330262 0x1d3c32086e70476 0x1964059857705ee) (w 0x642d782d705be 0x2cc06e85768033 0x31419085570cb2 0xb7c31583070032)) (q (w 0x66040853505ae 0x14d432c80b3010d 0x2e200cc0810032 0x19442e481df0642) (w 0x2ec040862b0e9e 0x20600c80f10032 0xb5c07386c70aad 0x2e61108590810f)))) (q (q (q (w 0x6404080870c55 0x1d3a00cc01901e2 0xe14299408186a2 0x2c414a8266810f) (w 0x20c1b4872d0a0a 0x21a062c20906a2 0x196403c80c50102 0xb5c00c86bb06a2)) (q (w 0x15e439f863e8263 0x1cf42f185010442 0xe02099c08705ae 0xdcc07f81df87a6) (w 0x14ac294873708d6 0x88639e87a50a66 0xb5c31f85a90c69 0xa409b825a8513))) (q (q (w 0x11ac23c83ef051a 0xa2439b848f0cf6 0xb7c39e87a50442 0x136a09bc2130872) (w 0x29c04b85630d2a 0x14842a185f90166 0xd841838133026e 0xe411d820905be)) (q (w 0x12041a886590d76 0xc4418782e70506 0xb5c09882e50642 0x25e02384390032) (w 0x178410d85830441 0x1aec1048351012e 0xc3c17382830902 0x4c417283210622)))))) (q (q (q (q (q (w 0x11c21c801905ae 0x14f4059808c812f 0xd4432c80970a36 0xb5c09882e50642) (w 0x1532046c4390032 0x82429783cf0cba 0x20c03d807905ae 0x23421c8071048e)) (q (w 0x14ba03dc01906be 0x56a04bc4390162 0xbec04b828f0b96 0xb5c038808300f6) (w 0x114c1af808d008e 0x1b9a03dc0790032 0x23409740838242 0x6403d81a706be))) (q (q (w 0x25e072855c80f7 0x23403d80b18b76 0x18a203dc01906be 0x48426541318e7e) (w 0x4ce0d181d50dd6 0x1b9c0dc81210299 0xab4175413783de 0x158c0d3c1930786)) (q (w 0xa4c1b7836d01f2 0x15b423d8775054a 0x1d409b85690ad6 0x123c05787a501fe) (w 0x138c21c82df0e6e 0x2be099866b03aa 0x23400c835f00f6 0x20c0e7407b808e)))) (q (q (q (w 0x1ec05840838346 0x1ee00c835f011a 0x48407cc3950345 0x195c0f080790352) (w 0x1cfc2aa42218032 0x21c3da81328513 0x11c03d822100f2 0x10cc1c9808e810f)) (q (w 0x165c22681b500d6 0x1ad2035c44908de 0x12a402984330726 0xe421c81e7016e) (w 0x81c26984bf02de 0xb5c17b846f053a 0x81c14e84d300d6 0xc5c17382f708de))) (q (q (w 0x195c2628659064e 0x6421c82d70892 0x11c04680ae811f 0x2be03d8087011e) (w 0x14ac233837303bd 0x1cdc3d280ff0a52 0x149c29981d508f6 0x11c21c80af0f6a)) (q (w 0x1ec043808f011a 0x21e05c852880f7 0x1572057c0ed0585 0x16ec28d80e50e16) (w 0x1ee00c808d00f6 0x174c1e0818b0281 0x19c403d408d8216 0x2e600c835f06a2))))) (q (q (q (q (w 0xd943a783210511 0x1af4376413381ce 0x3c409983b90262 0x4ce09286ac8263) (w 0x1d9c36485430aa6 0xd9419084ff002a 0x8f20dac0e701de 0x123c349822183e2)) (q (w 0x23c0da84fb0c52 0x1e404980a1017e 0x11c00c80f10262 0x14f2047c0b900f6) (w 0x23c34d80e70906 0x19e203dc07b0172 0xffc238408f8436 0x10e412082e68173))) (q (q (w 0xcac03640bf832e 0xd7c1a8867080db 0x6b427c41318032 0x8f61ff8414836b) (w 0xd7c07281ad0a29 0xb1403d80190262 0x6403d813106a2 0x90607285268263)) (q (w 0x1fc04584870039 0x149a00ec2e705c6 0x79c05983b902e2 0x12d426984bd00d6) (w 0x11240a58317063e 0xa7400e816f088e 0x3f417b80390cee 0x161200ec2d70872)))) (q (q (q (w 0x1ec42cb807f0116 0x5bc00e83c505ca 0x196417b86770072 0xb5c224865701fa) (w 0x4c403d80190872 0x1ae076854c803b 0xe424686430065 0xbdc03f80890116)) (q (w 0x10e416b865905ce 0x14098807b0032 0xb9a0a5c0f10176 0x65c21c82d7015e) (w 0x2ba0b8c14b00f6 0x123432140af832e 0xbdc03f808b0072 0xb5c07e865905ce))) (q (q (w 0x4c403d80190872 0x22c0b880be8117 0x22e03d82d70296 0xc42c180b700e1) (w 0x178411f806b0632 0xd8414182070436 0xc616b82f70072 0x3b409780b30a25)) (q (w 0x21a035c65906c2 0x14ac05b83e70486 0x64c1e185150e36 0x14c4290824108f6) (w 0xe41b082070a66 0x21e16b82f7035a 0x12f40f380b30a55 0x59c0a88451028e))))))) (q (q (q (q (q (q (w 0xca420b846f08ea 0x18ec35a8295053a 0xc40358319010e 0xb5c32c82f70072) (w 0x74098807b0032 0x3c40458283040e 0x464106852a8063 0x9c08b813a80d7)) (q (w 0x14c05b8194810f 0x8fc31083110642 0xbdc018808b040e 0x14e098865905ae) (w 0x150a05fc0e70a99 0x177c12e40fd81ce 0xcc40bf80630786 0x4bc18883b8825f))) (q (q (w 0x84c05f824301fa 0x4be11d8283040e 0x6343448017022d 0x99c20683f1091a) (w 0x4fc12182c90242 0x18c0a0862104ba 0x17bc05b81930786 0x18a4338862708f2)) (q (w 0xb5c09786c70632 0x81c109830f032e 0x2de01c823b0506 0x18ec05f86c70c41) (w 0x196417b8053016e 0x4c403d801905ae 0x14e018808b003a 0x188418885830a55)))) (q (q (q (w 0xb5c17b85e1047e 0x2de14182070436 0x64c05fc4790405 0x18ec1f88627025f) (w 0x15a40f986210d32 0x52e29386290166 0x150c05980dd0ac5 0x177c01441678a42)) (q (w 0x14c43d383c307ce 0xc3c0d685330a26 0x8ec0a5832102ce 0x7432c82d705ee) (w 0xb7c1838019016e 0x4c404580530062 0x154435a402980f6 0x52c18880290c76))) (q (q (w 0xe41418207003a 0x2dc32c82d705ee 0x4c4045803100a6 0x354185401d8032) (w 0x3dc0478589085e 0x1fc17182150bc2 0xb9417b80390002 0x150a000c2d70872)) (q (w 0xe4003800101d2 0x6432c811d05ee 0x1e408d80050262 0xb5c21c82e50112) (w 0xca000c07b003a 0x1ec26283650112 0xa6164840c8033 0x7409880010031))))) (q (q (q (q (w 0x2bc1b285268003 0x7408d8131098a 0x11c00082d700f6 0x6613f82508003) (w 0xd7c31180e50add 0xf241e6846f06a2 0x600086490002 0xbda00ec5870c55)) (q (w 0xc616b8659018a 0x1082019c15700e5 0x11dc3bb40478816 0x1ce1fb86f480a7) (w 0x5040b981cf0f49 0x42c03183c1027a 0x1fe39d823c80f7 0xe3c1c5802d0469))) (q (q (w 0x22e12182fc805b 0x9b2047c3d907b5 0x9ac1f740af8856 0xb601685e2816f) (w 0x22a062c23f04f5 0x40c2c0408b86ba 0x914121859081ab 0xfac110820281d3)) (q (w 0x2242ab40f78326 0x80c1f581ee8113 0xff4057411b88ce 0x106423a847307fe) (w 0xe24180838e815f 0x8bc088838e823b 0x16841d9861e8223 0x4f60d580c88263)))) (q (q (q (w 0x17ba0a5c7230b35 0x62c09f415781e2 0x1884190828682cf 0x14ac073854d01e2) (w 0x1b1c0bf41718c82 0x16941db863c82e7 0x14c4350852882ff 0x16ac35085a2831b)) (q (w 0x79e350856a839f 0x1a842a584830c3d 0x39c07881e706be 0x1b1c31341e781be) (w 0x39c0788553041b 0x17dc319807b0b8a 0x18da0f3c2d703ce 0x79c10ac64f0d42))) (q (q (w 0x17120c6c18d039e 0x18cc313807b02e6 0x11ec2fb85ab0a62 0xe9c1d1818d08f2) (w 0x5c416b8001075a 0x1c6c36f852680f7 0x14a4289818b07ce 0xe7c29085190a62)) (q (w 0x5dc20e41738002 0xfc41f3818d82ce 0x3f42a5818b00c6 0x76c0e6853b0aa6) (w 0x168c2c985a0839f 0xf9c30f41e78b36 0x59c0bb82eb083a 0x1b7c0f3815700c6)))))) (q (q (q (q (q (w 0x55e000839f031e 0x16ac031812102cd 0x7341f881570bee 0x5cc0e78001073e) (w 0xe7c03d81db039a 0x41d183a7075a 0x62c0c6415782e2 0x1714334806307e2)) (q (w 0x55c2da851b0b2a 0x1ec0ea81cd08a6 0xe8c1d383ad073e 0x17120abc1710002) (w 0x11e423d8553041a 0x75400083a702ae 0x5c416b807b03b6 0x1ec1d5800080f7))) (q (q (w 0x123c110407b82e2 0x189c350861e82af 0x171407b879882e3 0x136a0b9c1ad0b2a) (w 0x5de009800d0022 0x16ec0c980f70e35 0x6b42ca85b50b8a 0x6bc000839f02e6)) (q (w 0x6361d185a482e7 0x7361b2830f0cf5 0x12dc0c981570405 0x1ed42b941cf82e6) (w 0x7340e7862701ca 0x6b42df417382e6 0x76e00083a7039f 0x76c0bf87a50c59)))) (q (q (q (w 0x41d783a7081e 0xe8c320417382e6 0x79e0d685c883b7 0x1682106c3a70c81) (w 0x86e1a8835f0f36 0x10940f9836f0ad1 0x64c07b820308da 0x6bc000839f0436)) (q (w 0x86e0b9835106be 0x86c31380e50ae5 0x86e0b9835106be 0x8be30f80e50ad5) (w 0xd441af81ad0161 0x1e9411740b182e6 0xe9c1d780b102fe 0xd7c000821b081e))) (q (q (w 0x16ba058c17306a2 0x1ec058821b835e 0x17ec38d801c845f 0x64c15180f703e6) (w 0x41cf83af0c9e 0x8bc03d80b102e6 0x741068214803b 0x7603d80b10002)) (q (w 0x1a62043c121010d 0x7641f880c90442 0x7603d801d035e 0x2c62e283a70b7d) (w 0x1ec0008173835a 0x2106c01d08f2 0x85600e84790bba 0x8be2d583a702fd))))) (q (q (q (q (w 0x8d631983a70c59 0x6bc10a822f0f4a 0x11e4000807b041a 0x7610681d5003a) (w 0x1ec00083ab039d 0x42c016407b803a 0x93c16f84890c5a 0xeac1cf83b103aa)) (q (w 0x7600e807b0002 0xb82016c3f9068d 0x10d4362407b8506 0x83616d83d6839f) (w 0x1b22003c085000d 0x81c35b408586ae 0x85610486b4840f 0x3a2047c3c7011d))) (q (q (w 0x11e407b40e98412 0xb61e4802c81ef 0x87a104c43508b5 0xf2c136421f8886) (w 0x8ee1d2851c845f 0x6361d0818d0b45 0x8f62d083ad0c41 0x90628c83ad0a55)) (q (w 0x9b61d383ad0b55 0xc61a887430061 0x9fe2d783ad0c81 0x52e391837f0295) (w 0x16fa0edc1db0c6d 0x1882144c5bd0746 0xe4417b428d8d02 0x14a41d1852a851f)))) (q (q (q (w 0xec41d185f2854b 0x17c41d5862c85c3 0x177411a42e185c2 0xb9e085838e846b) (w 0xbee29880630bed 0xc062fb83a70be5 0x45a182c3510a69 0x45e09d802702c2)) (q (w 0x5861f881f90d31 0x1c2183c33b0f29 0x4c107407186c2 0x8c611982310022) (w 0x13ea119c30f0ee1 0x101a185c0950146 0x7fc02343118962 0x882023c3f108c6))) (q (q (w 0xc66101842507d6 0x14c2034c06902b1 0x18c3564159835a 0x3d4030813e864f) (w 0xaf42f940618242 0x10c415f43298a16 0xcc608281a0857f 0x46e0ea81930235)) (q (w 0x17a40ae86a10229 0x75408d87370eae 0x57609e85ba8237 0x452034c18100d1) (w 0x4560ea87370bd2 0xddc20781d502e1 0x60621482be82e3 0x4d415fc3f108d1)))))))) (q (q (q (q (q (q (q (w 0x5e41558046868f 0x64c09082210546 0xcd42c6840b0292 0xb2418c4047867e) (w 0x119a0a4c1930786 0x11e02383f101ee 0xc020bcc1ad0b75 0x19ec2e442ab8f5e)) (q (w 0xc6607785108603 0x46c2ad82330aed 0x85208ac5c9022a 0x4f408a411b8a0a) (w 0x8560e6855c822b 0x16041e9810100d1 0xad40dd846503d2 0x39c28182030a7a))) (q (q (w 0x3bc0b2818903e2 0x73410a8419057e 0xc3c1b485050e86 0xbd4249406986ca) (w 0x1a606f80688203 0xc3c034867b0b4d 0xd44333813d06ca 0x16f2034c0c9022a)) (q (w 0x1a42d1813d0a82 0x149c3c485ba80d3 0x4562d081af027a 0x8b433e406980d2) (w 0x17240ea86a08313 0x4f43bb830f050e 0x5c40ae41cd80d2 0x1722034c1cd00d2)))) (q (q (q (w 0x214248415d83aa 0x169c2e280df0aba 0x4f40ae81d5027a 0x1a2c06c415d80d2) (w 0x4f40d780d98a6a 0x5c6064801d08a6 0x73607786c90a05 0x7a6372842d0ca5)) (q (w 0x80e115830305d9 0x8562e287890a61 0x5740b883510f2d 0x5c6181867e82bb) (w 0x7d208ac15d0229 0xda20aec3f90486 0x1c4432d422d8bb6 0xd4438386530232))) (q (q (w 0x10c401b82fc8467 0x45201bc653047e 0x85215ac36108f2 0x3240d7813d039a) (w 0x14aa0e6c789056a 0x73429a85310c76 0x73615a80c9035e 0x74229835101b1)) (q (w 0x4f406481af039a 0x3641db821481b3 0x4f406481af056a 0x193c160831881b3) (w 0x8560f28474839b 0xad6364863b0a15 0xb6c251863109ad 0x1d0c3298037085a))))) (q (q (q (q (w 0xcd623c87308633 0xc0c03183c104c5 0xc64194434b8456 0x1409580ef0a22) (w 0x36415e824f0176 0x1dda15ec3690a0a 0x11e419a82af0af6 0xd1a194c3e7077e)) (q (w 0x7c40db436788f2 0x254274869303fa 0xbec18182f50182 0xad20dbc0bb0bee) (w 0xd9c0db81cd01de 0xc3c1b482bd01b2 0x8ec31c41b786ca 0x5b43b741cd8792))) (q (q (w 0x73411d86ff096a 0x94400d822682db 0x60c0db401b84aa 0xafc35480868307) (w 0xca423c81930786 0x21c31d8530810f 0xabc18783190a42 0x14ac1b483650a0a)) (q (w 0x14d41828005032e 0x6de0c180d90256 0x88c04d869309f1 0x36428d838502ae) (w 0x6b40c1c1b70306 0xc6404385b4836f 0xd9428282af061e 0x16c406c812b06d2)))) (q (q (q (w 0x21c31d85c4810f 0x16fa043c1b70b92 0x13a2043c087036e 0x60a0dbc05900be) (w 0x21e043835103ce 0x4be0ea8157025d 0x11aa0e6c0d9010e 0x18cc21b837303be)) (q (w 0x75439b87a501fe 0x3641b2830f039a 0x49405b41cd810e 0x1e9404d81a908d6) (w 0x75439f848f02ae 0x3640438223081e 0x2de0e68365061e 0x20c34a809b09cd))) (q (q (w 0x1aca041c5870446 0xd4404141578782 0x36404380b70107 0x7360858736816f) (w 0x36405b812f0c79 0x83408d41df810e 0x15b411680b305fa 0x13dc01786950df2)) (q (w 0x18e4320873f0136 0x2dc0ef82230306 0x36404180d9010e 0xe9c2984083810e) (w 0x8a400840878a56 0x198c12f82a7049a 0x8ac18180630696 0x8d41558087016f)))))) (q (q (q (q (q (w 0x103420e411b873e 0x4841f880f70292 0x18c356819308f2 0x364041839f05c2) (w 0x1ddc19f82d281ef 0xcd4077841d0552 0x5261f3819308f2 0x3641b080f7016e)) (q (w 0xa2207bc083073e 0x364152812f035a 0xe220c1c0f70106 0x8e415481df8462) (w 0x64c23c8335083a 0x1c5c1cf830907ce 0xd8407b818307ce 0x3de041839f01b2))) (q (q (w 0x60e32083ab0bf5 0x46c11582e702e5 0xe7c06c82350556 0x1a2041c0f70106) (w 0x13f2034c4790402 0x2943d186fb02be 0x8fc0f983e481b3 0x7a41af856907ee)) (q (w 0x20c08a80d70bde 0x52c04186210c4e 0x16ea034c20100d2 0x1a4293813d01b2) (w 0x1a606481af0106 0x17242eb8387012d 0x98c01f8258812f 0x1a6100806881b3)))) (q (q (q (w 0x20c23c8047068d 0x17bc062862a808f 0x31604186270c3e 0x3040f086930615) (w 0x37c2b4835f0d4a 0x20c02386270c56 0x8ba07bc30300c6 0x9140b584ad0206)) (q (w 0x75c18686a50832 0x10dc1fb835f04f6 0x3dc062411586e6 0x1a40418527008e) (w 0x11e419d8346808f 0x11a062c04700d2 0x57408a40f781e2 0x14a429680050256))) (q (q (w 0x1c629a80710a62 0x11ec038867b0a35 0xcec062823501ee 0x5e2023c069008e) (w 0x20c0238069025e 0xcec1a3806880e3 0xc02038c47900e2 0xa4a062c47b0676)) (q (w 0x20c0d685bb03aa 0x15a207bc071008e 0xe1c08ac1190dce 0x3dc06b83f703ae) (w 0x11c041861f0c4e 0x19ea06bc071046a 0x25a07bc47b0676 0x11c06b80f7035a))))) (q (q (q (q (w 0x2ac27c404780e2 0xb24166800c80e3 0x35e025821c812f 0x2d605a824505f9) (w 0x3de11f85170915 0x18aa029c33b00a5 0x3c429a412b8106 0xf0405b412b8256)) (q (w 0x5261df81488297 0x7a41ce835f0229 0x8fc0a4862707ee 0x149c0a580830bde) (w 0x4ac02380690106 0x14541af863a822b 0x4ac078853101ca 0x456023811500a6))) (q (q (w 0x14c2f780b70a4d 0x4541cf811b0756 0x4560418069008e 0x6b42dd810b01c1) (w 0x314070c08308a6 0x1a40238115035a 0x46e072871e818b 0xcec3ba85c503d2)) (q (w 0x14e0d680e100a6 0x14c3ba83070b69 0x38419d81ad018a 0x11e0348047022a) (w 0x14ac04180f10c41 0x1dd42df4053808e 0x20c310833b035a 0x12ca023c053008e)))) (q (q (q (w 0x1a8c0574053890a 0x17602e827880d3 0xf8a041c0ab0e1d 0x10c417b40af850a) (w 0x16e2062c4ed052e 0x1492070c525035a 0x742dc4115835a 0x7426e412b8b6e)) (q (w 0x11c2db4149808e 0x75409782928297 0x5ae23d820102bb 0x5ac0a5c1ad0295) (w 0x52a0b5c0470a46 0x5ac0238523039a 0x16e408a814b8402 0xcec23d867b0296))) (q (q (w 0x5720a5c14b0bfa 0x7423d80e1039a 0x79405c40e18296 0x3c407082008173) (w 0x1174213846081c3 0x57618982668297 0x1ce422d844b011d 0xd64329416b864a)) (q (w 0x11c2ff417385b6 0x11c0954179803a 0xa0c00c412b8b72 0x73614d85808033) (w 0xe5a029c0530309 0x1daa0c2c3990eda 0x6bc27c41d78626 0x83622486d883d3))))))) (q (q (q (q (q (q (w 0x13440c2421d863e 0x1562114c4d7030b 0x103c1cf83af063a 0x5dc18181b4845b) (w 0x8be135827104ee 0x40c225832d0059 0x9d42d9814b0826 0x70c1ea84450252)) (q (w 0x83c11782ec805b 0xd1404f81b48463 0x9c413b87530292 0x136211cc23104d6) (w 0xabc1cf83c1005a 0x2b4031825b04be 0x1e8419e84e5002a 0x83c10282f10472))) (q (q (w 0x130c0cb81770422 0x9ac13882310356 0xf0418e402d84ee 0x13dc117802c8463) (w 0x41d384f6805b 0x9dc016875309ba 0xbca016c27104d6 0x8be18783250daa)) (q (w 0x52c07f81bb0341 0x136411cc3d50cc2 0x8bc207831d0477 0x426e82ff0b1a) (w 0x83c016851f045a 0x5dc3a9814909ca 0x916135827104ee 0x8bc12283c10475)))) (q (q (q (w 0x13940bb82ff0b1a 0x524116800109ba 0x9ac1388753041e 0x8ee016851f04ee) (w 0xc3c11c82310ab1 0x426e823b05da 0x103c0a4822d09ca 0x9dc0bb8753041e)) (q (w 0xb428f826b04e2 0x83c38181e8845b 0x8c600084dd0986 0x9dc0bb830303d1) (w 0x8b4261826b04e2 0x8b4016851f0462 0x9c43a9800109ba 0x130c1db827704d6))) (q (q (w 0xed43bd402d845a 0x1d4c0a484e5005a 0xb613b826b04e2 0x6fc0e2807f0b01) (w 0x13da03fc32d0636 0x1162016c4e7005a 0x526258808f038a 0x73c2e7807f0b65)) (q (w 0x67203fc3d50892 0x1aaa0bbc43f0db6 0x7a606f819d8b0e 0x3da116c31f0ca1) (w 0x139a022c04b008a 0xa8a025c68f024a 0xe5402540f788fa 0x42411086990352))))) (q (q (q (q (w 0x18340f3821b020a 0x39c0f485568097 0x3c431580470ca2 0x12c29a861d0c1a) (w 0x6760ce85568097 0xd120f3c27d044d 0x2b20f4c26904e6 0x2c431d40098012)) (q (w 0x2b61af85bf0b8a 0x64c17583f50ced 0x2cc32f85b5015a 0x39428d855d06be) (w 0x171c2df820101e2 0x46c38440ad8256 0x171409585c70b7e 0x16a056c0ad08fa))) (q (q (w 0x91c28d405b8322 0x131c00d411b8a7a 0x81e01082068037 0x86e07d83830b79) (w 0x2f404c807b003e 0x3a400b80490a3e 0x16dc09285bf016a 0xc3c17e85c10002)) (q (w 0x8410d40178b6a 0x147c05e80990122 0x9c021805901fe 0x125400b86ad0276) (w 0xc3c2da84d70786 0xd942828767052a 0x10c416e82fd06d2 0x16c400082f90b6e)))) (q (q (q (w 0x16ec06681930b82 0x71a00bc0b301da 0x264179401f80be 0xc3c18f85b70456) (w 0x7c28f85b90ee2 0x7e09585c7073e 0x7c02c86ad0161 0x157407685bb0512)) (q (w 0x31c0dc401f81ba 0x41c28f8221029a 0x4840e58125021a 0x16dc2c585b88043) (w 0x7c144802102ae 0x3742ae812b0b8e 0x171200fc0ed0b76 0x10d40a780170d92))) (q (q (w 0x16e409583530b8e 0x134c25f850c802f 0x2600780088043 0x312007c43506e1) (w 0x13240f34027852a 0x8c0aa837d015e 0x10e21e81d68047 0x14c2024c02d09d1)) (q (w 0x430c405f835e 0xe54087407b8c12 0x46c2db40918442 0x26c03840af8b8e) (w 0x2c6181805c80e3 0x7d2019c1b30065 0x1332001c0030f3e 0x6600c81cf0502)))))) (q (q (q (q (w 0x2d632b816f0ced 0x1c205ec26d02fd 0x7441984071814a 0x2460f88090818b) (w 0x1a82063c43f0685 0x1d5408040cd88f2 0xce1e3803281d3 0x1fa080c3c90621)) (q (w 0x144022407f875e 0x863a18020808b 0x18fa028c3cb00d1 0x15aa034c5f90756) (w 0x18d2083c56d0746 0x682086c63f0746 0x174c0c5813b028a 0x43e100810b073e))) (q (q (w 0xe8c2a6411b8002 0x4320a7c1d30a96 0x40dd814f0dda 0x1c64083414f803a) (w 0x43411a80e501ee 0x4100801d029e 0x43c0ed40f78236 0x144a07bc00101ee)) (q (w 0x14cc07682c30de2 0x41e07b82d7003a 0x41c0d680ed015d 0x3c407b801d05be) (w 0x19341d3863e815f 0xb9426f820681ef 0x8943ac410785c6 0x99418b8499018e)))) (q (w 0x19da087c43905ae 0x5ec083411b851e 0x43c1bd8758820f 0x10e40008317018e) (w 0x18f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,906210194052755325548975734854),(2,548888),(3,3136185199805092503558),(4,810733705035423879),(6,119860593524869),(7,69827377856572),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,3651252199844754914362701067264017),(12,4686036001855420047430),(13,982955826953629079724622422086),(14,16979255381),(15,7416401858483435937844),(16,2576175533086661015109635825704990),(17,4132561611055247695909),(19,468430991934496847),(20,1085498915863208110),(22,80273342496881),(24,4685909891720541315093),(25,4021673968383801278492),(26,572009935610241048),(27,88859885128365020432375848),(33,563009333828001883),(34,257522661627167865631523676169),(35,16980287575),(36,131951194325124),(37,11073994836),(38,1013429776953188487),(40,21103847472405447752588714991191097375),(41,32038674262801896899411984),(45,1044928033289543813),(46,972894630990520453),(47,131951596797993),(48,4706073685939803866490833024024728),(52,138551887888489),(53,752184708037386264),(54,5645266689291344060446),(56,959366236432547864),(57,4686026999605779816518),(59,1008923426667438233),(61,131955623329896),(62,131952066560028),(63,38388006967747942472499229),(64,572025878663061589),(65,125908377051269),(66,572019281592836113),(67,131951596740632),(68,702630816807034901),(69,572013783364001814),(70,1031434827734524040),(71,309519165997544756919495245870),(72,15369494709),(75,1085487370991116421),(83,139100368904325),(86,1013408880728399924),(87,15100207189),(88,117111478493317),(90,69827377741871),(91,76473118411316922678583449),(92,572024230469034015),(94,16107503721),(95,1139543209628106928),(98,12148121769),(99,4612190471619271630920),(100,1376296),(101,468430992672546863),(102,139104396026044),(104,8154415727273508487300),(106,17614319690372888063741565640496234533),(107,3837377671030823395333),(108,8560262142083443753095),(109,77380144848953015792959657),(112,2072801),(116,8117526769665899298969),(123,138554572243049),(124,12148129940),(125,1031445275242733716),(126,109961431023644),(128,33854018585804027250196524),(131,170161456540412081538814588936055421517896),(134,138553766936681),(136,1044961021121699973),(138,10201251893),(139,71637415128336662732808358),(141,38388006931717495716503634),(142,76473118411307575420452996),(143,1324083581899038726),(145,10603995228),(148,4280153591239049781284),(149,16980017204),(150,1843241),(151,139104395632809),(152,1026943871617933408),(153,1085478022457393287),(154,1433769),(155,846771299288342682),(158,1376309),(161,1031441426146336915),(162,103915996913831),(163,1769972931565568044),(164,4560672554556052876716265463093521489265541149),(165,68726725247036),(166,12483674284),(169,4280113054993776877613),(172,131951596798005),(173,138553766846531),(174,1010196854899879905402200621122),(175,12148121748),(176,16980091049),(179,1044937379474096264),(180,8892362091552025682056),(181,20771540473460729793991271328740917277),(182,20937612818534210775861838628795260994),(184,1031441426146336916),(185,572013783632502857),(186,105011884302446),(187,37782326446705681499455508),(188,139103254085719),(190,132506520494249),(192,66498779058369931111981092),(193,13422805097),(194,982957640490018032547256713288),(196,990909029500231813),(197,12483698857),(198,15302197353),(199,16174760113),(202,10267901980),(206,711654511488245857),(211,633898146196754207207637680297),(218,684627416702812213),(219,8855342471824217809008),(228,309520072839564499570345345060),(230,2150170653798176453410861072367660),(231,69827377856604),(237,15301853289),(239,8707908163813171175630),(244,1135030266232430748),(245,65289669037080275546341511),(247,12819202207),(250,495453140528439366),(251,11745411231),(256,1843368),(257,1031445275242733721),(258,80273342496835),(260,68727664771132),(262,572025879736918108),(263,108311694327940),(264,109411205955716),(266,572017632124198943),(267,4612154448320548937801),(268,72846230253987597116801177),(270,4686036006804833181781),(271,3837377684775725842509),(272,1564844),(273,117110136447109),(276,149741855825782718109070696984806588743746),(278,1134976381840236629),(279,64382531833381105919860829),(281,4685941425714831745097),(282,16107995241),(283,572019281391935567),(286,123156577460320),(288,92369178140696),(292,689120568419278935),(294,13826056326),(304,972894630655205523),(307,15053020595190753755202),(309,112709740839044),(311,2271892347914856037619194541916176),(312,113809252466820),(315,120406322233476),(319,11275321449),(323,69825498677335),(326,125359358812256),(328,572025879535558743),(335,38387453479846891496267846),(336,572025878662783005),(337,1153054008510218409),(338,125354526973976),(341,16107765865),(342,8818588621107931717828),(344,53332153065545),(354,123155503644725),(360,6678284360168126455881),(364,4612109407376003186714),(368,15302459497),(372,6678284360167790911561),(373,77380144857960215047700649),(389,8265100695865148883040),(398,9298240004618901356740),(403,1085478022457639065),(420,117110136447129),(421,8449568166842304110745),(442,563017030409265229),(451,572017631654305817),(458,12685058222),(482,69827377725500),(487,1012666085185398941849200246788),(488,572025878461669447),(504,16980091054),(505,1135037413527748780),(509,572025877991931983),(513,314470321470415540720478142508),(516,13503584177088541343790),(518,16040706222),(524,69825297080351),(527,4686036001307006525513),(550,563013732343971899),(559,1008905832266203164),(575,4685981958661636603942),(576,563003285574426644),(577,53332622876701),(580,13423149161),(582,1842008532686258180),(583,139100369035433),(591,3186983),(594,4612235521360380002349),(595,3350823),(597,14352044320389790793794),(602,14499618272979467206722),(603,1376281),(619,14610298737421724516418),(620,1026900988382969956),(621,900800198816596040),(622,954843394345042004),(626,1134987379439861884),(627,80273342496894),(632,80273342496854),(635,80273342496870),(636,684627416702812184),(637,1008886589873487968),(638,7859218307238809895077),(647,9298059812248247607377),(651,463918595274121235),(668,66498779058369929702613062),(688,711649014467035166),(703,563003284634443793),(704,262470492037476332793191841836),(707,10603995231),(711,4612208489316315996180),(715,69825297096763),(716,1026920232118288521),(723,12080971928),(741,125906229469332),(743,4686022496006420889679),(745,125906632220841),(756,12617949317),(762,98966314582044),(797,572019282063188062),(802,138546250604604),(810,846776247090651269),(811,69827377741886),(812,51682885672982),(813,69825297276990),(815,463922444504735766),(818,7859195780443304616061),(823,2271904730338006202848682145497134),(825,977365238222061640),(827,69827377872990),(829,140754468700341),(831,1031443076219478164),(834,689132662241525788),(835,7379386762146062336052),(838,572004986935042073),(839,117110606307475),(842,11342700679),(843,1080989265095893016),(844,12752117929),(846,10268442710),(847,1085495064887853192),(851,572025878663061566),(853,68725987065885),(854,1085478022457639048),(857,1044961021927170212),(863,69825498578975),(864,139100368904339),(865,572010484829167686),(868,62128917299217),(874,959366236432547868),(878,92365487071272),(880,4685936913317500280857),(881,495453140528291910),(882,572024230469492830),(883,1360031),(887,103912372674652),(888,562996688168656916),(891,69825498669118),(896,572025877991768095),(897,972894630655205529),(900,572025879736934494),(902,123314603042287727034376258),(914,12147990681),(916,14831853662),(921,68725986992208),(922,572025879736918076),(923,16980025508),(924,563013731270221853),(927,16980025492),(931,9445872501801958678696),(933,76170185763930494244798588),(934,2271899778577775274351287710793789),(941,14295670941),(943,8412688192242479177875),(944,1134993975838253151),(945,69825498677279),(946,119688342092277903713206338),(947,53332622778385),(948,7822068058931142991945),(952,53332488675359),(953,572025878663045151),(956,4686036006805034557510),(958,62128917282833),(959,572025878662602781),(962,572019281593180191),(963,572010484694507549),(965,1026920232118288516),(966,117110606307481),(967,1031445275444158665),(970,1031448024491663561),(972,9445872506200004501598),(977,117110136406169),(978,125906699329705),(981,981897982155882520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2740289,get4 s2740289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2740289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x73a006c00d0091 0x10d40478149065e 0x12ac27082670892 0x104414c8100811f) (w 0x19dc1b1840302de 0x11c301410f8cae 0xf420a4c613003a 0xa5c33b414f8536)) (q (w 0x5f40a641558532 0xccc3ca414d8d32 0x174c0c5813a82af 0x1e94086413b8216) (w 0x3242aa85c703a6 0xd9419081af035a 0x4057862906a2 0x120c2aa417b8ca2))) (q (q (w 0xd440bd853301ce 0x5ee05786290ca2 0x5f60bd83490c15 0x19a01ec03d0351) (w 0x7e401e84e50286 0x182c2cc81a30106 0x19e07780c102f6 0xc0c077850f06d1)) (q (w 0x5ec305817d00ce 0x18a406f857506a6 0x6bc299406781e2 0x19c30d417d8b5a) (w 0x1d841b24067814a 0x39c31485550642 0x19c30580f101be 0xf7c0a9800e80cf)))) (q (q (q (w 0xd441898364801f 0x5fe1a880b482a7 0x10d40e7803308b5 0xa0422b40338892) (w 0x17d20c5c32306c6 0xd9409585c7064a 0x7c00b41b386a6 0x16d429e80eb0a06)) (q (w 0x2cc3b8865f064a 0x16fc0d9851b0b4e 0x16e409585c706a6 0x16e41a885c8802f) (w 0x4ac2e3832506ca 0x5c2ae80dd0a7a 0x16e405685c8802f 0xbf200bc0170b76))) (q (q (w 0xd3c1b1401f8166 0x54402940ad8566 0x151a029c413082e 0x48a095c60f0906) (w 0xc3c078860f01be 0x48e0ea847908d2 0x69a0a8c395002d 0x75400b41a7859e)) (q (w 0x3e4347874a8367 0x8840d441c7872a 0x71a0ebc0c50397 0x11c0eb8121024a) (w 0x5f6033817c838f 0x1b920ebc0470bd9 0x5ec305407380e6 0xa420e41e78c36))))) (q (q (q (q (w 0x743044029884a 0x92c12c41f9808e 0x86e355864c840f 0x89630c81f906a6) (w 0x232113c0e70aa6 0x17c2d5423180c6 0x4ee0a2813a80bf 0x51602f87a50782)) (q (w 0x74c1ca81ff00c1 0x1ee347807a80c3 0x3d40d180cf0371 0x4fc0b381fb0322) (w 0x33e030807b036e 0x42432a805b01e9 0x16c03d804880b7 0x8d403080cf024a))) (q (q (w 0x1d6c2a9405b81a6 0x432686090d56 0x5c30c858703f2 0x5c0a2805b073e) (w 0x189c06985f7044e 0x16e313822700be 0x39c2a982250c4d 0x202dc05b02b2)) (q (w 0xd4410d405f817a 0x1f4327861903f2 0x7e432640618ae6 0x186030862680f7) (w 0x182403ec2350001 0x2360db8223011a 0x12202dc05b00c1 0x6a407c81250136)))) (q (q (q (w 0x18240628221026a 0x1862030c619015e 0x5c030800b011a 0x3c42988201035a) (w 0x1492005c5f700b6 0x183202dc523015e 0x1512030c61d015e 0x69a046c547015e)) (q (w 0x38406283f30456 0xbfc23e819301b6 0xbfc11582ac819f 0x45c035852881a7) (w 0x33c00b81ad01a6 0xfd41e180f1059e 0x8040c980db05d6 0x5d4030406b88fa))) (q (q (w 0x3840f381630546 0x174c0a640cf88fa 0x5c067822107e6 0xfd4035805b035a) (w 0x64c07882eb01b6 0x2c23e80e10402 0x4d420682ea80d7 0x804134847d0326)) (q (w 0x1482035c00b00d6 0x88415140cf835a 0x6b400b80c5072a 0x148423e8201026a) (w 0x1ae035800b01e2 0x37c2b187630bf5 0x17bc07385430642 0x1dfc2fc40d380d6)))))) (q (q (q (q (q (w 0x150c06f856303ae 0x17ac2f785fb01ce 0x5a069c06b01a6 0x7643cc40db8eb6) (w 0x5a07ac47907d6 0x6b42cd8117825e 0x19ea0a2c521035e 0x34c067414d88f2)) (q (w 0x17b4018858e819f 0x1d6c2f585fb086a 0xd442f640318bde 0xc42a185fb0d56) (w 0x5142fc80cf002e 0x2c2f780d30a42 0x4ec3d2403180d6 0x100c0c28764819f))) (q (q (w 0xf141ba81c5037e 0x18441b983a306d6 0xd4422485d10c26 0xf0c0678355069a) (w 0x1b72069c3510c2a 0x2c1b280d3035e 0x151a069c0170062 0xd941a8858701ba)) (q (w 0x6bc29d40d381a6 0x4ee06e80d3064a 0x151436a813501f1 0xc9409d869501ba) (w 0x3e600b80d3063e 0x4ee3d281af0b39 0x3c0f181e50b01 0xdcc1d1808b0cae)))) (q (q (q (w 0x2cc09d86010c06 0xd5c2e68605086a 0x22c3ad85fc8117 0x22e3ad81d30aca) (w 0x95c27e81210d59 0x6941ca82ef045e 0xc9436a815f0346 0x164099413b861e)) (q (w 0x4ec0d7853b0267 0xc4c07c808b0a8a 0x34c191831f064a 0x22e00b80310016) (w 0x186c0f381c702f9 0x22e00b808b01a7 0x149207cc0670a65 0x144c3ad85230002))) (q (q (w 0x1e94120413b802e 0x144c0e9813b054a 0xd44292413b802e 0x73c0c5810e828b) (w 0xf140e281bf02a6 0x43e1928449086a 0x1409d81450a4a 0x39c07485448277)) (q (w 0xc9434280c100c6 0x161c1b2830f063e 0x15120a2c0170276 0xc7c192815381ce) (w 0x161c0a2830306ca 0xc409d80df0276 0xc7c19285448277 0x22c09d80f8828b))))) (q (q (q (q (w 0x2c43c5408b802e 0x4c400085ff014a 0x19cc052867e8163 0x2c411e80010bfe) (w 0x17fc14680008163 0x2c41a4823101f3 0x6bc2d040b18c1e 0xf1418780fa8263)) (q (w 0x26c27d413b8f16 0x17fc18781890276 0x183c09380010412 0x88409a81a9047a) (w 0x11240dd81d1072a 0x13ec0998130824f 0x33c14641318d1e 0x17fc000839f047a))) (q (q (w 0x17a4093860f0262 0x18a40588527024e 0xc4035800b0116 0xf840a3408b802e) (w 0xa7420484ef096a 0x10ac22583990736 0xc940a5845b0e72 0x19442ab8641086a)) (q (w 0x48432485e704fe 0x18ac08c839502ca 0x7440e581d30376 0x46602581a08163) (w 0xe7c0ed80cf04fd 0x4c6000861c824f 0x1ac0588119024e 0x1d1a045c0170116)))) (q (q (q (w 0x11e409781d5019a 0x22e00580170116 0xf0c01440b1827a 0x8840c783eb0162) (w 0x7b400584790062 0x5e4307402983e2 0x22c151813c8063 0xa6014800b08f2)) (q (w 0xa601481610161 0x722058c01d0c1d 0x141a066c3d5087a 0xa7408041198ece) (w 0x1e01c80068203 0xe600e848102f5 0x32058c0b10bfd 0xb2c006c0130022))) (q (q (w 0x49e0e980168027 0x5a097c5e9002d 0x27400b40a98152 0x4ee1d3863a813b) (w 0x51e023801d0c06 0x5a082c105002d 0x69400b41598342 0x5860d1801682bf)) (q (w 0x5a052c0a5002d 0x24c00b4163833e 0x26e04d80168127 0x5a050c0a1002d) (w 0x42400b40ab8156 0x42e08580168213 0x5a089c1970225 0x29c00b416783ba))))))) (q (q (q (q (q (q (w 0x5d63818016814f 0x5a0bec73f002d 0x1d7c00b41858e6e 0x63e33280168313) (w 0x5a0c8c5cb002d 0x1dc00b419f891e 0x686174801680ef 0x5a0d1c2d1002d)) (q (w 0x1e9400b41a58e4a 0x6e622f8016836f 0x5a08ec1970239 0x44400b41c58d82) (w 0x71e3c680168223 0x5a062c0c5002d 0x98400b40e981d2 0x72e34780168393))) (q (q (w 0x5a048c091002d 0x65c004407180e2 0x20e04180168013 0x5a033c067002d) (w 0x33c00b41978f46 0x48e0918016819f 0x5a069c0d3002d 0x8c400b414d829a)) (q (w 0x14410f80d4802f 0x10ac32d8439075e 0x11d41ff83fd08e6 0x68403f806a81ab) (w 0x1bbc0db41a18656 0x7440d0861083a3 0xcac100811500c2 0x185407880ed011a)))) (q (q (q (w 0x3840f385fd0ba2 0x74607881148343 0x5420e9c3c50c39 0x31411082a3026a) (w 0x3c429281af0b3e 0x31630c847d03a2 0x1832009c2c70025 0x17f41a98609028e)) (q (w 0x51e07085fe826b 0x4bc0248075026d 0x6cc0b0819f0d2a 0x45c0a381350aca) (w 0x45e00e817a80eb 0x4be1e0810b0719 0xb7c18f81a10c1d 0x4de0778508826b))) (q (q (w 0x6ec0e983250d39 0x6cc30d81270a8e 0x25c1314147838e 0x1d3422d4097877a) (w 0x48c30d8449039e 0xdac16082b90c32 0x4ac1908355069a 0x10e42e886150a8e)) (q (w 0xddc0d2861d0c1e 0x14240a381a10bfa 0x27c0b8414781de 0x1340f5800c813f) (w 0x80c11581570672 0x1740a1804900ae 0x1bc09f400d8606 0x7a4145804105aa))))) (q (q (q (q (w 0xf0405b834b04be 0x3402b8175027a 0xc0c02e81430092 0x36115809f0406) (w 0x98c12c80570421 0x97c0208326809b 0xc0c02b800d077a 0xc0c0ba813d0456)) (q (w 0x18c08e40578456 0x84413b825f068a 0x13414582cf00ae 0x80c02e800d077a) (w 0x50c1818175013e 0xf9c0ef400d8456 0xdac162404d868a 0x8ac12c82af059e))) (q (q (w 0x15e18783bd001a 0x15c02381e90499 0x3408a405786c2 0x34162405780ae) (w 0x69a02bc05700bb 0x94032406f88fa 0x8ac03780f30cfe 0x19fa032c169001a)) (q (w 0x19402b4025804a 0x15c004867e80af 0x2611582ed001a 0x4600882c9040d) (w 0x3433f80990369 0x1e3c1a083370022 0x15e11583bd0012 0xcdc02b8025012d)))) (q (q (q (w 0x2611580090f1e 0x9600480a90cfd 0x96417682cf0099 0xef4108826b04e2) (w 0x9411580090392 0x4416680d8804b 0x24088822b004a 0xdac2934011877a)) (q (w 0x341578025896e 0x9dc06c830f02ae 0xbb40e483bd0222 0x136008822b0012) (w 0x134097841b027d 0x9dc06c803f0082 0x2400881c90222 0x9201fc22b077a))) (q (q (w 0x3401f825f00b2 0xabc176830f02ae 0x444008827701b2 0x8ac1de80090392) (w 0x2417f805c8013 0x44085838e8023 0x149c25b83bd0456 0x26006800905fe)) (q (w 0x3429282870a69 0x460d6830f0012 0x96127840f0115 0x1aac28940118022) (w 0x4541a881ad0a66 0x12c1f3800d0132 0x8ac1c4800905be 0x340da83bd0d66)))))) (q (q (q (q (q (w 0x4cc1de86b30056 0xe2401583e90226 0x3ec1de822b0d66 0x1c22004c0250022) (w 0x2440d4401186a2 0x90c37182f6804b 0x43a015c34f07f2 0x24244403f86a2)) (q (w 0xd5c20c4041831a 0x10fc16b8106809b 0xd7414f4057822e 0x119a02ec1550802) (w 0xfb40f883f103fa 0x11c29240658442 0x35407f818480df 0x1a5c02686f700a2))) (q (q (w 0xd5c29680050a62 0x38429385290886 0x384293835701ea 0x19403785230a6a) (w 0x7cc28a822103c2 0x784380852480a3 0x14cc29a81f30a2a 0x6dc064405180a2)) (q (w 0x183400e861c80cb 0x141c00e850880df 0x4d4106808a803b 0x25e0a386110346) (w 0x2941e281bb02c1 0x25e30e80970bfa 0xc9404cc0e70a8d 0x1b242844097812e)))) (q (q (q (w 0x186406f80ef0b0e 0x1a7404b861b0246 0x27e0a080c8812f 0x22a05bc10b0191) (w 0x1da41b540d58776 0xedc00040f381de 0x52c056816a81eb 0x14e2056c435064a)) (q (w 0x33c14640fb82aa 0x17fc000839f047a 0x93c04540cf812e 0x8d420782e1020f) (w 0x41e2860c821f 0x6ec04b8191021e 0x43e0b081b300ce 0x59405680f30115))) (q (q (w 0x2ec002854502a2 0x19c0a280970376 0x2b60b081270366 0x2b400080f501a9) (w 0x33c0a2810f0192 0x6cc0338127012e 0x10405e40ad82c2 0x2f61e2804a8083)) (q (w 0xaec11f801b09ad 0x154c2a180cd0056 0xc8c18980e90a9a 0x191405e830f064a) (w 0x49c0dd80bb000a 0x25c0cb80ff05be 0x1040d98067086a 0x6e0b080ad00ee))))) (q (q (q (q (w 0x2b403b80410a71 0x8fc3bc862a8057 0x33430f800d0bde 0x25c0cb80ff0376) (w 0x2b431080770082 0x6cc033801b0c4e 0x63c315401b82c2 0x58405681b300ce)) (q (w 0x9bc02782530426 0xc3c18d80fb0056 0x8fc31583c50032 0x1431185490c42) (w 0x32409381bb0176 0x1dc02081b300ce 0x103c0458161015a 0x155a015c0970036))) (q (q (w 0x2f4192854d0466 0x6c207808b0056 0x49c0dd80970082 0x1dc16f81b300ce) (w 0x3c40b080ad032e 0xae02f860c8037 0x42ff83510c75 0x29420783a90056)) (q (w 0x32407880970036 0x1061d680008057 0xae127802b0115 0x25c027c3a70001) (w 0x1fc306405f820e 0x181403a860100ce 0x5c083805f0d0a 0x6c05280050056)))) (q (q (q (w 0x3bc08c40178176 0x5c343860d06a2 0x3c400d80a50bfe 0x60c000402b812e) (w 0x154085869e80bf 0xe7c15582e10912 0x28404b84db0002 0xac00b801b0126)) (q (w 0x25c01580010756 0xe43788548802f 0x45c00d809d00f2 0x180c04b80af05ae) (w 0x5e00b801b014a 0x148a00dc76709fd 0x11c278402b815e 0xf0c064405589ca))) (q (q (w 0x39c3c3801480eb 0x15426e80df0ac2 0x9ac13b81ad0f56 0x13ea00ac4e704e2) (w 0x56272801501c2 0x45a009c2cf0025 0x87408b40778102 0x206063811680f3)) (q (w 0x19ba007c437001d 0xe8c00140938792 0x176121805c8007 0x32204bc1050191) (w 0x64c064409d830e 0x2961df80c88143 0x322056c3c10191 0x164064406380c6)))))))) (q (q (q (q (q (q (q (w 0x2f608480c880b3 0x322063c1210191 0x4e406440cd824a 0x32609f80c8819f) (w 0x53206ac015002d 0x12406a817d01a2 0x5600a805509ca 0x32202ac0b7071d)) (q (w 0x6ac00b40c98142 0xb40d6808a81a3 0x18c03a825e81ab 0xabc39984fa81d3) (w 0x136c031825d0432 0xe7c1d183ab09b2 0x124108820f002a 0x107c27840f389ba))) (q (q (w 0x3d600a84f709ce 0x13ea074c30301d1 0x3a426d80f501e2 0x6ac10780490422) (w 0x29402a40e9802e 0x407984f680ab 0x34407484dd09e2 0x13d2068c1b5014b)) (q (w 0x5b400182db079e 0x1582001c517047e 0x107c37084fb01ca 0x95406b80270006) (w 0xb41028045042e 0x13641b983b1002a 0x13e406a84f7047e 0x152001c4f1014a)))) (q (q (q (w 0x83c0688003035e 0xe05284f90092 0x148a00ac1ad01a5 0x6a2013c533008e) (w 0xc2c060402d819a 0x189c03a80c9019a 0x5e431440498e12 0x34605b819680ab)) (q (w 0x99c2538249006d 0x175411f81730032 0xc4314805d0c46 0x15a41af804881ab) (w 0x17bc339806301be 0x18a400085ff01aa 0x12600b81ab0062 0x1741af806d00ad))) (q (q (w 0x18a422480810236 0xb5c1d383a30062 0xeac2f7800d0bfe 0x57a024c049051a) (w 0x1243104057816e 0x732036c62b0093 0x11c40fa86770196 0x20622483730806)) (q (w 0x11041ef81030701 0x1d406680c88197 0x24034405980b2 0xf40674069821a) (w 0x59c04b815880eb 0x326036860e812f 0x5c29440d58a4e 0x28e05180a481d3))))) (q (q (q (q (w 0x1832052c0dd0a29 0x70425240f3845a 0x1124148804d0806 0x25405140f58882) (w 0xd6c06182d8812b 0x2c607080b08147 0x30e29080090a51 0x36612c80d90499)) (q (w 0x18fa081c1ad0a55 0x38430541058292 0x386070861a820f 0x4261e482910c45) (w 0x128401b82330069 0x17400c8173096a 0x9c11f852d000a 0x40c1d581150002))) (q (q (w 0x6ac0d68535035a 0xd61ab82148033 0x17fa070c0e10c1d 0x11c0834103820e) (w 0xc601880e1015e 0x572034c06901ed 0x8dc1fd40f78646 0xb5c08d410786ba)) (q (w 0x45c013410b8002 0x1ac2078086804f 0x14d2043c1ad0032 0x66c1c0410d8e6a) (w 0x14ac1b980870876 0x9c00c806b07aa 0x1ac08681ad022a 0x149c08a80270032)))) (q (q (q (w 0x9a418e4087835a 0x8ac0ab801301b2 0x103c0438529015a 0x149c02d82ff00d6) (w 0x9c22980190a42 0xa92009c1ad022a 0x1dc29a405b835a 0x4c02d80090a46)) (q (w 0x6b408a80190a42 0xc4c07a80a48013 0xa841e2818b0a26 0x9c00283510892) (w 0x6400085230186 0x454009843b0012 0x20202dc1ad0a56 0x6640de843305b6))) (q (q (w 0xd44224805b0316 0x14ac1b980cb0a6a 0x2400085230186 0x14b400280190876) (w 0x45400981ad004e 0x14ac00885348013 0x242988013004e 0x260d581ad022a)) (q (w 0x3c403640118d3a 0x6a008c0110012 0x65407380ef06a6 0x1c32c40138012) (w 0x1e1a887730072 0x32200cc0950181 0x37c07380f1033a 0x187402386510012)))))) (q (q (q (q (q (w 0x17cc15080128037 0x9e06f80088027 0x4c20f82a101f9 0x16400c40138012) (w 0x153409d800b0033 0xc0c03180e70d56 0x3241a88013049e 0x2e004801b01e2)) (q (w 0x17e418180630031 0xd4409d864d0466 0x41403480f10192 0x6c00480470016) (w 0x6c15080988017 0x4e00580090d3a 0x9c2c38767026d 0x4c00585ed01c2))) (q (q (w 0x161c31d40198012 0xe8c070802901be 0x64127800d0c22 0x2c30980130c36) (w 0x1832005c0090036 0x70c0bb400d80be 0x39c07f80890aae 0x193c07980a1013e)) (q (w 0x13c0648063073e 0x19040068001022e 0x2c306806f00c2 0x1c361400d8012) (w 0xeac11940078c06 0x2c00380108027 0xa840a94007801a 0x42c00680090016)))) (q (q (q (w 0x1e003800d06a2 0x2400380f10191 0x4ec0098028800f 0x41408b810306a2) (w 0x2c006800703ce 0x1dcc06f8566800f 0x68400480c90c3a 0x36003800b0bfa)) (q (w 0xa407787670039 0x129c38640118012 0x14c227803b023e 0x1b94039847f006a) (w 0x13400883f70d92 0x1401385670b0e 0x185430e80090176 0x1c07081e70c26))) (q (q (w 0xa2004c00d0016 0x79c00483ab074e 0x2c0038613001a 0x11c0a340078356) (w 0x14ca004c00700ce 0x612005c009002a 0x11c29281af016e 0x2600380090016)) (q (w 0x2e00381470a49 0xc4c049814f01f5 0x144c01980a9061e 0xfc0bf82910316) (w 0x10d422483510d4e 0xc6c051400d800e 0x26c0af401185b6 0xcb40e74013800e))))) (q (q (q (q (w 0xda00cc3d9002b 0xc4c25380930756 0xac40bf810901ee 0xd44148818b06ca) (w 0x6e224843506c2 0x1440d480cd00e1 0x34200ec00700ae 0x5a00ec01d000e)) (q (w 0xfc29a4027800e 0x35401380db0a26 0x1400e800b025a 0x23a004c0070012) (w 0x1c0400880b903c6 0x33a008c0190892 0x2440a8803d013a 0x1c0668065016e))) (q (q (w 0x2dc00980830006 0x260038009035e 0x5e00380170a49 0x57a00cc00702b1) (w 0x1c0b0401d800e 0xce00381628053 0x26a01ac0070151 0x1c0554039800e)) (q (w 0xf600381b08077 0x29a026c0070365 0x1c0a8404f800e 0x14e003818880a3) (w 0x6e202bc0070345 0x1c0e24059800e 0x17e00381ca80b7 0x22a030c00701a5)))) (q (q (q (w 0x1c0a64063800e 0x1a600380da80cf 0x2f2012c0070049 0x1c032406d800e) (w 0x1be003809680cb 0x92003c00701d1 0x960328051018e 0x10601280410a55)) (q (w 0x2600480270a45 0x2600480270081 0x2a020c0270a69 0x6bc01240098012) (w 0xec00140098012 0x1b400e400b8072 0x13c001401d8076 0x7bc016402580b6))) (q (q (w 0x2fa012c06f004a 0xca01cc04d0142 0x17c001803b00da 0x15ac10685748067) (w 0x161a01dc0090ec6 0x15fc355850901c6 0x18442e8807f00c6 0x8a2027c0090c2a)) (q (w 0x1d8c15982b7062a 0xdcc1fb86bf0f0a 0x184c11a86190ace 0x88406680390dce) (w 0x186c026806f0066 0x17440348547009e 0x5c0d786110c2a 0x37401d404d8012))))))) (q (q (q (q (q (w 0x15c02780630a8e 0x17f430881e7026a 0xee004860f009a 0x3ac2b380850a11) (w 0x88401c8619004a 0x38c284402580de 0x4ac19085870efa 0xe430c80250a8e)) (q (w 0x17f401d806f0442 0x5c30781af009a 0x9606381f6802f 0xe600b804700c1) (w 0x18c20f83b10019 0x240138005000e 0x1aac29f801a801b 0x1a4031801706a2))) (q (q (w 0xe400681af0072 0x1ca4033400d802e 0x5c1a881e700f6 0x24316401b801a) (w 0xec02b86028077 0x3400d8063083e 0x4ec082400d802e 0x3c218868c8037)) (q (w 0x165c0c585810042 0x5bc1e487350086 0xebc2e786570cee 0x1124229835102b6) (w 0x8600483d5087a 0x1401f80690a25 0xfc2a5403b804e 0x8400485d900d2)))) (q (q (q (w 0xe400680170076 0x5c1a8801a8073 0x1e4291401b801a 0xee0048027000e) (w 0x84004807d0c01 0xe400d803b081e 0x5a006c017001a 0x188200dc00d00aa)) (q (w 0x33437385690dc2 0x5c06a801d0006 0xc2402981af001a 0x12406a8063049e) (w 0x86004800d002e 0x1fc2a4803500b1 0x6c01086230baa 0x3e4004800d0c3e))) (q (q (w 0x36004800d002e 0x1842000c3af0001 0x2400340178012 0x2cc32f862c800f) (w 0x394035856b06be 0x2400b800d000e 0x5e062800c800f 0x6e1b0803100c1)) (q (w 0x86105868d0abd 0xc61e483870add 0x7c20c80b50201 0x7e00b835f070e) (w 0x1a3400f8431001d 0x561ee8014803f 0x144a01cc0270a29 0x9c296403b804e))))) (q (q (q (q (w 0xdcc0078080807f 0x5c00f8006801f 0xe41af8036803f 0xec401380e50a56) (w 0xf425c849f00d6 0x1c0068017025a 0xbc0058180806f 0xf3c2468023061e)) (q (w 0x99c0df844d0e72 0x35c1298255001e 0x11402e81730a2e 0x10f416f8373047e) (w 0x1c00b80150762 0xec4370801e8017 0x14da003c007002e 0xc4003856d0016))) (q (q (w 0x1ac07680e50042 0x6c01b800d002e 0x9c015400b801a 0x1ac0038564801f) (w 0x3c00b800d015e 0x2c05881e701ca 0x1e006801706c2 0x151a005c07f0075)) (q (w 0x17440d0806900fe 0x38430880070c2a 0x3e004800d06c2 0xc200ac01b0019) (w 0x5e007800d01ca 0xb4019802500a1 0x41c008856b03e6 0xd42a640118a96)))) (q (q (q (w 0x1a4008401b8052 0x1c1b085d90c5e 0x4b400a800f015e 0x2a008c009001a) (w 0x54002803f00d2 0x6a002c0070022 0x5c07f807f0252 0x56c39a81bb0032)) (q (w 0x1c00883d5000a 0x2400a843508a6 0x1fc076808c800b 0x1430285cd0c02) (w 0x1c00680af002a 0x1d2002c009001e 0x144066809d03e2 0x7400c80130006))) (q (w 0xe002860d0096 0xc31b80010c39 0x4c2000c009000a 0x18dc00080630762) (w 0x600480050006 0x40d780050081 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h28 h44 h60 h64 h75 h80 h81 h91 h96 h123 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2740289 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u96 (R u80 Z1652 80) 96),Z2823,Z4116⟩,⟨Z472,(R u37 Z1908 37),Z3317,Z472⟩,⟨Z896,Z2262,Z3900,Z896⟩,⟨Z1194,(R Z2563 u178 178),Z3995,Z1194⟩⟩,⟨⟨(R u1 Z44 1),Z1732,Z2909,(R Z4134 u115 115)⟩,⟨Z499,(R u37 Z1972 37),Z3500,Z499⟩,⟨(R u91 Z967 91),Z2342,Z3928,(R u91 Z967 91)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2648,Z4025,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1774,(R u57 Z2953 57),(R (R Z4153 u115 115) u127 127)⟩,⟨(R (R Z615 u75 75) u92 92),Z2031,Z3612,(R (R Z615 u75 75) u92 92)⟩,⟨(R Z1041 u92 92),Z2373,Z3948,(R Z1041 u92 92)⟩,⟨Z1518,Z2689,Z4044,Z1518⟩⟩,⟨⟨Z186,Z1869,(R (R Z3184 u64 64) u190 190),Z186⟩,⟨(R u80 Z810 80),Z2135,Z3742,(R u80 Z810 80)⟩,⟨(R u85 Z1109 85),Z2435,Z3968,(R u85 Z1109 85)⟩,⟨Z1553,Z2773,Z4096,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1672 1) 37),Z2830,Z4120⟩,⟨Z478,(R u101 Z1932 101),Z3322,Z478⟩,⟨Z923,(R (R Z2274 u107 107) u124 124),(R Z3908 u107 107),Z923⟩,⟨(R u96 Z1217 96),(R (R Z2588 u113 113) u122 122),(R Z4003 u115 115),(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z65 65),Z1749,(R u57 Z2917 57),Z4139⟩,⟨Z504,(R u101 Z1987 101),Z3517,Z504⟩,⟨(R (R Z985 u81 81) u115 115),Z2347,Z3932,(R (R Z985 u81 81) u115 115)⟩,⟨(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92),Z2654,Z4029,(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92)⟩⟩,⟨⟨Z152,Z1788,(R u57 Z3106 57),(R Z4160 u127 127)⟩,⟨(R Z666 u69 69),Z2043,Z3639,(R Z666 u69 69)⟩,⟨(R u85 Z1060 85),Z2382,Z3952,(R u85 Z1060 85)⟩,⟨(R u96 Z1527 96),(R u37 (R u21 Z2716 21) 37),(R Z4049 u127 127),(R u96 Z1527 96)⟩⟩,⟨⟨Z261,(R u101 Z1889 101),(R (R Z3207 u122 122) u125 125),Z261⟩,⟨(R u80 Z816 80),(R (R Z2143 u44 44) u170 170),Z3774,(R u80 Z816 80)⟩,⟨(R u21 Z1133 21),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3972,(R u21 Z1133 21)⟩,⟨(R (R Z1576 u27 27) u32 32),Z2792,(R Z4102 u127 127),(R (R Z1576 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1698 65) 101),Z2862,(R Z4125 u107 107)⟩,⟨Z484,(R u101 Z1937 101),Z3390,Z484⟩,⟨Z929,Z2330,(R Z3917 u127 127),Z929⟩,⟨(R u96 Z1225 96),Z2600,Z4013,(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z90 1),Z1755,(R u57 Z2926 57),Z4143⟩,⟨Z516,Z2016,Z3525,Z516⟩,⟨Z1018,Z2353,Z3936,Z1018⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),(R u60 Z2661 60),Z4036,(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩⟩,⟨⟨Z161,(R (R Z1839 u44 44) u164 164),(R u57 Z3118 57),(R Z4167 u127 127)⟩,⟨(R u80 Z710 80),Z2057,Z3645,(R u80 Z710 80)⟩,⟨(R u21 Z1080 21),Z2388,Z3956,(R u21 Z1080 21)⟩,⟨(R u96 Z1537 96),(R u101 (R u85 Z2742 85) 101),(R Z4083 u107 107),(R u96 Z1537 96)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1894 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z408 1)⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R Z2167 u105 105) u122 122),Z3823,(R u96 (R u80 Z822 80) 96)⟩,⟨(R Z1154 u151 151),Z2482,Z3976,(R Z1154 u151 151)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z2803,Z4106,(R u96 (R u91 Z1584 91) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1726,(R (R Z2885 u64 64) u184 184),(R Z4129 u107 107)⟩,⟨Z492,(R u37 Z1961 37),Z3424,Z492⟩,⟨Z936,Z2336,Z3922,Z936⟩,⟨(R u28 Z1289 28),(R (R Z2616 u59 59) u179 179),Z4021,(R u28 Z1289 28)⟩⟩,⟨⟨(R u1 Z103 1),Z1763,(R u60 (R u57 Z2949 57) 60),(R Z4148 u115 115)⟩,⟨(R Z533 u27 27),Z2026,Z3581,(R Z533 u27 27)⟩,⟨(R Z1036 u92 92),Z2366,Z3941,(R Z1036 u92 92)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2666,(R Z4040 u107 107),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z177,Z1865,(R (R Z3180 u64 64) u190 190),Z177⟩,⟨(R (R Z748 u16 16) u143 143),(R u57 Z2070 57),Z3666,(R (R Z748 u16 16) u143 143)⟩,⟨(R Z1102 u150 150),Z2394,Z3961,(R Z1102 u150 150)⟩,⟨(R u96 Z1541 96),Z2767,Z4087,(R u96 Z1541 96)⟩⟩,⟨⟨Z459,(R u101 Z1901 101),(R u96 Z3305 96),Z459⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3866,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1180,Z2547,Z3981,Z1180⟩,⟨(R u96 (R u80 Z1635 80) 96),Z2812,Z4112,(R u96 (R u80 Z1635 80) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u96 (R Z1654 u92 92) 96),Z2824,(R Z4117 u115 115)⟩,⟨Z474,(R u37 Z1910 37),Z3318,Z474⟩,⟨Z901,Z2264,Z3901,Z901⟩,⟨Z1201,(R Z2565 u178 178),(R Z3997 u107 107),Z1201⟩⟩,⟨⟨(R u1 Z45 1),Z1734,Z2910,Z4135⟩,⟨Z500,(R u37 Z1974 37),Z3501,Z500⟩,⟨Z968,Z2343,Z3929,Z968⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u60 Z2649 60),Z4026,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z141,Z1782,(R u57 Z2954 57),Z4155⟩,⟨Z622,Z2034,Z3613,Z622⟩,⟨(R u21 Z1045 21),Z2377,Z3949,(R u21 Z1045 21)⟩,⟨Z1519,Z2692,Z4045,Z1519⟩⟩,⟨⟨Z187,Z1870,Z3204,Z187⟩,⟨(R u96 (R u80 Z811 80) 96),(R (R Z2138 u44 44) u170 170),Z3746,(R u96 (R u80 Z811 80) 96)⟩,⟨(R u85 Z1111 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3969,(R u85 Z1111 85)⟩,⟨Z1569,Z2776,Z4099,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u37 (R u1 Z1677 1) 37),Z2842,Z4122⟩,⟨Z479,(R u101 Z1933 101),Z3325,Z479⟩,⟨Z924,(R Z2299 u173 173),(R Z3911 u115 115),Z924⟩,⟨(R u96 Z1219 96),(R (R Z2589 u113 113) u122 122),Z4005,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z69 65),Z1752,(R u57 Z2923 57),(R Z4140 u127 127)⟩,⟨Z505,(R u101 Z1988 101),Z3519,Z505⟩,⟨Z989,Z2348,(R Z3933 u115 115),Z989⟩,⟨(R u60 (R u28 Z1409 28) 60),(R u60 Z2655 60),Z4030,(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨Z156,Z1798,(R u57 Z3111 57),(R Z4161 u127 127)⟩,⟨(R Z668 u69 69),Z2048,Z3641,(R Z668 u69 69)⟩,⟨(R u85 Z1068 85),Z2383,Z3953,(R u85 Z1068 85)⟩,⟨(R u96 Z1529 96),(R u37 (R u21 Z2719 21) 37),Z4080,(R u96 Z1529 96)⟩⟩,⟨⟨(R Z323 u5 5),(R u101 Z1890 101),(R (R Z3209 u122 122) u125 125),(R Z323 u5 5)⟩,⟨(R u96 (R u80 Z817 80) 96),Z2161,Z3810,(R u96 (R u80 Z817 80) 96)⟩,⟨(R u21 Z1140 21),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3973,(R u21 Z1140 21)⟩,⟨(R (R Z1578 u27 27) u32 32),Z2794,Z4103,(R (R Z1578 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1712,(R (R Z2880 u64 64) u184 184),(R (R Z4126 u107 107) u115 115)⟩,⟨Z488,(R u101 Z1939 101),Z3412,Z488⟩,⟨(R Z930 u81 81),Z2332,Z3918,(R Z930 u81 81)⟩,⟨(R u96 Z1226 96),Z2606,(R Z4015 u127 127),(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z92 1),Z1758,(R (R (R u57 Z2929 57) u59 59) u185 185),Z4144⟩,⟨Z519,Z2019,Z3545,Z519⟩,⟨Z1019,Z2356,Z3938,Z1019⟩,⟨(R u21 Z1449 21),(R u60 Z2662 60),Z4037,(R u21 Z1449 21)⟩⟩,⟨⟨Z174,(R (R Z1842 u44 44) u164 164),Z3158,Z174⟩,⟨Z724,Z2059,Z3661,Z724⟩,⟨(R u21 Z1081 21),Z2389,Z3957,(R u21 Z1081 21)⟩,⟨(R u96 Z1538 96),Z2753,(R Z4084 u107 107),(R u96 Z1538 96)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1895 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z414 1)⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z2168 u105 105) u122 122),Z3824,(R u96 (R u80 Z823 80) 96)⟩,⟨(R u85 Z1156 85),(R u57 Z2490 57),Z3977,(R u85 Z1156 85)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z2804,(R Z4107 u115 115),(R u96 (R u91 Z1585 91) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1727,Z2901,(R Z4131 u107 107)⟩,⟨Z495,(R u37 Z1969 37),Z3430,Z495⟩,⟨Z942,Z2339,Z3923,Z942⟩,⟨(R u28 Z1299 28),(R (R Z2618 u59 59) u179 179),Z4022,(R u28 Z1299 28)⟩⟩,⟨⟨(R u1 Z104 1),Z1765,(R u60 (R u57 Z2950 57) 60),(R Z4149 u115 115)⟩,⟨Z565,Z2028,Z3598,Z565⟩,⟨(R Z1037 u92 92),Z2367,Z3943,(R Z1037 u92 92)⟩,⟨Z1500,(R u60 Z2667 60),Z4041,Z1500⟩⟩,⟨⟨Z179,Z1866,(R (R Z3181 u64 64) u190 190),Z179⟩,⟨(R u80 Z804 80),(R u57 Z2076 57),Z3668,(R u80 Z804 80)⟩,⟨(R u85 Z1103 85),Z2395,Z3963,(R u85 Z1103 85)⟩,⟨(R u96 Z1542 96),Z2768,Z4088,(R u96 Z1542 96)⟩⟩,⟨⟨Z463,(R u101 (R Z1904 u69 69) 101),(R u96 Z3306 96),Z463⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3868,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1182,Z2553,Z3983,Z1182⟩,⟨(R u96 (R u80 Z1640 80) 96),Z2813,(R Z4113 u127 127),(R u96 (R u80 Z1640 80) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1659,Z2827,Z4118⟩,⟨Z475,(R u37 Z1911 37),Z3319,Z475⟩,⟨Z920,Z2267,Z3905,Z920⟩,⟨(R Z1203 u32 32),Z2580,Z3999,(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z63 65),Z1735,Z2911,Z4136⟩,⟨Z501,(R Z1983 u167 167),Z3505,Z501⟩,⟨(R u91 Z970 91),Z2345,(R Z3930 u107 107),(R u91 Z970 91)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2650,(R Z4027 u115 115),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z150,Z1785,(R u57 Z2955 57),Z4158⟩,⟨(R Z643 u5 5),Z2035,Z3632,(R Z643 u5 5)⟩,⟨(R u21 Z1050 21),Z2379,Z3950,(R u21 Z1050 21)⟩,⟨Z1520,(R (R Z2697 u115 115) u124 124),Z4046,Z1520⟩⟩,⟨⟨Z188,(R u37 Z1875 37),(R (R Z3205 u122 122) u125 125),Z188⟩,⟨(R u96 (R u80 Z813 80) 96),(R (R Z2140 u44 44) u170 170),Z3756,(R u96 (R u80 Z813 80) 96)⟩,⟨Z1129,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3970,Z1129⟩,⟨Z1573,Z2777,Z4100,Z1573⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1678 1) 37),(R (R Z2858 u115 115) u127 127),(R Z4123 u127 127)⟩,⟨Z480,(R u101 Z1934 101),Z3327,Z480⟩,⟨Z925,(R u101 Z2311 101),Z3913,Z925⟩,⟨Z1221,(R Z2590 u113 113),Z4006,Z1221⟩⟩,⟨⟨(R u65 Z70 65),Z1753,(R u57 Z2924 57),(R Z4141 u115 115)⟩,⟨Z506,(R u101 Z1996 101),Z3521,Z506⟩,⟨(R u28 Z991 28),Z2349,Z3934,(R u28 Z991 28)⟩,⟨(R u60 (R u28 Z1410 28) 60),(R u60 Z2656 60),Z4032,(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨Z159,(R (R Z1817 u107 107) u115 115),(R u57 Z3112 57),Z4163⟩,⟨Z671,Z2049,Z3642,Z671⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2385,(R Z3954 u115 115),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u96 Z1530 96),(R u37 (R u21 Z2720 21) 37),Z4081,(R u96 Z1530 96)⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R u101 Z1891 101),(R Z3210 u122 122),(R (R Z374 u16 16) u136 136)⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R Z2164 u105 105) u122 122),Z3816,(R u96 (R u80 Z819 80) 96)⟩,⟨(R u21 Z1142 21),(R u80 Z2474 80),(R Z3974 u115 115),(R u21 Z1142 21)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z2797,(R Z4104 u107 107),(R u96 (R u91 Z1580 91) 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1723,(R (R Z2881 u64 64) u184 184),(R Z4127 u107 107)⟩,⟨Z489,(R u37 Z1959 37),Z3415,Z489⟩,⟨(R Z932 u81 81),Z2333,Z3919,(R Z932 u81 81)⟩,⟨(R Z1256 u27 27),Z2613,Z4017,(R Z1256 u27 27)⟩⟩,⟨⟨(R u1 Z99 1),Z1760,(R u60 (R u57 Z2947 57) 60),Z4146⟩,⟨Z521,Z2020,Z3560,Z521⟩,⟨Z1028,Z2361,(R Z3939 u127 127),Z1028⟩,⟨(R u21 Z1458 21),(R u60 Z2664 60),Z4038,(R u21 Z1458 21)⟩⟩,⟨⟨Z175,(R (R Z1843 u44 44) u164 164),Z3166,Z175⟩,⟨Z736,Z2061,Z3663,Z736⟩,⟨(R u21 Z1083 21),Z2390,Z3959,(R u21 Z1083 21)⟩,⟨(R u96 Z1539 96),Z2764,Z4085,(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1896 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z437 65)⟩,⟨(R u80 Z825 80),(R Z2169 u122 122),Z3825,(R u80 Z825 80)⟩,⟨(R u85 Z1166 85),Z2511,Z3979,(R u85 Z1166 85)⟩,⟨(R u96 Z1587 96),Z2806,Z4109,(R u96 Z1587 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1728,Z2907,(R (R Z4132 u107 107) u127 127)⟩,⟨Z497,(R u37 Z1970 37),Z3449,Z497⟩,⟨Z946,Z2340,Z3926,Z946⟩,⟨(R Z1313 u154 154),(R (R Z2619 u59 59) u179 179),Z4023,(R Z1313 u154 154)⟩⟩,⟨⟨(R u65 Z117 65),Z1770,(R u57 Z2951 57),(R Z4150 u115 115)⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z2029,Z3608,(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨(R Z1039 u92 92),Z2368,Z3944,(R Z1039 u92 92)⟩,⟨Z1507,Z2685,Z4042,Z1507⟩⟩,⟨⟨Z182,Z1867,(R (R Z3182 u64 64) u190 190),Z182⟩,⟨(R u96 (R u80 Z806 80) 96),(R u57 Z2080 57),Z3670,(R u96 (R u80 Z806 80) 96)⟩,⟨(R u85 Z1106 85),Z2399,Z3964,(R u85 Z1106 85)⟩,⟨Z1544,Z2770,(R Z4090 u115 115),Z1544⟩⟩,⟨⟨Z466,(R u37 Z1906 37),(R u96 Z3310 96),Z466⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3895,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1188,Z2560,Z3989,Z1188⟩,⟨(R u96 (R u80 Z1642 80) 96),Z2814,(R Z4114 u107 107),(R u96 (R u80 Z1642 80) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1666 1) 37),Z2829,Z4119⟩,⟨Z477,(R u37 Z1913 37),Z3321,Z477⟩,⟨Z922,(R (R Z2272 u107 107) u124 124),Z3907,Z922⟩,⟨(R u96 Z1213 96),Z2583,Z4001,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z64 65),Z1737,(R u57 Z2915 57),Z4137⟩,⟨Z502,(R u101 Z1985 101),Z3506,Z502⟩,⟨(R u91 Z979 91),Z2346,Z3931,(R u91 Z979 91)⟩,⟨(R u123 (R u91 Z1385 91) 123),(R u60 Z2652 60),Z4028,(R u123 (R u91 Z1385 91) 123)⟩⟩,⟨⟨Z151,Z1787,(R u57 Z2956 57),Z4159⟩,⟨Z650,Z2042,Z3635,Z650⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2380,(R Z3951 u107 107),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1521 u32 32),(R u37 (R u21 Z2710 21) 37),Z4048,(R Z1521 u32 32)⟩⟩,⟨⟨Z190,(R u37 (R Z1888 u5 5) 37),(R (R Z3206 u122 122) u125 125),Z190⟩,⟨(R u96 (R u80 Z815 80) 96),(R (R Z2141 u44 44) u170 170),Z3773,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u21 Z1131 21),(R (R (R Z2459 u16 16) u64 64) u176 176),(R Z3971 u107 107),(R u21 Z1131 21)⟩,⟨(R (R Z1574 u27 27) u32 32),Z2790,(R Z4101 u127 127),(R (R Z1574 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 (R u65 Z1692 65) 101),Z2859,(R Z4124 u107 107)⟩,⟨Z481,(R u101 Z1936 101),Z3328,Z481⟩,⟨Z927,Z2329,Z3916,Z927⟩,⟨(R u96 Z1223 96),(R (R Z2591 u113 113) u122 122),Z4009,(R u96 Z1223 96)⟩⟩,⟨⟨Z88,Z1754,(R u57 Z2925 57),Z4142⟩,⟨Z507,Z2011,Z3524,Z507⟩,⟨(R Z1012 u148 148),Z2351,Z3935,(R Z1012 u148 148)⟩,⟨(R u60 (R u28 Z1414 28) 60),(R u60 Z2658 60),(R Z4033 u127 127),(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨Z160,Z1818,(R u57 Z3117 57),(R Z4164 u127 127)⟩,⟨(R u80 Z698 80),Z2054,Z3644,(R u80 Z698 80)⟩,⟨Z1076,Z2387,Z3955,Z1076⟩,⟨Z1533,(R u101 (R u85 Z2736 85) 101),Z4082,Z1533⟩⟩,⟨⟨(R u80 Z399 80),(R u101 Z1892 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u80 Z399 80)⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z2166 u105 105) u122 122),Z3820,(R u96 (R u80 Z820 80) 96)⟩,⟨(R u21 Z1144 21),(R u80 Z2476 80),Z3975,(R u21 Z1144 21)⟩,⟨(R u96 Z1582 96),Z2802,Z4105,(R u96 Z1582 96)⟩⟩⟩,⟨⟨⟨Z35,Z1724,(R (R Z2884 u64 64) u184 184),(R Z4128 u107 107)⟩,⟨Z491,(R u37 Z1960 37),Z3420,Z491⟩,⟨(R Z934 u81 81),Z2335,Z3920,(R Z934 u81 81)⟩,⟨Z1288,(R (R Z2615 u59 59) u179 179),Z4020,Z1288⟩⟩,⟨⟨(R u1 Z102 1),Z1761,(R u60 (R u57 Z2948 57) 60),(R Z4147 u127 127)⟩,⟨Z525,Z2025,Z3561,Z525⟩,⟨Z1031,Z2362,Z3940,Z1031⟩,⟨(R u85 Z1475 85),(R u60 Z2665 60),Z4039,(R u85 Z1475 85)⟩⟩,⟨⟨Z176,Z1859,(R (R Z3179 u64 64) u190 190),Z176⟩,⟨Z741,(R u57 Z2067 57),Z3665,Z741⟩,⟨(R u21 Z1085 21),Z2392,(R Z3960 u127 127),(R u21 Z1085 21)⟩,⟨(R u96 Z1540 96),Z2766,Z4086,(R u96 Z1540 96)⟩⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u101 Z1898 101),Z3304,(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3854,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1168 85),Z2541,(R Z3980 u127 127),(R u85 Z1168 85)⟩,⟨(R u91 Z1596 91),Z2811,Z4110,(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1729,Z2908,Z4133⟩,⟨Z498,(R u37 Z1971 37),Z3498,Z498⟩,⟨(R Z957 u27 27),Z2341,Z3927,(R Z957 u27 27)⟩,⟨(R (R Z1335 u89 89) u92 92),Z2647,(R Z4024 u107 107),(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u65 Z118 65),Z1773,(R u57 Z2952 57),(R Z4152 u115 115)⟩,⟨(R u80 Z602 80),Z2030,Z3611,(R u80 Z602 80)⟩,⟨(R Z1040 u92 92),Z2372,Z3947,(R Z1040 u92 92)⟩,⟨Z1510,Z2686,(R Z4043 u115 115),Z1510⟩⟩,⟨⟨Z183,Z1868,(R Z3183 u190 190),Z183⟩,⟨(R u96 (R u80 Z809 80) 96),Z2117,Z3689,(R u96 (R u80 Z809 80) 96)⟩,⟨(R u85 Z1107 85),Z2401,Z3967,(R u85 Z1107 85)⟩,⟨Z1545,Z2771,Z4095,Z1545⟩⟩,⟨⟨Z469,(R u37 Z1907 37),(R (R Z3311 u124 124) u127 127),Z469⟩,⟨Z883,Z2260,Z3896,Z883⟩,⟨Z1189,(R Z2562 u178 178),Z3993,Z1189⟩,⟨(R u96 (R u80 Z1646 80) 96),Z2815,Z4115,(R u96 (R u80 Z1646 80) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
