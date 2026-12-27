import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 100344827939109294114897932) (lf 136349911810076) (lf 9518817198302440767492)) (node (lf 6715326495144419672198) (lf 1558297154291458074) (lf 125358553464916) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 15906676909) (lf 16040452263) (lf 16040452263)) (node (lf 12953575611) (lf 139104127525053) (lf 12953575611) (lf 12953575611))) (node (node (lf 11208302727) (lf 1712209) (lf 14362001443) (lf 11208302727)) (node (lf 1286297) (lf 139103053652125) (lf 16644923512) (lf 1286297)) (node (lf 12148170899) (lf 16040714415) (lf 12148170899) (lf 12148170899)) (node (lf 565315) (lf 3350935) (lf 565315) (lf 565315))) (node (node (lf 17043571204103) (lf 1744981) (lf 13087703092) (lf 17043571204103)) (node (lf 1368103) (lf 1827033) (lf 1368103) (lf 1368103)) (node (lf 1107989974220161190) (lf 1126035161941164210) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 125908377182341) (lf 3342667) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 117108257235077) (lf 9076798001593970114710) (lf 13422362691) (lf 117108257235077)) (node (lf 96768365985928) (lf 1108016365720846534) (lf 96768365985928) (lf 96768365985928)) (node (lf 103916399665309) (lf 2023607) (lf 103916399665309) (lf 103916399665309)) (node (lf 12101532526851584983048) (lf 3416479) (lf 12101532526851584983048) (lf 12101532526851584983048)))) (node (node (node (lf 1204359) (lf 14832738501) (lf 13087522846) (lf 1204359)) (node (lf 1261038683667218440) (lf 68725718491165) (lf 138552693194836) (lf 1261038683667218440)) (node (lf 106114751783081) (lf 139104127590605) (lf 106114751783081) (lf 106114751783081)) (node (lf 12953575583) (lf 139104060407996) (lf 12953575583) (lf 12953575583))) (node (node (lf 13356032135) (lf 14027448521) (lf 16643981347) (lf 13356032135)) (node (lf 864778000343957648) (lf 1827035) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 103366241173668) (lf 15973613744) (lf 103366241173668) (lf 103366241173668)) (node (lf 1728707) (lf 3375385) (lf 1728707) (lf 1728707))) (node (node (lf 10403111059) (lf 972894631594852500) (lf 138550545711156) (lf 10403111059)) (node (lf 96218610196615) (lf 1053968771944571074) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076653868811560468630) (lf 991285) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 56630687899719) (lf 3408215) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 117110136283269) (lf 119311441764505) (lf 14362894422) (lf 117110136283269)) (node (lf 1532079) (lf 57731273498697) (lf 1532079) (lf 1532079)) (node (lf 139101174472885) (lf 16712122584) (lf 139101174472885) (lf 139101174472885)) (node (lf 972891882211819656) (lf 136349106503696) (lf 972891882211819656) (lf 972891882211819656)))) (node (node (node (lf 10000343173) (lf 7449747535) (lf 138549069316126) (lf 10000343173)) (node (lf 120409073868947) (lf 14832804045) (lf 138552827412566) (lf 120409073868947)) (node (lf 106114751766697) (lf 1958119) (lf 106114751766697) (lf 106114751766697)) (node (lf 12819292319) (lf 137455464071358) (lf 12819292319) (lf 12819292319))) (node (node (lf 110511187370119) (lf 1712333) (lf 1597608) (lf 110511187370119)) (node (lf 125905692598437) (lf 14966972575) (lf 125905692598437) (lf 125905692598437)) (node (lf 103366241058964) (lf 2023635) (lf 103366241058964) (lf 103366241058964)) (node (lf 55531042054213) (lf 3359031) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 29139004497941) (lf 188022797295638) (lf 136351656640566) (lf 29139004497941)) (node (lf 127005875364007) (lf 129757741859012) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524279136281) (lf 827477) (lf 66524279136281) (lf 66524279136281)) (node (lf 127008023060679) (lf 3514795) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 30238650343447) (lf 136903762043033) (lf 16643981379) (lf 30238650343447)) (node (lf 12684992677) (lf 1941739) (lf 12684992677) (lf 12684992677)) (node (lf 139100905971885) (lf 2072827) (lf 139100905971885) (lf 139100905971885)) (node (lf 1679555) (lf 13087473688) (lf 1679555) (lf 1679555)))) (node (node (node (lf 13221666949) (lf 14966972615) (lf 12885426211) (lf 13221666949)) (node (lf 12819095703) (lf 16980353181) (lf 15435915366) (lf 12819095703)) (node (lf 12953460905) (lf 1958063) (lf 12953460905) (lf 12953460905)) (node (lf 12953575613) (lf 8389599297) (lf 12953575613) (lf 12953575613))) (node (node (lf 110512261111941) (lf 14698586323) (lf 1925288) (lf 110512261111941)) (node (lf 125906229436549) (lf 14967038159) (lf 125906229436549) (lf 125906229436549)) (node (lf 1396146674501730326) (lf 2056371) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 125908377215173) (lf 3375433) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 117108525670547) (lf 8191327264458147414166) (lf 117660629778496) (lf 117108525670547)) (node (lf 792726454291169416) (lf 129757741613220) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16845873339) (lf 16712130775) (lf 16845873339) (lf 16845873339)) (node (lf 8486430125394151096454) (lf 3211631) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 118207768879251) (lf 119311307448473) (lf 116561655005256) (lf 118207768879251)) (node (lf 11879702695) (lf 1941613) (lf 11879702695) (lf 11879702695)) (node (lf 9298023808194401632412) (lf 2056379) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925327) (lf 136349643374616) (lf 1925327) (lf 1925327))))) (node (node (node (node (lf 1106053) (lf 14027432133) (lf 10603487262) (lf 1106053)) (node (lf 1253401) (lf 9224371956933029675162) (lf 126458065109076) (lf 1253401)) (node (lf 12819226767) (lf 16980484301) (lf 12819226767) (lf 12819226767)) (node (lf 106115691372719) (lf 139105000063196) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 13355786375) (lf 44535523123217) (lf 15301640227) (lf 13355786375)) (node (lf 1581213) (lf 1826911) (lf 16913358972) (lf 1581213)) (node (lf 12282388627) (lf 15973843152) (lf 12282388627) (lf 12282388627)) (node (lf 581699) (lf 3547567) (lf 581699) (lf 581699))) (node (node (lf 11879456905) (lf 1531274456545656852) (lf 116560312827956) (lf 11879456905)) (node (lf 56628540203047) (lf 1810649) (lf 56628540203047) (lf 56628540203047)) (node (lf 1107989974220161174) (lf 1024121) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7822338331541218279556) (lf 3391821) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 117110136316053) (lf 14564384981) (lf 14227767363) (lf 117110136316053)) (node (lf 1433773) (lf 1108016365720846502) (lf 1433773) (lf 1433773)) (node (lf 139100906021045) (lf 16577781975) (lf 139100906021045) (lf 139100906021045)) (node (lf 12101532530700077023240) (lf 3383707) (lf 12101532530700077023240) (lf 12101532530700077023240)))) (node (node (node (lf 1597575) (lf 15906480325) (lf 116558836432926) (lf 1597575)) (node (lf 10268893333) (lf 14832853205) (lf 125358687682646) (lf 10268893333)) (node (lf 11879702697) (lf 139104127590573) (lf 11879702697) (lf 11879702697)) (node (lf 12819325111) (lf 16040845503) (lf 12819325111) (lf 12819325111))) (node (node (lf 40133852209159) (lf 1712335) (lf 16912449571) (lf 40133852209159)) (node (lf 303139) (lf 14967038159) (lf 303139) (lf 303139)) (node (lf 103366241173652) (lf 15839396016) (lf 103366241173652) (lf 103366241173652)) (node (lf 1859779) (lf 3408153) (lf 1859779) (lf 1859779))) (node (node (lf 12013756563) (lf 990909030104334484) (lf 12214362166) (lf 12013756563)) (node (lf 127005338443943) (lf 1876069) (lf 127005338443943) (lf 127005338443943)) (node (lf 31339772813337) (lf 1024101) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211393167559) (lf 3473751) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 6641530511650192507012) (lf 14564384969) (lf 15301640259) (lf 6641530511650192507012)) (node (lf 128655344124076) (lf 66527500755017) (lf 128655344124076) (lf 128655344124076)) (node (lf 139101174472877) (lf 2040054) (lf 139101174472877) (lf 139101174472877)) (node (lf 972891882211803272) (lf 138548129792016) (lf 972891882211803272) (lf 972891882211803272)))) (node (node (node (lf 11074084997) (lf 14027448519) (lf 1376291) (lf 11074084997)) (node (lf 837756402579759250) (lf 16980353237) (lf 15772450916) (lf 837756402579759250)) (node (lf 11879686313) (lf 16040911055) (lf 11879686313) (lf 11879686313)) (node (lf 12819226783) (lf 137454927200446) (lf 12819226783) (lf 12819226783))) (node (node (lf 110512261111943) (lf 1712329) (lf 14228455508) (lf 110512261111943)) (node (lf 99517145063557) (lf 1826975) (lf 99517145063557) (lf 99517145063557)) (node (lf 1499191) (lf 2023603) (lf 1499191) (lf 1499191)) (node (lf 55530236715013) (lf 3408183) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 46731190542357) (lf 188022327394326) (lf 138550679928886) (lf 46731190542357)) (node (lf 1035923583082487942) (lf 129757741858980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 66524816023577) (lf 696373) (lf 66524816023577) (lf 66524816023577)) (node (lf 127007083520135) (lf 3391845) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 47830836387863) (lf 14564368585) (lf 16644595832) (lf 47830836387863)) (node (lf 15906218149) (lf 1958123) (lf 15906218149) (lf 15906218149)) (node (lf 139100905971869) (lf 16980599003) (lf 139100905971869) (lf 139100905971869)) (node (lf 1794253) (lf 116558433779736) (lf 1794253) (lf 1794253)))) (node (node (node (lf 13221798021) (lf 16040714439) (lf 1597475) (lf 13221798021)) (node (lf 1302681) (lf 139103053717709) (lf 136354877866086) (lf 1302681)) (node (lf 11879653521) (lf 16040714415) (lf 11879653521) (lf 11879653521)) (node (lf 12953575601) (lf 3227907) (lf 12953575601) (lf 12953575601))) (node (node (lf 110512261243017) (lf 14295916691) (lf 16644374648) (lf 110512261243017)) (node (lf 810742502202318980) (lf 14967038111) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 11437260579666835849238) (lf 1859795) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 117111478853765) (lf 3408201) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 117110136283283) (lf 9076798002144061571222) (lf 15772155968) (lf 117110136283283)) (node (lf 96768366002340) (lf 1892455) (lf 96768366002340) (lf 96768366002340)) (node (lf 16845889723) (lf 16712130743) (lf 16845889723) (lf 16845889723)) (node (lf 8486466154191170060422) (lf 3244399) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 118207768879239) (lf 16711885001) (lf 136352864600136) (lf 118207768879239)) (node (lf 12819243183) (lf 68726792429645) (lf 12819243183) (lf 12819243183)) (node (lf 1564735) (lf 16846119099) (lf 1564735) (lf 1564735)) (node (lf 1794243) (lf 138548666662936) (lf 1794243) (lf 1794243))))) (node (node (node (node (lf 1204357) (lf 14832771277) (lf 100066161770526) (lf 1204357)) (node (lf 1261021641035644936) (lf 68725718605853) (lf 15772319828) (lf 1261021641035644936)) (node (lf 16040583343) (lf 16980484269) (lf 16040583343) (lf 16040583343)) (node (lf 12953575607) (lf 139105000063164) (lf 12953575607) (lf 12953575607))) (node (node (lf 11208417415) (lf 44535388905489) (lf 15435874339) (lf 11208417415)) (node (lf 1581209) (lf 52232909938719) (lf 138555109113976) (lf 1581209)) (node (lf 1482805) (lf 15973843120) (lf 1482805) (lf 1482805)) (node (lf 1614019) (lf 3383707) (lf 1614019) (lf 1614019))) (node (node (lf 10134659219) (lf 990910679573217476) (lf 125356405981236) (lf 10134659219)) (node (lf 56628540137479) (lf 122060556402896) (lf 56628540137479) (lf 56628540137479)) (node (lf 1107986125593821334) (lf 991333) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8412634141899923931268) (lf 3391829) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 117108525670533) (lf 119311441764553) (lf 14228676692) (lf 117108525670533)) (node (lf 1532077) (lf 1108016365720617126) (lf 1532077) (lf 1532077)) (node (lf 139100906021021) (lf 16577781943) (lf 139100906021021) (lf 139100906021021)) (node (lf 972891882211819716) (lf 9664225296) (lf 972891882211819716) (lf 972891882211819716)))) (node (node (node (lf 1597587) (lf 15906611405) (lf 117658348077086) (lf 1597587)) (node (lf 50029859676187) (lf 16980353243) (lf 15772336214) (lf 50029859676187)) (node (lf 12953460911) (lf 9298226494919463764140) (lf 12953460911) (lf 12953460911)) (node (lf 12819325087) (lf 137455464202462) (lf 12819325087) (lf 12819325087))) (node (node (lf 40133852209157) (lf 14027432137) (lf 12886278208) (lf 40133852209157)) (node (lf 319523) (lf 1827031) (lf 319523) (lf 319523)) (node (lf 99517749035156) (lf 2056439) (lf 99517749035156) (lf 99517749035156)) (node (lf 1613893) (lf 3490073) (lf 1613893) (lf 1613893))) (node (node (lf 1220629) (lf 990910679573102740) (lf 13087719478) (lf 1220629)) (node (lf 100616656707719) (lf 13134568226422339960868) (lf 100616656707719) (lf 100616656707719)) (node (lf 35737953558553) (lf 1024085) (lf 35737953558553) (lf 35737953558553)) (node (lf 127007486189767) (lf 3539287) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 7822122132367603810436) (lf 16711885015) (lf 15302418532) (lf 7822122132367603810436)) (node (lf 12685025453) (lf 66527500738633) (lf 12685025453) (lf 12685025453)) (node (lf 139101174472861) (lf 16712122584) (lf 139101174472861) (lf 139101174472861)) (node (lf 12175328519692063703106) (lf 10200834072) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 13221568645) (lf 16040730831) (lf 12080021539) (lf 13221568645)) (node (lf 12684861595) (lf 14832803997) (lf 136354743648356) (lf 12684861595)) (node (lf 12953460909) (lf 16040911023) (lf 12953460909) (lf 12953460909)) (node (lf 7084410014100092207262) (lf 135255903944894) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 92919001325701) (lf 1712273) (lf 14362673238) (lf 92919001325701)) (node (lf 125906229469349) (lf 14967070935) (lf 125906229469349) (lf 125906229469349)) (node (lf 1396149973103861798) (lf 2056419) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 117111747322053) (lf 3506487) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 99516071190675) (lf 1540282755446259734) (lf 12885450816) (lf 99516071190675)) (node (lf 1035927981531652230) (lf 125909249589412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819341499) (lf 2040055) (lf 12819341499) (lf 12819341499)) (node (lf 127008023109831) (lf 3408231) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 47832447000599) (lf 16711885013) (lf 16912449603) (lf 47832447000599)) (node (lf 15906349229) (lf 1925347) (lf 15906349229) (lf 15906349229)) (node (lf 139100905906333) (lf 16980598971) (lf 139100905906333) (lf 139100905906333)) (node (lf 1695939) (lf 117657945423896) (lf 1695939) (lf 1695939)))) (node (node (node (lf 79187223900077411688054791) (lf 16040845519) (lf 13422362659) (lf 79187223900077411688054791)) (node (lf 1302673) (lf 121510330736797) (lf 138553901154406) (lf 1302673)) (node (lf 12282405043) (lf 16040911055) (lf 12282405043) (lf 12282405043)) (node (lf 12953559217) (lf 3252619) (lf 12953559217) (lf 12953559217))) (node (node (lf 6198790635083801870468) (lf 14698602707) (lf 16912810108) (lf 6198790635083801870468)) (node (lf 1026915284316102788) (lf 14966972575) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 105015642742935) (lf 1859763) (lf 105015642742935) (lf 105015642742935)) (node (lf 125907571875973) (lf 3457353) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 99516339658901) (lf 9076770979996205891734) (lf 136352327729216) (lf 99516339658901)) (node (lf 92919873962120) (lf 1612349146718330950) (lf 92919873962120) (lf 92919873962120)) (node (lf 106115557187765) (lf 2023655) (lf 106115557187765) (lf 106115557187765)) (node (lf 8486466157489704943750) (lf 3482023) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 118209782161559) (lf 14564270233) (lf 138551887888456) (lf 118209782161559)) (node (lf 16040468655) (lf 16980484325) (lf 16040468655) (lf 16040468655)) (node (lf 35738356211743) (lf 2072701) (lf 35738356211743) (lf 35738356211743)) (node (lf 1053962173398220994) (lf 10469269532) (lf 1053962173398220994) (lf 1053962173398220994))))) (node (node (node (node (lf 1597573) (lf 15906513101) (lf 10603749406) (lf 1597573)) (node (lf 1261038683667218452) (lf 68725718556701) (lf 136353669906516) (lf 1261038683667218452)) (node (lf 8781505959783715618958) (lf 15906480301) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12953575599) (lf 139104999932092) (lf 12953575599) (lf 12953575599))) (node (node (lf 13355901063) (lf 14027448521) (lf 1925155) (lf 13355901063)) (node (lf 1581201) (lf 14967070935) (lf 1581201) (lf 1581201)) (node (lf 103915996881045) (lf 130857723101360) (lf 103915996881045) (lf 103915996881045)) (node (lf 1630403) (lf 3490055) (lf 1630403) (lf 1630403))) (node (node (lf 14161191059) (lf 990910679573217428) (lf 136351522422836) (lf 14161191059)) (node (lf 100617059377319) (lf 15504023779) (lf 100617059377319) (lf 100617059377319)) (node (lf 1107989974220062870) (lf 991317) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1630279) (lf 3359063) (lf 1630279) (lf 1630279))) (node (node (lf 117110136348821) (lf 136903762043093) (lf 14362001475) (lf 117110136348821)) (node (lf 1925293) (lf 66527500755045) (lf 1925293) (lf 1925293)) (node (lf 106115557138605) (lf 16577650871) (lf 106115557138605) (lf 106115557138605)) (node (lf 7969930299079227113608) (lf 116557896908816) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 106662426886276) (lf 5436465223) (lf 136350046027806) (lf 106662426886276)) (node (lf 120409073901723) (lf 139103053766869) (lf 136353804124246) (lf 120409073901723)) (node (lf 11879702673) (lf 1648378493627121710) (lf 11879702673) (lf 11879702673)) (node (lf 12819292335) (lf 137455464202430) (lf 12819292335) (lf 12819292335))) (node (node (lf 40133852274697) (lf 14027432137) (lf 1376323) (lf 40133852274697)) (node (lf 99517413531813) (lf 1827023) (lf 99517413531813) (lf 99517413531813)) (node (lf 846776247694688404) (lf 2023651) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 55530505183301) (lf 3522841) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 15944596496403) (lf 1761367) (lf 117659958689846) (lf 15944596496403)) (node (lf 127005875314855) (lf 130307497681093) (lf 127005875314855) (lf 127005875314855)) (node (lf 66524816023607) (lf 1024053) (lf 66524816023607) (lf 66524816023607)) (node (lf 113812943986823) (lf 3391835) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 47830433718291) (lf 14564384921) (lf 1925187) (lf 47830433718291)) (node (lf 15906250925) (lf 909419) (lf 15906250925) (lf 15906250925)) (node (lf 103915996946589) (lf 2040024) (lf 103915996946589) (lf 103915996946589)) (node (lf 1695949) (lf 10201096216) (lf 1695949) (lf 1695949)))) (node (node (node (lf 11074183301) (lf 14027448463) (lf 12214255651) (lf 11074183301)) (node (lf 12684861589) (lf 16980353229) (lf 138553766936676) (lf 12684861589)) (node (lf 11879686289) (lf 1958095) (lf 11879686289) (lf 11879686289)) (node (lf 1581121) (lf 1126035162746568894) (lf 1581121) (lf 1581121))) (node (node (lf 110511187370117) (lf 14430150867) (lf 15302197348) (lf 110511187370117)) (node (lf 125906229502117) (lf 14967070879) (lf 125906229502117) (lf 125906229502117)) (node (lf 1396149973103861782) (lf 2056403) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 125907840344261) (lf 3522871) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 117108257235091) (lf 9076798002144061571270) (lf 116561118134336) (lf 117108257235091)) (node (lf 97318121808009) (lf 1062975421309026468) (lf 97318121808009) (lf 97318121808009)) (node (lf 12685107355) (lf 16712130791) (lf 12685107355) (lf 12685107355)) (node (lf 7896134315035445444742) (lf 3506535) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 47832447049751) (lf 14564368537) (lf 16913031292) (lf 47832447049751)) (node (lf 7449468967) (lf 2056427) (lf 7449468967) (lf 7449468967)) (node (lf 7084401006900703232156) (lf 2056411) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1794255) (lf 15771828248) (lf 1794255) (lf 1794255)))) (node (node (node (lf 10134560903) (lf 8781650092566125265038) (lf 14227767331) (lf 10134560903)) (node (lf 1581215) (lf 139103053717661) (lf 16643981419) (lf 1581215)) (node (lf 12550840499) (lf 16040911023) (lf 12550840499) (lf 12550840499)) (node (lf 106115624304816) (lf 3326211) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 42333143965709) (lf 14430134419) (lf 12080144436) (lf 42333143965709)) (node (lf 1026919682631049348) (lf 1827037) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 855784546461073558) (lf 1728691) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 125908377247941) (lf 3195211) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 99516071190661) (lf 9076798002144061472918) (lf 138551351017536) (lf 99516071190661)) (node (lf 96768366002312) (lf 1612345848116068390) (lf 96768366002312) (lf 96768366002312)) (node (lf 139101174472891) (lf 2023639) (lf 139101174472891) (lf 139101174472891)) (node (lf 12101424440460528091144) (lf 3219847) (lf 12101424440460528091144) (lf 12101424440460528091144))) (node (node (lf 118209782145171) (lf 16711884953) (lf 117661971955796) (lf 118209782145171)) (node (lf 12819226791) (lf 15906676941) (lf 12819226791) (lf 12819226791)) (node (lf 106115691405495) (lf 139105067180221) (lf 106115691405495) (lf 106115691405495)) (node (lf 5436448837) (lf 13087506460) (lf 5436448837) (lf 5436448837))))))
set_option maxRecDepth 65536 in
private def p2720930 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe09f8333028d 0x3aa0a3c11d0285 0xf4a0c0c181030e 0xf1c12a43d387c2) (w 0x95a12ac3a9074a 0xf1a253c35f0572 0xf8c1d843c787c6 0x4dc254c3a907c7)) (q (w 0x21a256c0870957 0xcdc1c644af80ea 0x640e244b18662 0xe0c122824705fa) (w 0xea2259c23906e6 0xcdc12344b5878e 0x1dc09b44b78706 0x12ee1b883828973))) (q (q (w 0x97a25ec35f04b5 0x92212cc2590662 0x111212fc0690376 0x120225fc44905fa) (w 0xe1a260c48905fa 0x18c12344c386e2 0x103c04f845c898b 0x132617e84ba898f)) (q (w 0x5a42614437886e 0xdc40b883868997 0x133e0c980ea899b 0x9721e2c3e10789) (w 0x6d412241d183a2 0x13461b8838484bb 0x932088c11101d5 0xbf41c444d3836a)))) (q (q (q (w 0x135e05a812889ab 0x4aa26cc35906d9 0x67a26dc05b0242 0x5a41c344dd8232) (w 0x13860b9838689bf 0x91a271c37501d5 0x11cc00744e5853e 0xa7402c824c88e7)) (q (w 0x62c075429d836a 0x13a61aa836a89cf 0xa0a275c0a508b1 0xa5c16244ed86e6) (w 0x13c61aa836c89df 0x1382279c2930985 0x44c19544f58532 0x102400744f7860a))) (q (q (w 0x13e60dc82d48813 0xe321bdc37b0681 0x5c407544fb86e2 0x47409644fd82c6) (w 0x5940ba80ea89ff 0x5d61d0839e82cb 0xdaa1cfc3730681 0xc1c0fe435786ae)) (q (w 0x69c19483250426 0xca40778322860f 0x99e13383688743 0xda619183a10619) (w 0xeba280c37901d5 0xe6c00043af8746 0x8f41bd439b873a 0xe7608e812886f7))))) (q (q (q (q (w 0xeda0adc15b0681 0x32c07543a38746 0x140e0ae80ea876f 0x5be0b7816101d5) (w 0xef2078c0f10255 0xc2c16943bd87ba 0xeae1e283aa87bb 0x14021e2c4b504a5)) (q (w 0x13404342f785ee 0x14161b8838e8a03 0xb52202c0730809 0xec409c45078382) (w 0x70412643a5874a 0x8ec09183408763 0xe5e0c683968683 0xe5a284c23704b5))) (q (q (w 0x59c281439786f2 0x9ee13d836e82cf 0xc92281c2370491 0x1362285c329040e) (w 0xeac04244d984da 0x61415683908757 0xacc1c8450d86ce 0x144619c812a8a1f)) (q (w 0x144e1b081850281 0x122228ac2630a11 0xe1228bc343068e 0xcf4094451985fa) (w 0xcf619e812c8a37 0x228ec2330651 0xab412c400182ea 0x139e0c784e682eb)))) (q (q (q (w 0x51228fc0b90259 0x148608e814701fe 0x12f2078c0f10259 0x72416f44bd855a) (w 0x6141b0814685bf 0x149617b838e8a47 0x90a293c23303d1 0xa4c12342438756)) (q (w 0x5ac0af80ea8757 0x14a616382e082bf 0xbda0e9c1d30a4d 0x14ae1ca83910632) (w 0xd741888397099e 0xb5e19a82d6899f 0xbdc075818d0721 0xe4c1968394831b))) (q (q (w 0x7760d381dc8727 0xb220ecc1a703b1 0x69c0eb41ab8356 0x70e0d281c283af) (w 0x76a0e2c1a50389 0xbc418641db834e 0x99e1ac82668593 0xc3a186c35b06d5)) (q (w 0xba416f430f85de 0x39e073830685bf 0x72183c1fb0965 0xefc0f6401d874e) (w 0x7b61e081ec86b7 0xa02100c3c30401 0xf841004281879e 0xa061f082808403)))))) (q (q (q (q (q (w 0x721cac3d10759 0xf7c1ad401d87a2 0x7d60fa800e86b7 0x3a0d4c1a9001d) (w 0x106c00741a5834a 0x69e0d3800e874f 0x3a0f8c1f1001d 0x10c400741fb83f6)) (q (w 0xefe236800e875b 0x3a1e0c465001d 0x11a400743c388ee 0xf46226800e879f) (w 0x3a1efc3f1001d 0xffc00743e18882 0x3600681fc801f 0x7f2003c00703f9))) (q (q (w 0x7cc183400b8016 0x2c00381a883e7 0x8ec258831703fb 0xc1c15781fc860f) (w 0x8ec11c82f10606 0x7f61498247096e 0x7aa183c03103a5 0xffe11983f18372)) (q (w 0x1c005800d08e5 0x5f425c441b8942 0x47c18081788863 0xcf4098812d05a6) (w 0x8c41914441816a 0xabc005444d85fe 0x5e409544658552 0x11a619c837901e2)))) (q (q (q (w 0x11b605a81210259 0x11de1a383450901 0x13ec1c881050329 0x894100448186e2) (w 0xbec14481af007e 0x6be059812c807f 0x8061a18345092d 0xabc112c22b0589)) (q (w 0xd141a484448513 0x111600b812885f7 0xe241c380ef09c5 0x125e1b8839081df) (w 0x4ac00b80f30179 0xe241c383390252 0x12ce1af8496817b 0x129a25cc375070d))) (q (q (w 0xa6c12e41cb8396 0x14b618284d089c7 0x14be0b4811d0255 0xe72298c3110651) (w 0x6c0d2453382d2 0x34606881488037 0x1c006800b077d 0x8dc13281d08293)) (q (w 0xefe18b84fa83a3 0xb8a296c1710a59 0x2c1e745358622 0x1236246800d000e) (w 0x149229bc183033d 0x149608a810d0302 0x7120d9c1b303c1 0x14e612382490412))))) (q (q (q (q (w 0x6321c2c3750709 0x14b425984fb020a 0xe3419a82e0831b 0x224254813a8a77) (w 0x45408680ea8277 0x4562968180821b 0x6aa254c05b034d 0x16c12441ab85ea)) (q (w 0x1116222812a85eb 0x12ea296c31706d1 0x4aa29ec3030536 0x103229fc06702de) (w 0x5f409b440d80e2 0x82c0e2454180e2 0x84410782dc8a87 0x8461ec830e841f))) (q (q (w 0x1516063818f0281 0xdb22a3c0c70281 0x772138c35904e2 0xa4c12643598432) (w 0x152617e838286db 0x14961ae83110a49 0xb4a2a5c0310351 0xb4a2a6c301016e)) (q (w 0xa7c261454f858e 0xd0c21e416d82da 0x9cc0dc82448aa3 0x155613a836e8aa7) (w 0x34a2abc34d0865 0xa4c1c4455981f2 0x1576119832a8ab7 0x94a09ac0ad0269)))) (q (q (q (w 0xbc1f2455f80ea 0x68c110823503be 0x6412341a18342 0x48400d41df848a) (w 0x21a00dc1310256 0xc641c9405180a2 0x131613b84c48443 0x10fa2b0c34308e9)) (q (w 0xd1423545638692 0x159e11984608acb 0x73618e81cd05c1 0xc761ae83110719) (w 0x9dc2b4c34708c5 0x15b615783928ad7 0xa4c231456f862e 0x15c61a1834708ea))) (q (q (w 0x9222b9c0f30175 0x46406d45758372 0xc5c15e83928aef 0x6860d08566857b) (w 0x9e12b802704b5 0x118a2b3c2fd05a5 0xb122bcc275069a 0xbc044457b8546)) (q (w 0x11541f2814d0afb 0x7aa1f2c09f013a 0x55c1c3457f8452 0xd7c0c645818126) (w 0x161613985688b07 0x5442a083e5080d 0xf341d783a300ea 0x98c23381a30abe))))))) (q (q (q (q (q (q (w 0x1614225856908c2 0x10fc0b484d487cb 0xd242b8847508d6 0xf9422a8343068a) (w 0xf942b583ee87cb 0xb4c17e856087cb 0x1582203c42f016a 0x118c12282cf0706)) (q (w 0x101c19a833b068e 0x8ec12342cf87ca 0x15c4167856487cb 0x3f427e84d0859f) (w 0x3f617e832b0646 0xc9a1c2c2fd0709 0x8ec2ba440781f6 0x115615384ec885f))) (q (q (w 0xa0a167c2cf0ac5 0xca2230c2a906ee 0x9c0d344d58636 0x91419b838289db) (w 0x81e10182070a83 0x1586167836f08e1 0x11d22b1c23d004d 0xb3c23885610af2)) (q (w 0x11bc0d080fc88eb 0x10fc23a835108d6 0x157c1e583bd06a6 0x9fc233846307de) (w 0x11c42b0826d04ea 0x3f622581a3059e 0xc920d0c2290651 0xc5c19141a38636)))) (q (q (q (w 0xb3e18b832884db 0x14321dec1d904ad 0x15cc16843cb86e2 0x7aa1f7c33b05aa) (w 0x15c217443f8466 0x10be149824480af 0x4b2225c2930975 0x8fc25e446380c6)) (q (w 0x11ae1b3850888cf 0x14b21dfc2af077d 0xf02237c1ef0456 0x12140058007001a) (w 0x2d408f81288783 0x446084811088e3 0x11d6065810b01bd 0x7721b2c3650281))) (q (q (w 0x7940f5821b0046 0x14261ae82e0897b 0xb920e8c36303a1 0x3e406e42e586ba) (w 0x49e27e812701c2 0x1c005800d07bd 0x8f422a43df87ee 0x8b400543f7851a)) (q (w 0x5540754455844e 0x14361c3838301ea 0x108a12ec29104b9 0x60c2a3452d816a) (w 0x6be03481ae8a8f 0x59c21583990831 0x15402f83a68ac3 0x3ac0d5815a8acb))))) (q (q (q (q (w 0x56e21380af016a 0x15a608e81550251 0x3ac09481710ac1 0x109c023815b0ad2) (w 0x51406781470a42 0x11e1868429023a 0x15a407580ed0889 0xe9c059801101c2)) (q (w 0x14840a380cd008e 0x11e08e8427028a 0x51e059801101b9 0x7c06e80af09cd) (w 0x109c09e8147074e 0xe642154147808a 0x6bc1a3841e82b7 0x51c0a08025074e))) (q (q (w 0x10a408e8047008a 0x56a023c361061a 0xc34214842709fa 0x1514023811d0256) (w 0x4aa0a3c11d06c2 0x11c08e842702ce 0x144a023c1470832 0x51c20c8047018e)) (q (w 0x108a023c413023a 0xd0c1a2842b05fa 0x56e0528418828f 0x2c0b8c30309a1) (w 0x13ec2b1821b02c6 0xd7c15681750902 0x10a20bac047084e 0x26c0ba41af84e2)))) (q (q (q (w 0x12da03dc0a500f6 0xd1c0a3841f0526 0x2d417e854e82eb 0xbb41758423084a) (w 0xd7c156849684e3 0x4d4186c17b05d7 0x15940ba4135829e 0x100a03dc1af00f6)) (q (w 0x11c20b80770136 0x118c166852c80ef 0x12dc19f81ad05f2 0x18c14983ab06da) (w 0xecc1e98347083e 0x105c05580ad0272 0x1dc1b78429008e 0x1de03d84210826))) (q (q (w 0x105c03b814f02b5 0x1de1b78429008e 0x7ac27e85650035 0x8cc01d8475060e) (w 0xbb4173841d084a 0x1dc1b78429084e 0x146c01d81268037 0x9c4169841d067a)) (q (w 0x108c05a842705fa 0x1dc1b784290036 0xd1c214401b8826 0x6c13b841f04fe) (w 0x4e403a84208037 0x1de0a880ad026a 0x100c1af82ad0319 0x21c25780710842)))))) (q (q (q (q (q (w 0xdc427a83fd00a6 0xed41ca8151084e 0x105c00d83ed00ee 0x51c25d401b808e) (w 0x6e00d841f0526 0x137c19c84d70825 0xd1420f84230526 0x6c20c8169068e)) (q (w 0x6c27484288037 0x11e00181c48037 0x10aa03bc20b0385 0x13a4214801b0686) (w 0x1ee0ae84708037 0x105204dc3170341 0x107a055c01b06a6 0x57a055c0ab0aaa))) (q (q (w 0xd2421440ad8632 0x6e00d84150156 0x15a055c3050711 0x9cc1ff405784f2) (w 0x4d61028206824f 0x11a20a3c28f03e5 0x7e4237414f86e2 0x10ec019847282b7)) (q (w 0x5d6057853282bb 0x19c0b9851109c1 0x82c1c44067853e 0x7240378252831b) (w 0x68625a825080df 0x72416e41ad810e 0x5262498148835f 0x7ce11982730589)))) (q (q (q (w 0x12a20fcc1c904a5 0x714125420780d2 0x9c6131842e8417 0x94603982a504a1) (w 0x213fc0730111 0x6c1cd40018036 0xa7e1aa84fa8037 0x8fc1b3807f04b5)) (q (w 0x636104818c847f 0x36a056c0ad0a09 0x11aa06fc0df0026 0x440f3407d80fa) (w 0x10e20f3c1bb049a 0xe6425142098232 0x9c611b827084b7 0xb36149823703bd))) (q (q (w 0x143a16ec4e90941 0x96a173c3610322 0x82422d82f10896 0x8241a384848413) (w 0xbcc192420985ba 0xec2104c20905e2 0xec293406580ca 0x14cc00b806c84b7)) (q (w 0x5a405e406d8a5e 0xbb611981e485bb 0x50c0bf818301d5 0xb1c28441438412) (w 0x82427342f18622 0xbe617e82d885e7 0xc1e1ae82c70a69 0x602192c33505a1))))) (q (q (q (q (w 0x82407541818412 0x596104816481d7 0x59a0b7c20902dd 0x8241b441678412) (w 0xdb610484ce86d3 0x13f20afc20902bd 0x82400343958412 0x3be10480ee800f)) (q (w 0x32005c2090015 0x824232400d8412 0xe9e10485828737 0x4321d8c2090a7d) (w 0x82408a410d8412 0xece1048524822b 0x4421dac2090a19 0x82422a41118412))) (q (q (w 0xede10483b687a7 0xf82056c2090159 0x341e84209800e 0x341e143d1800e) (w 0xfb618c851c87c3 0x826006800b0411 0xff61b082f30a55 0xffe0b4811509b9)) (q (w 0xeb6003800d0759 0xe540c9c1930441 0xccc08f84808443 0x104e18883688807) (w 0xf86003800b07c1 0x37212dc27d04b5 0x88426144158192 0x42c08980ea8443)))) (q (q (q (w 0x1460398050882f 0xe3220cc0b50739 0x10760ee82190436 0x3a20fc3050975) (w 0x3e003800d0016 0xc7e1ae831f0a09 0xeb2110c2b30441 0x2c1e843ad8016)) (q (w 0x5fe0bf80ea87a3 0x5a408c819f0a6e 0x60c0bf417582ea 0x152417e832482ff) (w 0x37c05f80da8307 0x100402983f8817f 0x4742a3816680a7 0x2c605883dc81bf))) (q (q (w 0xbda18ac31505c5 0x8423942f78742 0x146c1ee80ea864b 0x38407c839508e2) (w 0x57420a40f981ba 0x48400c81a501d6 0x146c09482d507ba 0x57605a84710262)) (q (w 0x5be02e816f0261 0x1da07cc0b501f1 0x4b416a82d30032 0x147200cc32f0666) (w 0x105c075841b0636 0xe241ba83730606 0x1de11984f7070e 0x1172169c1050769)))))))) (q (q (q (q (q (q (q (w 0xd4424a4333814a 0xcd414b85488743 0xbe42b380150386 0xd4424a80b501f2) (w 0x561a384a50482 0xbf40b184170ab9 0x541a8849502ba 0x561a68347094a)) (q (w 0x3e615482af0835 0x111a00ac4e90029 0x5600a834709d2 0x57607583b70629) (w 0x520e1c32f05a9 0xaa420d401586a6 0xa3414b841a85f3 0xcce19983f8876f))) (q (q (w 0x125a1eec30501d5 0x10561b8838f043a 0xb0e0b482c30179 0x6f60de80b905a9) (w 0x57c0b58181063d 0x2fe06380be863f 0x572086c3850219 0xc6c191415d86ba)) (q (w 0x89c15882c48637 0xc2415083828563 0xc8e0aa81768543 0xb3203ec26900f9) (w 0xaec1d3426984c6 0xb3608e84028577 0x2f20d7c2e9035d 0xf7205ec1730532)))) (q (q (q (w 0x5ce1c3838906ea 0x5627480150875 0xca214cc3a50751 0x521c2c3b501f6) (w 0x39c0ae4015868e 0x12e4075415d882e 0x9540434389872a 0xa3c14d83ac84ab)) (q (w 0x16411d84e4874b 0xc7e18f84c2874f 0x70428380170499 0xa3414b83c0802f) (w 0x100e16384f887bb 0xa3e147829b0835 0x106a14dc0fb01d5 0x108619b837309c6))) (q (q (w 0x6fc005800d0349 0x7fc0f044238382 0x7fe03a840483c3 0x1420e2c1c5085d) (w 0x146039814b0342 0xc5c14782830835 0xdc424b83930662 0xed407581570a7a)) (q (w 0x11ea0d0c371083e 0x2b2141c3e9005e 0x92a056c16b0302 0x3940ca428f8a86) (w 0x1ac125440581c6 0x34003800b0352 0x1462184c3090846 0xdcc2114425866a))))) (q (q (q (q (w 0xe4a0c1c5490306 0x57c0c083190582 0x112c14984c3060a 0xaa4006806a8583) (w 0xc640ef8393014a 0x2b40af81810662 0xa240b6853d03fa 0xa4c261844b060a)) (q (w 0x2540bb41fd8582 0xa4c230809582ae 0xaa418e41778472 0x5de18281768583) (w 0xabc18b83850725 0xeb4182c22b0526 0x112c1bf830302ee 0x5de14984c303fa))) (q (q (w 0x24c002805b051d 0x8e4154846103e6 0x112c1108305075a 0xa4c03383710a7a) (w 0x5dc14984c302c6 0xa4c165843682c7 0x57c0b9416382c6 0x105c0d180ea82e7)) (q (w 0xbf419a83750162 0xf4402884088163 0x824003800d001e 0xaa4159839b07be) (w 0x61c1b083930546 0x5b426180ad0632 0x5cc052853d07fe 0x61c2b6400f8526)))) (q (q (q (w 0x3c11584d480a3 0x3e14981730232 0x2fe0718119017d 0xe4a007c00f02c5) (w 0x16c10541778552 0x8e42308093000a 0x24c1a281488127 0x3a4033853d0442)) (q (w 0xfb414984cd0712 0xa4c26683890216 0x11c12540e985f6 0xc8c10f809703b6) (w 0xd741c983b50206 0xc5c20f82af0662 0xa4c1b884c3077e 0x11e127822b03de))) (q (q (w 0x25e1c4810b09a9 0xa4c02384cd0456 0x5260b280a88207 0x96c085811b01de) (w 0xac410e82190a3a 0xa4c081827303e6 0xa4c0ef81c481df 0x25e26680968207)) (q (w 0x24a074c0ef01d1 0x55c0c9809500ce 0x8e415484610342 0x14f4261841f0836) (w 0x3c0b180e90526 0xe0c18182f880cf 0x19c13981f30842 0x58c00780e90526)))))) (q (q (q (q (q (w 0x25c007804700cf 0x19c11581630526 0x42c08d8148808f 0x87410c851d04b6) (w 0x9cc03b81f30562 0x3c0748067008e 0x60a007c29302c6 0x3c023c5490162)) (q (w 0x142007c1630526 0x11403540518642 0x108c1848540808b 0x2c0d440678526) (w 0xe9c03283370542 0xa4c2118067085e 0x3e2aa800e80cf 0x121a03bc09f0815))) (q (q (w 0x24e00a800f08ee 0xb941e381c70abd 0x4ec04480c10752 0xb4c24b409580ea) (w 0xc0c1e082a9053e 0xd541df83dd0706 0xd5c241409786e2 0x5400780968163)) (q (w 0x8ac13640938126 0xdf426084c907ba 0x24c165800f002a 0x24e08780ea801f) (w 0x25e17781af0931 0xb7c1ad80f70421 0x6a204bc097035e 0x8c0f240e9800e)))) (q (q (q (w 0xb40d9402383d6 0x11e149804681df 0xb84171802903ad 0x43e034851e81ef) (w 0x4ee11b826304ad 0x51a0a4c3130a51 0xe820b1c4870466 0xb141b981630a92)) (q (w 0x11da0b1c36f051a 0x58c1b981470a92 0xa341628233051a 0x58e007847e828f) (w 0x13ea0b2c3490885 0xdcc2c0418385a6 0x5fc06880ea8343 0x2ae0b580aa81a3))) (q (q (w 0x12c13081d901a2 0x68400480490122 0xa340fb809f0146 0x9ac11e836707ee) (w 0x2fa024c2a7028e 0x137c1c3815f0a92 0x10d2025c373051a 0x126024804b001e)) (q (w 0x12e1f3802f08f1 0xa4c0ba80bf02e5 0x5fc086819e8123 0x2fe2998169016e) (w 0xafc23f823f00d9 0x2f416e82c30526 0x150a036c00f017e 0x10cc138855b03a2))))) (q (q (q (q (w 0x514071816b01a6 0x141b3807f0286 0x3c21a81230012 0x9a403583aa80ff) (w 0x28c21a823704c6 0x1b4007807f0866 0x4ec11f84ec80ff 0x98c13480670556)) (q (w 0x12421a8367046e 0x3c036807f0866 0x122023c0470093 0x11fa023c0470122) (w 0x11e00780470796 0x11a024c21b064d 0xf02023c0a5002a 0xd7c27d4067802a))) (q (q (w 0x1fe0d2827080db 0x592048c2a7028d 0xc04040bd868e 0xbc401483068103) (w 0x2e419e85068053 0x69c0d482568173 0x3461e381f8817f 0x1452069c21303b1)) (q (w 0xaac01340e3855a 0x48e1538026821b 0xddc1bc815d0a11 0x50e18e8311066a) (w 0x9220aec00f0949 0x94289406180c2 0x4aa012c11d0a46 0x7540a4416580c6)))) (q (q (q (w 0x5ae0dc83ee8293 0x15d20bac2ff05a1 0x8ec17a416b82d6 0x1860dd806082ff) (w 0x68611d805b048d 0x1aa082c10501d5 0x11429c41a38006 0xca407a81048367)) (q (w 0x52207ac1550656 0xac00d410586c6 0xa40eb401b805a 0x12c4253402b85e2) (w 0x152a016c2150426 0xae40364037806e 0x240d1406d862e 0xdc40c183908013))) (q (q (w 0xab41af83dd0293 0x1224007847f00da 0xde420b41838732 0xa6a0d1c329071a) (w 0x25a076c15501da 0x8f41cf409785b6 0x71600a848682ab 0x106a071c35f01c5)) (q (w 0xf720e3c28b0522 0xaa40a341d18526 0x2e603480b8828f 0x48a0eac27304b9) (w 0xae40164123847a 0x3d607680f4805b 0xb020ecc2330a61 0x2d42bb41db86ee))))))) (q (q (q (q (q (q (w 0x7de1d9853083bf 0x9e1af82ad004d 0x89202cc05907c9 0x3c21e41f98556) (w 0x8e4145855283fb 0x13a41a384a48413 0xddc15b83908417 0x129422082008423)) (q (w 0x86621e80a509d2 0x87611c828b0989 0x86603180a10431 0x864105c20b0911) (w 0x9bc03c84668433 0x6c0f081e280f3 0xc3c1ec83db06b6 0x4de1f181368037))) (q (q (w 0xda2049c1170125 0x4c27c41178436 0x3520f0c33b07de 0x12fc225421f8042) (w 0xd0c1a280bd0892 0xc9a05ec4e9088e 0xc5c115839301da 0xa3414b848d055e)) (q (w 0xdc42a482fd0a32 0x59e0b380bc8443 0x61c18c81770919 0xa4c0b980510a7a) (w 0x7da0b9c34708fe 0xd0c24841778466 0xd14245418782e6 0x11641cc84910442)))) (q (q (q (w 0x5a405e4187830e 0xf0c02d846c82d3 0x2e40ef80e10042 0x3c05a807b0222) (w 0x2a03dc00f0402 0x1532086c123021a 0x5640754111858e 0x53e0a780bc8247)) (q (w 0x18c0acc29109a5 0x73c0f241df84fa 0x7de10682c8839f 0x4fa106c3470865) (w 0x79209fc021003e 0x9cc0ac4221834a 0x82c03d843c82b3 0xecc2ac407b8922))) (q (q (w 0x896289819f09ba 0x4ba0b9c00f02e5 0x103211ec12100b6 0xf4c074423f80ea) (w 0x3a2113c22d044e 0x52c25640e98016 0x12e0258088845b 0x912044c3a5070d)) (q (w 0x10740f342498846 0x129c10d84fa83cf 0x222125c35f0572 0xd7c11b824b015a) (w 0x2261b8800f086a 0x98c21a834303f9 0x1542056c4e90876 0x13a421d80ad0112))))) (q (q (q (q (w 0x13a4106843a8113 0x9d42ab40898112 0x10d4007843d09e2 0x8c427740ad89b2) (w 0xab403683ad03fb 0x10ec1cc843d0122 0x224216424b815a 0x832125c24b0113)) (q (w 0x2b421d824b04c6 0x2261cc8088841b 0x10f4007820d0869 0x226056843b0112) (w 0x2b618c8407071d 0x2f202ec05d0179 0x64410841218242 0x2be05780bc841b))) (q (q (w 0x2f2094c1290179 0x4ac05e412d825a 0x18e03180bc8257 0x2f2097c12f0179) (w 0x49403541318262 0x15602a80bc80d7 0x2f202dc05b0179 0x1a405e405f80be)) (q (w 0x2ce05980bc80d3 0x2f208ec11d0179 0x58405e411f823e 0x2d605a80bc82c3) (w 0x2ea05bc0b70179 0xe7405e40bb824a 0x3c607880bc8497 0x2f2127c3950179)))) (q (q (q (w 0xaec05e4257867a 0x97612f80bc84b7 0x2f212fc4cb0179 0x45405e42618762) (w 0x9b626f80bc822b 0xfba137c4630179 0x13fc05e427d824a 0x81e10380bc851f)) (q (w 0x2f214dc2cd0179 0x106405e40df81be 0x5be0b780bc853f 0x2f200cc0190179) (w 0x2e405e41bd837a 0x11609280448173 0x2f20b2c1650179 0x5fc05e41a18342))) (q (q (w 0xa8626d80bc82ff 0x2f20d9c1250365 0x153405e4025804a 0x2609280088563) (w 0x2f2087c10f0179 0x86405e421d843a 0x78609281e08433 0x2f203dc07b0179)) (q (w 0x4940b5423d847a 0x5ae0ef80bc824b 0x121a05ec1110179 0x80c16c40b18162) (w 0x4ba088c2ff0656 0x9220b0c11f02c2 0x72a0efc263046e 0x7ca0e5c23704ca)))))) (q (q (q (q (q (w 0x1fc1e14203855a 0x6ee0dd81a480ff 0xa4414581cb0019 0x69c11042498406) (w 0x8cc0e5800b000e 0x80c14582910492 0xad41c641cb84d6 0x5d2101c35f06ee)) (q (w 0x9e41f84175836e 0x8e41138057006e 0xc40d3403780ae 0x18411981eb03ca) (w 0x6e402b8279006e 0xde0dc82ec8063 0x3406b821b0651 0x4c079806b0176))) (q (q (w 0xcc40e182d10aea 0x8cc01881b9065e 0x15e09382910412 0x734009800d034d) (w 0x68a009c2c70806 0x10c19440618466 0xd640188061007a 0x4c0dc8233097a)) (q (w 0x49c104829100ae 0x7842ba4013806e 0x4c0dc80390022 0x49a008c1cb024e) (w 0xc00481250066 0x1aa001c0310022 0x93419d823b002e 0xc40dc8003048a)))) (q (q (q (w 0xcc2bf800a8007 0x8e413e81a902ea 0x91403280590676 0x73a008c0030372) (w 0x42009c00b0452 0xbb2001c003052a 0x6e4001817f034e 0x4c11780228023)) (q (w 0x6f419d825c8027 0x6e40098010802f 0x113a001c003002e 0xa008c1ff047e) (w 0x8e407440038412 0x9cc00140138476 0x5e02d812c8007 0x123a018c31b049d))) (q (q (w 0x30414c4037801e 0x1c05f403d810e 0x1b4277800d0016 0x244119835f055a) (w 0x79c0d4404384d6 0x75400483310476 0x14420d813502b2 0x97c18f815f028e)) (q (w 0xa4c279827302da 0x20c13d8371038a 0xfd2004c04302e6 0x10e0cb800f09d6) (w 0x8cc03684ef07bd 0x29413582ad0122 0x202004c0090086 0x5cc01b4005800a))))) (q (q (q (q (w 0xd240d6848e8087 0x4cc008814b0aaa 0x4240444057813e 0xf8c09c80c1020e) (w 0x21c11683a902f6 0xe1c185837501d6 0xaac02b40598ab6 0xa4c02c40618546)) (q (w 0xf408340598296 0x1640cc819d02be 0x27c0a581330022 0xf602282588023) (w 0x854109801104d2 0x29403082c5042e 0x4602682930146 0x8dc02b822b0af5))) (q (q (w 0x2402680110206 0x1052008c29303de 0xcc419b83870332 0x461498011048e) (w 0x4413a8263006d 0x46008826302e6 0xb1412382130079 0x9a411b82630146)) (q (w 0x4400783f50556 0x13a40e28293014a 0x13a401b40118692 0x116153841a807b) (w 0x2ac15681810965 0x136401e8011076e 0x12a008c349007a 0x12aa01ec3f3014e)))) (q (q (q (w 0xfcc0a8803d061a 0x58c26c8487014a 0x1c403b40098012 0x2605283f30012) (w 0xf600485550085 0x6340d0810d0349 0xf4138826904c6 0xa4c136832d066e)) (q (w 0x2600881690012 0x22008c0b30261 0xa7c0444009802a 0x10e0678088807b) (w 0x12e15681430111 0x22202bc0b30111 0x44044405981c2 0x18605780888023))) (q (q (w 0x222032c4dd0111 0x484096406b816a 0x364044405580aa 0x206065808880ef) (w 0x222043c3390255 0xc04193409f81be 0x2be06e80888157 0xf0a059c0cd0111)) (q (w 0x1fc1e740b5801e 0x7c40fd8067016a 0xd84106406783ea 0xc61c0803080ff) (w 0xce40788123010d 0x2d60898088810f 0x22205dc1190111 0x42c04440bf8236))))))))) (q (q (q (q (q (q (q (w 0xee01d80888183 0x22201ac0350111 0x31c04440338066 0x3260648088818f) (w 0x22201cc0390111 0xbbc00d408981b6 0x32e03582d48037 0x19a066c4e908e5)) (q (w 0x3aa033c0cd0686 0x7a2066c0b50182 0xaac022403b8076 0xbfc0df82d8808b) (w 0x35e00783fa819f 0x4206cc1c10a05 0x1ac147401180be 0x126109804880bf))) (q (q (w 0x61408e80250449 0x3760c2806481b7 0xe0c12782050159 0x2b61b8830302e2) (w 0x84075806100b1 0xb419440218192 0x184044402d862e 0x67c06a81810193)) (q (w 0x35605d816701ba 0x19a040c0810629 0x1e003800b001a 0x1b40a48297051a) (w 0x3c0c382ad06be 0xc421285668017 0x2d4195400d80d6 0xd1c0c140318602)))) (q (q (q (w 0x115c1a6845e816b 0xef206ec00b016a 0x37e1af82ad004e 0x3ec0e081f70091) (w 0x12620281950a06 0x24e05480930651 0x1f4045804900cd 0xa2411b802700f2)) (q (w 0x98c071856f0132 0x4ec10d838d06f2 0xde404982ad06be 0xa241c68099052a) (w 0x37c109821b0ade 0x98c0e580e30276 0x2c156835f046e 0xd2410c404981ba))) (q (q (w 0x117a03cc00b0732 0x1e4005807d8686 0x104404e83ea80f3 0xe8c1d784310afa) (w 0x72403a8253079a 0xe6424e8049030e 0xf12045c1530016 0x24e0a9827f00e6)) (q (w 0xb9c16b82bd0845 0xfaa03fc07f0322 0x24c0178031046a 0x2dc180807f0822) (w 0x61c0e480dd07fa 0x2c1cc849d0092 0x22c22982010692 0x802017c3990016))))) (q (q (q (q (w 0x954026834900be 0xa8c159841100e6 0x54c0458453005e 0x127423e80d70392) (w 0x61c03c800b0732 0xbe005807d0092 0xbc024c0030401 0xf82017c00b01ba)) (q (w 0xbda026c105089a 0x1340eb821301fe 0x76c01482f1060e 0xa61888393063a) (w 0x8c4162826301ed 0xc440ed83e10522 0xc7419a80b506ba 0x56c005802f0732))) (q (q (w 0x2c01783990052 0xab401582008053 0x2c0178029055e 0xa4024820a8053) (w 0x2c03e800b0732 0x144043838c8053 0x37c013821b040e 0xd7c11b82630276)) (q (w 0x86c06f402b855a 0x8dc131813b0726 0x2c28b402f855a 0x2ac0d9802a8093) (w 0xc5c052819b000a 0x28c0c0818901a6 0x4ec017802701be 0xd7c11b826301c6)))) (q (q (q (w 0x160248029055a 0x141a4834300f5 0x222002c0290016 0x8ac00340218042) (w 0x2ec298850b005f 0x14026c31103b6 0x27c06d40058052 0x141a4836100a3)) (q (w 0xd3c10540058052 0xaa40f9405f8016 0x12f40da80070516 0x5dc05d809b0652) (w 0x17c0e582730466 0x35202fc0050052 0xb2407280610042 0x13418c84bd036a))) (q (q (w 0x8cc194800304e6 0x1240e580bb0aba 0xa4002805f0016 0x16401a8066800b) (w 0x5bc0b080c10042 0x2e035805500ba 0x862b78211000d 0x444003822b059d)) (q (w 0x3b403b402980d6 0xfb40b34035827a 0x2b410180068093 0xd7429d405580da) (w 0x17406680e680bb 0xd74159839706da 0x32202ec1db0622 0xd940c582f3019a)))))) (q (q (q (q (q (w 0xdea02fc11d0086 0xddc0034073823e 0xab41af856f0722 0xde4066802c80ef) (w 0x8dc06f8317071a 0x12c1af82630396 0xd4c26c8487055a 0x2440fc8006805b)) (q (w 0x11c228407983fa 0xaac0ef40098012 0x98c1498079054e 0x1e61488006808f) (w 0x1ee044821f00b1 0x123a03ec2830109 0xb61a7802d02ba 0x1fe152808d0501))) (q (q (w 0x26252800908b9 0x19a016c4e90059 0x772019c0390066 0xb2011c1e50046) (w 0x31c0a0402d800a 0xbe118802e8073 0x1e2042c0bb0651 0xc0f9815b0516)) (q (w 0x10fc0e981ba80f3 0x2a2019c2730066 0x56c00380bf053a 0x5dc0ec82730066) (w 0xce00181db00ba 0x108c075802d00e5 0x2f408280810196 0x1ce0168363058e)))) (q (q (q (w 0x20600282670949 0x202043c06901b1 0x142528037008e 0x534228403789d2) (w 0x2c1588178808f 0x141fc400b805a 0x9bc08f800a8103 0x4c401b837d014a)) (q (w 0xb4031806b04ae 0xa1403f400b8102 0x5e0908016806f 0x8f203fc02d010d) (w 0x4ec23980d301ea 0x11403b835f004e 0xc03580cf00e6 0x123c131807f046e))) (q (q (w 0x5a013c02d000a 0xc940444017805a 0x5c05d80b900b2 0x11622e802d00d6) (w 0x118404782b101d5 0x71c009841b065e 0x3e42b780210326 0xb40bd817d081e)) (q (w 0x55c280812e8043 0x71c0098461023e 0xc6418b802901d6 0x2fc11a80310652) (w 0x4dc1d4857d07d2 0xc013807508f6 0x1ac06780210016 0x14022802d000a))))) (q (q (q (q (w 0x5440a680448007 0x4fa001c00b0006 0x2cc04480af01da 0xf400b810f08e6) (w 0xc228811d00d6 0xdbc001c02d000a 0x121a001c00304ea 0xb4094400b800a)) (q (w 0x86016812c8027 0x16a013c02d0261 0xb40344029805a 0xf6016811c8063) (w 0x92a022c02d02d1 0xb40a74059805a 0x1a6016825a80b7 0x452039c02d04c1))) (q (q (w 0xb414d4075805a 0x66016801880ef 0xa8203fc02d02c9 0xb40124081805a) (w 0x21e016816a804b 0x18a045c02d0439 0xb40354063805a 0x15e016805680d7)) (q (w 0x2b2030c02d00c1 0xb4008408d805a 0x12601680488023 0x142006c02d0019) (w 0xb404f4051805a 0xae016802a811f 0x17a02ac02d00a9 0x8ac006402d805a)))) (q (q (q (w 0xc24484c903a2 0x17e1a68486801b 0xdaa006c0150019 0x5603580030032) (w 0x34001827b00bd 0x6400a805e8033 0xe002800d0006 0x21403d81010111)) (q (w 0xc4033400d8176 0x15c01040158052 0x11403240198062 0xc402b80268043) (w 0x1a013c08100ce 0xcfc29c4029822e 0x11600284948063 0x14c14381b10485))) (q (q (w 0x14e2008083090e 0x22c04380290075 0xee0a980468053 0xc13982330051) (w 0x8e0da80228053 0x112013c08f004d 0x4401840458006 0x552008c00300fe)) (q (w 0x2341c5800700ee 0xd7c02a82eb00da 0x129416d81ab032e 0x12940348003091e) (w 0x12940078005091e 0x1e022834b000a 0xc6033805b0681 0xd8401e818f0071))))))) (q (q (q (q (w 0xd8400a80308073 0x18401a8058802b 0x5140a0801f05e6 0x6403980150166) (w 0x5601c8361007a 0x76c017850b0825 0x126a018c0030622 0x1424780070096)) (q (w 0xe3c07a80108073 0x3c188802f0052 0x22c13b806306ba 0xfe4050806300b6) (w 0xe4003849b032e 0x5f404a4011800a 0x17405f840f0506 0x3c01980310622))) (q (q (w 0x114400880830076 0x1401c80070936 0x3c1a880b0801f 0xc0038005092a) (w 0x19c00f8034801f 0x4601e80170026 0x3c002802d0935 0x82003c4e9000e)) (q (w 0xabc011400f80ea 0x72c03c823301f2 0x1c22e800f04e6 0x314020801c801f) (w 0x25c0f683d70002 0x3bc0f1804f0446 0x3441d483b900fa 0xfa424f8037007e)))) (q (q (q (w 0x1254174828300e2 0x6001847b0392 0x6bc10780c30035 0x78c128806f05be) (w 0x41dd83c907aa 0xac174848f0392 0x126c007847b0506 0x28c02684c70802)) (q (w 0x117422880a70012 0x1c00284950666 0x600180fd0016 0x51417980610021) (w 0x641b0804306ca 0x94013400f807a 0xd8400781ab002a 0x6001800b0002))) (q (q (w 0x340cf80610301 0x13405d82330092 0x2e003800508ba 0x2c23d828300a5) (w 0x114424a84c700e2 0x28c19980a70012 0x904002800708ba 0x142000c0030002)) (w 0x1422e800106c2 0x4e9000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720930 : (runProg 5 (evenMask 217) (s2720930,get4 s2720930 0) p2720930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h64 h80 h81 h92 h112 h116 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1931,Z3958,(R (R u1 Z18 1) u5 5)⟩,⟨Z559,(R (R Z2299 u41 41) u61 61),Z4116,Z559⟩,⟨(R u85 Z1168 85),(R u120 Z2792 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u127 Z1583 127),Z3204,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨(R u65 Z117 65),Z2011,Z3997,(R u65 Z117 65)⟩,⟨(R u112 (R u80 Z816 80) 112),Z2375,Z4157,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u121 Z1271 121),(R u127 Z2852 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3328,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z305,Z2117,Z4037,Z305⟩,⟨Z936,(R u112 (R u80 Z2468 80) 112),Z936,Z936⟩,⟨(R Z1389 u92 92),(R (R u121 Z2945 121) u122 122),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z1758,Z3670,Z1758,Z1758⟩⟩,⟨⟨Z500,Z2222,Z4079,Z500⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z2641 u116 116),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1532,(R u127 (R u121 Z3038 121) 127),Z1532,Z1532⟩,⟨(R Z1842 u44 44),Z3875,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1936 101),Z3968,(R u65 Z25 65)⟩,⟨(R (R Z590 u16 16) u44 44),Z2349,Z4122,(R (R Z590 u16 16) u44 44)⟩,⟨Z1213,Z2796,Z1213,Z1213⟩,⟨(R u127 Z1589 127),(R (R Z3210 u122 122) u128 128),(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z2043 120),Z4011,(R u65 Z130 65)⟩,⟨(R u80 Z824 80),(R u127 (R u112 Z2411 112) 127),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3432,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2167 u122 122),Z4048,(R u65 Z443 65)⟩,⟨Z968,(R Z2537 u81 81),Z968,Z968⟩,⟨Z1393,(R u58 (R u57 Z2950 57) 58),Z1393,Z1393⟩,⟨Z1773,Z3718,Z1773,Z1773⟩⟩,⟨⟨Z505,Z2253,Z4084,Z505⟩,⟨(R u85 Z1066 85),Z2650,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1539,(R (R (R Z3099 u116 116) u122 122) u128 128),Z1539,Z1539⟩,⟨(R Z1869 u116 116),Z3915,(R Z1869 u116 116),(R Z1869 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1961 37),Z3979,(R u65 Z63 65)⟩,⟨Z663,(R u112 Z2366 112),Z4131,Z663⟩,⟨Z1219,(R u127 (R u120 Z2837 120) 127),Z1219,Z1219⟩,⟨(R u127 Z1598 127),(R (R u127 Z3260 127) u128 128),(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨Z176,(R u120 (R u112 Z2051 112) 120),(R Z4021 u20 20),Z176⟩,⟨Z922,(R u112 Z2417 112),Z922,Z922⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z2937 121),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z1726,Z3572,Z1726,Z1726⟩⟩,⟨⟨Z471,(R (R (R Z2193 u41 41) u44 44) u59 59),Z4062,Z471⟩,⟨Z980,(R (R Z2588 u116 116) u122 122),Z980,Z980⟩,⟨Z1404,(R u58 (R u57 Z2954 57) 58),Z1404,Z1404⟩,⟨Z1799,Z3763,Z1799,Z1799⟩⟩,⟨⟨Z518,Z2259,Z4097,Z518⟩,⟨(R u85 Z1107 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1544,(R u127 (R u121 Z3132 121) 127),Z1544,Z1544⟩,⟨(R u101 Z1890 101),Z3927,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1995 101),Z3987,(R u65 Z70 65)⟩,⟨(R u80 Z756 80),(R u112 Z2371 112),Z4148,(R u80 Z756 80)⟩,⟨(R u120 Z1226 120),(R u127 (R u120 Z2841 120) 127),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u80 Z1635 80),(R u64 Z3277 64),(R u80 Z1635 80),(R u80 Z1635 80)⟩⟩,⟨⟨Z183,(R u121 Z2096 121),(R Z4029 u20 20),Z183⟩,⟨Z929,(R u127 Z2425 127),Z929,Z929⟩,⟨(R (R Z1365 u25 25) u59 59),(R u121 Z2941 121),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨Z1752,Z3652,Z1752,Z1752⟩⟩,⟨⟨Z492,Z2218,Z4069,Z492⟩,⟨(R Z1036 u92 92),(R (R Z2593 u116 116) u122 122),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u85 Z1482 85),(R u121 Z3028 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z1814,Z3820,Z1814,Z1814⟩⟩,⟨⟨Z542,Z2264,Z4103,Z542⟩,⟨(R u85 Z1156 85),Z2753,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1550,(R u127 (R u121 Z3144 121) 127),Z1550,Z1550⟩,⟨(R u101 Z1896 101),Z3937,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1932 101),Z3961,(R u65 Z19 65)⟩,⟨Z565,Z2325,Z4117,Z565⟩,⟨(R u85 Z1169 85),(R u120 Z2793 120),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1584,(R (R Z3205 u122 122) u128 128),Z1584,Z1584⟩⟩,⟨⟨(R u65 Z118 65),Z2018,Z4001,(R u65 Z118 65)⟩,⟨(R u112 (R u80 Z819 80) 112),Z2382,Z4159,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u121 Z1277 121),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3339,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z2139 u41 41) u44 44),Z4039,(R u80 Z396 80)⟩,⟨Z954,(R u112 (R u80 Z2474 80) 112),Z954,Z954⟩,⟨(R Z1390 u92 92),(R u58 (R u57 Z2947 57) 58),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z1760,Z3672,Z1760,Z1760⟩⟩,⟨⟨Z501,(R u112 Z2250 112),Z4081,Z501⟩,⟨(R u85 Z1060 85),(R Z2642 u116 116),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1533,(R u121 Z3039 121),Z1533,Z1533⟩,⟨(R Z1843 u44 44),Z3881,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1937 101),Z3970,(R u65 Z27 65)⟩,⟨(R u80 Z592 80),(R u112 Z2356 112),Z4125,(R u80 Z592 80)⟩,⟨(R u120 Z1215 120),Z2797,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u127 Z1592 127),(R u127 Z3257 127),(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z150,(R u120 (R u112 Z2045 112) 120),Z4013,Z150⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 Z2413 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3433,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2168 u122 122),Z4051,(R u65 Z449 65)⟩,⟨Z969,Z2541,Z969,Z969⟩,⟨Z1397,(R u58 (R u57 Z2951 57) 58),Z1397,Z1397⟩,⟨Z1796,Z3721,Z1796,Z1796⟩⟩,⟨⟨Z506,(R u112 Z2254 112),Z4087,Z506⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2655,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1541,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),Z1541,Z1541⟩,⟨(R Z1870 u116 116),Z3916,(R Z1870 u116 116),(R Z1870 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1985 101),(R Z3981 u20 20),(R u65 Z64 65)⟩,⟨(R Z665 u69 69),(R u112 Z2367 112),Z4143,(R Z665 u69 69)⟩,⟨(R u120 Z1221 120),(R u120 Z2838 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u127 Z1599 127),(R (R u127 Z3261 127) u128 128),(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨Z177,(R u120 (R u112 Z2054 112) 120),(R Z4023 u20 20),Z177⟩,⟨Z923,(R u127 (R u112 Z2418 112) 127),Z923,Z923⟩,⟨Z1341,(R u121 Z2938 121),Z1341,Z1341⟩,⟨Z1728,Z3574,Z1728,Z1728⟩⟩,⟨⟨Z472,(R (R (R Z2194 u41 41) u44 44) u59 59),Z4063,Z472⟩,⟨(R Z985 u81 81),(R (R Z2589 u116 116) u122 122),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1413,(R u58 (R u57 Z2956 57) 58),Z1413,Z1413⟩,⟨Z1801,Z3776,Z1801,Z1801⟩⟩,⟨⟨Z519,(R u112 Z2260 112),Z4098,Z519⟩,⟨(R u85 Z1109 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1545,(R u121 Z3137 121),Z1545,Z1545⟩,⟨(R u101 Z1891 101),Z3929,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1996 101),Z3990,(R u65 Z71 65)⟩,⟨(R u112 (R u80 Z810 80) 112),Z2372,Z4151,(R u112 (R u80 Z810 80) 112)⟩,⟨(R u120 Z1227 120),(R u120 Z2842 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u80 Z1640 80),Z3321,(R u80 Z1640 80),(R u80 Z1640 80)⟩⟩,⟨⟨Z187,(R u121 Z2100 121),(R Z4031 u20 20),Z187⟩,⟨(R Z930 u81 81),(R u127 Z2427 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1366 u59 59),(R u121 Z2942 121),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1753,Z3653,Z1753,Z1753⟩⟩,⟨⟨Z495,Z2219,Z4074,Z495⟩,⟨(R (R Z1037 u92 92) u116 116),Z2594,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R u85 Z1488 85),(R u121 Z3029 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z1815,Z3821,Z1815,Z1815⟩⟩,⟨⟨Z547,(R u112 Z2266 112),Z4111,Z547⟩,⟨(R u85 Z1157 85),Z2770,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1553,(R u121 Z3150 121),Z1553,Z1553⟩,⟨(R u101 Z1898 101),Z3938,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1933 101),Z3965,(R u65 Z21 65)⟩,⟨(R (R Z587 u16 16) u44 44),Z2339,Z4119,(R (R Z587 u16 16) u44 44)⟩,⟨(R u85 Z1170 85),(R u120 Z2794 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u127 Z1586 127),(R (R Z3206 u122 122) u128 128),(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨(R u65 Z128 65),Z2024,Z4003,(R u65 Z128 65)⟩,⟨(R u112 (R u80 Z822 80) 112),Z2395,Z4165,(R u112 (R u80 Z822 80) 112)⟩,⟨Z1288,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z1288,Z1288⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3341,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u65 Z434 65),(R Z2164 u122 122),Z4042,(R u65 Z434 65)⟩,⟨Z956,(R (R u112 Z2482 112) u128 128),Z956,Z956⟩,⟨(R Z1391 u92 92),(R u58 (R u57 Z2948 57) 58),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1761,Z3708,Z1761,Z1761⟩⟩,⟨⟨Z503,Z2251,Z4082,Z503⟩,⟨(R u85 Z1062 85),(R Z2645 u116 116),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1536,(R u121 Z3040 121),Z1536,Z1536⟩,⟨(R Z1865 u116 116),Z3904,(R Z1865 u116 116),(R Z1865 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1939 101),Z3971,(R u65 Z32 65)⟩,⟨Z622,(R u112 Z2358 112),Z4128,Z622⟩,⟨(R u120 Z1217 120),Z2804,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u127 Z1595 127),(R (R u127 Z3258 127) u128 128),(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨Z156,(R u112 Z2048 112),(R Z4019 u20 20),Z156⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 (R u112 Z2414 112) 127),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z2935 121),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z1712,Z3437,Z1712,Z1712⟩⟩,⟨⟨Z459,(R Z2169 u122 122),Z4052,Z459⟩,⟨Z970,(R Z2564 u49 49),Z970,Z970⟩,⟨Z1400,(R u58 (R u57 Z2952 57) 58),Z1400,Z1400⟩,⟨Z1797,Z3724,Z1797,Z1797⟩⟩,⟨⟨Z507,(R u112 Z2255 112),Z4088,Z507⟩,⟨(R u85 Z1104 85),Z2661,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1542,(R (R (R Z3101 u92 92) u122 122) u128 128),Z1542,Z1542⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3920,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1987 101),Z3983,(R u65 Z65 65)⟩,⟨(R u80 Z700 80),(R u112 Z2368 112),Z4145,(R u80 Z700 80)⟩,⟨(R u120 Z1223 120),(R u120 Z2839 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1600,(R (R u127 Z3262 127) u128 128),Z1600,Z1600⟩⟩,⟨⟨Z181,(R u120 (R u112 Z2057 112) 120),(R Z4024 u20 20),Z181⟩,⟨Z924,(R u127 Z2420 127),Z924,Z924⟩,⟨(R (R Z1363 u25 25) u59 59),(R u121 Z2939 121),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z1749,Z3578,Z1749,Z1749⟩⟩,⟨⟨Z488,(R (R Z2195 u44 44) u59 59),Z4065,Z488⟩,⟨(R Z988 u81 81),(R (R Z2591 u116 116) u122 122),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u85 Z1475 85),(R u127 (R u121 Z3026 121) 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1808,Z3786,Z1808,Z1808⟩⟩,⟨⟨Z522,(R u112 Z2261 112),Z4099,Z522⟩,⟨(R u85 Z1111 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1546,(R u121 Z3138 121),Z1546,Z1546⟩,⟨(R u101 Z1894 101),Z3930,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩,⟨⟨⟨Z113,(R u101 Z1998 101),Z3993,Z113⟩,⟨(R u112 (R u80 Z812 80) 112),Z2373,Z4152,(R u112 (R u80 Z812 80) 112)⟩,⟨(R u121 Z1265 121),(R u127 Z2849 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u80 Z1646 80),Z3322,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨Z188,(R u121 Z2102 121),(R Z4032 u20 20),Z188⟩,⟨(R Z932 u81 81),(R u127 Z2428 127),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1384,(R u121 Z2943 121),Z1384,Z1384⟩,⟨Z1754,Z3656,Z1754,Z1754⟩⟩,⟨⟨Z497,Z2220,Z4076,Z497⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z2615 u49 49) u59 59),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1527,(R u127 (R u121 Z3036 121) 127),Z1527,Z1527⟩,⟨Z1817,Z3830,Z1817,Z1817⟩⟩,⟨⟨Z548,(R u112 Z2267 112),Z4112,Z548⟩,⟨(R u85 Z1159 85),(R u120 Z2790 120),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1559,Z3158,Z1559,Z1559⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3941,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1934 101),Z3967,(R u65 Z23 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z2348,Z4121,(R (R Z588 u16 16) u44 44)⟩,⟨Z1180,(R u120 Z2795 120),Z1180,Z1180⟩,⟨(R u127 Z1588 127),(R (R Z3207 u122 122) u128 128),(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨(R u65 Z129 65),(R u112 Z2042 112),Z4006,(R u65 Z129 65)⟩,⟨(R u112 (R u80 Z823 80) 112),(R u112 Z2409 112),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1331,(R (R u120 Z2909 120) u128 128),Z1331,Z1331⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3347,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u65 Z441 65),(R Z2166 u122 122),Z4047,(R u65 Z441 65)⟩,⟨Z967,(R u121 Z2516 121),Z967,Z967⟩,⟨(R Z1392 u92 92),(R u58 (R u57 Z2949 57) 58),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z1765,Z3716,Z1765,Z1765⟩⟩,⟨⟨Z504,Z2252,Z4083,Z504⟩,⟨(R u85 Z1064 85),Z2649,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1537,(R u121 Z3041 121),Z1537,Z1537⟩,⟨Z1866,Z3907,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u37 Z1959 37),Z3978,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z660,Z2361,Z4130,Z660⟩,⟨(R u120 Z1218 120),(R (R Z2830 u56 56) u63 63),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u127 Z1597 127),(R (R u127 Z3259 127) u128 128),(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨Z159,(R u120 Z2049 120),(R Z4020 u20 20),Z159⟩,⟨Z920,(R u127 (R u112 Z2416 112) 127),Z920,Z920⟩,⟨(R Z1339 u122 122),(R u121 Z2936 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1724,Z3439,Z1724,Z1724⟩⟩,⟨⟨Z460,Z2170,Z4055,Z460⟩,⟨Z971,Z2573,Z971,Z971⟩,⟨Z1401,(R u58 (R u57 Z2953 57) 58),Z1401,Z1401⟩,⟨Z1798,Z3735,Z1798,Z1798⟩⟩,⟨⟨Z516,(R u112 Z2256 112),Z4092,Z516⟩,⟨(R u85 Z1106 85),(R u37 (R u21 Z2716 21) 37),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1543,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z1543,Z1543⟩,⟨(R u101 Z1889 101),Z3926,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1988 101),Z3985,(R u65 Z69 65)⟩,⟨(R u80 Z709 80),(R u112 Z2369 112),Z4146,(R u80 Z709 80)⟩,⟨(R u120 Z1224 120),(R u127 (R u120 Z2840 120) 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1606,(R u127 Z3263 127),Z1606,Z1606⟩⟩,⟨⟨Z182,(R u121 Z2093 121),(R Z4026 u20 20),Z182⟩,⟨Z927,(R u127 Z2424 127),Z927,Z927⟩,⟨(R (R Z1364 u25 25) u59 59),(R u121 Z2940 121),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨Z1750,Z3579,Z1750,Z1750⟩⟩,⟨⟨Z489,Z2217,Z4068,Z489⟩,⟨Z1027,(R Z2592 u122 122),Z1027,Z1027⟩,⟨(R u85 Z1481 85),(R u121 Z3027 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1813,Z3791,Z1813,Z1813⟩⟩,⟨⟨Z531,(R u112 Z2262 112),Z4100,Z531⟩,⟨(R u21 Z1142 21),(R u101 (R u85 Z2746 85) 101),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1547,(R u127 (R u121 Z3143 121) 127),Z1547,Z1547⟩,⟨(R u101 Z1895 101),Z3935,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2009,Z3995,(R u65 Z116 65)⟩,⟨(R u112 (R u80 Z813 80) 112),Z2374,Z4156,(R u112 (R u80 Z813 80) 112)⟩,⟨(R u121 Z1268 121),(R u127 Z2850 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z1654 u92 92) u128 128),Z3327,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨Z262,(R u121 Z2106 121),Z4036,Z262⟩,⟨(R Z934 u81 81),(R u112 (R u80 Z2465 80) 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1388 u92 92),(R u121 Z2944 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1755,Z3663,Z1755,Z1755⟩⟩,⟨⟨Z499,Z2221,Z4077,Z499⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z2618 u49 49) u59 59),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1530,(R u127 (R u121 Z3037 121) 127),Z1530,Z1530⟩,⟨(R Z1840 u44 44),Z3868,(R Z1840 u44 44),(R Z1840 u44 44)⟩⟩,⟨⟨Z554,(R u112 Z2268 112),Z4114,Z554⟩,⟨(R u85 Z1166 85),(R u120 Z2791 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1580,Z3193,Z1580,Z1580⟩,⟨(R u37 Z1906 37),Z3948,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720930 ok2720930)
