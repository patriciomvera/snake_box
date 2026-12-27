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
private def s2720569 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 118211393167559) (lf 10604183582) (lf 9518817198302440767492)) (node (lf 30238650343447) (lf 117112082825364) (lf 30238650343447) (lf 30238650343447)) (node (lf 96768365985928) (lf 129757741613220) (lf 96768365985928) (lf 96768365985928)) (node (lf 66524279119897) (lf 2023607) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 13221798021) (lf 936859236700815496) (lf 117659824472116) (lf 13221798021)) (node (lf 10268893333) (lf 8120885273) (lf 10268893333) (lf 10268893333)) (node (lf 12819243183) (lf 16980484269) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472877) (lf 139104999932092) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 110512261177481) (lf 14832738501) (lf 983107) (lf 110512261177481)) (node (lf 1581213) (lf 16980353229) (lf 1581213) (lf 1581213)) (node (lf 12953460905) (lf 16040960209) (lf 12953460905) (lf 12953460905)) (node (lf 12953575583) (lf 3391797) (lf 12953575583) (lf 12953575583))) (node (node (lf 46732801187861) (lf 14027432137) (lf 14362280022) (lf 46732801187861)) (node (lf 1026915284316102788) (lf 1826975) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 103366241058964) (lf 1859763) (lf 103366241058964) (lf 103366241058964)) (node (lf 55531042054213) (lf 9664659472) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 1204359) (lf 118210990497927) (lf 1597608) (lf 1204359)) (node (lf 100615582834823) (lf 103367511432038389123694614) (lf 100615582834823) (lf 100615582834823)) (node (lf 1532079) (lf 1108016365720846534) (lf 1532079) (lf 1532079)) (node (lf 16845873339) (lf 2072827) (lf 16845873339) (lf 16845873339))) (node (node (lf 13355786375) (lf 1695949) (lf 117659958689846) (lf 13355786375)) (node (lf 837756402579759250) (lf 8120770585) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16040583343) (lf 139104127393965) (lf 16040583343) (lf 16040583343)) (node (lf 139100905971869) (lf 137455464202430) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 17043571204103) (lf 14027448519) (lf 117661166649416) (lf 17043571204103)) (node (lf 303139) (lf 121510330736797) (lf 303139) (lf 303139)) (node (lf 12550840499) (lf 15973843120) (lf 12550840499) (lf 12550840499)) (node (lf 12819226783) (lf 3473719) (lf 12819226783) (lf 12819226783))) (node (node (lf 117110136283283) (lf 1712273) (lf 15436021862) (lf 117110136283283)) (node (lf 96218610196615) (lf 122609976598687) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015642742935) (lf 8121131109) (lf 105015642742935) (lf 105015642742935)) (node (lf 125908377215173) (lf 13087473688) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 2483200005) (lf 127008023044231) (lf 15302197348) (lf 2483200005)) (node (lf 118209782145171) (lf 1108003719927611542) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685025453) (lf 1941739) (lf 12685025453) (lf 12685025453)) (node (lf 68723570810909) (lf 2056379) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1122313) (lf 1695939) (lf 109964048269376) (lf 1122313)) (node (lf 12684861589) (lf 68725718556701) (lf 12684861589) (lf 12684861589)) (node (lf 106114751783081) (lf 16040911055) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298010295745849426076) (lf 1126035162746568894) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 10134659219) (lf 13893165199) (lf 125358553464916) (lf 10134659219)) (node (lf 95119098552453) (lf 1826911) (lf 95119098552453) (lf 95119098552453)) (node (lf 1482805) (lf 2056439) (lf 1482805) (lf 1482805)) (node (lf 12953575613) (lf 3490133) (lf 12953575613) (lf 12953575613))) (node (node (lf 117110136316053) (lf 14295916691) (lf 117110136316053) (lf 117110136316053)) (node (lf 1035923583082487942) (lf 14899970256) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1107986125593821334) (lf 7852564533) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 117111747289221) (lf 15771828248) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 13221568645) (lf 8486466157489704943750) (lf 105565196386356) (lf 13221568645)) (node (lf 7895918115861830975622) (lf 8120885333) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15906349229) (lf 16980484325) (lf 15906349229) (lf 15906349229)) (node (lf 139100906021045) (lf 139105067180221) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 92919001325701) (lf 1053962173398220994) (lf 12885884992) (lf 92919001325701)) (node (lf 12819095703) (lf 139103053766869) (lf 12819095703) (lf 12819095703)) (node (lf 106114751766697) (lf 16040714415) (lf 106114751766697) (lf 106114751766697)) (node (lf 12953575611) (lf 3457287) (lf 12953575611) (lf 12953575611))) (node (node (lf 1220629) (lf 14027448521) (lf 138552693194836) (lf 1220629)) (node (lf 125905424130181) (lf 1827031) (lf 125905424130181) (lf 125905424130181)) (node (lf 103366241173668) (lf 2056419) (lf 103366241173668) (lf 103366241173668)) (node (lf 1614019) (lf 3506535) (lf 1614019) (lf 1614019))) (node (node (lf 6641530511650192507012) (lf 102762974726246480931749908) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 792726454291169416) (lf 1876069) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 35737953558553) (lf 7986798647) (lf 35737953558553) (lf 35737953558553)) (node (lf 8412670172895966150788) (lf 117658213859356) (lf 8412670172895966150788) (lf 8412670172895966150788))))) (node (node (node (node (lf 1106053) (lf 127007486189767) (lf 12080971828) (lf 1106053)) (node (lf 47832447049751) (lf 990909030104334484) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433773) (lf 1892455) (lf 1433773) (lf 1433773)) (node (lf 66524816023577) (lf 16577781975) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 79187223900077411688054791) (lf 110514207752328) (lf 12080578612) (lf 79187223900077411688054791)) (node (lf 10268876937) (lf 8120868937) (lf 10268876937) (lf 10268876937)) (node (lf 12819226791) (lf 15906480301) (lf 12819226791) (lf 12819226791)) (node (lf 139101174472861) (lf 139104060407996) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 110512261243017) (lf 15906480325) (lf 1597560) (lf 110512261243017)) (node (lf 1581209) (lf 14832738461) (lf 1581209) (lf 1581209)) (node (lf 11879653521) (lf 16040960177) (lf 11879653521) (lf 11879653521)) (node (lf 12819325111) (lf 3506485) (lf 12819325111) (lf 12819325111))) (node (node (lf 99516071190675) (lf 1712333) (lf 138552827412566) (lf 99516071190675)) (node (lf 1026919682631049348) (lf 14967070935) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1499191) (lf 1728691) (lf 1499191) (lf 1499191)) (node (lf 117111747322053) (lf 11275534360) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 1597575) (lf 127007083520135) (lf 13423149128) (lf 1597575)) (node (lf 118207768879239) (lf 1108007568553951430) (lf 118207768879239) (lf 118207768879239)) (node (lf 128655344124076) (lf 1108016365720846502) (lf 128655344124076) (lf 128655344124076)) (node (lf 9224227824150620029082) (lf 16980599003) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 11208417415) (lf 1679555) (lf 12214796342) (lf 11208417415)) (node (lf 981871590655615122) (lf 14832853147) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16040452239) (lf 9298226494919463764140) (lf 16040452239) (lf 16040452239)) (node (lf 139100905906333) (lf 137455464071358) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 927837191354310790) (lf 16040730831) (lf 13422755912) (lf 927837191354310790)) (node (lf 1351717) (lf 139103053717661) (lf 1351717) (lf 1351717)) (node (lf 12148170899) (lf 130857723101360) (lf 12148170899) (lf 12148170899)) (node (lf 7084410014100092207262) (lf 3375425) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 99516339658901) (lf 1728595) (lf 1925240) (lf 99516339658901)) (node (lf 127005338443943) (lf 14967038111) (lf 127005338443943) (lf 127005338443943)) (node (lf 855784546461073558) (lf 8389566565) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 117111478853765) (lf 109961363914776) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 9463472261) (lf 7896134315035445444742) (lf 1925288) (lf 9463472261)) (node (lf 118208171532423) (lf 1108007568553853078) (lf 118208171532423) (lf 118208171532423)) (node (lf 15906250925) (lf 1958123) (lf 15906250925) (lf 15906250925)) (node (lf 106115557187765) (lf 16846119099) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 92919001325703) (lf 1794255) (lf 116561118134336) (lf 92919001325703)) (node (lf 10671579287) (lf 14832853205) (lf 10671579287) (lf 10671579287)) (node (lf 11879702697) (lf 16040911023) (lf 11879702697) (lf 11879702697)) (node (lf 1564735) (lf 8389599297) (lf 1564735) (lf 1564735))) (node (node (lf 14161191059) (lf 16040845519) (lf 126458065109076) (lf 14161191059)) (node (lf 125905692598437) (lf 14967070935) (lf 125905692598437) (lf 125905692598437)) (node (lf 93091568025198314593337380) (lf 2023651) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12953575601) (lf 3490135) (lf 12953575601) (lf 12953575601))) (node (node (lf 117108525670533) (lf 14698602707) (lf 117108525670533) (lf 117108525670533)) (node (lf 1035927981531652230) (lf 6913040483) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1107989974220062870) (lf 7852433461) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 125908377182341) (lf 10201530392) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 11074117765) (lf 1646665) (lf 13087703092) (lf 11074117765)) (node (lf 7896026205551422750854) (lf 5839167513) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15906218125) (lf 15906676941) (lf 15906218125) (lf 15906218125)) (node (lf 139100906021021) (lf 139104127525053) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 110511187370117) (lf 14027432133) (lf 13423370312) (lf 110511187370117)) (node (lf 1302681) (lf 14832804045) (lf 1302681) (lf 1302681)) (node (lf 11879686313) (lf 16040911055) (lf 11879686313) (lf 11879686313)) (node (lf 106115691372719) (lf 3490073) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 29139004465171) (lf 14027448521) (lf 125358687682646) (lf 29139004465171)) (node (lf 125906229502117) (lf 14967038111) (lf 125906229502117) (lf 125906229502117)) (node (lf 103366241173652) (lf 2056403) (lf 103366241173652) (lf 103366241173652)) (node (lf 1630403) (lf 3482023) (lf 1630403) (lf 1630403))) (node (node (lf 7822122132367603810436) (lf 121510330671253) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 96768366002340) (lf 129757741859012) (lf 96768366002340) (lf 96768366002340)) (node (lf 66524816023607) (lf 7986667575) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630279) (lf 10469965852) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1204357) (lf 113812943986823) (lf 12215189558) (lf 1204357)) (node (lf 100615582834835) (lf 120960574849172) (lf 100615582834835) (lf 100615582834835)) (node (lf 1532077) (lf 108203214782563847118798918) (lf 1532077) (lf 1532077)) (node (lf 12819341499) (lf 16577781943) (lf 12819341499) (lf 12819341499))) (node (node (lf 10134560903) (lf 114362699792520) (lf 138550545711156) (lf 10134560903)) (node (lf 84122707067016) (lf 5704851481) (lf 84122707067016) (lf 84122707067016)) (node (lf 16040452263) (lf 139104127590605) (lf 16040452263) (lf 16040452263)) (node (lf 103915996946589) (lf 16040845503) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 6198790635083801870468) (lf 15906611405) (lf 16913031292) (lf 6198790635083801870468)) (node (lf 1581201) (lf 16980353181) (lf 1581201) (lf 1581201)) (node (lf 3691421747) (lf 15906513073) (lf 3691421747) (lf 3691421747)) (node (lf 12819325087) (lf 3359031) (lf 12819325087) (lf 12819325087))) (node (node (lf 117108257235091) (lf 1712329) (lf 15301804132) (lf 117108257235091)) (node (lf 1368103) (lf 122610245099679) (lf 1368103) (lf 1368103)) (node (lf 93696104730989123407855638) (lf 1126035161941164210) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 125907840344261) (lf 98966247473176) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 1597587) (lf 127008023109831) (lf 14228455508) (lf 1597587)) (node (lf 118209782161559) (lf 999917328870719638) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288703013) (lf 1108012517094375590) (lf 3288703013) (lf 3288703013)) (node (lf 35738221977629) (lf 16980598971) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 13355901063) (lf 1794253) (lf 138550679928886) (lf 13355901063)) (node (lf 981886983952629915) (lf 9224371956933029675162) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8781505959783715618958) (lf 1957999) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7084401006900703232156) (lf 137454927200446) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 11879456905) (lf 14966972615) (lf 138551887888456) (lf 11879456905)) (node (lf 10773348923200854310916) (lf 139103053652125) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12550856883) (lf 15973613744) (lf 12550856883) (lf 12550856883)) (node (lf 1581121) (lf 3408193) (lf 1581121) (lf 1581121))) (node (node (lf 99516071190661) (lf 14430150867) (lf 16913358972) (lf 99516071190661)) (node (lf 100616656707719) (lf 1827037) (lf 100616656707719) (lf 100616656707719)) (node (lf 1107989974220161190) (lf 8389566549) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 125907571875973) (lf 116558433779736) (lf 125907571875973) (lf 125907571875973)))) (node (node (node (lf 10000343173) (lf 8486430125394151096454) (lf 1376376) (lf 10000343173)) (node (lf 118209782145159) (lf 9076798001593970114710) (lf 118209782145159) (lf 118209782145159)) (node (lf 12684992677) (lf 1925347) (lf 12684992677) (lf 12684992677)) (node (lf 139101174472891) (lf 2072701) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 110511187370119) (lf 1925327) (lf 117660629778496) (lf 110511187370119)) (node (lf 10671579279) (lf 16980353243) (lf 10671579279) (lf 10671579279)) (node (lf 12953460911) (lf 1958095) (lf 12953460911) (lf 12953460911)) (node (lf 35738356211743) (lf 3162371) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 10403111059) (lf 16040714383) (lf 15772319828) (lf 10403111059)) (node (lf 99517145063557) (lf 1827035) (lf 99517145063557) (lf 99517145063557)) (node (lf 93091568025198314593337364) (lf 2023635) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12953559217) (lf 3514795) (lf 12953559217) (lf 12953559217))) (node (node (lf 117110136348821) (lf 14430134419) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318121824393) (lf 15504023779) (lf 97318121824393) (lf 97318121824393)) (node (lf 35737953558581) (lf 8121147479) (lf 35737953558581) (lf 35737953558581)) (node (lf 7822338331541218279556) (lf 138548666662936) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 11074183301) (lf 114362699792580) (lf 109963242962996) (lf 11074183301)) (node (lf 1253401) (lf 8120885321) (lf 1253401) (lf 1253401)) (node (lf 8707709976289488437388) (lf 15906676909) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 106115557138605) (lf 139105000063196) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 110512261111941) (lf 14832771277) (lf 14228676692) (lf 110512261111941)) (node (lf 1581215) (lf 16980353237) (lf 1581215) (lf 1581215)) (node (lf 12953460909) (lf 16040911023) (lf 12953460909) (lf 12953460909)) (node (lf 12953575607) (lf 3178789) (lf 12953575607) (lf 12953575607))) (node (node (lf 29139004497941) (lf 1712335) (lf 126458199326806) (lf 29139004497941)) (node (lf 125906229436549) (lf 1827023) (lf 125906229436549) (lf 125906229436549)) (node (lf 99517749035156) (lf 2056371) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728707) (lf 3416479) (lf 1728707) (lf 1728707))) (node (node (lf 7822230220957885309074) (lf 120960574963908) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 92919873962120) (lf 129757741858980) (lf 92919873962120) (lf 92919873962120)) (node (lf 66524279136281) (lf 2023655) (lf 66524279136281) (lf 66524279136281)) (node (lf 56630687899719) (lf 138548935098396) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 1597573) (lf 127008023060679) (lf 12886278208) (lf 1597573)) (node (lf 118207768879251) (lf 1761367) (lf 118207768879251) (lf 118207768879251)) (node (lf 1925293) (lf 131407143297191) (lf 1925293) (lf 1925293)) (node (lf 12685107355) (lf 16577650871) (lf 12685107355) (lf 12685107355))) (node (node (lf 11208302727) (lf 114362699776136) (lf 116560447045686) (lf 11208302727)) (node (lf 120409073901723) (lf 8120868889) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226767) (lf 139104127590573) (lf 12819226767) (lf 12819226767)) (node (lf 139100905971885) (lf 137455464202462) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7379382255801213173892) (lf 15906480269) (lf 116561655005256) (lf 7379382255801213173892)) (node (lf 864778000343957648) (lf 139103053717709) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12282405043) (lf 15973843152) (lf 12282405043) (lf 12282405043)) (node (lf 12819292335) (lf 3408183) (lf 12819292335) (lf 12819292335))) (node (node (lf 117108525670547) (lf 14027399313) (lf 138553766936676) (lf 117108525670547)) (node (lf 100617059377319) (lf 14967038159) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015642841239) (lf 8389599349) (lf 105015642841239) (lf 105015642841239)) (node (lf 112713432342661) (lf 105563317338136) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 106662426886276) (lf 118211393151111) (lf 14362673238) (lf 106662426886276)) (node (lf 118208171532435) (lf 1108007568553951382) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686309) (lf 57731273498697) (lf 11879686309) (lf 11879686309)) (node (lf 68723839311925) (lf 2056411) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 13356032135) (lf 1925325) (lf 13087801408) (lf 13356032135)) (node (lf 12684861595) (lf 1810525) (lf 12684861595) (lf 12684861595)) (node (lf 1450033) (lf 1958119) (lf 1450033) (lf 1450033)) (node (lf 9298023808194401632412) (lf 135255903944894) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 7674638247921714299016) (lf 16040714439) (lf 117661971955796) (lf 7674638247921714299016)) (node (lf 99517413531813) (lf 9298154428528259072156) (lf 99517413531813) (lf 99517413531813)) (node (lf 12282388627) (lf 15839396016) (lf 12282388627) (lf 12282388627)) (node (lf 11806208975238779568176) (lf 3375445) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 117108257235077) (lf 14698586323) (lf 16912449656) (lf 117108257235077)) (node (lf 127005875314855) (lf 1827025) (lf 127005875314855) (lf 127005875314855)) (node (lf 1107989974220161174) (lf 8389566517) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 125908377247941) (lf 117657945423896) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 11074084997) (lf 8486466154191170060422) (lf 16912810108) (lf 11074084997)) (node (lf 6715326495144419672198) (lf 5839167561) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15906218149) (lf 2056427) (lf 15906218149) (lf 15906218149)) (node (lf 103916399665309) (lf 139105067180253) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 110512261111943) (lf 1794243) (lf 15772155968) (lf 110512261111943)) (node (lf 12819095707) (lf 14832853149) (lf 12819095707) (lf 12819095707)) (node (lf 11879702673) (lf 1958063) (lf 11879702673) (lf 11879702673)) (node (lf 106115691405495) (lf 3187075) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 7748434236364146507923) (lf 8781650092566125265038) (lf 14228062292) (lf 7748434236364146507923)) (node (lf 125906229469349) (lf 14967038159) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996881045) (lf 2023603) (lf 103915996881045) (lf 103915996881045)) (node (lf 106115624304816) (lf 3359079) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 117110136283269) (lf 1744981) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318121808009) (lf 1053968771944571074) (lf 97318121808009) (lf 97318121808009)) (node (lf 31339772813337) (lf 7986798679) (lf 31339772813337) (lf 31339772813337)) (node (lf 8412634141899923931268) (lf 116558702215196) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 13221666949) (lf 936859236700815496) (lf 116560312827956) (lf 13221666949)) (node (lf 10330428896601853558792) (lf 5839069209) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879702695) (lf 16980484301) (lf 11879702695) (lf 11879702695)) (node (lf 139101174472885) (lf 139105000063164) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 92919001391241) (lf 15906513101) (lf 14362894422) (lf 92919001391241)) (node (lf 1286297) (lf 14832803997) (lf 1286297) (lf 1286297)) (node (lf 11879686289) (lf 16040714415) (lf 11879686289) (lf 11879686289)) (node (lf 12953575599) (lf 3375413) (lf 12953575599) (lf 12953575599))) (node (node (lf 46732801155093) (lf 14027432137) (lf 15772336214) (lf 46732801155093)) (node (lf 810742502202318980) (lf 14966972575) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 846776247694688404) (lf 1859795) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1859779) (lf 3383707) (lf 1859779) (lf 1859779))) (node (node (lf 7822230220957885309060) (lf 120960574963860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 96768366002312) (lf 125909249589412) (lf 96768366002312) (lf 96768366002312)) (node (lf 66524816023605) (lf 2023639) (lf 66524816023605) (lf 66524816023605)) (node (lf 47833655336967) (lf 116558836432926) (lf 47833655336967) (lf 47833655336967))))))
set_option maxRecDepth 65536 in
private def p2720569 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ca238c17b0809 0x5ba0b5c16b06ae 0x6fc0854173828e 0xb9c14541b98372) (w 0xf1223ac37f08e7 0xef406643c587be 0x600083b5076e 0x3361ab83610615)) (q (w 0xed61aa835b074d 0x9fc18c801f03ed 0x9bc1c5839d04fa 0xe741ad827e876f) (w 0x20c0a28164877b 0x11e61c4839c88ef 0xa4a23dc37f051d 0x804146c28d06aa))) (q (q (w 0x7ac140429385ae 0xc64228447d80ee 0xd441ce445188b2 0x1206179830488ff) (w 0x9fa241c3890741 0x2f421c448580e2 0xf361ee83cc890f 0x1044244c31908f1)) (q (w 0x122e13282f08823 0xe82246c19f0905 0x42a247c389034e 0xf141df44918392) (w 0x73c1e683c08927 0x12561038290879b 0xe7a24bc1e304f9 0x82414644998712)))) (q (q (q (w 0xf2e1e283ca8937 0xa1209cc1390215 0x3b40b8449d83c6 0x12860a081d6893f) (w 0xe82251c209001d 0xe040b744a5833e 0x12a60d483a0894f 0x9fa255c38d0215)) (q (w 0x8ec11244ad8596 0x43c08544af8446 0xf061ee83c0821f 0xa121eec443001d) (w 0xb260f182c900ce 0x42a221c0e702d5 0xf541e844b18386 0x12ce061841887a3))) (q (q (w 0x10d2251c1db0945 0xb4c24d44b58186 0xf5e1ef83d6896f 0xf7e1aa836302e1) (w 0xbc225cc38b0559 0xe040b844bb8582 0x12fe15e8482897b 0xd3a260c243068d)) (q (w 0x3fa261c3210276 0x7a417f44c58282 0xe4e1c98364898f 0x42a264c389074d) (w 0x54a265c199034e 0x51c0ae44cd828a 0x66c0d5810a899f 0x6ae1ea83d28337))))) (q (q (q (q (w 0xd921e9c14d0215 0xc8c11c44d18716 0x76c1a683490492 0xd34089834689a7) (w 0xdee1bd847689ab 0x11de1a384d50655 0x75a26bc3910215 0xe4a26cc123023e)) (q (w 0x51c0ac439384e6 0x1376075810a89b7 0x42a0c9c1930215 0x56a0d2c1a5032e) (w 0xc9c17e44df822a 0x135e18b84d6864f 0xbfa270c3890751 0x7cc14244e383e6))) (q (q (w 0x9c40a7836489cb 0xec60e283b086cb 0xec2273c26d051d 0x6740c943b18722) (w 0x45608a81ae8327 0xa02249c49302a9 0x8fc1a444e984da 0xc04c44eb869a)) (q (w 0xb4c14544ed800a 0x9d414844ef84e6 0xf72278c3870122 0xb641d544f38122) (w 0xeaa27ac387037a 0x3840ac44f785c2 0x5c227cc1050292 0x45227dc02d005e)))) (q (q (q (w 0x4560ae815b030a 0x5b227ec35d02b5 0xe7a27fc381037a 0x48408745018632) (w 0xc36014830c821f 0x572281c36102b1 0x9941a6450586c2 0x142616c828c8a0f)) (q (w 0x572258c1c70961 0x4940b6450b81ba 0xe240e383a90a1b 0x48c0b8450f8702) (w 0x892288c14702e6 0x137c0ae45138416 0x11ee16c847a89bf 0x26e00280030135))) (q (q (w 0x14560de838102e5 0x143e0a3850f0995 0x89228bc4d70751 0xa7c225451984ca) (w 0x146e15e827e853f 0x6560d081950215 0x6c608181090361 0x146228ec2f50611)) (q (w 0xcdc26b420b8416 0x124428fc3af0756 0x12461be832f0762 0x135c08581c50755) (w 0xeb41a883ae8a43 0x8660ed8218875b 0xbda10ac1db0429 0x76c10942f783be)))))) (q (q (q (q (q (w 0x7e60ec81f88427 0x7da0fac1d903e9 0x76c10b41f783b2 0xcae188832a842f) (w 0xeda083c10709a5 0x32400043af846e 0xf6c1dc80228003 0x3261ea83ba8047)) (q (w 0x3a118c231001d 0x76400741dd83ba 0x76e0ed800e83b3 0x3a0efc1df001d) (w 0x8dc007422b8456 0xede204800e846f 0x3a1dcc43b001d 0x10bc00743bb887a))) (q (q (w 0xf6e222800e87ab 0x3a204c43f001d 0x106c00743e987d2 0x360068238801f) (w 0x8e2003c0070471 0x8b41d7400b8016 0x2c00381dc8473 0x9c41da8335075f)) (q (w 0xdec1e581ce8837 0xb741d741cf836a 0x9bc188831f0836 0xaf413f83bd04e2) (w 0xef601a820a875f 0x9941e5c1e9044d 0x2c00683dc8837 0xf72217c46b000e)))) (q (q (q (w 0xd1a21dc089010a 0x2a21ec31b04c6 0x56a21fc2d505ba 0xd741c884df035e) (w 0x129e25884a6888b 0x134e14c829d088d 0x13241d581290395 0x3540ae45238712)) (q (w 0xda42334525828e 0x974178436786ce 0x43a293c2dd08cf 0x3fc07e816d0386) (w 0x3bc1c0832f019a 0x6340ba81ce819b 0x514249837a8387 0x124e0da8175039f))) (q (q (w 0x524294c01d02b1 0x44c25544f989f2 0xeaa255c3a30742 0x45c070452b8712) (w 0xd740ac815b003a 0x56a296c3a30742 0xa4227cc14909f2 0xdfc295452f86b6)) (q (w 0x14ce1c683a08a63 0x125a29ac20108e9 0x341ea4537858e 0x126a29cc0070016) (w 0x254279449b8126 0x14ee190849889e7 0x67c29ec14702b5 0x1506197834c8a7f))))) (q (q (q (q (w 0x75a2a1c19f09b5 0xcbc1d64545837a 0x152601081d88a8f 0x1252070c32101c1) (w 0xe1c0b9454b84da 0x153e03b83da8a9b 0x132229cc4370a71 0x69c29d4551866a)) (q (w 0x154e00681da834f 0x10222aac32f0615 0x117c00680070016 0x15660dd81d68aaf) (w 0x147a2adc1e3043d 0x6e428b455d8372 0x13aa28bc13d026a 0x157e1978517065e))) (q (q (w 0x7da2b0c2070449 0x158e13f82810482 0x14822b2c38d073d 0x69c29884c90252) (w 0x90400381f68acf 0xc222b4c27f0502 0x147a2b5c3a706b2 0x32404f456d8392)) (q (w 0x4f409a810a813f 0x69e0d381b88193 0x154e10082090aa5 0x89a2b7c06903b5) (w 0x7e4111457183ce 0xc5417b44af895e 0x89400c821c85ef 0x15ce0fc821c862b)))) (q (q (q (w 0x56a2bac0690501 0x25414645298a52 0x9d40ee45778412 0x15ee19a84768af3) (w 0x15f618f82c708f1 0x15fe03a81a502b5 0xe7c29480e102b1 0x592070c35106ae)) (q (w 0x7da0b2c081036a 0x39c0b645818486 0x161612782148b07 0x10522c3c24d0431) (w 0xbb41d045898766 0x129c08b84988b17 0x56c05084db028e 0x104c28781470826))) (q (q (w 0x163e18c839c8b1b 0x10540bf80c3080d 0x10522c6c58d0806 0x1634061840708e2) (w 0x30c2c4840688e3 0x145a238c471082e 0xc3228bc37d065e 0xc6c1a7430d804e)) (q (w 0x1636046828e8b13 0xbf22c8c03503b9 0x14322c9c31d01b6 0xac078450d8252) (w 0x68c16584828b2b 0x14401583b68347 0x135a2cbc16f02da 0x12c41d683ab0a1a))))))) (q (q (q (q (q (q (w 0x14a42cb853c8b33 0xa842074529828e 0xe042cc82d90b2f 0x5f42028147033a) (w 0x676209847107c6 0x10522ccc1e904f9 0xe04294419d833a 0x5f420a4529837a)) (q (w 0xf8c0ce8529080a 0x47c078417d88e2 0xe8a202c16b033b 0x9941a74529857a) (w 0x100c0c084148b37 0x5f623883e302fa 0x5f420381830829 0xbc20bec47107c6))) (q (q (w 0x9fa0c0c2d704b2 0xeb2238c27d003e 0x7ac142459d866e 0x80c184459f80e6) (w 0xcbc1d3433b8676 0xb741d645a186fa 0x5522d2c3350b47 0x45c06f45a780c2)) (q (w 0x12561c184948b53 0x15ca2d5c1e90501 0xc7c1ce4573862a 0x9fc12082808b5b) (w 0x16c613082268b5f 0x16ce145802d051d 0x24e049820f0519 0x5522dac31905f9)))) (q (q (q (w 0x16de0a2836f02ea 0x159a2dcc25b044d 0xd6c2d9456786fe 0x2bc1d045bb86a2) (w 0x16fe0a281548b7b 0x170612f81e5043d 0x2a2e1c1410a81 0xbc225bc293096e)) (q (w 0x9c413f45c585b2 0x159618c85648b8f 0x12da2e4c1210695 0xd404582090b82) (w 0x170613885aa896f 0xab225cc2d30971 0xd322e5c2d5071e 0x16cc0ed45cd8672))) (q (q (w 0x9f41ad839c8b9f 0x8ee11d823f0ba3 0x12522e9c2730b65 0x96c1a6449584ea) (w 0x175e19c83488bab 0xa3a2ecc2150515 0xe2427a45db84e6 0xbfc2d482fa8bbb)) (q (w 0x99411345a986be 0x170603285c08bbf 0x17861328043044d 0x11e22f1c2bd04f9) (w 0x3bc0b845e5857a 0x17a6038815c8bcf 0x6600c801f0149 0x139a2f5c27508f5))))) (q (q (q (q (w 0x18c0ae45ed870e 0xb641d345ef81ae 0x154616e85508be3 0x87418a824303f1) (w 0x8a412e857a8be7 0x1c00683ba8af7 0x15e22fac4550016 0xe0c146828f0422)) (q (w 0x35c0a481588423 0x4c6098813882b3 0x86209cc38502d9 0x874113824f0052) (w 0x7c13d81f88af3 0x17de1be830884f7 0xfa22a5c3830a95 0xfc4003800b001a))) (q (q (w 0xad413984b887e3 0xd6c1aa84f68973 0x96412f800a89ef 0x4640c2810a8bf3) (w 0x3e22fdc3a1073a 0x13ba009c01b0026 0x234146401b86fe 0x125e15d84968bfb)) (q (w 0x6ec2c145ff86be 0x127e04a849e8c03 0x14922fec2d90bf9 0xc7c24c452580da) (w 0xdfc16c852a8933 0x181600181f68c07 0x17520fac24303e9 0x34408045d5866a)))) (q (q (q (w 0x182619b81948c0f 0xe8a24ac0870929 0x98c1a7460b8642 0x90413d460d863e) (w 0x8ee11e823a84f7 0x8e224fc387093d 0xe2422242398572 0x5960bc8164888b)) (q (w 0x157a0bcc2350af5 0x1403f423586fa 0x52c2f7407d80fa 0x8be117823480ff) (w 0x88e111801f095d 0x12a211ac0cf0a85 0xb2c03a81a909fa 0x12a612183a28597))) (q (q (w 0xdd61ba837708d1 0x15ba182c1fd0609 0x9cc14a44af80ee 0x7dc141429586fe) (w 0xe0c10384ee89fb 0xe1c048828e89df 0x904254455f84ea 0x15be30484e08953)) (q (w 0x15ee07f801701f5 0x115a2f7c35d0739 0x17b2304c2a9054a 0x85414645ed811a) (w 0x4400042118422 0x6b2000c15302aa 0xf4a008c1030212 0x4260b584a701ce)))))) (q (q (q (q (q (w 0x169a0a9c06d0a15 0x113a1e9c373031a 0x134e26984490546 0xa12285c3850bcd) (w 0x87a2d3c1eb00de 0x87e0f58285002a 0x5ba209c1410825 0xea22cac16d0b2a)) (q (w 0x1940ed45e786fa 0x11b61d9846c8c1f 0x11c2308c26d0bc5 0xa3a309c2bd04da) (w 0xdfc2f843df87be 0x11b218bc313062e 0x104c21b83110bca 0xa6418b845e8827))) (q (q (w 0xc5c2098454862f 0x104e0178214862f 0xd2218bc31708d5 0xc4618b83110626) (w 0x1462039c07309c9 0xb1424143138086 0x150c00e807a862f 0x67c29643498a7e)) (q (w 0x1156132821c886f 0x42a22fc2d507e1 0xc440b781b70376 0x11b60a384bc88d7) (w 0x139619782f50bed 0x179a258c3110961 0xbd42aa453f865e 0x6f41d5455586fa)))) (q (q (q (w 0xd6417d45e78702 0x185617a82fa8be3 0x42a0dcc3110371 0xc440cd410b8622) (w 0x69618881a48337 0x11da0c9c3110325 0xc4424844778622 0x43e188810e8923)) (q (w 0x132a0cac3110329 0xc4429044cb8622 0x143e188850e8a43 0x332253c311094d) (w 0xc4400340cd8622 0x12ae18884aa800f 0x32005c3110015 0xc4421f400d8622))) (q (q (w 0x159e1888566887f 0x15722b4c3110ad1 0xc442bf455d8622 0x32618880c88aff) (w 0x145a0d3c311034d 0xc442a945178622 0x12de18884b68aa7 0x4c22fdc3110bf5)) (q (w 0xc442fc41318622 0x137618884dc8bf3 0x4222b7c3110add 0x1c00741098622) (w 0x185e00683da8623 0x9942ef827b05e1 0x186619b850684f7 0xc46006800b0621))))) (q (q (q (q (w 0x186e1c084b10a3d 0xede003800d076d 0x132c2cec1c90b39 0x143e287853c8c3b) (w 0x148e1ab81490a45 0x185e003800b0c2d 0x187e0e481c50215 0x12f230ec61d0905)) (q (w 0xecc20c44bd81da 0x4cc09d810a8c43 0x189606b84da8c47 0x934313c24f074d) (w 0x12c408446298432 0x11e619084788213 0xc1e01783070431 0x132c31183370695))) (q (q (w 0xe741cf823d0332 0x12c2315c389063e 0x51c1c0817309be 0xdf419e84e082e7) (w 0x13860a384bc867b 0xeda30ec2e10c39 0x6dc08543b78016 0x15660eb85590c5b)) (q (w 0x18be11a819f0282 0x141a318c0ef0271 0x18b2319c1410af2 0xc642f8462d8376) (w 0x38c07d45f18b1e 0x18040c940e38af6 0x10ec25e83dc8af7 0x15ea25ec06d00c6)))) (q (q (q (w 0x51c25e457b828e 0x180610c8220897b 0xc2a069c0d3064d 0x135426b43338666) (w 0x18de05d83f28c6b 0x7e2193c3270215 0xc9a31cc5e10c56 0x47c26581590a06)) (q (w 0x10c0acc0fd0202 0x6940b0432781ae 0xbc07941a580d6 0x56606b81588a07) (w 0xbfc17e801f03e9 0xd4c1ab815d003f 0x524067810a83eb 0x141a17ec15b02c2))) (q (q (w 0x188c085842f0672 0xe8c1c6838b063e 0x18ee13284c30742 0x148231ec1290bf5) (w 0x2fc1fd456d8ada 0x12f625e850e8c7f 0x1202287c0c30871 0xcc0ef43d787ae)) (q (w 0x1fc0ac85b50072 0x26c00c407f81ae 0x1fc05d86390033 0x794180407f8bc2) (w 0xb74217409b8636 0x714311415985aa 0x42c26e8332838b 0xad4160831083bf)))))))) (q (q (q (q (q (q (q (w 0x13761a982fe8903 0x3ca27dc4fb03b5 0x175410c4641823e 0x1916130834e8c87) (w 0x10ba323c2d5085d 0xfca324c2b50582 0xc84085464b8a1e 0x50419085588c9b)) (q (w 0x193e15a85fa8ab3 0xe241d482530a55 0x140407084028ca3 0xddc182440386a2) (w 0x8860fc8220860b 0x3760f680dd05fd 0x3fa09cc14d0271 0x12cc1f241ed8262))) (q (q (w 0x6840dc833c86ef 0x2c1dc433d832a 0x38a329c00d000e 0x159406440e381ce) (w 0x195607380fe8acb 0xd1a0efc37d03bd 0xb7c17843398672 0xb341ce42df84b2)) (q (w 0x6140d642cd864a 0xf4e0a283d28caf 0x54a14ac2e30529 0xbac2b34153828e) (w 0xf7e1c383de8acf 0x9ea291c1470a45 0xb14296427b8086 0xe3432641a98352)))) (q (q (q (w 0xeb2296c3a10746 0x71619a85d5038a 0x130c10c802d0211 0x10c1328313019a) (w 0x1a066c3810aa2 0x1782261c25f04b2 0x10aa31cc6390032 0xdcc0c68493019a)) (q (w 0x112c20a82870846 0x2fc1fd86370802 0xfcc14b80c30872 0xc9c31c44938536) (w 0x18dc24984bd064f 0xa5c1f9844b082a 0x124e13b82870536 0x12f62fd81210699))) (q (q (w 0x66426586230ca9 0xca4003453d8a7a 0xbf626582fc8653 0x2ec021853d064d) (w 0xfec03084230896 0xa6c14b83f3017e 0xa1c2498059082a 0x77a193c29904ee)) (q (w 0x42a0efc623020e 0x1032249c4cb0a66 0xb1c1db4533864e 0x9c4256453d8572) (w 0xcf424144ad80ce 0x138c00e8284867b 0xb042fa401d83e6 0xbd426344e3856a))))) (q (q (q (q (w 0xae4163842e8c6f 0xb1e090810a8573 0xd6c1c58537085d 0xaf416283f68a6f) (w 0x99e133822687ef 0xa7a31cc06707b9 0x340ec429f8542 0x19360f981ef0016)) (q (w 0x178a0b2c14502c9 0xab421741f783ee 0xeb41aa83350572 0x61c2be83890a56) (w 0xe2423c85fb0216 0x6840dc856e8573 0x19562c082828adf 0x196608181050395))) (q (q (w 0x2c0ee80790505 0xc94326800d000e 0xe240e485fa864b 0x196e1ac85008393) (w 0x163c2f8838b0c99 0x90e12182848be3 0x30c16a800d00f1 0xd5419b8471075a)) (q (w 0xebc2b781950372 0xc8429381a30afa 0x197615e84830bca 0x6b60c380af0359) (w 0x197e13782bd0b96 0x197a330c2d50b41 0x12f41d643218642 0x97415e82dd066a)))) (q (q (q (w 0xc7c19083b7097b 0x120c32e85e50732 0x1a432a4321857a 0x172c24580a9000a) (w 0x12f41db826f05aa 0xe242be85e50c3a 0x120c0cc82bd0596 0x10420ccc321057a)) (q (w 0x6660cc82bd05f2 0x42a190c1950a59 0xe3406986230bae 0xfc2069c31906b2) (w 0x6fc1d682d50542 0xc84061857d066e 0x6fc2d14399857a 0x12f612e85cc8823))) (q (q (w 0xaf419081410732 0x40c0a080e28733 0xe661cc819881c7 0x14b6150829d07d5) (w 0x10bc2d1c2d50759 0xc842be8337037e 0xc840a084bd057a 0xe660cc8399057a)) (q (w 0x78c1d7843f0c1d 0xebe18985e10b4e 0x194a22fc57d08bd 0xeba25ec2390afa) (w 0x12f4245845f057a 0xebe15082bd053a 0x2a4002806909f9 0xfa222fc26f0b96)))))) (q (q (q (q (q (w 0x181414144bd8542 0x195c12b80b1042e 0xdf41d685fb024e 0xcd423c82dd06aa) (w 0xaf41c484830aa2 0x2c6143825d0452 0x49e24981330b99 0xaf4058848f04ba)) (q (w 0x66e0cd80c684af 0xc4c09981430956 0xb7c129824d0a0e 0x95e15e82570916) (w 0x7de15e847103ed 0xeba093c48f024d 0xb2c22f425784ae 0xae40c3859d035a))) (q (q (w 0x10bc13782d50b96 0xaf42be848308f2 0x6b61cc819904ae 0x14dc1ce831f0c8d) (w 0x95c15e81ad0916 0x2c40d6c1990732 0x66415e81270732 0x66a058c1ad04ba)) (q (w 0x141c18981330286 0x122c16f8253049a 0x95c0d680b10c76 0x2c615e81990732) (w 0x34e2c780d30be1 0x2c60cc82bd0162 0x1e2093c33f0821 0x97c178419980a2)))) (q (q (q (w 0x193419285d08337 0x2c0ee41ad857a 0x12b4039835b059a 0xaf432681ad0bc6) (w 0x9360588532835b 0x17d425882d50a3d 0xe841ce831f0232 0xe042a884e30712)) (q (w 0xa1c269845684af 0x124a141c3270162 0xcd427142b9891e 0x11442448265068e) (w 0xc82165c2f9072a 0x141c2ea833709c6 0xb5400342cd8282 0x17840fc82f10a4e))) (q (q (w 0xa841f642df84ca 0xffa16fc2df0627 0x16b416f43258386 0xc9c141824d0712) (w 0x4bc19242df8162 0xfdc16e85d5038a 0xb3421982df09c6 0x2c41938283049a)) (q (w 0xa8406683ec838b 0xc9c14381c5084e 0x33612682830162 0x107c12b807f0625) (w 0x9341418287019a 0xc9c22b80b1064e 0xc9c14182cb0162 0x4dc085407f8162))))) (q (q (q (q (w 0x33600381dc8163 0x4de0f681b70271 0x87209cc1c909ed 0x160a014c2270052) (w 0xd8c1aa819503a2 0x34e15e80d2838b 0xc24185802f0425 0x7b616c828a8393)) (q (w 0xa2a126c03d0c0d 0xcc428e425784da 0x61c05780a88507 0x8e2057c0b300aa) (w 0xad4245423984ca 0xb3611c84568597 0xb2c16fc6090895 0xbc41f982cd04ee))) (q (q (w 0xfb2166c2b50176 0xc9622383098c12 0xe0c209812d0215 0x134c11985db051a) (w 0x2d416583450682 0xb3405380b3016e 0xe8408c82f10472 0x29e1c582b5073a)) (q (w 0xe2c05381390559 0x2410a40a7856a 0x61c05780a9051a 0x12e42d080b38742) (w 0x8cc05f80a7016b 0x134c16582b50716 0x12e205bc2cb04ee 0x4e615a838b0b7a)))) (q (q (q (w 0xb3615382a307d5 0xe8c0db834503ad 0x15405780970152 0x2cc1c185db0b66) (w 0xe2c11982730972 0xad406080a705e2 0xb2c05b82cc80ab 0x9a402a80c68153)) (q (w 0x4e405382b505e2 0x2a4193846100ab 0x2de15a82f104ca 0xe0c2ed80af0741) (w 0x2d423040af8166 0x2a405b80bf0596 0xad41c58233064e 0x2fc05740a9814e))) (q (q (w 0xe2c11984b900aa 0x113a02ac0a7056a 0xad4178823900fe 0xbc413280550152) (w 0xd541564055856a 0x2a631e84c8814f 0x152057c1a10c15 0x163c07140b385a6)) (q (w 0xad425283a1032a 0x1fc20740b58716 0x179a05ac0b3016a 0x38c19040b785aa) (w 0x75a071c2bd0c5e 0x15940eb41398262 0x150c0cf80db0c5a 0x113c2af834881b7))))))) (q (q (q (q (q (q (w 0x6a421b82bd05da 0x160206dc07f01b6 0x103430885290a96 0x5c408181a101e2) (w 0x141c3809108d6 0x1fc207814f0012 0x686100828a81e3 0x9b430980790a35)) (q (w 0x3c420680c1081e 0x173a078c0db00fe 0x6b416b82570abe 0x103c1c3826d0c26) (w 0x36c078840d016a 0x34e06980db80fe 0x34e06980e301b5 0x8d41a4809108d5))) (q (q (w 0x177422740db828e 0x36a069c07f01a6 0x6dc05640db870e 0x9d4048816f00ae) (w 0xe8a071c387029e 0xa4417681db0652 0xa3a078c293051e 0x3c4148841305ae)) (q (w 0xb7a078c387016a 0x15641cf41a9854e 0x5c40e880f106b6 0x127c285816f08d6) (w 0x30405e80e3070e 0x110c0ca40f1816a 0x162c147416f83a2 0x3c41ae836302de)))) (q (q (q (w 0x59c09c40f1870e 0x62c0984139829a 0x45c07d416783ae 0x59c31681d302d2) (w 0x2f406080ab073e 0x47209cc139016a 0xa2c0ed80d10026 0xc841ad82ed072e)) (q (w 0x75c0dd862d02d2 0xe1c09c838d0262 0x2f406080e3012a 0x4b2009c0f1016a) (w 0x76c0038251049e 0x47616082ed0516 0xbc4124823f000d 0x9dc0d4412d8516))) (q (q (w 0xb5c18f80068263 0xbbc10e412d825a 0x76c07f828b008e 0x17bc08e812d03b2) (w 0x714073816d023a 0x4c0e881d5032a 0x1f407180f1012a 0x30405e80c501b6)) (q (w 0xe1c0698277016a 0x1f6127834a8027 0xfbc19382a708c1 0x4e06983270026) (w 0x4c0698327081d 0x2d616b81a08027 0x772062c1d50745 0x2d42bb855f062a))))) (q (q (q (q (w 0xb5c1c382590402 0x4e2ee8012816b 0x1c0ec855308a9 0x1832069c00b001a) (w 0x316160831f018a 0x17d2009c0c30025 0x132206dc557064e 0x2c10a40e386fe)) (q (w 0x76430840f18492 0x4b61bf81ec823b 0x25a09cc0bd012d 0xd44297416785b6) (w 0x686001809682df 0x6a604a809103b1 0x6de272802f0aa9 0x6ee1ab83630515))) (q (q (w 0x7160ed81dd0515 0x38a0eac07f0841 0x92410a41ed85b2 0x8e616c84e6846b) (w 0xeb209cc139051d 0x85409c824f037a 0x16ca09cc2d906fe 0xb4c2d9423f85ae)) (q (w 0xe440ef85f684a3 0x16841978359071e 0xab6037828083bf 0x51c28a802b09fd) (w 0xb6e1d984628597 0x10a40bf85250841 0x5f40c183ef02f6 0xcc604484e08653)))) (q (q (q (w 0xcfe04280890811 0xb6a1a2c07102b5 0xcfc031851105fa 0xe0419883290812) (w 0x5fc1f784290842 0x5ee0c1817d02f6 0x16a20bec20d0505 0xc6c17d417f83d2)) (q (w 0x5fe0bf85aa8307 0xa0e235814d0215 0x94e12782530519 0x8361c1820d08e5) (w 0x176a16dc2710ae9 0x81c22a432985a6 0xab60f582ac8663 0xcfe138806904fd))) (q (q (w 0xd260da817506f5 0x1a1bdc3230c89 0x12a1c5c5530402 0x21c007404b8256) (w 0x4a4085400f8116 0x4a61c582908117 0x158a095c00300f1 0x464045438d8332)) (q (w 0x22e0c2834f069a 0x4d609a81950ac9 0x18520bec38302f9 0x8521cbc64d0636) (w 0x12a00dc01b0ba6 0xe1c2c6404b84aa 0x13940db821284ab 0xe7e1d984248733)))))) (q (q (q (q (q (w 0x9241d7c3b508e9 0xec2c8424b8496 0xcd417380e287ef 0xffe1bf855c81c7) (w 0x104621183b30965 0x3c20886130849 0xc42007c26d08f6 0x2409543118576)) (q (w 0xf94154841c8257 0x3c16c82f104ca 0x2a41d544118846 0xacc18840a98712) (w 0xc4613685350822 0xc4420e82a90845 0x2a2007c00f07ca 0x38c16c837f09c6))) (q (q (w 0xecc22c807f089e 0xe9c1c886228623 0x44416343e5869a 0x9cc2684111830a) (w 0x14b41548448830b 0xfba163c29f08c2 0x11821f6c3ed064e 0xeda208c457064e)) (q (w 0x43a20ec2b30576 0x78c2d8410f829a 0x10de0ef8406884f 0x10ba11cc37f0471) (w 0x152221c2b30576 0x274163405585aa 0x66e15d819a858f 0x94205bc38f016d)))) (q (q (q (w 0xb9c125425184e6 0x22e088808a8497 0x85a1d7c2e7075d 0x9942a041398272) (w 0x11463168630842f 0x11da22fc38f0cc1 0x145c2a0446b8982 0x135c08f830a88e7)) (q (w 0x34a08fc37d06b2 0xcc40be84ef03ca 0x10cc14c843481a7 0xb642d943318872) (w 0xaec329435986fe 0x19c2e344838566 0x119e16b8466891f 0x16ec145825f0429))) (q (q (w 0xd6c1a8822905e2 0x27e04f83c2842b 0x124e10e82410ae5 0x1662255c2bf0b3d) (w 0x11ba256c26f0566 0x36408044b38532 0x6c60d884d881b3 0x121613782b30909)) (q (w 0x51c036806309f5 0x130604385ea8973 0xcaa09bc0ef026d 0xe7a08dc11b048e) (w 0x7c4142424783aa 0x1346286859483e3 0x11da058c13f0161 0xf42b8413f849e))))) (q (q (q (q (w 0x130e00384c308ef 0xd7c2d48017098d 0x120624080a8898f 0x362007c00f0841) (w 0x7b40ea40d9807a 0xcd4240842483ab 0x108a0f6c37f05b2 0x9c07944218c42)) (q (w 0x7b621081ec884b 0x10640f682470845 0x7b40ea839e83db 0x107a0eac4230832) (w 0x108c15382a1001e 0x3e0ea81cd06ee 0x67c09a84f90191 0xcd42ab40c98282))) (q (q (w 0xeb4088834a826b 0x155c16e833504ba 0xc6428082b50582 0x103a0eac3890b1e) (w 0x64c00741ed8b86 0x30c15383ee8327 0xcdc2d18556848f 0xc84093857d037e)) (q (w 0x6fe123844f057a 0x155a123c26508e5 0xe94191848b0566 0xb1c283859b066a) (w 0xa9c22781b903a6 0xc660e684b507de 0x66c1d682b30269 0x99431941358916)))) (q (q (q (w 0x155c0f1840f0643 0x113c09a82d505ba 0x12d41f782c7054e 0x4d61818319039a) (w 0x11742a382ef03d9 0x16b209ac319026a 0xecc23183890582 0x14aa0f6c135086a)) (q (w 0xe2416a82b5014e 0x14ac1a1847e814f 0x155c16a82b5075a 0xe2432742ef8b4a) (w 0xf340aa43198242 0x134a0aac145031a 0x75400782fd04f6 0x31c16e84bf0242))) (q (q (w 0xc5c29d861f0286 0xbbc08883190aae 0x10d41d9846303da 0x1840aa427b826a) (w 0x3c13d80e085fb 0xc5c21483f905fa 0xc642ab85510702 0x6cc08884bf089e)) (q (w 0x5ec09781ed05de 0x118c0ea845b06d2 0x38609a84350766 0x134a0bdc5270aad) (w 0xad42ab83350a0e 0x4d421a83b308c6 0x11220f6c27701c2 0xae419b85070546))))))))) (q (q (q (q (q (q (q (q (w 0x118c31580e103da 0x7b609a84350766 0x113c15e805502f5 0xecc231862b03da) (w 0x103c0078135086a 0x175426181f882f7 0x103c2cd85e1063e 0x134c15383ef00aa)) (q (w 0x10d41d9846303aa 0x75613b80e1026a 0x16940c380a70aad 0x15f423c85fb0216) (w 0x75422782bd097e 0x10d41d984630712 0xb1c1f740a7826a 0x12fc00880bf0a0e))) (q (q (w 0x29c19b81d5089e 0x118c070817b02a2 0x4609a84350766 0x153a053c19f001d) (w 0x8fc00540e180d2 0xbd42c9417b84a2 0x6260c4810a830f 0x7c20cfc3970a71)) (q (w 0x111400741d58576 0x118c259845883db 0x8fe15d849c83e3 0x81410e427b80e2) (w 0x11dc126832a840b 0x4c0a0859b01b2 0xb6430d42b984ca 0x5ac0d8828285df)))) (q (q (q (w 0x6c631683870a9a 0xc52122c2450655 0x95c1674207840e 0x13420c0c2d70302) (w 0xb6427a83ad06ba 0x81c15c8387037a 0xa9c22c428384ca 0x8040c0431787ea)) (q (w 0xdea0c0c2290466 0xa64206413d827a 0x4dc3004201881e 0x79c1148003007a) (w 0x79c01d85de826f 0x99409b82008077 0x8bc10c41378506 0x8a409b82bb043e))) (q (q (w 0x4de141800304ca 0xacc14280150bbd 0x1152117c1eb000e 0x74c20242038406) (w 0x30c05e84ed069a 0xae40018265049e 0xc540f5822f0406 0x364195420384ca)) (q (w 0x4c0a0859b049a 0xa0c09b82030402 0x76419083b681b3 0x1694005800d048e) (w 0x5aa05bc1bd016e 0x2da09bc027004a 0x76c10e40b781b2 0x25604a80910352))))) (q (q (q (q (w 0x340d4c1d90439 0x254194838b0016 0xe2a04ac387016a 0xe1c04884f10652) (w 0x2dc1328094816b 0x4f4177409581b2 0x117414c8452816f 0x4f422882008407)) (q (w 0x53c028823f0406 0x82c2ad8202845f 0x8bc115802d004a 0xb2c04c420384ca) (w 0x2f406180510332 0x80204cc0c1047e 0x8be0158025098a 0x5042c485f30b35))) (q (q (w 0xc0c11782190402 0x26411482650406 0x80409e81088133 0x9c424b41098132) (w 0x8fc061851500f2 0x2dc04c81090182 0xfaa04ac0d9012a 0x25422480c30542)) (q (w 0x157c23883b88133 0x5ec241865305a6 0x95a05bc26d070e 0x8342af80d98272) (w 0xe1c0bd80b705ae 0x171205bc0c304da 0x26405b82630576 0xa9c1f54099812a)))) (q (q (q (w 0x25404c80b7888e 0x145c0ce40958186 0x26627f81d70942 0xcaa084c07f037d) (w 0x1a40af41398232 0xc34289419d8296 0x9642fc80cc837f 0x2fc16740cd84be)) (q (w 0x806119822905e2 0xa3a101c2bf091d 0xe82047c275011e 0x193413e42298a7a) (w 0x87e314821e845f 0xb9c23a824f0991 0x15bc114424d86fe 0x103c1bf826d049a))) (q (q (w 0xa02114c38900fe 0xaa41f1424d86b6 0x96620584150186 0x105406182a707c5) (w 0x122c0c0841c84bf 0x8a42cb82d906fe 0xf8c060825f081a 0x60620a82590186)) (q (w 0x16fa03ac075001d 0x98c25d422986de 0xb6407183b704b3 0x10541d984170166) (w 0x6060c0840684bf 0xecc0c0425f84be 0x1fc12f840e8303 0x60620a8181082e)))))) (q (q (q (q (q (w 0x97e19b85c90751 0x3a140c2eb0ad9 0xb8c00d406b80d6 0x52c007401b8466) (w 0x75603781d48297 0x14e029805108f5 0x3a067c0cf001d 0x56c007415d82ba)) (q (w 0x1c6038800e82b7 0x3a0afc15f001d 0x54403c416182c2 0x18e031800e80f3) (w 0x3a034c069001d 0x1dc007406d80da 0x35606a800e80ef 0x3a0a3c147001d))) (q (q (w 0x65c00741498292 0x35e06b800e832f 0x3a06fc15101bd 0x136c007415782ae) (w 0xa0e26f800e8467 0x3a08ac115001d 0x141400742b98996 0xbae2b3800e85cf)) (q (w 0x3a186c47d001d 0x15fc0074315891a 0x69e0d3800e8633 0x3a190c4a5001d) (w 0x5442d443238bd2 0xda6267800e8687 0x3a1bbc4af001d 0x11b4007415382a6)))) (q (q (q (w 0xe1e291800e86f7 0x3a1cbc57b001d 0x694007439f8c4a 0x7d60fa800e834b) (w 0x6b206ec0dd001d 0x5440cc41ad82a2 0xd161a2800e8333 0x3a19fc33f001d)) (q (w 0x5441c642db85b6 0xb2e165800e871b 0x4aa1dbc593001d 0x1214007412b82a2) (w 0xf360a884c68773 0x3a1f1c4b9001d 0x674007417382e6 0x386070800e833b))) (q (q (w 0x5fa064c0c9001d 0x9ec007415182a2 0x3e0c3800e82ff 0x57a0c3c01108c1) (w 0x2b20cbc149032e 0x6440e740ad8556 0x8ba0e7c36d00c2 0x167c31c422f84da)) (q (w 0xaae136853484f7 0x8aa1b6c2d90915 0xf6a033c59f00ce 0xca4094411d823a) (w 0x762094c17b012e 0xaac00641eb83d6 0xfae1b682bb0566 0x2c00381db0351))))) (q (q (q (q (w 0xaec1f582650556 0xe9a0d4c36d0566 0xaae1bf838f05c6 0xd5c1b1814b0251) (w 0xd5e19384b28253 0xdb615d82b30a71 0x5ca1f5c2d9086d 0x7940c14173811a)) (q (w 0x17041fb83ca8307 0x3362e0826f019a 0x89c10e803503b5 0x170406682ad04ca) (w 0x7a422a403583d2 0x3dc127834c819b 0x45c03c80df001a 0x137417d85ab002e))) (q (q (w 0xd40f4835306aa 0x106c15d84ad04ca 0x5c00681da81bf 0x5e17a86370676) (w 0xd3207bc26507c9 0xd407b8045009a 0x7a413285790b0e 0x12b415d80df002e)) (q (w 0x16aa00bc0cd0836 0x7a401e8015079a 0x5e0d4841b002e 0x4ac0a880370835) (w 0x5e01a80170006 0xd7c138801d00f1 0x7a400b827d050a 0x16e40054017806a)))) (q (q (q (w 0xd0c0ee8183006e 0x1cc247835f04de 0x7600b81e904fa 0xd6005825b0409) (w 0x5e00b82bf0039 0x5c16d81db08a9 0x984014401d83d2 0xd7c1864035806a)) (q (w 0xd400e404581ba 0x12b400b804503d2 0x7625883a8802f 0x1182022c3390571) (w 0x854078404d80fe 0x1ce1ad828b05e2 0x1e61c58335075d 0x3400580070389))) (q (q (w 0xdfc16c80e30976 0x772066c0b304ca 0x4ac1aa8271043e 0x10bc11d823f092e) (w 0xcf40ca8055024e 0xaf425f81a3062a 0x15604e83890822 0x15206fc3270269)) (q (w 0xfba02ac0cd0212 0x3c60e6807f096a 0x99407184bb07e1 0x3c406182d90166) (w 0x140d0405580aa 0x3c6084804c800b 0xb1a07bc055058d 0xa32084c05505ae))))))) (q (q (q (q (q (q (w 0x3dc309812b8332 0x30c08482f10492 0x194207bc2bd0182 0xd541ad83a103a2) (w 0x3de15e80f704fe 0xbc413f82490255 0xb5c309826d0182 0x30c07b807f07de)) (q (w 0x38c1f640f7857a 0xb7a084c0c301ee 0x4ae08480f700aa 0x54609582a90211) (w 0x54422382a70255 0x3de08480f700aa 0x14c2084c2d3085d 0x192405782d90372))) (q (q (w 0xc22057c04d01ee 0x15405bc0b70546 0x7da095c0c3015e 0x9b405981ad018a) (w 0x4ac03f80c3026a 0x2be07b8055015e 0x31602a80c30649 0x12a419f817b03b1)) (q (w 0xd6c07886110c26 0x31415e832106a2 0x1ca062c0af014e 0xd6c1a882d7041a) (w 0xb3409883f280e7 0x7140b3816e81e3 0x5ec003800d03b6 0xd441ad8073063e)))) (q (q (q (w 0x1540b183210746 0x2cc05780c3014e 0x84207bc2ed00e7 0x2c003800d012e) (w 0x52c053815a8257 0x29c201828e826b 0x5440a0834c82a3 0x9d409a805104a6)) (q (w 0x3dc095825d015e 0x30c05980730582 0x56a028c16300aa 0x1ec118820f0376) (w 0x9dc05780a700a2 0x3dc09582c5018a 0x30c05980730582 0x582028c16300aa))) (q (q (w 0x3241a6407b81aa 0x974028800504a6 0x1540b180f70256 0xb0405980af0186) (w 0x1042028c0bd00e6 0x31413b805101be 0x1561cf818080a3 0x602039c0ef0301)) (q (w 0x602057c2d903be 0x3540c0403f807e 0x3160808180817b 0x60203dc07b0301) (w 0xcc0c040c9819e 0x33e25081808067 0x57206ac0d70301 0x62a06bc0630296))))) (q (q (q (q (w 0x3e40c040df8292 0x3ae075818081df 0x60207bc35d02b5 0xc741a540f9872e) (w 0x3f607e81808203 0x602095c4c50301 0x60209ac147093e 0x1fc1ed40ed81da)) (q (w 0x54408e840882a3 0x7740ed812c823b 0x8dc08e80db025b 0x36e1ed82310456) (w 0x6a049c2e90125 0x5d41e9401b86fe 0x5461bf8280823b 0xd5a00ec3810039))) (q (q (w 0x5d40aa415b839e 0x58e0ba82fc82ab 0x3da022c39b0089 0x3de1ae82830312) (w 0x60209dc13b0301 0x5040c040d181a2 0x50e0a181808283 0x602099c1330301)) (q (w 0x1040c040f581ea 0x10e02181808083 0x60201cc0390301 0x39c0c04037806e) (w 0x3a6074818081cf 0x60201ec03d0301 0x3fc0c040fb81f6 0x59e06a82fe81ff)))) (q (q (q (w 0xf520b7c3b301b5 0xf7406d83b30186 0x36c15383e881b7 0x5bc1ee417b87ba) (w 0x3040cc824c82df 0x76416c847b0b42 0x5ec1dd826d01b6 0x3620c0c16f07aa)) (q (w 0x6a4136837f05b2 0xeec0b783d50302 0x102206cc0db02f6 0x36c1f480d90542) (w 0x36c25e40d987ba 0x5be1ee812d0812 0x5ee0bc821908a9 0x3120c0c2650ac1))) (q (q (w 0x4cc08541898276 0x63c2db418b8276 0x6560218224831f 0xc02084c2d70211) (w 0x5920ccc31b03de 0x13a20d0c3bf078a 0x1b403d41a383e6 0x31432080fc80f7)) (q (w 0x5c408780fe835b 0x39c08540ff82d6 0x129c258814d02d6 0x53606a8368821f) (w 0xdc07fc0ff01f9 0x92403e416b81da 0x51c165809880fb 0x8f412f4099837a)))))) (q (q (q (q (q (w 0xc7c24c839d0572 0x34407741bb8712 0xb8c1398254838b 0x9418e8220839f) (w 0x2c171829507fe 0xd0400480030946 0xdc076812a8007 0x42c06480c48257)) (q (w 0xd32013c0e9004e 0xcca074c3350496 0x3409640eb81d6 0xb0415a80070016) (w 0xdfc07180a9025b 0x1fc00880a985b2 0x5ce1f1817283a3 0x354022865b0b69))) (q (q (w 0xc7409d834e808b 0xc44151844c83b3 0x10c20edc1d10766 0x7760ed84330546) (w 0x17620efc25d0401 0x7961bf82d906b2 0x6b20f4c2a707cd 0x15240f382cf039e)) (q (w 0x10c10484a30bbe 0x2fc2608265032a 0xb640ee848b039f 0xecc18b41dd83a2) (w 0x10ca0f3c1dd03a2 0x7760ee81e703d2 0x7740f883b30661 0x91403e41dd83a2)))) (q (q (q (w 0x72c274812103e6 0x2c41a6407d8cb2 0x1f40b740b1818e 0xd6426085ed0142) (w 0x169405c852704da 0x93c1d383910472 0x2c416c837f04ae 0xe9c05c82bf0722)) (q (w 0x92412785a50a4e 0x6a411c825703ca 0x74416c837f04da 0xa74226407d83ba) (w 0x1f400881d10766 0x2c414e84308163 0x185a058c07d0022 0x122c0cd82b302f2))) (q (q (w 0x74405880170766 0x28c213412183ba 0x185c11f82a107ea 0xecc09082dd05aa) (w 0x774058807d0022 0x5e41b640a383a2 0x74405880170916 0x5ea090c0a303ba)) (q (w 0x14e40f18017006a 0x28c09082dd05aa 0x7440ee807d0162 0x5f421e8616806b) (w 0x924091863480fb 0x13942aa807d0426 0xeb42d0845f036e 0x98c178407d865e))))) (q (q (q (q (w 0x76c22f86170576 0x5e40e880350766 0x74401a83b300fa 0x11ac1af827c80fb) (w 0xe641be832f0392 0x76c15d82d90147 0x1f416e861704c6 0x74401a845f0766)) (q (w 0x3840aa83fc80fb 0x6fc1b3805900ce 0x5c15d823f0bfe 0xb7421681f10c2e) (w 0xe9c00e81b305b2 0x1354097811f0a7e 0xecc03e8265042e 0xd41be832f08be))) (q (q (w 0xfac198401d83a2 0x47a033c035003a 0x1f6197854109aa 0x2c600e84370069) (w 0xb64033836d0145 0x2c416e853904c6 0x74401a845f003a 0x89c07a830a80cf)) (q (w 0x67c29c846b0bfe 0xe9c16c82dd0662 0x19c132821700fa 0x117c197837d003a) (w 0x11a00ec1d1006a 0x3dc1d34015802a 0xd641278377024e 0xdfc136825703ca)))) (q (q (q (w 0x93c0f2403585b2 0xb641368257075a 0x7406180b6808f 0x4041c6803480cf) (w 0xcd406181d3000a 0x3040dc81c1046a 0x95c023835903ca 0xb641bf826d0472)) (q (w 0x14b2002c067003a 0x4400e80a38186 0x28c0084005800a 0x9e01380fa8147) (w 0x34005800702dd 0x13ac005c25d000f 0xcbc22f81410a82 0x1600e8005001b))) (q (q (w 0x4600882990625 0x28a04cc0f90131 0x6f41c08067008e 0x74006801d000a) (w 0xc07980fa800b 0xb641ff813d022e 0xcdc2ea859b048e 0xe1328141069a)) (q (w 0x1410d80950022 0x122a008c01d0186 0x78c00382b305aa 0x5042ea834d0af2) (w 0x440d48265048e 0x362002c005003a 0x312008c0330072 0x4200ec113022e)))))))) (q (q (q (q (q (q (q (w 0x16141454047829e 0xeac1d6835b0b76 0xe40b7406786fe 0x65c0998027018a) (w 0x35406b806b034a 0x73c071812c804f 0x622035c2d90916 0x5cc2fe40958192)) (q (w 0x1e400340a386fe 0xb6424582c3056e 0x5a408880ee80f3 0x3f401781ac8163) (w 0x2de30c8192805f 0x1a06cc08d07bd 0x38607181bb0556 0x36207ac37d0ad5))) (q (q (w 0x62c08340d985b2 0xb841d8849101ea 0x3d622f832f06fa 0x1a07bc1490725) (w 0xdfc2d283ab071e 0x10f400340f985b2 0x3a2080c32f08be 0xcd41d383910316)) (q (w 0xdfc0d4826d03ca 0x1bc06d40e9815e 0x9b403885ae80df 0x41e172800681b7) (w 0x115c089c2d901d1 0x3c603c80f0823f 0x1a08fc0bf023e 0x2ce12c80b308ce)))) (q (q (q (w 0x11bc15880e908ad 0x47c16c83fb0166 0x117c00d411f855e 0x149c1328263000e) (w 0x4c21541218b8a 0xb5c117401380a2 0x1624232405185a6 0x49e01e81c48247)) (q (w 0x1740bb809f0451 0xca4003405d8322 0x20402e409f8526 0xb64074860880bb) (w 0xa040c44b07e6 0xe21c80810352 0xf406285490bbd 0x4f40d840e982de))) (q (q (w 0x4ac07480b50122 0x50404080c10006 0x2ca001c4390026 0x202028c2bd00a2) (w 0xde40d04091819a 0x5442158401031e 0x34c23481d905de 0x17c048826508de)) (q (w 0xc1f981a908ae 0x4ec07440b38102 0x1674290808f016b 0xefc1e281650802) (w 0x11bc215818f06f2 0x2bc23482d906fe 0x2cc09084930412 0x115c02f809104ca))))) (q (q (q (q (w 0x20400183f30352 0xbbc2af80b48007 0x48424982090006 0x6a413280b305b2) (w 0x17e28780038102 0x9e409781e10245 0x6cc131826b02c6 0x77c03382cf03ca)) (q (w 0x2a416c801b0242 0x18408e83c307a2 0x47c089845706e6 0xc02f844b07f6) (w 0xc046823880bf 0x3640ef841280c3 0x2a403082d90bfa 0x2bc001805f0856))) (q (q (w 0x6a4035800280bf 0x81c1ee406180be 0x9940308495077a 0xa02fc00300be) (w 0x1a001c05f017e 0x104133405f8576 0x3ec21280c480c3 0x206001804c80d7)) (q (w 0xc407785030449 0x45c2a2842b00ba 0x78c19581390206 0x11bc24384010af2) (w 0x3041fd80170026 0xd342cd829b08ae 0xa7c21c82650282 0x91c1f9800308c2)))) (q (q (q (w 0xfcc0018461053e 0xc16340138872 0xe3c217405d87e6 0x4ec00e859a811b) (w 0xafc245401d8c36 0x5c04081788123 0xc230829b08ae 0x182040c05d07e6)) (q (w 0xb840ac80c703c6 0x115c04084430916 0x73400184610536 0x4e02e83f30026) (w 0x78c11f802904f5 0x115c15f809102b2 0xc23082650536 0x4e009805d07e6))) (q (q (w 0x1cc0b8804701fd 0x1940374047870a 0x10e4061801280bb 0x20605d801280df) (w 0x7fc02480e50045 0x158c17c800101f6 0xe401f827107c2 0x51422080310022)) (q (w 0x4bc04180130896 0x63c02d80590792 0xf04266810d0196 0xdbc0ba8349078e) (w 0x70c0c6807f08de 0x10ac03780810802 0x312000c00308c2 0xf1c1e084cd0196)))))) (q (q (q (q (q (w 0x5d400184610692 0xdbc000842b00de 0x70c03f812f08de 0x11840c680810802) (w 0x18fc215806f0006 0xa5c22b40018026 0xc23080010047 0x93c18340018896)) (q (w 0x4bc065846b01de 0x6340e184cd00fe 0xd241e383c102ea 0x5c23283710c7e) (w 0x10c1328227032a 0x20420080130002 0xc230842b00de 0x115c0ad863e8003))) (q (q (w 0x20420081b50002 0x1184215806f02ea 0x3fa000c0130006 0x29402e80ed0702) (w 0xeaa018c0130002 0x3bc0b485a5011a 0x56430d813b01a2 0xc421d81d50702)) (q (w 0x9fa018c0130002 0x2fc0878105015a 0x9c4042814f00ae 0x2ec018801100ca) (w 0x112c01180130002 0x190a008c00308c2 0xe04087816b0276 0x6540008003008e)))) (q (q (q (w 0x8e009801104ca 0x1cc0b485a50431 0x10ec044802101fa 0x10c2ef81950046) (w 0xc000801104ca 0xdc0b740018026 0xa410c4003807a 0x140004011843a)) (q (w 0x4e073816c8003 0xd32005c2630015 0xacc02f40218282 0x8e00b848b02f2) (w 0xc2ef820b03d5 0x50c16480c68007 0x85c0018179000e 0x5c22f80f5048e))) (q (q (w 0xc603e85a08007 0xc201bc0430301 0xc6080825d05ba 0x1934085800101ed) (w 0x3c0be80eb02ce 0x3e000838305ea 0x68a01fc00508dd 0x14401f404780ee)) (q (w 0xfe002846f009a 0x401383b7035d 0x12600283f2804f 0x30c1918149004d) (w 0xb9c0b0803f072a 0x124000807101aa 0xfe0008046804f 0xf7411a808b0339))))) (q (q (q (q (w 0x3e41bf835904ae 0x3540cc800f0212 0x118401f826d002e 0x5c14f8001000a) (w 0xc4234400f804e 0x3f40888136802f 0x6b2013c0ed01f6 0x41a018c16f0072)) (q (w 0x3740b7849b0126 0x115a01fc0010306 0x1360078047800a 0x1224096825d0089) (w 0x40ae40458002 0x15e000815e80a3 0x18a02dc00100e9 0x4034405d8002))) (q (q (w 0x18e000806c80bf 0x52a032c00100ed 0x40a340698002 0x1be000814880db) (w 0x29a039c00102ad 0x411940758002 0x1f6000811480ef 0xbaa040c00103d9)) (q (w 0x418c40858002 0x23600081a68113 0xdea048c00102a5 0x41c340938002) (w 0x2a600081f4814f 0x5fa056c0010689 0x41dc40b38002 0x1c60008070816b)))) (q (q (q (w 0x352060c0010251 0x406f40c38002 0x2f600080bc8197 0x35a064c0010191) (w 0x40dd40cd8002 0x156000805481a3 0x1ea069c0010299 0x405b407b8002)) (q (w 0x2560008094816f 0x4d204cc0010131 0x401a40d58002 0x35e00080e0806b) (w 0x28a06cc00101b5 0x12dc01840018002 0xa42051c0c3019a 0x28c054801f06be))) (q (q (w 0x3f4015802f001e 0x30c06680310066 0xae14b844a803f 0x7c0c382990a32) (w 0xbc0c5806f00a2 0x3340188033018a 0x30200fc0c30606 0xc61b08069007e)) (q (w 0x5c026801f0091 0x2740784017800a 0x15a00fc00f08ae 0x944045809700a6) (w 0xb3c07c80310172 0x484132809b013e 0x30c04e800f0262 0x115c00f837f008a))))))) (q (q (q (q (q (q (w 0x7e00b800f000a 0x7640c586190215 0xa6c230403184ca 0x1400784570067) (w 0x3ea007c017003e 0x504010806b024a 0x244066816e802f 0x9c024800f0186)) (q (w 0x7e00780550186 0x25401882690029 0x354177810503b2 0x7c04e800f01a6) (w 0x7c02680050066 0x17c032816e801f 0x19405e8050802b 0x18c2518222803f))) (q (q (w 0x3c02180a500ba 0x9e03a80ce8043 0x1a018c0bd02dd 0xd8c2b14033827e) (w 0x1160028464807f 0x82401780870061 0x9940ca80430042 0x652010c0370352)) (q (w 0x99405a80b30066 0x78c0084031801e 0xce00780448023 0x3c056807b007d) (w 0x1c0538184806f 0x180c07180d1074a 0xbdc0e6837f01ae 0x3c230846f0606)))) (q (q (q (w 0x14230846f010a 0xfe002846f00fe 0x95c0408627000d 0xb641bf807101b2) (w 0xf3c0fd83d6800f 0x16405082790a12 0x9ac1da807d065a 0x77c03381e506c6)) (q (w 0x1c02381e10562 0x84225801b061e 0xde405f82d907f6 0x1421583f308c2) (w 0xdac1ca8303039a 0x1182003c033007e 0x1e4230401b8352 0x46c0274021800a))) (q (q (w 0x50c235834f0096 0x994063804100c2 0x3cc0934041801e 0x5442ce84a30276) (w 0x124c1048041011e 0xb641bf82650242 0x73400d8021001e 0x27401f83950606)) (q (w 0x6e0028461000e 0x9b40f2800f02f1 0x6c01f83950606 0x112c304800508c2) (w 0x1e00380050036 0x90a00dc0bf07e5 0x3c09c8119048a 0x6ac16882888043))))) (q (q (q (q (w 0x15a41ec82f104d6 0xcb419a83050886 0x7f4005830306ea 0x841a3800f0896) (w 0x2c2258037061e 0x2ec20080830062 0xe541798071016a 0xcc00383f30856)) (q (w 0x32a010c03f000a 0x1cc05582f1074a 0x8b412084d70216 0xb40fc8337014a) (w 0xbc00c846b0012 0x5e404a82270432 0x10c05d8265032a 0x8402382970896))) (q (q (w 0xfc1ca83030036 0x141f98007050e 0x10fc0114009801e 0x80c02d816f047e) (w 0x78c01440198956 0x994011804102b2 0x661ca8019039a 0x11c00c82e10045)) (q (w 0x27401f83950536 0x6600380050012 0x64003829f0011 0x5bc0408364800f) (w 0x1b40e380128013 0x5400440138702 0x2c403b40098702 0x5b401284b10192)))) (q (q (q (w 0x22400480ed02e2 0x4c1c0806d003e 0x1c00083f28013 0x17ac0b74001800a) (w 0x140c380d509e6 0xb6400e4013800e 0x1c0098187007a 0x4c152844a8027)) (q (w 0x2402381870002 0xc0c17b8007000a 0x292000c00f039a 0x5bc02e802b0086) (w 0x11c21d809301da 0x3c18182f70012 0x7401d81588027 0x41f980130072))) (q (q (w 0xac0e68007000a 0x1400480470002 0x73418182f7000e 0x11c000829b001e) (w 0xc0c17b80070012 0x11a2000c00f039a 0x142308001015e 0xea40458036800f)) (q (w 0x1fc197800b0062 0x20405a807106fa 0x7341f980bf00e2 0x14003800108d2) (w 0x1fc001829e8013 0x42348009013a 0x177a001c005000e 0x2c235802b0086)))))) (q (q (q (w 0x115c234832f08be 0xa1c00184110002 0x3c00283f3000e 0x1c00184570536) (w 0x2340134001800a 0x56416e80108007 0xc0d4802304ca 0xb1a001c0010872)) (q (w 0x10e40068003006a 0x11c00080050c96 0x75c06481b88007 0x50413280b7002e) (w 0x40028439001a 0x14000864b05be 0x262001c00304ee 0x1421c80030702))) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720569 : (runProg 5 (evenMask 217) (s2720569,get4 s2720569 0) p2720569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h64 h80 h81 h92 h112 h116 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s2720569 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1796,(R Z3978 u124 124),(R (R u1 Z18 1) u5 5)⟩,⟨Z518,(R (R Z2167 u108 108) u122 122),Z518,Z518⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z2593 u116 116) u122 122),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1410,(R u127 (R u121 Z3038 121) 127),Z1410,Z1410⟩⟩,⟨⟨(R u65 Z71 65),(R Z1867 u116 116),Z4040,(R u65 Z71 65)⟩,⟨(R u80 Z592 80),(R u44 Z2233 44),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u85 Z1157 85),(R u120 Z2794 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1541,(R (R Z3207 u122 122) u128 128),Z1541,Z1541⟩⟩,⟨⟨Z186,(R u101 Z1936 101),(R Z4097 u124 124),Z186⟩,⟨(R u112 (R u80 Z819 80) 112),(R u112 Z2369 112),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u120 Z1226 120),(R u120 Z2888 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u127 Z1589 127),Z3564,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩,⟨⟨Z478,(R u120 Z2049 120),(R Z4130 u124 124),Z478⟩,⟨(R Z932 u81 81),(R u127 (R u112 Z2418 112) 127),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z2943 121),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z1726,(R Z3915 u124 124),Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1800,(R Z4021 u20 20),(R u65 Z25 65)⟩,⟨Z546,Z2196,Z546,Z546⟩,⟨(R u85 Z1066 85),(R Z2641 u116 116),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u85 Z1482 85),(R u127 (R u121 Z3132 121) 127),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1889 101),Z4055,(R u65 Z118 65)⟩,⟨(R Z665 u69 69),(R u44 Z2243 44),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1170 85),Z2799,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1545,(R (R u127 Z3259 127) u128 128),Z1545,Z1545⟩⟩,⟨⟨Z305,(R u101 Z1985 101),Z4104,Z305⟩,⟨(R u21 (R u1 Z836 1) 21),Z2373,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z1268 121),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u127 Z1599 127),Z3577,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨Z495,(R u120 (R u112 Z2057 112) 120),(R Z4151 u124 124),Z495⟩,⟨Z968,Z2426,Z968,Z968⟩,⟨Z1384,(R u57 Z2948 57),Z1384,Z1384⟩,⟨Z1752,Z3927,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1811,(R Z4026 u20 20),(R u1 Z43 1)⟩,⟨Z554,(R Z2220 u108 108),Z554,Z554⟩,⟨(R u85 Z1104 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1519,(R u127 (R u121 Z3144 121) 127),Z1519,Z1519⟩⟩,⟨⟨Z141,(R u101 Z1894 101),Z4067,Z141⟩,⟨(R u80 Z709 80),Z2348,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1213,(R u120 Z2838 120),Z1213,Z1213⟩,⟨Z1551,(R u127 Z3263 127),Z1551,Z1551⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1997 101),Z4116,(R u65 Z434 65)⟩,⟨Z921,Z2382,Z921,Z921⟩,⟨Z1288,(R u121 Z2935 121),Z1288,Z1288⟩,⟨(R u80 Z1635 80),Z3713,(R u80 Z1635 80),(R u80 Z1635 80)⟩⟩,⟨⟨Z501,(R u121 Z2100 121),Z501,Z501⟩,⟨(R Z985 u81 81),(R (R u112 (R Z2482 u108 108) 112) u128 128),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1391 u92 92),(R u57 Z2955 57),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1756,Z3935,Z1756,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1817,Z4035,(R u65 Z65 65)⟩,⟨Z560,(R u44 Z2226 44),Z560,Z560⟩,⟨(R u85 Z1111 85),(R u120 Z2790 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1533,Z3193,Z1533,Z1533⟩⟩,⟨⟨Z181,(R u101 (R Z1904 u69 69) 101),(R Z4076 u124 124),Z181⟩,⟨(R u80 Z756 80),Z2361,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1219,(R u120 Z2842 120),Z1219,Z1219⟩,⟨(R u127 Z1583 127),Z3345,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z459,(R u112 Z2042 112),Z4122,Z459⟩,⟨Z925,(R u127 (R u112 Z2414 112) 127),Z925,Z925⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2939 121),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3791,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z506,Z2142,Z506,Z506⟩,⟨(R Z1036 u92 92),Z2541,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1400,(R u57 Z3014 57),Z1400,Z1400⟩,⟨Z1763,Z3951,Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1797,(R Z4017 u20 20),(R u65 Z19 65)⟩,⟨Z531,(R Z2168 u122 122),Z531,Z531⟩,⟨(R u85 Z1060 85),Z2594,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1413,(R u121 Z3039 121),Z1413,Z1413⟩⟩,⟨⟨Z113,(R (R Z1868 u108 108) u116 116),(R Z4047 u124 124),Z113⟩,⟨(R u80 Z602 80),(R u44 Z2237 44),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u85 Z1166 85),(R u120 Z2795 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1542,(R (R Z3210 u122 122) u128 128),Z1542,Z1542⟩⟩,⟨⟨Z187,(R u101 Z1937 101),(R Z4098 u124 124),Z187⟩,⟨(R u112 (R u80 Z822 80) 112),(R u112 Z2370 112),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u120 Z1227 120),(R u120 Z2889 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u127 Z1592 127),Z3569,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z488,(R u120 (R u112 Z2051 112) 120),Z4131,Z488⟩,⟨(R Z934 u81 81),(R u127 Z2420 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1341,(R u121 Z2944 121),Z1341,Z1341⟩,⟨Z1749,(R Z3922 u20 20),Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1801,(R Z4022 u20 20),(R u65 Z27 65)⟩,⟨Z547,(R Z2217 u108 108),Z547,Z547⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2642 u116 116),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1496,(R u121 Z3137 121),Z1496,Z1496⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1890 101),(R Z4062 u124 124),(R u65 Z128 65)⟩,⟨(R Z666 u69 69),(R u101 Z2311 101),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1171 85),Z2804,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1546,(R (R u127 Z3260 127) u128 128),Z1546,Z1546⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1987 101),(R Z4111 u124 124),(R Z352 u69 69)⟩,⟨Z883,Z2374,Z883,Z883⟩,⟨(R u121 Z1271 121),(R (R u120 Z2909 120) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1600,Z3614,Z1600,Z1600⟩⟩,⟨⟨Z497,Z2064,(R Z4157 u124 124),Z497⟩,⟨Z969,(R u127 Z2427 127),Z969,Z969⟩,⟨(R Z1388 u92 92),(R u57 Z2951 57),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1753,Z3928,Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1813,(R Z4029 u20 20),(R u65 Z62 65)⟩,⟨Z556,(R Z2221 u108 108),Z556,Z556⟩,⟨(R u85 Z1106 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1527,(R u121 Z3150 121),Z1527,Z1527⟩⟩,⟨⟨Z175,(R u101 Z1895 101),Z4068,Z175⟩,⟨(R u80 Z751 80),(R u112 Z2356 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u120 Z1215 120),(R u120 Z2839 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1553,(R u64 Z3277 64),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1998 101),Z4117,(R u65 Z441 65)⟩,⟨Z922,(R u112 Z2409 112),Z922,Z922⟩,⟨Z1310,(R u121 Z2936 121),Z1310,Z1310⟩,⟨(R u80 Z1640 80),Z3722,(R u80 Z1640 80),(R u80 Z1640 80)⟩⟩,⟨⟨Z503,(R u121 Z2102 121),Z503,Z503⟩,⟨(R Z988 u81 81),(R u57 Z2490 57),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1392 u92 92),(R u57 Z2956 57),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z1758,(R Z3937 u124 124),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1818,Z4037,(R u65 Z67 65)⟩,⟨Z564,(R u44 Z2227 44),Z564,Z564⟩,⟨(R u85 Z1112 85),(R u120 Z2791 120),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1536,Z3204,Z1536,Z1536⟩⟩,⟨⟨Z182,(R u101 Z1932 101),Z4080,Z182⟩,⟨(R u112 (R u80 Z810 80) 112),(R u112 Z2366 112),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u120 Z1221 120),(R u127 Z2849 127),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1584,Z3437,Z1584,Z1584⟩⟩,⟨⟨Z465,(R u120 Z2043 120),Z4125,Z465⟩,⟨Z927,(R u112 Z2415 112),Z927,Z927⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 Z2940 121),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3830,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z507,Z2161,Z507,Z507⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R Z2588 u116 116) u122 122),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1401,(R u57 Z3015 57),Z1401,Z1401⟩,⟨Z1765,(R Z3958 u124 124),Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1798,(R Z4018 u20 20),(R u65 Z21 65)⟩,⟨Z541,(R (R Z2169 u108 108) u122 122),Z541,Z541⟩,⟨(R u85 Z1062 85),Z2615,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),(R u121 Z3040 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1869 u108 108) u116 116),Z4048,(R u65 Z116 65)⟩,⟨(R (R Z615 u92 92) u108 108),(R u44 Z2238 44),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u85 Z1168 85),Z2796,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1543,(R u127 Z3257 127),Z1543,Z1543⟩⟩,⟨⟨Z188,(R u101 Z1939 101),Z4100,Z188⟩,⟨(R u112 (R u80 Z823 80) 112),(R u112 Z2371 112),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R u57 Z1239 57),(R u120 Z2901 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u127 Z1595 127),Z3572,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨Z489,(R u120 (R u112 Z2054 112) 120),(R Z4145 u124 124),Z489⟩,⟨Z936,Z2421,Z936,Z936⟩,⟨Z1364,(R (R u121 Z2945 121) u122 122),Z1364,Z1364⟩,⟨Z1750,Z3923,Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1808,(R Z4023 u20 20),(R u65 Z32 65)⟩,⟨Z548,(R Z2218 u108 108),Z548,Z548⟩,⟨(R u21 Z1077 21),(R Z2644 u116 116),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1512,(R u121 Z3138 121),Z1512,Z1512⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1891 101),Z4063,(R u65 Z129 65)⟩,⟨(R Z668 u69 69),Z2325,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1180,Z2806,Z1180,Z1180⟩,⟨Z1547,(R (R u127 Z3261 127) u128 128),Z1547,Z1547⟩⟩,⟨⟨(R u80 Z396 80),(R u101 Z1995 101),Z4112,(R u80 Z396 80)⟩,⟨(R Z906 u20 20),Z2375,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u121 Z1274 121),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1606,Z3615,Z1606,Z1606⟩⟩,⟨⟨Z499,(R u121 Z2093 121),Z4159,Z499⟩,⟨Z970,(R u112 (R u80 Z2465 80) 112),Z970,Z970⟩,⟨(R Z1389 u92 92),(R u57 Z2952 57),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z1754,Z3929,Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1814,(R (R Z4031 u20 20) u124 124),(R u65 Z63 65)⟩,⟨Z558,Z2222,Z558,Z558⟩,⟨(R u85 Z1107 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1530,Z3158,Z1530,Z1530⟩⟩,⟨⟨Z176,(R u101 Z1896 101),Z4069,Z176⟩,⟨(R u80 Z752 80),(R u112 Z2358 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u120 Z1217 120),(R u127 (R u120 Z2840 120) 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1559,Z3317,Z1559,Z1559⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z2000 101),Z4119,(R u65 Z443 65)⟩,⟨Z923,(R u127 (R u112 Z2411 112) 127),Z923,Z923⟩,⟨Z1311,(R u121 Z2937 121),Z1311,Z1311⟩,⟨(R u80 Z1646 80),Z3763,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨Z504,(R u121 Z2106 121),Z504,Z504⟩,⟨Z1021,(R u121 Z2516 121),Z1021,Z1021⟩,⟨Z1395,(R u57 Z3002 57),Z1395,Z1395⟩,⟨Z1760,Z3938,Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1865 u108 108) u116 116),Z4038,(R u65 Z69 65)⟩,⟨Z565,(R u44 Z2231 44),Z565,Z565⟩,⟨Z1128,(R u120 Z2792 120),Z1128,Z1128⟩,⟨Z1537,(R (R Z3205 u122 122) u128 128),Z1537,Z1537⟩⟩,⟨⟨Z183,(R u101 Z1933 101),Z4082,Z183⟩,⟨(R u112 (R u80 Z813 80) 112),(R u112 Z2367 112),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u120 Z1223 120),(R u127 Z2850 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u127 Z1586 127),Z3488,(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨Z471,(R u120 (R u112 Z2045 112) 120),Z4126,Z471⟩,⟨Z929,(R u127 (R u112 Z2416 112) 127),Z929,Z929⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z2941 121),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3875,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z508,(R (R Z2164 u108 108) u122 122),Z508,Z508⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z2589 u116 116) u122 122),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1404,(R u127 (R u121 Z3036 121) 127),Z1404,Z1404⟩,⟨Z1773,Z3959,Z1773,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1799,(R Z4019 u20 20),(R u65 Z23 65)⟩,⟨Z542,Z2170,Z542,Z542⟩,⟨(R u85 Z1064 85),Z2639,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u85 Z1481 85),(R u121 Z3041 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1870 u108 108) u116 116),Z4054,(R u65 Z117 65)⟩,⟨Z660,(R u44 Z2239 44),Z660,Z660⟩,⟨(R u85 Z1169 85),Z2797,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1544,(R (R u127 Z3258 127) u128 128),Z1544,Z1544⟩⟩,⟨⟨Z189,(R u101 Z1941 101),Z4103,Z189⟩,⟨(R u80 Z824 80),Z2372,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u121 Z1265 121),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u127 Z1597 127),Z3574,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨Z492,(R u112 Z2055 112),Z4146,Z492⟩,⟨Z967,(R u127 Z2425 127),Z967,Z967⟩,⟨Z1379,(R u57 Z2947 57),Z1379,Z1379⟩,⟨Z1751,Z3925,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1809,(R Z4024 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z551,(R Z2219 u108 108),Z551,Z551⟩,⟨(R u85 Z1103 85),Z2650,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1513,(R u127 (R u121 Z3143 121) 127),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1892 101),Z4066,(R u65 Z130 65)⟩,⟨(R u80 Z700 80),Z2329,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1182,(R u127 (R u120 Z2837 120) 127),Z1182,Z1182⟩,⟨Z1550,(R (R u127 Z3262 127) u128 128),Z1550,Z1550⟩⟩,⟨⟨Z402,(R u101 Z1996 101),Z4114,Z402⟩,⟨Z920,Z2380,Z920,Z920⟩,⟨(R u121 Z1277 121),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1627 u16 16),Z3707,(R Z1627 u16 16),(R Z1627 u16 16)⟩⟩,⟨⟨Z500,(R u121 Z2096 121),(R Z4165 u124 124),Z500⟩,⟨Z971,(R u112 (R u80 Z2470 80) 112),Z971,Z971⟩,⟨(R Z1390 u92 92),(R u57 Z2953 57),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z1755,Z3930,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1815,(R Z4032 u20 20),(R u65 Z64 65)⟩,⟨Z559,(R u44 Z2225 44),Z559,Z559⟩,⟨(R u85 Z1109 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1532,Z3192,Z1532,Z1532⟩⟩,⟨⟨Z177,(R u101 Z1898 101),Z4074,Z177⟩,⟨(R u80 Z753 80),(R u112 Z2359 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u120 Z1218 120),(R u127 (R u120 Z2841 120) 127),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1580,Z3318,Z1580,Z1580⟩⟩,⟨⟨Z455,Z2009,(R Z4121 u124 124),Z455⟩,⟨Z924,(R u112 Z2413 112),Z924,Z924⟩,⟨Z1331,(R u121 Z2938 121),Z1331,Z1331⟩,⟨(R (R Z1654 u92 92) u128 128),Z3784,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨Z505,Z2117,Z505,Z505⟩,⟨Z1027,(R Z2537 u81 81),Z1027,Z1027⟩,⟨Z1397,(R u57 Z3013 57),Z1397,Z1397⟩,⟨Z1761,Z3950,Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1866 u108 108),Z4039,(R u65 Z70 65)⟩,⟨(R Z586 u16 16),(R u44 Z2232 44),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u85 Z1156 85),(R u120 Z2793 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1539,(R (R Z3206 u122 122) u128 128),Z1539,Z1539⟩⟩,⟨⟨Z184,(R u101 Z1934 101),Z4084,Z184⟩,⟨(R u112 (R u80 Z816 80) 112),(R u112 Z2368 112),(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨(R u120 Z1224 120),(R u127 Z2852 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u127 Z1588 127),Z3563,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨Z475,(R u112 Z2048 112),Z4128,Z475⟩,⟨(R Z930 u81 81),(R u112 Z2417 112),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1339 u122 122),(R u121 Z2942 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3881,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z511,(R (R Z2166 u108 108) u122 122),Z511,Z511⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z2591 u116 116) u122 122),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1407,(R u127 (R u121 Z3037 121) 127),Z1407,Z1407⟩,⟨Z1774,Z3970,Z1774,Z1774⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720569 ok2720569)
