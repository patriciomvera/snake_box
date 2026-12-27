import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (lf 548869) (lf 66524816023605) (lf 59930162520101) (lf 1597592)) (node (lf 84672462880915) (lf 680003) (lf 1007667) (lf 1925288)) (node (lf 10478164998020038606868) (lf 1794243) (lf 3514795) (lf 15772221512)) (node (lf 1925307) (lf 14564384981) (lf 3408215) (lf 1925307))) (node (node (lf 11074084997) (lf 68723570810909) (lf 15973802182) (lf 105563585773596)) (node (lf 99516071190661) (lf 125908377215173) (lf 8523817079) (lf 138550545711156)) (node (lf 1581213) (lf 5436465223) (lf 3490079) (lf 139652339056726)) (node (lf 11879702695) (lf 8255152219) (lf 3424613) (lf 11879702695))) (node (node (lf 13355901063) (lf 35738356211743) (lf 68726792429645) (lf 13087522846)) (node (lf 118207768879251) (lf 118211393167559) (lf 8523833435) (lf 109964048269376)) (node (lf 125905692598437) (lf 1712329) (lf 3408183) (lf 17046683755)) (node (lf 3691421747) (lf 16980353237) (lf 3252619) (lf 3691421747))) (node (node (lf 24740957921293) (lf 140200551833775) (lf 17114718383) (lf 15435874339)) (node (lf 10268876937) (lf 7969930299079227113608) (lf 8523849849) (lf 15301640259)) (node (lf 1035923583082487942) (lf 990910679573102740) (lf 3457353) (lf 1035923583082487942)) (node (lf 31339772796967) (lf 17114587343) (lf 10201726992) (lf 31339772796967)))) (node (node (node (lf 1597573) (lf 12819341499) (lf 13134568226422340206628) (lf 15302066276)) (node (lf 46732801122323) (lf 1613893) (lf 13651140118577370775602) (lf 100067638165556)) (node (lf 1302559) (lf 6241787981) (lf 3211529) (lf 117661971955796)) (node (lf 4094009381) (lf 14564384921) (lf 3539287) (lf 4094009381))) (node (node (lf 13221798021) (lf 139100906021045) (lf 130857387475110) (lf 117658213859356)) (node (lf 117110136283269) (lf 8412670172896167502018) (lf 8523800679) (lf 13087719478)) (node (lf 864778000343957648) (lf 7449862223) (lf 3326245) (lf 136354743648356)) (node (lf 16040583343) (lf 1810525) (lf 3457383) (lf 16040583343))) (node (node (lf 40133315338245) (lf 34638576148511) (lf 15906676941) (lf 10604077086)) (node (lf 118207768879239) (lf 118210990497927) (lf 8389615677) (lf 126456722931776)) (node (lf 810742502202318980) (lf 5704933395) (lf 3309881) (lf 139654889193596)) (node (lf 3691405331) (lf 9298154428528259072156) (lf 3506553) (lf 3691405331))) (node (node (lf 25840603766799) (lf 9371810785588751483038) (lf 16040960177) (lf 17046683683)) (node (lf 32437673631771) (lf 972891882211803272) (lf 211114689265728) (lf 1925187)) (node (lf 97318121824393) (lf 12618104422856248672278) (lf 3244363) (lf 97318121824393)) (node (lf 93696104730989123407855638) (lf 140202699579599) (lf 109960827043856) (lf 93696104730989123407855638)))) (node (node (node (lf 106662426886276) (lf 1548349) (lf 129757741613220) (lf 16644243576)) (node (lf 46732801122309) (lf 46734143692805) (lf 2039989) (lf 109963242962996)) (node (lf 10551960982613777367054) (lf 14027432133) (lf 3522835) (lf 136353669906516)) (node (lf 15906250925) (lf 16711885013) (lf 3342685) (lf 15906250925))) (node (node (lf 2617434119) (lf 139101174472877) (lf 66527500738633) (lf 136349911810076)) (node (lf 1237015) (lf 1630279) (lf 7986798647) (lf 125356540198966)) (node (lf 811043) (lf 1712209) (lf 3244331) (lf 15772467302)) (node (lf 106114751783081) (lf 51132995575837) (lf 3309933) (lf 106114751783081))) (node (node (lf 110512261111943) (lf 140200686117051) (lf 15906480301) (lf 1376291)) (node (lf 6715326495144419672198) (lf 8486430125394151096454) (lf 139104060407996) (lf 138551351017536)) (node (lf 56628540137479) (lf 51132995510293) (lf 3522881) (lf 56628540137479)) (node (lf 11363464596172608782372) (lf 52232641437727) (lf 3309947) (lf 11363464596172608782372))) (node (node (lf 1204243) (lf 11806208975238779568176) (lf 130857723101360) (lf 1376323)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 3227907) (lf 16913031292)) (node (lf 92919873962120) (lf 122610110881991) (lf 3391821) (lf 92919873962120)) (node (lf 104465886920854) (lf 1827033) (lf 10470227996) (lf 104465886920854)))) (node (node (node (lf 4630683653) (lf 35738221977629) (lf 108203214782563847118798886) (lf 10469269532)) (node (lf 99516339626131) (lf 97926681079912863791333380) (lf 1876181) (lf 126455917625396)) (node (lf 1302681) (lf 15906611405) (lf 3440925) (lf 126458199326806)) (node (lf 12684992653) (lf 14564270233) (lf 3514795) (lf 12684992653))) (node (node (lf 10134560903) (lf 9298010295745849426076) (lf 1007723) (lf 98966650126366)) (node (lf 47832447049751) (lf 47833655336967) (lf 1693419988264484920) (lf 138550679928886)) (node (lf 10773132750418740527108) (lf 1712335) (lf 3473717) (lf 16643981419)) (node (lf 11879686313) (lf 14832853205) (lf 3285391) (lf 11879686313))) (node (node (lf 92919001391241) (lf 140200686117039) (lf 17114718439) (lf 13422362659)) (node (lf 10268893333) (lf 12101532526851584983048) (lf 17114710206) (lf 14227767363)) (node (lf 100616656707719) (lf 1531270608053633044) (lf 3260741) (lf 100616656707719)) (node (lf 11363464596172608667668) (lf 17114587355) (lf 3383707) (lf 11363464596172608667668))) (node (node (lf 82814444134824463330082835) (lf 106115624304816) (lf 974947) (lf 14362673238)) (node (lf 981886983952629915) (lf 1925325) (lf 3326211) (lf 117661166649416)) (node (lf 1433773) (lf 999917878962077846) (lf 3473749) (lf 1433773)) (node (lf 104465886920854) (lf 122060556402896) (lf 12080840756) (lf 104465886920854))))) (node (node (node (node (lf 9518817198302440767492) (lf 1405158271937331252) (lf 55531981545509) (lf 13423018056)) (node (lf 1220629) (lf 811075) (lf 811091) (lf 16644374648)) (node (lf 10478164998020038557708) (lf 1053962173398220994) (lf 3547567) (lf 136352864600136)) (node (lf 128655344124076) (lf 119311441764553) (lf 3424599) (lf 128655344124076))) (node (node (lf 13221568645) (lf 106115557187765) (lf 15973802150) (lf 10469531676)) (node (lf 117108257235077) (lf 117111478853765) (lf 8121147495) (lf 139650057355316)) (node (lf 1253521) (lf 7449747535) (lf 3522847) (lf 126459138850916)) (node (lf 12819243183) (lf 14832853147) (lf 3457381) (lf 12819243183))) (node (node (lf 13356032135) (lf 69823350956087) (lf 68726792429613) (lf 116558836432926)) (node (lf 100615985504407) (lf 127007486189767) (lf 114248139091603012690067514) (lf 116561118134336)) (node (lf 99517145063557) (lf 1712273) (lf 3473719) (lf 17047576702)) (node (lf 3959857203) (lf 16980353229) (lf 3375481) (lf 3959857203))) (node (node (lf 42333143965709) (lf 140200551833759) (lf 140203773452495) (lf 1925155)) (node (lf 14563877013) (lf 936859236700815496) (lf 8523849793) (lf 15302418532)) (node (lf 1035927981531652230) (lf 1761367) (lf 3490121) (lf 1035927981531652230)) (node (lf 31339772698647) (lf 17114587295) (lf 11275468816) (lf 31339772698647)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 13134550210374361710628) (lf 15436284006)) (node (lf 29139004465157) (lf 46734412161093) (lf 2072825) (lf 105565196386356)) (node (lf 52228882915351) (lf 7315529805) (lf 3522833) (lf 125358553464916)) (node (lf 7315234853) (lf 119311441666201) (lf 3178845) (lf 7315234853))) (node (node (lf 7231862348606289805445) (lf 139100906021021) (lf 66527500755045) (lf 125354795368476)) (node (lf 6641530511650192507012) (lf 7822338331541218279556) (lf 8523800663) (lf 109963377180726)) (node (lf 303139) (lf 14027448519) (lf 3211559) (lf 138553766936676)) (node (lf 1450033) (lf 68725718605909) (lf 3506535) (lf 1450033))) (node (node (lf 1188989884648439812) (lf 34638307647519) (lf 15906676909) (lf 136350046027806)) (node (lf 118209782161559) (lf 127007083520135) (lf 68727732019293) (lf 12885778496)) (node (lf 1026919682631049348) (lf 6107619411) (lf 3350935) (lf 1026919682631049348)) (node (lf 1482805) (lf 1826911) (lf 3539321) (lf 1482805))) (node (node (lf 43432789811215) (lf 9371806279240076607646) (lf 15906513073) (lf 12080971828)) (node (lf 50029859676187) (lf 647245) (lf 3162371) (lf 16643981379)) (node (lf 792726454291169416) (lf 12618104419007622332438) (lf 3260747) (lf 792726454291169416)) (node (lf 93696104703966975552176150) (lf 140202699514015) (lf 125353990062096) (lf 93696104703966975552176150)))) (node (node (node (lf 1089541) (lf 35738222026805) (lf 1892455) (lf 16912679036)) (node (lf 10182836931262867980292) (lf 55530236715013) (lf 2072805) (lf 116560312827956)) (node (lf 10671579287) (lf 15906513101) (lf 3178773) (lf 138552693194836)) (node (lf 12684992677) (lf 14564368537) (lf 3211615) (lf 12684992677))) (node (node (lf 4764917767) (lf 103915996946589) (lf 893035) (lf 138548935098396)) (node (lf 47830836371475) (lf 47834058006599) (lf 7986667575) (lf 126456051843126)) (node (lf 1351717) (lf 44535388905489) (lf 3309867) (lf 136354877866086)) (node (lf 11879702697) (lf 68725718556701) (lf 3342701) (lf 11879702697))) (node (node (lf 92919001325701) (lf 106115691372719) (lf 9298226494919463764140) (lf 12080021539)) (node (lf 7895918115861830975622) (lf 8486466157489704943750) (lf 2089087) (lf 139650862661696)) (node (lf 10846928735012479320070) (lf 1531274456545771588) (lf 3547567) (lf 10846928735012479320070)) (node (lf 11363464596172608782356) (lf 69825364418591) (lf 3342715) (lf 11363464596172608782356))) (node (node (lf 1543675923) (lf 12953575613) (lf 130857723101360) (lf 1597608)) (node (lf 120407194820755) (lf 1695949) (lf 3252619) (lf 17046683715)) (node (lf 96768366002312) (lf 119311441649815) (lf 3375445) (lf 96768366002312)) (node (lf 12752183462) (lf 1827025) (lf 10604445726) (lf 12752183462)))) (node (node (node (lf 4630814725) (lf 68723839311925) (lf 108203214755541699262988326) (lf 11275567132)) (node (lf 117108525670547) (lf 117111747322053) (lf 1876149) (lf 12080472116)) (node (lf 1581215) (lf 15906480269) (lf 3490077) (lf 15772336214)) (node (lf 15906349229) (lf 16711884953) (lf 3342691) (lf 15906349229))) (node (node (lf 11208302727) (lf 1564735) (lf 1941739) (lf 100066161770526)) (node (lf 47832446984199) (lf 56630687948871) (lf 2040024) (lf 139650191573046)) (node (lf 10773348923200854310916) (lf 14027432137) (lf 3506485) (lf 16644923512)) (node (lf 12953460909) (lf 16980353243) (lf 3482023) (lf 12953460909))) (node (node (lf 110512261243017) (lf 140200686117023) (lf 16040911055) (lf 14227767331)) (node (lf 84122774184073) (lf 12101532530700077006856) (lf 17114579134) (lf 14228676692)) (node (lf 127005875314855) (lf 12544200348022960848916) (lf 3227975) (lf 127005875314855)) (node (lf 12148056213) (lf 14967038159) (lf 3178881) (lf 12148056213))) (node (node (lf 10134659219) (lf 1597507) (lf 974931) (lf 15302197348)) (node (lf 1286173) (lf 1695939) (lf 3350935) (lf 125357748158536)) (node (lf 1532077) (lf 122060287959190) (lf 3490133) (lf 1532077)) (node (lf 35737953558581) (lf 6913040483) (lf 12215058486) (lf 35737953558581))))) (node (node (node (node (lf 1106053) (lf 8254890043) (lf 57731139018789) (lf 14228324436)) (node (lf 29139004465171) (lf 1614019) (lf 811059) (lf 16912810108)) (node (lf 10537361557) (lf 1679437) (lf 3383707) (lf 138551887888456)) (node (lf 1417261) (lf 14564384969) (lf 3473751) (lf 1417261))) (node (node (lf 11074117765) (lf 139101174472891) (lf 130857387475110) (lf 109961632350236)) (node (lf 99516339626117) (lf 125907571875973) (lf 8121147479) (lf 105565330604086)) (node (lf 1581209) (lf 6375989319) (lf 3178789) (lf 15301697636)) (node (lf 12819226791) (lf 14967070875) (lf 3359079) (lf 12819226791))) (node (node (lf 1122313) (lf 35738356146207) (lf 13429788191944845393964) (lf 125354929586206)) (node (lf 118208171548823) (lf 113812943986823) (lf 2072701) (lf 117660629778496)) (node (lf 125906229469349) (lf 5839167571) (lf 3506487) (lf 138555109113976)) (node (lf 3557187603) (lf 14832738461) (lf 3408249) (lf 3557187603))) (node (node (lf 918828892453732493) (lf 140200551768223) (lf 9372022478413690945710) (lf 16643981347)) (node (lf 972861642219094152) (lf 972888033719779464) (lf 8523817025) (lf 15435874371)) (node (lf 97318121824421) (lf 12618104422856248672326) (lf 3162443) (lf 97318121824421)) (node (lf 93694038668630720082395158) (lf 140202699612375) (lf 98965710602256) (lf 93694038668630720082395158)))) (node (node (node (lf 1597575) (lf 12819325083) (lf 13134568224772871192612) (lf 1245291)) (node (lf 46731190509573) (lf 55530505183301) (lf 2040037) (lf 12080144436)) (node (lf 10551816850382935736334) (lf 6241755205) (lf 3358995) (lf 126458065109076)) (node (lf 11879686309) (lf 136903762043033) (lf 3244381) (lf 11879686309))) (node (node (lf 1105927) (lf 106115557138605) (lf 57731273498697) (lf 126454307012636)) (node (lf 7822122132367603810436) (lf 8412634141899923931268) (lf 8523800631) (lf 116560447045686)) (node (lf 319523) (lf 14966972615) (lf 3309863) (lf 139653278580836)) (node (lf 35737416622097) (lf 51133398294557) (lf 3539303) (lf 35737416622097))) (node (node (lf 92919001325703) (lf 69823216672799) (lf 16980484301) (lf 138549069316126)) (node (lf 118209782145171) (lf 127008023109831) (lf 8389501021) (lf 15772155968)) (node (lf 1368103) (lf 5839151123) (lf 3375425) (lf 1368103)) (node (lf 29140480991253) (lf 52232909938719) (lf 3187075) (lf 29140480991253))) (node (node (lf 10035389090457605750792) (lf 1581121) (lf 15973843152) (lf 12215189558)) (node (lf 10404369013426501156891) (lf 630851) (lf 3187075) (lf 16644595832)) (node (lf 96768366002340) (lf 12618104422856248573974) (lf 3293515) (lf 96768366002340)) (node (lf 93696104730989123407757334) (lf 9371950412022486253726) (lf 136349106503696) (lf 93696104730989123407757334)))) (node (node (node (lf 2483101701) (lf 33539064504349) (lf 56631493189671) (lf 17046896766)) (node (lf 99516071190675) (lf 55531042086981) (lf 2072789) (lf 117659824472116)) (node (lf 14966579355) (lf 14832738501) (lf 3277079) (lf 139652204838996)) (node (lf 11611185293) (lf 119311307448473) (lf 3318163) (lf 11611185293))) (node (node (lf 4765048839) (lf 139100905906333) (lf 909419) (lf 139648446742556)) (node (lf 47832446984211) (lf 56630151028807) (lf 2039929) (lf 12214689846)) (node (lf 55528894341157) (lf 14027448521) (lf 3375413) (lf 138553901154406)) (node (lf 12953460911) (lf 68725718491165) (lf 3162479) (lf 12953460911))) (node (node (lf 110511187370117) (lf 106115691372703) (lf 1957999) (lf 12214255651)) (node (lf 7896026205551489900690) (lf 1646665) (lf 140203773386943) (lf 13422362691)) (node (lf 10847144907794593103878) (lf 12544200348022960848916) (lf 3178821) (lf 10847144907794593103878)) (node (lf 11363446580124630417428) (lf 12913288357382577569822) (lf 3416479) (lf 11363446580124630417428))) (node (node (lf 1812111379) (lf 12953575601) (lf 15973613744) (lf 13423149128)) (node (lf 837756402579759250) (lf 1679555) (lf 3260675) (lf 17047249022)) (node (lf 96768365985928) (lf 122609976533143) (lf 3391829) (lf 96768365985928)) (node (lf 12752183446) (lf 1810641) (lf 1245219) (lf 12752183446)))) (node (node (node (lf 78582687194285503361908741) (lf 35738221912093) (lf 108203214782563847118569510) (lf 98966515908636)) (node (lf 117110136283283) (lf 125907840344261) (lf 1745077) (lf 15772057652)) (node (lf 12953297049) (lf 8707854109071898083468) (lf 3522845) (lf 136353804124246)) (node (lf 15906218125) (lf 9150562459341049888920) (lf 3375461) (lf 15906218125))) (node (node (lf 13355786375) (lf 35738356244511) (lf 1958123) (lf 105563719991326)) (node (lf 10256632915856606773254) (lf 56630687883271) (lf 8523849851) (lf 12885450816)) (node (lf 99517413531813) (lf 14027432137) (lf 3522869) (lf 16912449643)) (node (lf 12953460905) (lf 14832853149) (lf 3359091) (lf 12953460905))) (node (node (lf 7379382255801213173892) (lf 140200551866551) (lf 16040911023) (lf 14362001443)) (node (lf 10268893321) (lf 114912455598217) (lf 140203706269886) (lf 14362001475)) (node (lf 127004935774343) (lf 1531274456545656852) (lf 3375433) (lf 127004935774343)) (node (lf 103366241058964) (lf 17114587351) (lf 3211649) (lf 103366241058964))) (node (node (lf 10403094675) (lf 565315) (lf 974899) (lf 15436415078)) (node (lf 51129237069845) (lf 1794255) (lf 3391749) (lf 126457259802696)) (node (lf 1532079) (lf 118761685827734) (lf 3539285) (lf 1532079)) (node (lf 66524279136309) (lf 106993846205060452603936802) (lf 12886147136) (lf 66524279136309))))) (node (node (node (node (lf 1204357) (lf 4228341787) (lf 13134568226422340206660) (lf 14362542166)) (node (lf 46731190509587) (lf 1630403) (lf 679987) (lf 17047027838)) (node (lf 12684861595) (lf 5436448837) (lf 3457287) (lf 139651399532616)) (node (lf 3288703013) (lf 16711885015) (lf 3490135) (lf 3288703013))) (node (node (lf 13221666949) (lf 103916399665309) (lf 15503769766) (lf 116558702215196)) (node (lf 117108525670533) (lf 117111747289221) (lf 8121147447) (lf 12214362166)) (node (lf 1581201) (lf 5302181903) (lf 3309861) (lf 15772450916)) (node (lf 16040452263) (lf 122060556427418) (lf 3408231) (lf 16040452263))) (node (node (lf 40133315338247) (lf 69823350956063) (lf 16980484325) (lf 126454441230366)) (node (lf 100615582834823) (lf 127008023060679) (lf 8389615725) (lf 125357211287616)) (node (lf 125905424130181) (lf 6107603027) (lf 3522871) (lf 139654620758136)) (node (lf 3959873587) (lf 16980353181) (lf 3449251) (lf 3959873587))) (node (node (lf 17043571204103) (lf 7084410014100092207262) (lf 16040960209) (lf 16912449571)) (node (lf 17044376608787) (lf 972891882211819656) (lf 8389599297) (lf 15436636262)) (node (lf 92919941079177) (lf 12617996332616565440534) (lf 3195211) (lf 92919941079177)) (node (lf 93696104730989123407855654) (lf 140202699612319) (lf 105562780467216) (lf 93696104730989123407855654)))) (node (node (node (lf 1597587) (lf 104466222637210) (lf 13134568226422339960868) (lf 1925272)) (node (lf 46732801187861) (lf 55531042054213) (lf 2040021) (lf 13087703092)) (node (lf 10551960982613777399830) (lf 100344827939109294114897932) (lf 3490067) (lf 15772319828)) (node (lf 12685025453) (lf 14564368585) (lf 3277149) (lf 12685025453))) (node (node (lf 2617368583) (lf 106115557138589) (lf 66527500755017) (lf 10469859356)) (node (lf 7822230220957683957892) (lf 8412670172895966150788) (lf 7986798679) (lf 117659958689846)) (node (lf 417827) (lf 16040714439) (lf 3162411) (lf 15435915366)) (node (lf 35737416605713) (lf 68725718556749) (lf 3178861) (lf 35737416605713))) (node (node (lf 110511187370119) (lf 106115691405495) (lf 16980484269) (lf 139648580960286)) (node (lf 118209782145159) (lf 7896134315035445444742) (lf 14020088513050138345532) (lf 136352327729216)) (node (lf 56628540203047) (lf 1744981) (lf 3408193) (lf 56628540203047)) (node (lf 31339638464533) (lf 69825364418639) (lf 3219847) (lf 31339638464533))) (node (node (lf 11879456905) (lf 4362592313) (lf 15973843120) (lf 12886278208)) (node (lf 120407060603027) (lf 745551) (lf 3195139) (lf 16912449603)) (node (lf 792726454291169416) (lf 103367511432038389123694614) (lf 3342667) (lf 792726454291169416)) (node (lf 105015642742935) (lf 1827037) (lf 138548129792016) (lf 105015642742935)))) (node (node (node (lf 2483200005) (lf 35738221977645) (lf 108203214782563847118798918) (lf 86871887822876)) (node (lf 117108257235091) (lf 55531042021381) (lf 2072757) (lf 125356405981236)) (node (lf 1302685) (lf 15906480325) (lf 3326235) (lf 125358687682646)) (node (lf 15906218149) (lf 16711885001) (lf 3342687) (lf 15906218149))) (node (node (lf 79187223900077411688054791) (lf 7084401006900703232156) (lf 876643) (lf 11275583518)) (node (lf 47830836371463) (lf 56630687899719) (lf 8121032761) (lf 136351656640566)) (node (lf 55528894275589) (lf 14027448521) (lf 3391797) (lf 139653412798566)) (node (lf 106114751766697) (lf 12839492372788972978204) (lf 3211631) (lf 106114751766697))) (node (node (lf 110512261111941) (lf 140200686117047) (lf 13503584176538449985582) (lf 12885426211)) (node (lf 7896026205551489900678) (lf 12101532530700077023300) (lf 17114710238) (lf 13423370312)) (node (lf 100617059377319) (lf 1531274456545771540) (lf 3227973) (lf 100617059377319)) (node (lf 11363464594523139899412) (lf 14967070935) (lf 3441021) (lf 11363464594523139899412))) (node (node (lf 1812127763) (lf 12953559217) (lf 15839396016) (lf 14228455508)) (node (lf 981871590655615122) (lf 1794253) (lf 3293443) (lf 116561655005256)) (node (lf 10994736881380318609442) (lf 122060287959238) (lf 3424597) (lf 10994736881380318609442)) (node (lf 12282282134) (lf 1777873) (lf 1376408) (lf 12282282134)))) (node (node (node (lf 10000343173) (lf 33538661785629) (lf 131407143297191) (lf 100066027552796)) (node (lf 99516339658901) (lf 112713432342661) (lf 1135043460841767092) (lf 136351522422836)) (node (lf 1286297) (lf 1695823) (lf 3440927) (lf 138552827412566)) (node (lf 7449468967) (lf 6376104027) (lf 3391845) (lf 7449468967))) (node (node (lf 11208417415) (lf 35738356211759) (lf 1941613) (lf 10603749406)) (node (lf 100615582834835) (lf 98531217785703672605851654) (lf 8389615675) (lf 13087801408)) (node (lf 95119098552453) (lf 1712333) (lf 3359031) (lf 16913358972)) (node (lf 11879653521) (lf 14832804045) (lf 3391859) (lf 11879653521))) (node (node (lf 15944059559941) (lf 140200551866527) (lf 17114718415) (lf 15301640227)) (node (lf 14563877015) (lf 972891882211819716) (lf 140203706269886) (lf 14362894422)) (node (lf 127005875364007) (lf 121510330671253) (lf 3408201) (lf 127005875364007)) (node (lf 1499191) (lf 14967038111) (lf 3309953) (lf 1499191))) (node (node (lf 10403111059) (lf 581699) (lf 1007715) (lf 1376363)) (node (lf 51131384569883) (lf 1925327) (lf 3416479) (lf 13422649416)) (node (lf 1925295) (lf 122060220711062) (lf 3359063) (lf 1925295)) (node (lf 66524816023607) (lf 1876069) (lf 1245251) (lf 66524816023607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x772261c4390985 0xda2052c0a50286 0x9640c1474b868a 0x17542cf425184a2) (w 0xdb423d83668e9b 0xdb62ec857e86cf 0x7e229fc5d90a7d 0x60c13084d9034e)) (q (w 0x1d3e268822b046a 0x13ac27685250275 0x1f407a47518006 0x121c1b4407d820a) (w 0x7040f4410588fa 0xd5a3aac0b90ea7 0x2e41b54757868a 0x1d6e1a284b30eb3))) (q (q (w 0x1d761ed82c106f1 0x1d7e24884970e89 0x1d86368811b0c99 0x1c0a3b1c3fb082d) (w 0x180a3b2c39b0732 0x1d9e3b28611072e 0x1da62bf85d90ae5 0xd561a2836506aa)) (q (w 0x1a123b5c5d50a9d 0xfe23b6c677092a 0x1da41ac476f8682 0x1dce1a2877186ca) (w 0x141628285bd0911 0x1bda2dec1190c95 0x18f23bac3990726 0x16123bbc1250232)))) (q (q (q (w 0x14d23bcc5a90b76 0x1df60f3877b8a7e 0x15d23bfc26303e9 0x7f40ea47818baa) (w 0x9c43b585368f07 0x1e16163837c8ed7 0x14643c3c5c70aed 0xdea3c4c10306b6)) (q (w 0xe64360478b87be 0x1e3e1cc87068f1b 0x15323b9c4a50ee5 0x6dc0c147918a7e) (w 0x1c3c12887148f27 0x1e5e14d83608f2b 0x1a823c1c1c10f05 0x140428d47998916))) (q (q (w 0x122c24a87108a03 0x125c24a86928a37 0x14cc2ca856c8f37 0x1a7a3cec17705e2) (w 0x7da3cfc4970916 0x6f413c47a182b2 0x1e9616480108f47 0x1e0a3d3c13d03b9)) (q (w 0x70425381fd0efa 0x1ea602181708efb 0x1d1a3d5c15903e1 0xc4417347ad8956) (w 0x6340c147af85ca 0x14de2ea85368f63 0x1342376c6ed0021 0x166429d47b3889a))))) (q (q (q (q (w 0x16ec2bc457b8af6 0x102c1ac87b58b46 0x1ee60ab81f08f6f 0x1a2a3ddc25d0305) (w 0xa1c3d247bd824a 0x1efe09286c48f4b 0x13423e0c1bd02e9 0x1e042e247c3887e)) (q (w 0x17642d247c586b2 0xfe23e4c59d0f8f 0x121c1ac47cb8786 0x14ce29981768f9b) (w 0x11b23e7c32f08c9 0x56c0fb47d1862e 0x3be07783a68fa7 0x1f5622781b908ed))) (q (q (w 0x11ba320c6410021 0x5ca3ebc175032e 0x90c0f347d9837a 0xdbc28185888fb7) (w 0x121c0e9436f8a8e 0x1f7e2e385828fbb 0x14c43f0c5c109e1 0x1f842b447e38006)) (q (w 0x7423f0c2f10006 0x17042b447e58382 0x15d42ea855e8fcf 0x1fae0e081e68fd3) (w 0x8ae11582350305 0x101a27cc4fb09f1 0x15d42cf83530906 0x16642c344fb89fe)))) (q (q (q (w 0x1b022c3c54509ff 0xd922cfc6c7051e 0x11b23f6c3450966 0x135a3f7c4750322) (w 0x1d521b8c4bb06e2 0x1fbc22947558966 0x16642b147f188da 0x1fce14783528ac7)) (q (w 0xa2ebc7870bad 0x9e2278c4f309e2 0x18920d2c1a50342 0x11b2279c62b051e) (w 0xa3c34b47878662 0xa3c35547f58d22 0x140c2a347f78d62 0x140e281853c8a8f))) (q (q (w 0x5da29ec7e302ed 0x15a417845318a62 0x88e11181828ad3 0x89e11982270305) (w 0x15823f1c6cd0c42 0x13ac00145618b76 0x56c33744eb89da 0x12cc12081ec89db)) (q (w 0x7b423e81e48ff3 0x7b6243836a83cb 0x1572276c4ed0d49 0x2c41b547fb8bb2) (w 0x88e11682228ffb 0x74a3ffc39b0975 0xe5c167477b8ef6 0x12ec1b884d7065a)))))) (q (q (q (q (q (w 0xdc620f8043050e 0x18521cbc3970975 0x16721b8c7ff06e2 0xc4c23748018bb2) (w 0x120c20b431388ea 0xecc1ab480386d6 0x3a4075879c900b 0xe141a082e0900f)) (q (w 0x5e40bd82689013 0x1c00280d284d3 0xb6e3f482da9017 0xdda3f4c3db06ed) (w 0x3341be480d87ae 0x20461ee84da901f 0x1da41ab481384ae 0xf8c26d48158e96))) (q (q (w 0x20662cf8358902f 0x107440dc77906d5 0x207e2ea85a6903b 0x2086020804303ed) (w 0x106a411c13303b9 0x1da41b548258906 0x12bc15b8757104f 0x175c2674757868a)) (q (w 0x16822ebc35b099f 0x1ed420345a18b8e 0x16a62dd85a88f6b 0xd6240fc81f0ae9) (w 0x20a616a83450fea 0x14f2415c069100d 0x3a4073806700d2 0xd4a034c10f0222)))) (q (q (q (w 0x2c40fb40e98ae6 0xd4c266840e8a7b 0x168a2cec5730b3a 0x20941b545a38b76) (w 0x20b61b685c2904b 0x95c0f9482f86ce 0x7c01081dc9063 0x102c400857e9067)) (q (w 0xfec15b828f06d6 0x1ec60d187b09003 0x11d241ac03d084d 0x13e400148378682) (w 0x40c030880689f3 0xadc20e40618202 0xd940858100900f 0x17542e385810a32))) (q (q (w 0x1eea085c5750aee 0x115426c451984c2 0xd4c07e810e8aeb 0x171c2b9851f06b2) (w 0xda42bf85830bb2 0x7ca2bbc345051e 0x98426c81a7834e 0x160e1fd84188aff)) (q (w 0xdea2e3c2cb05cd 0x154c2a847bb87ba 0x20e628c81f48aa3 0xadc41dc3fb0835) (w 0x95c0fa483d895e 0x21061a082e6907f 0x35606b800b01a9 0x35e2d287fb05b1))))) (q (q (q (q (w 0x2b600580050159 0x89611882250305 0x8e22d2c08f1009 0x205211cc17902fa) (w 0xa2416f47fb868a 0x148e2a98522902b 0x21023d6c4a50f59 0x1f9c2ab42cb8596)) (q (w 0x1dfa2abc29905e2 0x2e435c477f8186 0xa3c39547e78c9a 0x10f423248438e0a) (w 0xb4e14382d288cb 0xb3a168c28705a1 0xa1415442cf850e 0xabe14282ae8553))) (q (q (w 0xab2155c2850555 0xe143ae42ad850a 0x114e21d84528ebb 0x11123e7c43d0f9d) (w 0x4b40a944458866 0x556096815482a7 0xafa14cc27d0531 0x4ac09c42bf84fe)) (q (w 0x115e21a84568273 0x4ea1fec43707f9 0x10b441e413b8256 0x1f6e25687da907b) (w 0x1f5a3fcc0b90ff1 0x12bc40e47d78372 0x20062578800903b 0xa3a8c12b0ea1)))) (q (q (q (w 0x13bc00144f789ee 0xe27a800289df 0xda00ec4fd0039 0x143403c40378a0e) (w 0x13f6287807889eb 0x5da03cc51100f1 0x159417841778a5e 0x14362b382f08a0f)) (q (w 0xbc2287c56b05e1 0x15bc17845118ada 0xc3e2b8830e85e3 0x12221fec59b07f9) (w 0x174c26144898b7e 0x130e2e884c28a5f 0x7227ac5d909e9 0x1754187401d8baa))) (q (q (w 0x12262ea8488861f 0x148201bc5bb006d 0x166427e45218b32 0x14762a9851c89fb) (w 0x1e2285c5530a15 0x17342da40798aa6 0x5de2e681768aa7 0x13ba283c5cd0a0d)) (q (w 0x173c28644ef8b9e 0x156e2e0855a8a1b 0xa2acc5b90ab1 0x16e428740038b72) (w 0x13de2ca84f68a1f 0x14a2288c5950a21 0x152c28b45298a96 0xbee17d80108a2f))))))) (q (q (q (q (q (q (w 0x42142c2850021 0xa1c008427b84f6 0xbd617a8010850f 0x42180c3010021) (w 0x1b8c008454b8ce6 0x159e36b80108acb 0x422b5c6db0021 0x1bc4008456d8d7e)) (q (w 0x15c637a80108adf 0x422cac6df0021 0x1b9c00845998d52 0x16d630080108b37) (w 0xc0a008c68f0021 0x24181400f801e 0x3600683028013 0x2002181c13107f9))) (q (q (w 0x2fc2b643fd885a 0x1e4413845b9818e 0xb2a2ddc2410eaa 0x86c319404f809e) (w 0xa8417445bf8432 0x3c37642a18682 0x170639d8009001a 0x17361a082a505d1)) (q (w 0x173e06380bf0509 0x174606380bf0dd9 0x174e12080b903d1 0x7a22eac15b084d) (w 0x42c3ab45d98a8e 0xd1404782210b4a 0x32085c3b3056e 0x1d52300c3d907c2)))) (q (q (q (w 0x12e2339c24d03fa 0x1a3e100808f0f8a 0x1aa60ff82010d11 0x1afe34882b70d31) (w 0x99a36bc45908dd 0x1b6e26b84db0352 0x12e427382010d41 0x18c199830e8dbf)) (q (w 0xa3622083b5051a 0xc3e1e883cd0a21 0xcce396828f0e0d 0xed612382410d75) (w 0x1b8e38384310e59 0x1b9e27384e50e91 0xfe2378c4a50e95 0x1e461f086f58672))) (q (q (w 0x1f1639584310e09 0x200614b805f0f11 0x13d60e280e709e9 0x5c40f9825d0f61) (w 0x42a422c15b02e6 0x20ac088410b895e 0x1ae088806b021e 0x16ee10c81fb0b75)) (q (w 0x1dee0e0877b0ea9 0x42415c24103f6 0x108a423c0c7017e 0x212e22c884982b6) (w 0x1f861a483470fc1 0x14dc3c087cd03a5 0x213e1e584d6909b 0x7240f4485188aa))))) (q (q (q (q (w 0x34007856c8393 0x342b848538012 0x197a42ac7430012 0x215e09581310812) (w 0x2166140827d06a5 0x10cc28385af0889 0x16be16383768867 0x136a42dc45909ad)) (q (w 0xa5427d485d84ae 0xcc20d44418882 0xd7414a87e090bf 0x105a3f0c85906ae) (w 0xc442f48618652 0x217e22c84748063 0x1cf2431c3fb080d 0xb1c210473d892e))) (q (q (w 0xfec018486588b2 0x128c41d48678946 0x21a601482849077 0x24007800d0ac9) (w 0x21ae25185828acb 0x214a054c0a90add 0xc2c27d48538d9a 0x117c26b4307860e)) (q (w 0x13ee0a681f88617 0x108a436c00f050d 0x57c211486f88b2 0x342ca415f88ba) (w 0x165638d800f0012 0xdf2438c25304f1 0xb82439c2c9019e 0x146426d48758536)))) (q (q (q (w 0x21e61a3835290ef 0x136243dc25109b5 0xc4a43ec1bb04a2 0x21fe22c887d08b2) (w 0xb9a1c1c3830b5d 0x3c42a45af858e 0x6d40c148558e86 0x135c3a141b58376)) (q (w 0x1d342034881887a 0xb04164886c9107 0x221614f82e890db 0x221e3d782af05c9) (w 0x2226173802305bd 0xb82445c2af05bd 0x117c3f8488d8072 0x218615a8860911f))) (q (q (w 0x5ba448c8590db1 0x53c0f3416f8266 0x105a0f3c4b1047e 0x115a11fc3230642) (w 0x55c0f943238b6e 0x16de1f283768963 0x134c21083710845 0xc28a80bc86e3)) (q (w 0x225619682d29127 0x1a1244bc4e10d0d 0x1394343489989ce 0x227627386829137) (w 0x80444fc1250cdd 0x125c335848b0d06 0x19bc3ff889c9143 0x22764508685024a)))))) (q (q (q (q (q (w 0x11fe23f84830bad 0x1a122ebc45910f9 0x3143c5487d89c2 0xec41a40c58712) (w 0x20d622484768f17 0xee0fb803b01c9 0x1bc2450c0cb06f5 0x10bc33e48a38172)) (q (w 0x155414c48a58cea 0xdb43a5455589d6 0xd640e7840a914f 0x69a0e7c7810e9a) (w 0x53441e41a78352 0x22ae01f81609153 0x1eda456c18b0865 0x125c34248af851e))) (q (q (w 0xdb43e388029163 0xe461c884ba9007 0x7c40b0c1a102c1 0x22d61a084769167) (w 0x12ea45bc48b0d05 0x1ed41ac48b9870e 0x227644e85f69177 0x22f61ed833507f1)) (q (w 0x1bca45fc53f0b85 0x3d410684db09c6 0x188a460c3a501f6 0x1af446088c3823e) (w 0x31424586ef024a 0xe1c1bd807f0bfe 0x23c41548c5874a 0x3bc07986230c7e)))) (q (q (q (w 0x2302079c3a3074a 0x49435e86230232 0x1bbc10d80f3023e 0x1af4248848b0d1a) (w 0x17fc24786d9024a 0x3ce46286dd0d4e 0x17fa460c3b310b1 0x15ec0e948c5824a)) (q (w 0x232623084dc918f 0xfe2465c4970ddd 0xd82466c341070a 0xdea053c0a70546) (w 0x7a436e80b10712 0x1b6a467c2410ba6 0x139431186f301e2 0x15043c08359011e))) (q (q (w 0x9f4140863f119e 0x70435e81ff094e 0x46435383a50bfe 0x125c36c868d0bfe) (w 0x3cc37586ef092a 0x9fc3ac46db918a 0x139c36d47598502 0x3cc37588c50d7a)) (q (w 0x1b6e161842081e7 0x139c37748cf88c6 0x234e27286f291a3 0x235624984310dc1) (w 0x3dc03f87bb11a5 0x3161c480c5023e 0x139c07bc8cb0d19 0x9040ff85470eaa))))) (q (q (q (q (w 0x234c2c4836a91a7 0x9fc08c863f0172 0x31436e84a70502 0x234e24a86ee818b) (w 0x1a9c35e80f30189 0x117c1f084dc818b 0x1d643b4885881e7 0x2413d48d7894e)) (q (w 0xf0436c427b801e 0x236e04781d291b3 0x3162ff81250189 0x53446ec1bd02d9) (w 0x170c3e3883b0ce2 0x129c13f842b0972 0x1143e048df8dc2 0x17242b182d90ce2))) (q (q (w 0x9f413f84310972 0x222444547c18dc2 0x238624986ee9117 0xdf22ecc5d90b11) (w 0x136a471c37b065a 0xcf4174420d841a 0x1d54259836e91cb 0x18fc36e82410172)) (q (w 0xa0413f83e307ba 0x1ffc375436f8796 0xdea062c5ff018a 0xdc2473c3770082) (w 0xe6c2ff48e988b2 0x7ec0e948eb8976 0x8640e948ed8382 0x23c608c863e91df)))) (q (q (q (w 0x23ce09284e50d79 0x1af247ac1c103a5 0x1d6c47848c5918a 0x9fc25c85c306da) (w 0x1b641c486dd094e 0x49435e81ff0726 0x238247bc6a70bfe 0x10c437088e189ce)) (q (w 0x1b5409286bd11ee 0x1af247bc5ff0732 0xf741fc48f989ce 0x1d6447885fe91f7) (w 0x102c09981708eb3 0x1b743ac85810e9a 0x19c442082c90086 0x9f416586e50856))) (q (q (w 0xfe2478c4a70506 0x232a47ec2d3065a 0x23fe0de86bd09ce 0x10fc20f816f0819) (w 0xa0c13e88b508ea 0x210447f88fd0682 0x16043a6836311e2 0x19c425383410eb2)) (q (w 0xc5c007886882df 0xfe445a83d702ea 0x210416086e911fe 0x5bc36e83410ce2) (w 0x23fc23b416f91e2 0xd0424e82af062e 0x126c370816f0046 0x5be33886a711ee)))))))) (q (q (q (q (q (q (q (w 0x19c4174805b0bfd 0x5be47b834102de 0x12e4206c1ff1189 0x49447c48f1894e) (w 0x111447ec5ff11f3 0x4e417685290b66 0x1d3420584070316 0x1b5421888f10b8a)) (q (w 0x424d86e102de 0x72c353828304fa 0x22441e088d08003 0x103425c85c50f02) (w 0x1b920b7c3a9094e 0x1f0436a88df0706 0x4cc36e816f0d7a 0xdb4448840b0eb2))) (q (q (w 0x17142e187810e9a 0x129c141827d0972 0xffc20683ef0752 0x5ec24b845282df) (w 0x1174111827904d6 0x11dc23a831908b2 0xfd4374811b037a 0x1bbc46b88d88317)) (q (w 0x18fc2d784e70dba 0x1af42ff811900b6 0x1b5437286710316 0xffc0b784310856) (w 0x41fa83a911ee 0x126c37040018d4e 0x3413d40018002 0x62e22c846c82df)))) (q (q (q (w 0x17320b7c6e902dd 0xf5c1d3426b80aa 0x16bc3ac86dc84f7 0x10ac33886e500b6) (w 0x129c24983410dc2 0xbb62ff88d50daa 0xe0e04788c30bfd 0xdb42e282ed0971)) (q (w 0xe0c1ac85730f02 0x7f4253827d0502 0x23dc00086d90d1a 0x231c1ac42ed8d4e) (w 0x103647e86ee8707 0xf641d342ed85da 0x16ce27088d28a53 0xbb406285290de6))) (q (q (w 0xfe41b788c4818b 0x1bcc3c8816f067e 0x7f447b80c50b66 0xbb435380010d1a) (w 0x41e0840c8003 0xf6c26b400185da 0x5be09286bc818b 0x1baa121c24303d1)) (q (w 0x11d2000c00111d6 0xb441bb42ed866e 0x10361a082e886df 0x1af2294c15b02e1) (w 0xea2d9c12511c2 0x1234375403b818e 0x73424445b38b66 0x18fe02d82e88b9b))))) (q (q (q (q (w 0x1b5433886a78682 0x1bac2d986e10862 0x23e437546718ffe 0xe243dd46e58ffe) (w 0x1b7437986e98196 0x1bac00084a50942 0x1a3c36c47598ffe 0xa0408f8623092a)) (q (w 0x1d643ff86eb04fa 0x1af433886e50dde 0x8040b74671824a 0xd6404788c282df) (w 0x9f414085c50f02 0x1bbe33883930db2 0x10c4377816f0971 0x1d6433883990daa))) (q (q (w 0x16cc37087ff0dd6 0x19c637288ca82df 0x3920b7c16f0d1a 0x1baa372c023004e) (w 0x49435e84e7091e 0x230407b46ef91a6 0x1e043118359011e 0x1b741b58581023e)) (q (w 0xa0413f80b10196 0x1bbc36c800104fa 0x13540fa40f78eb2 0x23cc23686f309ab) (w 0xc5418b831107f2 0xe6407b86e5055e 0x1ffc375816f0002 0x230a07bc5b30dde)))) (q (q (q (w 0x1a3409286bd0d1e 0x1b6413e82810ce2 0x1bac36a84310eb2 0x16cc07b86e10ffe) (w 0xf7426b40f78dde 0xa061f0830a82df 0xaba0a4c1950291 0x65616f8889062e)) (q (w 0x16ce1798339111d 0x34004800f0ad5 0x146426c456b8e1e 0x19c60d887928c47) (w 0xba4197803d05a5 0xd7c15746d585be 0x1164214435f804e 0x1b7624b868a8853))) (q (q (w 0x105c20d819f02a5 0x22404884f882a7 0x3400785b48dc3 0x9ea377c60f0012) (w 0xcec006427b8776 0x4140f44759866a 0x71400d88928f27 0xd440e981d90382)) (q (w 0x7ac01a836a8f83 0x172c2e1854706da 0x1444261488f8176 0xff61a283fc8987) (w 0xadc41e877906cd 0x1de60c7816a8a23 0x12c220dc81b0835 0x33c3d0481b84a6)))))) (q (q (q (q (q (w 0x224e27386649123 0x4ac460c28f0815 0x139c33348c38262 0x1ee612987b8918b) (w 0x124433284971189 0x56403f80d2918b 0x19a4432865c9197 0x1982432c4a1094a)) (q (w 0x4b415882c71076 0x234e092865691a3 0x125432d48d589ce 0x236622c84d891af) (w 0x237e32b81250be9 0x80446948c5918a 0x108c19782ce91c3 0xbb622f82ec91d7))) (q (q (w 0x1952478c13f02e9 0x57416748f383d6 0x237e10088de91ef 0x199247cc1fd0971) (w 0x47c30c48fd8ffe 0x17d446a88fc91ff 0x199c249865e91ab 0xf1c3e1885691fb)) (q (w 0x84404786190926 0x140c3a681d103aa 0x4bc25c85cb0b8a 0x194c46a86670256) (w 0x23843294619918a 0xe642064857918a 0x1964480c05b11c3 0xd6414488fd0862)))) (q (q (q (w 0x23fe04788fe91fb 0x194442b861911fa 0xd14462865311aa 0x17d230cc6650bea) (w 0x4ac09781d511fe 0x194c46f88c50ca6 0x18642be8503118a 0x2354333848b0cca)) (q (w 0x215e23082248c33 0x2354333861911ad 0x130626084888c33 0x19a425288e90cc9) (w 0x186425786610956 0x19a62bd83568c33 0x235630c88b90cb9 0x4ac09788ff03a9))) (q (q (w 0x231432984950cb6 0x199421888c291af 0x32c47948c391aa 0x4b43c288650162) (w 0x199430c865d025e 0x234440a412d91aa 0x4b4330842b0816 0x1974098812b0682)) (q (w 0x196446a86650c32 0x14fc3e385a31186 0x197c46b85350a72 0x4ae24a865b0926) (w 0x1f3c0c1805b0fad 0x56c0ab824f05a2 0x7dc0fa883f065a 0x2244065837b06fa))))) (q (q (q (q (w 0x80432886550cae 0x194c331812b03fa 0x199430c865d118a 0x3043c2412b91aa) (w 0x19741c4812a825b 0x113c268412b8c32 0x113419f8476825f 0x199c09585f48263)) (q (w 0x4ac46a88928257 0x17fa095c5f511a6 0xa0c18140f781ee 0xc0e18a835e8507) (w 0xa82096c38b0259 0xe6402742a1871e 0xd7e215883a809f 0x219a29cc42b10d5))) (q (q (w 0x129425c45f58856 0x9ae1cc826a8bff 0x174a27ac08509e9 0xe1445e45d38966) (w 0xbfe17f85b28c33 0x200a2d9c4a50ff5 0x12cc4474651895e 0x195604688008ca7)) (q (w 0x110217cc2f910fd 0xc241834441875e 0xb940138886860f 0xc262e68358804f) (w 0xadc20b885106c9 0x135a32bc5a70b02 0x1712231c46307c2 0x4dc0ea4659909a)))) (q (q (q (w 0xb6e16d83528cb7 0x7622aac12b0aa9 0xf1c310465d8af6 0xc5e18b84d08cbf) (w 0x198625284af0e65 0xfec331c2b7082d 0x159639385648ccb 0x199e1a0838f07f1)) (q (w 0x1ae43a4877f0c99 0x1405747278c26 0x164c1ea40af8016 0xadc1b545938a1a) (w 0x144c04947cf895e 0x17fa049c12b09d6 0x1aea289c6f1105a 0x1aba3ebc4a1094e))) (q (q (w 0x1c723fdc4a5094e 0x1fee3fd86b70966 0xde601c803d06f1 0x200612680b903c9) (w 0x182034c12b00d1 0x4ac27540618256 0xe095800289d7 0x13e2277c12b09dd)) (q (w 0x4ac27844f98256 0x13de09584f689e3 0x1aa299c12b0a65 0x4ac298406b8256) (w 0x5de09581768a63 0x1e723f0c12b0fc1 0x4ac3e0479d8256 0x4ae09586e08f83))))))) (q (q (q (q (q (q (w 0x14a402985d103ed 0x1d408746e182b6 0x4ac178407380e6 0x43e232847080eb) (w 0x12243f083a10985 0xfec45744718f02 0x113419e846c8987 0x200e27c82f08fc3)) (q (w 0x14140eb840108fd 0xd6c2be85730a06 0x17ec3aa85f286b7 0x96e11d825704b6) (w 0x184c1a0844708ed 0xc5418b447f89c2 0x205625388f8862f 0x5b2416c85709b1))) (q (q (w 0x1cda010c1730042 0x1d4241dc4a10946 0x7460e881d3002e 0x12841e782b306c9) (w 0x5e40be82368943 0x137e28c84de82fb 0x236a032c19d00c9 0xa2c401419d8432)) (q (w 0x28c1ca836090a3 0x7c17043958546 0x1a02170c2a306c2 0xd042364857837a) (w 0xafa432c43b087a 0x7da15fc5690ab6 0x1e041a9455b8196 0x7cc45581f490cf)))) (q (q (q (w 0x21fe05a836890d7 0x99a443c097050d 0x10f4424426787c6 0x1b3427288809093) (w 0x122c39f488190ae 0x10f41b8874309c6 0x1b3444083718e76 0x13941b8488190ae)) (q (w 0x1d0c13384d886e3 0x6040bf843d06e2 0x212444088570d9a 0x10f40b7417f8d02) (w 0xdb442783648303 0x1c3c1a2843d0b86 0x80424b869c84cf 0x125413384b886e3))) (q (q (w 0xadc1b881810e36 0x1c0421781810e36 0x139c3a1873f10ca 0x215c36684a309ca) (w 0x5c20bfc17f0e62 0xdba0c0c0530286 0x2ec412426791ce 0x98c40b4371857a)) (q (w 0x1a06158884084c7 0x183c0bf87ff0e75 0x10ec21e846e82ff 0x4cc0b6417f82fe) (w 0xd427c443b8812 0x3b610380ec887b 0x2102103c33105b5 0x5441b842db80b6))))) (q (q (q (q (w 0x143c2c783b68663 0x143e1a082e286e3 0x1b4a177c2ef076d 0x183e352863d04c6) (w 0x18aa1e7c3cf07a2 0x125c35c469d8242 0x18e413186a28d9b 0x4d40ec47018d12)) (q (w 0x125c3094135842e 0x17ca38dc5f90e1f 0x2cc398c5fb04c6 0x125c368473b816a) (w 0x1d0e1a082de8e7f 0x1a5a412c3d90ddd 0x200a424c6a10926 0x60a427c2910566))) (q (q (w 0x5fc0fa824f04a6 0xeb41d8880290af 0x7dc35c4865811a 0x1412447c4e71103) (w 0x1b42448c439086e 0x1082449c4e509c2 0xacc14c48ab88b2 0x162c2c785070ab2)) (q (w 0x188a14cc30d076e 0x5fc28c43b782fe 0x1ac441f86c68a0f 0x8f412285308a33) (w 0x14c60fb86a4847b 0x17f4360878d0e85 0xbae17582ee8ab3 0xd5c1ac830d0aa9)))) (q (q (q (w 0xe84102852e85df 0xe8608d85f2840b 0x1b442aac4930d8d 0x182408f862a8b17) (w 0xa2c15c884e8b1f 0xdac05b812a8c47 0xd14145862305e2 0x213e1e883cd0112)) (q (w 0x191a30bc1190c2d 0x124c2c748af90b6 0x22f609085f08b1f 0x1b1a012c0250291) (w 0x13e20a4c6b110ba 0x2d427e48c3838a 0x231608f862089fb 0x2f41b548d18bfa))) (q (q (w 0xbc428a832507a2 0x3dc1a2812b0006 0x1caa001c0890122 0x145635080bd8936) (w 0x722432c08710c9 0x5fc12841c9816a 0x60e0bf818284a3 0x8aa3a7c17f0e9d)) (q (w 0x5fc113422b82fe 0x88e0bf8222844f 0x1ec23f8c17f0fe1 0x5fc11247b182fe) (w 0x20e60bf8838844b 0x22422c17f1089 0x5fc006400982fe 0x3e0bf800e801b)))))) (q (q (q (q (q (w 0x21ea300c17f0c01 0x5fc0da487b82fe 0x175e0bf85d6836b 0x21da436c17f10d9) (w 0x5fc338487782fe 0x1d660bf87588ce3 0x20b226fc17f09bd 0x71c282417f82fe)) (q (w 0x4941d044bf897e 0x20b600480108743 0xd620d3c1a709bd 0x1cc430a44df90ca) (w 0x2400785988e63 0x23561cc876e91a7 0x166a46bc00f0add 0x166e004800f001a))) (q (q (w 0x17f246fc1190c9d 0xaf427848f38742 0x15a41b5808d010e 0x1e04220836d06ae) (w 0x12941a285c50b86 0xaf40a8881c8883 0x15a423a84f108aa 0x21c30182950682)) (q (w 0xd141ab87f306a6 0x39c03c481d81ee 0x15a4278808700f3 0xdac20382bd052a) (w 0x15cc2bc836d0b46 0x131c32a881d0afa 0xfec1a284810992 0x39e25280f70172)))) (q (q (q (w 0xd141ab808d1039 0xd0422a8474898f 0x1f3c0f086030b06 0x15cc1b687c70a0a) (w 0x11042ff80e7098e 0x3dc252834507f6 0x216c30540e78172 0x49c2f885e101ce)) (q (w 0x17ec30981bd0242 0x39e2fe85f710ba 0x39a0f0c15b0851 0x23cc1e683d10796) (w 0x21742fd40e78c2a 0x7040fe86528883 0x116433286c8898f 0x1ddc07344c988aa))) (q (q (w 0x1956263812a8ca7 0x39a3b4c7690f9d 0xa24353481d824a 0x1fcc1a986c10f1a) (w 0x39415887fc8d4f 0x1ff61cc805b1082 0x1b04264c4c909ad 0x15cc1b687c70ffa)) (q (w 0x19bc25283450d4e 0x103418183f891fb 0x56429843038682 0x57421445318d4a) (w 0x1d6c3ab82b10d92 0xc0c36085310172 0xd5c2b6857306da 0x28406c80e301c2))))) (q (q (q (q (w 0xd1447e8083012a 0x23120aec66f07fe 0xc0c3fe4429811e 0x1324360878d00b6) (w 0xd5c2b9836d0f8e 0x1b4c0ae868b0852 0x39c329881d0cde 0xf2c252834507fe)) (q (w 0x39c24d860881cf 0x46c42e863a82bb 0x14c60ab82228993 0x17e431dc08f1179) (w 0x34416465382ba 0x23e42204757801e 0x1e042e284a50bf2 0x57430a865306ae))) (q (q (w 0x57609283cb068a 0x11060a0844b0821 0x126c345808f11a1 0x194e0ae80e70d8e) (w 0x11dc02282070d81 0x112c1448175116a 0x21dc0a084410372 0x126c34588f90d4a)) (q (w 0x194c1ab87810b8a 0x57433786c70da6 0xf2c252834501ce 0x57647c85fa81cf) (w 0x18ec103c4c50e35 0x17140ae82068c77 0x217431d83570f02 0x39c1e584a5068a)))) (q (q (q (w 0x81e090863482bb 0x152a0aec15d0c29 0x5722a5c009001e 0x18ee2fe815d824a) (w 0x10a624b84290d15 0x214a329c49701cd 0x4bc1dd83c30502 0x23e435284db0a0e)) (q (w 0x1e042e283cb094a 0x20761a2842906ae 0x18c18785df09d1 0x1af409181030bce) (w 0x84411a86210a3a 0x1a9426d8507103a 0x194c34588f90c1e 0xd5c2be87810b8a))) (q (q (w 0xf2c25283450852 0x39c31d86d3098a 0x44c46540e782ba 0x20e40c1820f03e6) (w 0x83e1a2865482bb 0x1fe40e4843d06d5 0x164c17882410172 0x2400688d6846b)) (q (w 0x126c3fe88428853 0x20c30984a5068a 0x1e041b6835706a6 0x7fc2ff85c50b86) (w 0xd1427386850d72 0x10540aa443d81ce 0x99412f818282ab 0x184c08f863284cb))))))))) (q (q (q (q (q (q (q (q (w 0x139c3508415811e 0x1b7c2e2878106ae 0x39c2528345087a 0x177e27380e6887b) (w 0xac0ee819910ed 0x39405f856f0286 0xc0c02d83990076 0xa24421839900b6)) (q (w 0x78439a403b8d0a 0x1cd231dc2b1056e 0x223c3e9814d06be 0x77c252836b0162) (w 0x194e1cc82da86bf 0xd7c158863b0e0a 0xd4c2b9836d0f8e 0xd141ff86130076))) (q (q (w 0x1d2434280e70796 0x177c05e843d0bbe 0x1e0420a8356817b 0x2f436f86a10b8a) (w 0x39c25283450bbe 0xd7e15c836a817b 0x10561e883cd0469 0x16c3b783f505d1)) (q (w 0x10f614487f70732 0xc0a2efc3fb0815 0x125c05e43038732 0x17c404785f88cab) (w 0x17cc14a84148d7b 0x1af424981170c12 0x405e84a50bf6 0x170c1b685cb0a8e)))) (q (q (q (w 0x1e041ab83530032 0x195435485ff0b8a 0x187a40ec34501ce 0xd5c344808f023e) (w 0x1aa42ff85c50f02 0x20741a280e70caa 0x232e08f881c905b 0x105446bc1190c71)) (q (w 0x23e61a28697052a 0x70404785d30c2d 0x425288cb11f2 0x170c1b685cb0a8e) (w 0x1e041ab83530032 0x195435485ff0b8a 0x20b440e834501ce 0x20b605d835e903b))) (q (q (w 0x207640e84930179 0x18d230bc11f0c2d 0x4ba465c08f023e 0xf1c47cc5070456) (w 0x17143c083570d7a 0x9842fc82010bfe 0x199247ec34509b6 0x1fd43488353103e)) (q (w 0x22d41ff84a5068a 0x116422781b90d32 0x131433588490a0e 0x1ff431248ff88aa) (w 0x213c481c11f0c36 0x3dc25283450c2e 0xd5c1a9808f0106 0x17142e1878106da))))) (q (q (q (q (w 0x136c47f82010bfe 0x207447e834509ae 0xf2c07380bd0caa 0x1e044658356817b) (w 0x1a8c10085ff0b8a 0x39c32a80bd0c2a 0x5640f940bd868a 0x195609086a481cf)) (q (w 0x48440ec4e70bf9 0x23f6309884f8be2 0x2f447e83b30c25 0xecc36648fd892e) (w 0x241630b88fc91ff 0xecc08c84970c99 0x241647e80bd120a 0x186a483c4e70d49))) (q (q (w 0x139c3104909823e 0x2436092811f1217 0x243e47e80bd0766 0x125c31949118d9a) (w 0x1b043c6876e9227 0x2456092873e8f1b 0x6bc2f784930bd5 0x53c3ce821d04e2)) (q (w 0xd643118297057e 0xdac01a81c7011a 0x1fe42e981c9082a 0x15442a3878106da) (w 0x17fc2e585c50b86 0xec448a81ff0482 0xd1408f81231226 0xf4405e839f094a)))) (q (q (q (w 0x243c48880010172 0x17da01ac8fd120a 0x69c0ae41af9212 0x69e0ee813d0a0e) (w 0x8cc3f185070961 0x4f40dc816a838f 0x7dc0f980390a0e 0x69c04c856d02b2)) (q (w 0x6bc1b181c7014a 0xd41e580bd0766 0x217448584e70242 0xf2c05e83b3006a) (w 0x141c11387a6834f 0x1de40ee41af84c2 0x374283813d043b 0x872119c1f703e6))) (q (q (w 0x69a10ec13d00a6 0x69e05e83b3121a 0x39215fc1ef09b5 0x17ae02d84158732) (w 0xd64205808d0271 0x20f42d387810e9a 0x6142f587051086 0x1cd41fd82bf1072)) (q (w 0xd14119814d02b6 0x15ba046c5150936 0x25405080d90f42 0xec41878527011a) (w 0x3dc458811f1226 0x69c38d84970e4e 0xd40ef83cb017a 0x141c10e856e806b)))))) (q (q (q (q (q (w 0x2360fb81f3017e 0x1a2a0d3c0350bf1 0xe64420421d89ce 0x149e15886528467) (w 0xdb442d836b0d7e 0x7fc05c85ff0b86 0xd1408c87bd0c72 0xd622f7c66b094a)) (q (w 0xe7c11a88650522 0xd14252882d03fe 0x17bc0d342358762 0x8722f7c0350796) (w 0xecc30e81a7023a 0x43208ec035017a 0x219407e80b700ce 0x101c2d0851e81fb))) (q (q (w 0x195a07ec35101fa 0xd14414810d8f02 0x69e34b83fb094a 0x3f40d388b50d21) (w 0x6e442d869907f6 0x19ac3468445089e 0x1a842498697030a 0xec418785b10762)) (q (w 0x47c091861d0bca 0x17e41e8868d0796 0x1c0426d823b0a0e 0xd42f78689023a) (w 0x1eaa01ac0bd0796 0x6e40c140fd818e 0x3b427e411d8366 0xd6400d84f10392)))) (q (q (q (w 0x131c0e0820f03aa 0x1724252834503fa 0x1e042e585030a8e 0x11c2076c5170b8a) (w 0x13c40e281d30426 0x1e041ac829707f6 0x165c0958358834f 0xe7c2c983d5061a)) (q (w 0x1644076858c8393 0x131c1cf81c905d6 0x3b62e28781068a 0x17c40e4c1170be5) (w 0x87609085fc8427 0x98447c42eb8be2 0x17ec427861309b6 0x2f41d483cb0be2))) (q (q (w 0xc3e264860e84c3 0xf562fd885d0bf9 0x182c0d382bd0ec5 0x140c3e3885b0c12) (w 0x172c2e285c30926 0x135c10084550bfe 0x3dc30983d50ad2 0xecc1d8873107a2)) (q (w 0x12941a28261011e 0xd405e839f0796 0x98609288c4834f 0x199431643d5834e) (w 0x20c2c789031096 0xc3426b835908aa 0xf4427383710c66 0x47c30b861f0c36))))) (q (q (q (q (w 0xe7c1e584a5068a 0xdb42e2878101ee 0x8042ff85c30f8e 0xd7e05b835e888b) (w 0xd640e982911185 0x12941a2835f0006 0xe07b83d105e2 0xd405e844507a9)) (q (w 0x4943c643d5834e 0x13d400984f0888b 0x1b243e980b10b72 0xdb43e3835f0cca) (w 0x111416a88190ae6 0x15a422a84930292 0x19bc35283cf09ae 0x12941a286d1061e))) (q (q (w 0x3dc1cf83a90796 0xec41d98035011e 0x69c09280bd07aa 0xc46a86748293) (w 0x140c10c83cb0c6e 0xdb42e287810b96 0xc3e10085ff0b86 0xc941948417115d)) (q (w 0x46407b83cb0b26 0x16c18187fc864b 0x91413881ad0bd2 0x155c1ff81350f3a) (w 0xc3c19283d10006 0x76424281c30036 0x1e041b687c7033a 0x17142e185510a06)))) (q (q (q (w 0x86434785ff0b96 0x46409181490402 0xea41e584a5068a 0x23c0d380f7073e) (w 0x2f41ea83b1006a 0x19b413186368293 0x139c13082ea834f 0x14ac0aa8504848b)) (q (w 0x22410784ef0a5e 0x92418683590122 0xdc40f5836b0496 0x3b41e880b90eaa) (w 0x2f41cf84a5048a 0x7041a284c703fa 0x172c2a381df0002 0x170c1b685c50f02))) (q (q (w 0x22601a8149102a 0x149428284030275 0x13f427c84eb0a5e 0x6c10a80ff043e) (w 0xecc3c181d306b2 0x140c3c08089011e 0x172c2e285c30b92 0x7f426381c10002)) (q (w 0xd40a481df102a 0x2f41cf84a5068a 0x2f41d98206806b 0xfec0a94089806a) (w 0x3b627386d28123 0x1d22044c0350112 0xd404480ff892e 0x4ee01a86148113))))))) (q (q (q (q (q (q (w 0x17aa0a4c1250da5 0x1c1a0a9c05b0606 0x864001878f0ede 0x47c32786350762) (w 0xe7c1d483cb0232 0x17143c085cb0a06 0x8042ff85c306da 0x4ec0a480890d46)) (q (w 0xb6a001c0bd006a 0xdac3c787070562 0x151c3c0836d046a 0x17fc2e585c50b86) (w 0x18d40ff83d10172 0x46408f86d30c9e 0x2f42528345024a 0x4ec00186f30d0e))) (q (q (w 0x6dc0ae4003806a 0xd612b82790362 0x19bc28980b1107d 0x9e2044c89d0cda) (w 0x2f612b81bd02fe 0x135a09dc6dd0da1 0xb4c1968149865e 0x576227874e82ab)) (q (w 0x5fe021841f05a5 0x13e420182050a09 0xf9c1f588528363 0x74c32d81b0836f) (w 0x7d20d8c35903aa 0x18cc350809f035e 0x160a0f5c6850d72 0x236422a867d09f6)))) (q (q (q (w 0x57433d8507076e 0x64c26842058926 0x64e0dc844f02ea 0x1a2a103c69d0d8d) (w 0x14c4418420f8242 0x85612b81bd04f2 0x13dc2a442358c42 0x17ec11a80870406)) (q (w 0x144c2fb821d0d7a 0x1e041a9801910b2 0xd14252874b0b02 0x143a00cc0030b66) (w 0x7cc0ad816702aa 0x4840e381af03ba 0x4842cf808781f6 0x20c32a820f0936))) (q (q (w 0x8542fe41678512 0xb40b386bd0bf6 0x16cc2fb83630032 0x1d2c2c0878106a6) (w 0x661a28003094a 0x17ec058883f0bf9 0x167200cc019005b 0x3ec09d81c71046)) (q (w 0xd4424d82070242 0x59e32a80fb0106 0x21a101c22f0069 0x143a043c1af01ce) (w 0x2642b6882100a2 0x126c0528819010e 0xd641448203038e 0x3ec1a2836302ce))))) (q (q (q (q (w 0x14610785f70caa 0x21e30f88ff0d11 0x20c40ab82230069 0x18841d9873e8133) (w 0x14404385f90132 0x1d2c2c0836d0f02 0xb42fb84a506c6 0x102200cc0030032)) (q (w 0x88c1fd81dd0266 0x10fc22c84610c16 0x180c1a0847708ea 0x20c24d86090fe6) (w 0x17c41d98805037a 0x160409087810e9a 0x1c6c2fe88f31146 0xd142fb80190bf2))) (q (q (w 0x49435240198006 0x49435386c680a3 0x1d2c2c087810936 0x224043c4a5068a) (w 0xfec08683528133 0x17ac28c859f0d82 0x1b2425283450936 0x15b2052c83f0fa6)) (q (w 0x56405280950142 0x26405881f7107e 0x4ea044c08900a2 0x49408f86210766) (w 0xba2044c7bd0112 0x2e43bb409987e6 0xecc48a4087810e 0x227c001808704c2)))) (q (q (q (w 0x1ef400180190112 0x139c38740198032 0x10f2043c5f90032 0xa2424d87f70132) (w 0xea044c0dd01be 0x37c14488430132 0x22424d849701ba 0x126c24b88428077)) (q (w 0x22401d85ea8113 0x1604041878106a6 0x1d2c2d9889d03fe 0xee25283450a26) (w 0x1b3424b863b0e09 0xd4c2b9836d06ca 0x17ac25283450112 0x125c2b740a58162))) (q (q (w 0x28436681f702b2 0x22c405280e7812a 0x18da052c03b0162 0x17ac044413b8232) (w 0xd5c1a980830276 0x2e42ff85c50f02 0xec05880a503fe 0x6404384e7068a)) (q (w 0xa24480403b8006 0xffc1a987f50113 0x1d2c2c088490f02 0x29633584a5068a) (w 0x1a441a287f31091 0xd943e986be8277 0xd1409d857306da 0xd9209dc66b094a)))))) (q (q (q (q (q (w 0xd5c2b9836d0d02 0x16c2f583990106 0x1a2405280b10276 0x29633584a5068a) (w 0x144c09dc0b911ad 0x139c01d80a503fe 0xee0018019010e 0x56c39a85750a71)) (q (w 0x31c046814d03de 0x22c424b86b90a2a 0x12943a585850b52 0x15dc382408d81b2) (w 0x125c39381eb0a2a 0x23425288b10bd6 0x223c0ac856e814b 0x25405084970d72))) (q (q (w 0x144c137808d014a 0x13fc1b2408d9162 0x20f415b80a58b56 0x1c140a6815b0e6a) (w 0x129435c85151102 0x22c41a285eb092e 0x64273808d0162 0x2c407380870006)) (q (w 0x21c27388b1011a 0x1f9a046c0030032 0x7fc28984970232 0x21c273808d03be) (w 0x24a046c0030032 0x20a42888073005e 0x55411986910aee 0x4c02988450d32)))) (q (q (q (w 0x3dc1b18847018e 0x148c08885810f02 0x4e252874b0b12 0x1a44017c05b0325) (w 0x20e40ae861d0aee 0x1c0442484930026 0x144c0ff86a904de 0x4e350866b094a)) (q (w 0xd14159862309bd 0x29441e4073875a 0x1a6425286910d7e 0x1b5c0fb814d005e) (w 0x20e422781b91092 0x1a8433583450d12 0xea404680130162 0x6404384e70076))) (q (q (w 0x234009813b0006 0x21c273803b0752 0x1e2009c0030032 0x15fc1124019838a) (w 0x1e042d28613006a 0x16042fe82eb0bf6 0x12941a283630e96 0x23c175402f8bee)) (q (w 0xc016802e806b 0x2e41d0402d8026 0xb40fe85fd0a26 0x1bba016c0130006) (w 0xbe1f083d9089a 0x136a01dc3c702b9 0x1d3c01d8507005e 0x17ec35e8613078e))))) (q (q (q (q (w 0x144c27380b10396 0x4c01680030402 0x56c20c860a805f 0xedc0fc8455029a) (w 0xee0ae84850a0e 0x6c403cc4930c11 0x21e309835701ee 0x15a415d81e10c15)) (q (w 0xeb40ec801b09e2 0x21c01d85f10432 0x17dc2fd86130e76 0x1f1c2e585030162) (w 0x139c01982b101ee 0x12942e1836d06ca 0xc341d480030a26 0xd14017835906ae))) (q (q (w 0x8042ff85c50f02 0x17c2017c013005a 0x140c0e0819d022e 0x2e42f985ff0b96) (w 0x4c01682010a26 0x1b22016c003005e 0x23c130402f8fa6 0x21e01680130077)) (q (w 0xacc046c6530d81 0x1dc07584f10ad2 0x179c31e806300be 0x48c08c81030202) (w 0xcc15880f7024a 0x17141b285ff113a 0x1e042d9851d06da 0xecc110857d0ae6)))) (q (q (q (w 0x12941a282610b4a 0x21c01680130006 0x1b0404c844480ef 0x26606e80df024a) (w 0xb54052c4931031 0x1e041ac82890132 0x1d2c2d985810752 0x49425283450162)) (q (w 0x194c42281548133 0xd3c02d85eb015e 0x37e09286a506c6 0xdb41b282b7005d) (w 0x37c36080a50ae6 0x49435286d10132 0x3ec44f84a5068a 0x6c43a8409984c2))) (q (q (w 0xd5c1ac801b0312 0x140c3c0878303a6 0x172c2e285c3016a 0x70440a84c70a26) (w 0x21c03b809903fa 0x72c00184a5068a 0x1de01680f70026 0x1a1430d83c70409)) (q (w 0x18b2043c4a50cda 0x17ac31282b703c2 0x21c158811f0c3e 0x17fc2e187c70162) (w 0x23c04184e70402 0x11640dc846e810f 0x21c05c86168133 0x170c1b68365011e)))))))) (q (q (q (q (q (q (q (w 0x144c1a284a50bfe 0xb403b80030402 0x6b403640878026 0x12c19083270a66) (w 0xbbc2848569026a 0x6c27784f709e2 0xeb403981c303b2 0x178c059819d0432)) (q (w 0x80407b81a70c36 0xd641ab830d0066 0x2404279404b868a 0xd6414486330926) (w 0x17fc2e28781068a 0x17a2036c11f0402 0x8f413881ad1202 0x13c417781350a66))) (q (q (w 0x1f04311801b09ee 0xeb40e281c303b2 0x12c036819d0432 0x154407b811f0246) (w 0xcc2e5850b0a06 0xd64144835709ce 0x17fc2e28781068a 0x342a5404b8402)) (q (w 0x37e00688d280db 0x170c1b6804b06c9 0xb40018513094a 0x8042ff8345010e) (w 0x1d42016c01300ee 0x74c0d8801b042e 0xb40e080b50f06 0x139c043835706b2)))) (q (q (q (w 0x1e041b683650066 0x172c2e285c30a06 0x1dc10085ff0a26 0x12941a2801301ee) (w 0x93c0c140138006 0x12e13c8871005b 0x49403bc0130c29 0x200a043c0130da6)) (q (w 0x139c04340e7852e 0xd9207dc01301fe 0x232c03b40ff8a4e 0x44600980fb0d46) (w 0xac403b86530d0d 0x17fc2e1836d06ca 0x21c07d86a30402 0x1c1c0018345094a))) (q (q (w 0x124c3a440038026 0xc16a833309ce 0x17143c0811106b2 0x3ec35182010bfe) (w 0xe1a28013010e 0x7ca009c89f0bed 0x1384001407782b6 0x6f436a8836810f)) (q (w 0x446043871a81f7 0x1cfa073c0e70c11 0x4940884117810e 0x4ee27086a0826b) (w 0x45a016c2530059 0x44608887bd026a 0x24208bc29110a1 0x246304860b0bea))))) (q (q (q (q (w 0x44209ac2830981 0x18f2088c00309ca 0x87c0eb4157824a 0x1edc20784850866) (w 0x15e42d1857d0a06 0x46c364415d86b2 0xf4c272877682cf 0x72435e41898006)) (q (w 0x139447941938396 0x6260c4800307a6 0x59e15b87d302cd 0x55a0d3c11b0bf9) (w 0xec088415789ca 0xba01dc00309ca 0x139413041ad89ca 0xadc09281ac835f))) (q (q (w 0x49404641ad8162 0x1bc40d6c1ad011b 0x1dcc2b982b106da 0xd14272803b06b2) (w 0x14201dc1890006 0xec001805189ca 0x6c610e86bc8077 0x11fc304813702b9)) (q (w 0xeb4301856909e2 0x2cc15b82bb0762 0x6f42f9860b0be2 0x17f40d387d30242) (w 0xdb437880b10066 0xd643b9857304fe 0xc1a284e5006a 0xec04381890222)))) (q (q (q (w 0x59a01dc03b0bf6 0x1cc00c81570186 0x9f41a282b904c2 0x1e0404684e506a2) (w 0x12943a585890b02 0xac40d682b109ca 0x294449401989ca 0x29616a812509ca)) (q (w 0x4940abc9010d81 0xd942c08781014a 0x12941a284e50032 0xa240c481110006) (w 0x39a00cc03b06a2 0x182c05984470576 0x6f43e985f3116a 0x9f43098603034e))) (q (q (w 0x184a019c0330162 0x39e14780a580f2 0x5340ad85390c15 0x840a5816c82bb) (w 0xffc3ea845502ba 0x16a40de8341106e 0x184c30185fd014a 0x72c252874b0b0a)) (q (w 0x16a43e9809082cf 0x13dc1b2852d0b0a 0xa5c05980b70066 0x2942f983ad07fe) (w 0x12941a281a7117a 0x17f4058830d04fa 0x1394073811102ce 0x21c01d80190006)))))) (q (q (q (q (q (w 0x124c3fb40198312 0x6435c803b05aa 0x22401d4033810e 0x17ec00c80330d56) (w 0x49401740198032 0xbc15b808c805f 0x17fc05882b10402 0xdb42e286f106ca)) (q (w 0x12941a285730f02 0x6ba017c1890222 0xc0178357011e 0xbe1a281110032) (w 0x10fc0ae83fb0875 0x11fc45a84550c12 0x182c15b8603106e 0x1f1c2d183650fa6))) (q (q (w 0x15cc2bc80b106da 0x6f401a83570b66 0xc01784e50bfa 0x129408880190312) (w 0x1442fd4019868a 0x227a00cc0030032 0xc00c85f709ca 0x45c27c81348033)) (q (w 0x6c2017c291051e 0x64a019c08f0c2e 0x1cc01783590c2e 0x70425284a1056e) (w 0x77c0008345098e 0x151c33985c50f02 0xdb43f680030b96 0x144c05a88150b86)))) (q (q (q (w 0x6408881fd0312 0xce0e58032805f 0xd6414483a10ab1 0xac43c083450066) (w 0x151c33985c5005e 0x1fb400184e50b96 0x62440a85c306da 0xd5a017c0190222)) (q (w 0x19cc272802f0066 0x172c2e285470f02 0xc0888019102a 0x10643974003868a) (w 0x10dc21a814d02b6 0xdb43e381050a7a 0x10e42e285c30912 0x4943064019886e))) (q (q (w 0x139c019c6cb005f 0xc34d873d0006 0x205444885c2806b 0x47c317403b8382) (w 0x1bfa028c08f0c1a 0x198c30682891202 0x1e043e3872f06b2 0x17fc2e285c310b6)) (q (w 0x10d427282010e82 0x129401a867f086e 0x1922039c003068a 0x1d02043c3d30236) (w 0x1cc365808710ba 0xec35a83cb00a2 0xc1a284a5006a 0x80400c85fe80a3))))) (q (q (q (q (w 0xd401d86b50cfe 0x1440018345094a 0xecc11084ce8033 0x6401940358b4a) (w 0x23ac21340038006 0x6441084268033 0x5ac0c785068067 0x4343f9403b83e6)) (q (w 0x1ce2e8883880a3 0x1e22043c81b0445 0x2361d8829500c6 0x1ce09e814300e5) (w 0x1842048c2d305c5 0x1da43f940a58232 0x1ea432940e7868a 0xbdc1f6410580b6))) (q (q (w 0xd041fc82af065a 0xaba086c9010ca6 0x436480810d0786 0x446029804d0add) (w 0x27e04f822703b9 0x199416b84550f0d 0x140a54135856e 0x5c40b9818d0032)) (q (w 0x59e3da835282bb 0x1b3a0c4c1a90455 0x47c318419389c6 0xc3af83b3034f) (w 0xfec1a28050835b 0x194c082815480a3 0x198439980510e06 0x1cc24d87291096)))) (q (q (q (w 0xc1b184e30e8e 0x41609286ce80e7 0x6b43af800300e6 0x124400186b70c22) (w 0x556266888280e7 0xd141fd80510cae 0x23dc2114051851e 0x1ccc22c84630842)) (q (w 0x1d1c1b1870300a2 0xd4a028c00309c6 0xecc05c81ad904e 0x18c414482b10c96) (w 0x47c48086530232 0x14430884b3068a 0xc259849b0e52 0x4d421f816680a3))) (q (q (w 0x15cc3e3828f07f6 0xd143f985790ac2 0x1460288072826b 0x1b3c039c1250c21) (w 0x146001805102cf 0x1cca0d7c0b90b79 0x1443af41b190b6 0xa7420840518006)) (q (w 0xf842e041c38892 0x97c08e41c587b2 0x5560aa8580838f 0xca028c49100a1) (w 0x1ffc2fc403382b6 0x144001869f0393 0x39c0aa87ce80a3 0xf0c3ab415587f6))))))) (q (q (q (q (q (q (w 0x1e0418441e18776 0xd143e783fd0b02 0x102a0f5c3fb051e 0x1d342448359039a) (w 0x4ac26141cd8f02 0x5340b882f10266 0x20f40188045047e 0x157c2d382d905ae)) (q (w 0xfec0f582b7039a 0xc61478051068a 0xb4a095c0c30fa5 0x73617282e90656) (w 0x73200cc15b0031 0x31c0a382a50a52 0x69a0e6c05b0ba2 0x20f439941f9811e))) (q (q (w 0x672101c14d02b6 0x6840b142058af6 0x81e27187448343 0x132c203420f8006) (w 0xa3c0f580e7042b 0x1f3c2c0874d07f6 0x15d420e40e7868a 0x51c0b8814d03de)) (q (w 0x16142d480e70e52 0x198439982b70f9e 0x2c40018345108a 0x194c17f82d281cf) (w 0x39c3b38703039a 0x31c2e88053108a 0x1d1c3a2805106c6 0xc30886cf041e)))) (q (q (q (w 0x1ccc08581a681cf 0x80a0e6c003108a 0x35e001828f01ae 0x110423b833f0555) (w 0xadc06b87290896 0x14c3e981f70e66 0xd3c0dc81cd008a 0xc3bf864b1072)) (q (w 0x1d1c3a2805105aa 0x35e00186cf041e 0x21140e6c2ed05a5 0x2bc02d81b90ca6) (w 0x35c381811f0bd6 0xd8c1a780e71072 0x83c3a380510396 0x35e00186cf0c22))) (q (q (w 0x7040fd82050b49 0x35c35b81a701cf 0x1443a286cf068a 0x1cca06bc0030c22) (w 0x7ae1b282b70fa6 0x35e06b800300e5 0x1852102c33d08ed 0x35c3ff85fd09c6)) (q (w 0xc43a68214841f 0xfec1d783ab0cae 0x182c14784af026a 0xe5c47486090c06) (w 0x35c3ff8345091a 0x672018c20f01ee 0xc4309420f8a6e 0x174a018c0d70ffe))))) (q (q (q (q (w 0x57210ac75b0b0e 0x12340ad80190f16 0x85e12e87b082bb 0x4d210ec7ff0c15) (w 0x49409085f10766 0x87e3b384ba826b 0xb5409a815d0439 0x72c0018363043e)) (q (w 0x12ec16a8766845f 0x8bc257821d02ba 0x5760e5800306c6 0x17c41d9822106b5) (w 0x12f409081cb0d7a 0x8be0e0828f068a 0x17ec11788e90c29 0x17ea117c15d0ffe))) (q (q (w 0x87411784b30ffe 0x576001821f02ba 0x4d60ae84af0269 0x4d43b384bb01ad) (w 0x35c01880510006 0x1acc47486ba826b 0x8763ff860882bb 0x35e09a80d7091a)) (q (w 0x184a09ac7ff0c25 0xc606b8031024a 0x35e15e82bb1005 0x1dc2107c20f0a81) (w 0xa6210fc2b10512 0xd641ab836b0036 0x1e0427f819d03aa 0x7a42a085450a6e)))) (q (q (q (w 0x1d2a00dc1c1068a 0x21143a341d58bb2 0x192c2e883d300a6 0x1f3c399812b0fa6) (w 0xa3c1ac857306da 0x1d1a095c3450e06 0xa41e98171057e 0x46448085d10c96)) (q (w 0xffc095805b02a6 0x12140eb412b8796 0x7e402841538f6e 0x1702117c0030c22) (w 0x1842119c3bb0786 0x4ae11780030256 0x18c410c882b0b79 0x8bc09586b7023e))) (q (q (w 0x4ae001861100a2 0x54a11ac00303f1 0xa5c09b83590af6 0x2dc05982f109f2) (w 0x86404683cd07a2 0x46431885ed0c96 0x1bac1a2811f0246 0x59c09582350006)) (q (w 0x2de001861100a2 0x4ae0e081fb0485 0xa2414789010e05 0x16043c08359046b) (w 0xc1a287ad0e96 0x1d2c22c8660847b 0x234035851f0fbe 0x8640c281230bda)))))) (q (q (w 0x136c318823b0a0e 0x1441a2811f09ae 0x8f4131864b0dd6 0xc30880b7045e) (w 0xec02985d080d7 0x4cc21f84d10fa6 0x11e433087b71176 0xdb43e3874b0406)) (w 0xd1414783590ae6 0x3b8006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,810728206269186100),(9,1376320),(12,8523359642337515217030),(13,760206096035965364669713853706147394531378604422916653076),(14,126033025614159698469126149),(16,96768366002309),(18,98967322140813),(19,68916741666347340694462600),(22,106115691372716),(23,1581163),(24,9297920179767735935061),(25,1040449175090028713),(26,37783433354946641343717405),(27,128450951049373550557331463),(29,1563334791415028641081535631918592958568290720394772660244),(37,869298094457880748),(39,127007083143303),(40,761165517469425716),(48,3166850113202627131669033295454382120826470417),(50,1067465272343003277),(52,389300641935207681905832873525591345864708),(53,337596997774553400413046434799901276119062),(54,119860593524904),(57,16644579448),(58,2150158272886700134584118252052486),(59,127006345191593),(60,16979787876),(62,102265185853589),(67,869298644213735593),(68,110512261242949),(70,250089580634926464646554746897),(72,569517103277397695814928760966),(73,19949194611137382822494212),(76,1148547662855119017),(79,815247201072816281),(82,16644300920),(83,8117540287063193264261),(84,76170185763930494244798588),(86,954848893111279751),(87,954862087519248519),(91,614069340512605507951981682773),(94,1148557006153900201),(98,140203706212559),(106,963870386419859607),(107,2150190460839210870385628521054212),(111,981897982156128310),(115,37782068178780599597047837),(116,1855533629716447300),(118,1144019866925113465),(119,999920078253432979),(121,17114456254),(123,67),(125,569517707961677439213285941417),(126,855784545856987271),(127,846811741629324355681341071442),(130,136349710483520),(133,309516142871316460355549650973),(134,345768926251964421258174999174045718749316),(135,76775497444674020832575662),(136,9297920205609078169724),(139,2150158272886700121074969509773318),(142,12483698857),(149,93696437024588977114882070),(150,1040449724912705683),(151,139102986404013),(152,16980222128),(154,16913473660),(156,1315079681447600132),(157,1135006070667681844),(164,140202632405191),(169,51177387458407621515406594586446168084),(170,20771297059784266967696001725559767062),(171,7231988460941600161856),(174,1121496371229933622),(175,15503646895),(176,1035925232349929606),(179,16643981376),(183,17114710231),(187,1751958533056086060),(190,864795044384989340),(191,1076477972511776935),(192,815244452427931781),(193,12483674284),(196,1139542110183596189),(197,140203572125904),(201,1116998269227999352),(202,71637267500358471861739718),(206,93090424349583742737989661),(208,1035927981732978822),(210,106115489980583),(211,136349710483484),(214,292181657775317201225674948630),(215,9150274177279461875735),(216,1148554259320471654),(218,12953534641),(219,9408843892471847182400),(225,125907840344228),(226,1148554259388268664),(227,1148522920219582623),(228,16711581748),(230,77077507466587350813245574),(231,8458022326779910815842069404655669),(232,51177306242105847413077436796690907142),(234,2393557092255555563882138774683670),(240,1139532215585505332),(242,11437260579666835849238),(243,93695551342177711003418671),(245,465547487727812576950636612703513752518729),(246,12618104419006816870422),(252,9150274177279327641621),(258,129756131041456),(259,1135043454063018049),(262,140202632241307),(263,93997118714294714619019293),(265,10200793116),(266,215427259092159913787543404575),(267,1148522920622301349),(270,16711975012),(271,492759679586052357491593461780),(273,106115557138606),(274,139101174472878),(275,103915996954781),(277,139100905914525),(279,9150346226077407027221),(281,1139547059999326328),(282,74959636504720643124273221),(284,1135011022027219100),(286,345768094287648875375800222850197097725972),(287,108203214755541699263078479),(296,140200686117036),(301,767599900499239686596781867061),(304,10268180508),(305,17114259615),(306,140200551743647),(307,8486502191785355886792),(308,1144019871287582878),(309,125907571515525),(317,139102919516314),(320,2089167),(322,108311694327940),(323,109411205955716),(326,126035128835749417312296977),(336,125908377215112),(340,1026937276964864197),(341,954875284611965060),(342,1026932878649892996),(343,1026937276964839556),(351,1148539963052449943),(357,1040450274668380295),(359,963883583378350214),(360,1035941177416278150),(361,1035945575865442438),(368,66498890031625530464845957),(374,140201625723056),(376,15053020595190753755202),(378,112709740839044),(380,140203236368577),(381,113809252466820),(383,140204645843151),(384,120406322233476),(387,15385052987366054699085),(389,17114579151),(393,15973589168),(395,139101979844796),(401,1765480330611507246),(408,886468435639809360009598787591),(409,9371972920119111884869),(426,292182262422703458125880000532),(435,1540282755446259734),(438,3383639),(439,69521425955105635424600198),(444,999917878961578119),(449,210474592166844187422956601364),(456,2040021),(458,990909029500002437),(459,2040009),(464,1581086),(474,1144014365272825887),(475,140203705950380),(518,118760746287240),(522,905307647808536712),(525,2393581855892524277896355246293014),(532,1135026966690889852),(544,125907236135081),(553,1135037413527748780),(555,1648386740299874350),(561,17114652879),(562,1144045712428351662),(600,104465886994601),(607,124826203092707527279206455),(618,1148549311585771670),(630,1040437078246555702),(631,1769950938648330244),(636,1842008532686258180),(640,3514653),(641,3547445),(642,15237560108916392214578),(643,140200551833772),(646,14499618272979467206722),(648,31133566520765789206003734),(653,16979525716),(654,3547421),(656,3514655),(660,1040432130579267720),(667,3416373),(671,3383607),(675,3547447),(681,3187055),(682,139101106634816),(685,118209782268057),(688,3481929),(689,3514697),(690,1026940575633997924),(691,900800198816596040),(693,981901280825409620),(694,864771401797632064),(695,1134987379439861884),(696,1143994578694602878),(698,17114316911),(703,17114259631),(707,2810167),(709,105561438584896),(714,981902380337037398),(716,819735405523927094),(717,1035947774888738918),(719,8412616123095850721344),(721,3481957),(722,12544348966810663952413),(724,3481959),(727,8523368657784785150088),(730,83572682702980),(731,1148538315999994054),(732,7084373967159050666048),(733,26296534901074886576562205),(735,1134992872366907445),(736,1117012568181407864),(739,8523368653936024158343),(742,1032478869355378394698168442901),(743,887309742174822532),(744,9150409303414520447096),(745,93694961046367352297766943),(746,127006882062505),(747,140203236270257),(751,13134550211474074664996),(757,905316444102901908),(768,140202699489415),(780,120960709157065),(799,7969930299079092674713),(800,711649014467035166),(808,124825649627337670324174870),(809,110514207531161),(812,113944394751449094108389396),(814,12580949705037439074324),(815,1139532214645030940),(816,136354877857879),(818,886400735498763035597402202185),(819,122060556378313),(820,1391662868097286164),(824,106115355779241),(862,810733705034899477),(874,72241804197143180798927044),(877,130857387548873),(879,113648325013502753336262721),(880,74961924036120714193084536),(881,9371972920119112179817),(882,972885831676248197),(883,139654889152577),(884,140202162446489),(886,1116972980930379896),(887,119860593524888),(890,122060556402895),(929,118760746303684),(933,12618104422856248696854),(934,3416421),(937,93696104730989123407880214),(938,93694961032856553415680031),(939,981897982156111924),(940,119860794826887),(942,118211393167510),(944,138546787123230),(945,108203214782563847118823494),(946,119307280253000),(947,14563606600),(949,11400380605617169432624),(950,11275305044),(951,122060556402889),(954,119307279958088),(957,215420307399721715249061290004),(958,36572293687334791633207316),(959,140200014766233),(960,3416405),(961,11363739315200122454036),(962,1040450275608436886),(965,15503270023),(968,140202498261199),(969,6937351642940008279125071646613526),(970,7822288786995836600404),(971,8117540287063462060180),(972,136901278269492),(973,16979230772),(975,16979525684),(977,106115624304809),(978,968384434159108228),(982,139654620700759),(983,972890232944377992),(985,139102986543292),(988,869295345141883030),(989,140202229817494),(990,98966314680372),(991,117658012532800),(993,139102986403949),(994,9298185943824139755625),(995,3383655),(996,2941285),(997,1139532766012637389),(998,1531270607113969684),(999,12618036865013211799574),(1000,130855844028613),(1001,127005875314838),(1002,139102180974761),(1003,139650191532151),(1004,106114214838408),(1005,93696436785893249061896230),(1006,11363568181163262910484),(1008,139104194502857),(1010,11363464596172743024676),(1011,9297978755151536250903),(1012,118761685901510),(1013,93696104730989123407880230),(1015,15973613741),(1016,1135037963283595468),(1017,12544240884268099321929),(1021,136353804632183),(1023,2039961),(1024,93696436884972440863948831),(1027,886400735498763035596462563366),(1028,968384434092408968),(1029,963857191877664901),(1030,120411020517574),(1031,972895730301067411),(1032,17114521790),(1033,140202162528439),(1034,1693419987324559413),(1035,17114316959),(1038,105563317837945),(1039,2941269),(1040,13356163207),(1042,1148540514352070808),(1045,26296534923593984560586772),(1047,1697908742404227094),(1048,140200686051494),(1049,103366240837765),(1050,125908041703600),(1051,15973556400),(1052,140200014872726),(1053,139653412757623),(1054,13208332683068834390054),(1055,140200686051478),(1058,1148544910854791304),(1062,126033652947595385855451156),(1065,981897982156210240),(1066,1144034165945630846),(1067,106115154411670),(1069,17114652894),(1070,140202632290487),(1071,140203236393136),(1072,886400735277397600364078424137),(1073,13134568226422474448964),(1075,1878051627853299780),(1076,108312969494662),(1077,1035932380182200488),(1078,8043748802220925706372),(1079,17114652838),(1081,972895730502393991),(1082,65289853509026811628535944),(1083,140202632208556),(1084,1531274456948449348),(1085,140202632290476),(1086,138549740429433),(1087,103367511432038389123571731),(1090,7969930301278451204229),(1091,7859209275848755560580),(1092,972891882211819653),(1093,68916741666351189388239046),(1094,65289669010057028514799751),(1097,138551351042169),(1098,1035950524204638342),(1099,139649252040825),(1100,138549740380225),(1101,139649252008001),(1104,999917878961954969),(1106,1035937876733272169),(1107,15237542081323005026326),(1108,13208620914545437368393),(1109,17114652870),(1110,37480722203628425615786021),(1113,69520245214845237038596230),(1114,15839338672),(1115,16979918968),(1116,2040023),(1118,12953255964),(1119,3088695),(1120,107598235323386772274618404),(1123,12580949705037439189012),(1124,140202632265903),(1126,122060556394697),(1127,140203236384969),(1128,12885426204),(1132,17114652862),(1133,93090424327065744601137181),(1134,106114214838436),(1135,139648245415966),(1136,110514073182344),(1137,118761685901462),(1138,972890232944361608),(1139,122060287959175),(1140,17114800359),(1142,11363487116369903132692),(1143,93089686439286748240650260),(1144,792728653515522181),(1146,11363464596172743024660),(1149,1148538865755807952),(1152,110514073313433),(1155,864791192402862134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c09985290cc1 0x15cc281836d02a6 0x6161a283590afa 0x8640c2828905d1) (w 0x16c19d811f0c62 0xf0c01d87030ece 0x1ac1f083d90b82 0x8bc11e803100a2)) (q (w 0xee0018611016e 0x1624281819d034d 0x1fec0e081fb0e96 0x1441b1803b0d6e) (w 0x41400180b70c22 0x184201dc0030c22 0xdb40f5406b83f2 0xd1414783590ae6))) (q (q (w 0xdb407f41858f5a 0x1eb41a283590ae6 0x2c40c287030112 0x29432540898006) (w 0x184404486b70172 0x8bc01d8003016e 0x3ac1d681008113 0x1984399836501ae)) (q (w 0x54c09b81f702b6 0x15cc281851d06da 0x1441a283590afa 0x23411a80030dd6) (w 0x18c410c81230bda 0x98c32580b3023e 0x2dc3088051068a 0x8bc01d80b10006)))) (q (q (q (w 0x6bc35b40518112 0xec001861100a2 0xee0018611020a 0x12cc1e682410035) (w 0x124c394401b83f6 0xc4001803b00a3 0xee05888388063 0x12a044c2771169)) (q (w 0x18d2025c1bd089e 0x4942fb408d811e 0x2de13e81168167 0x35e1e9824d03a9) (w 0x3ae0f981a510d5 0xb8a07fc50303b1 0x113c1284101855e 0x70405c80d6820b))) (q (q (w 0xc018868281af 0x41423741178916 0x4162eb845911b2 0x35a0a9c48b00e5) (w 0x12c2fd81a583fa 0x22d441b845d044a 0x6be25281bd0742 0x17da0d2c4a50349)) (q (w 0x54c3058603035e 0x6bc0828614835f 0x5ca0d7c1250c16 0x2e40ea41eb8ce2) (w 0x17e20fcc1fd0382 0x6be0d784970f7a 0x80e24981250c11 0x45c0d7822f8862))))) (q (q (q (q (w 0x80a017c02f02a6 0xbc0a980030856 0x40c0318060805f 0x24006856680c3) (w 0x10ac33e4063801e 0x3fe07f85ca8207 0x69431e81190bf9 0xbc24586cf0d16)) (q (w 0x52c0148156822f 0x56c29481730372 0xc1ff842b0d92 0x19bc2aa86c100b6) (w 0x1b3c08b86a50bfa 0x155208bc02f0916 0xc08b81578862 0x45e017848b0d9e))) (q (q (w 0x140c426840503b1 0x7e20d2c5890b02 0x211435241af894a 0x8ec0db863d035e) (w 0x116446c83cb0fc2 0x45c369868b10b6 0x1b0433785fd00b6 0x122c367800302ae)) (q (w 0x7f447a4117805e 0x1b24215858a82af 0x1b3c00184c5022e 0x262017c02f0916) (w 0x125c0174099889e 0x116422d8854805f 0x6de07883a6822f 0xda20ecc45b0db5)))) (q (q (q (w 0x82411b41f98b0e 0x8d60e0819c8407 0xdfa032c31b00c9 0x12b4095423787ca) (w 0x24e07b80928257 0xcc211ec4af0cc9 0x12ac06b42438966 0x75625981d481af)) (q (w 0x8f2086c3990219 0xa3c1ac423d885a 0x9261dd8854848b 0x180a125c6d508d9) (w 0x122c308425f872e 0x137213ec11904df 0x71e22f82ed038e 0xd14329821f1201))) (q (q (w 0x15cc05888a6843f 0x1eb41a28245030a 0x61410f8702830b 0x1eb445b826f0d6e) (w 0x9f4325874707a6 0x7ec06b41858916 0x9fc0c2805084ff 0xbc13e864b0e8e)) (q (w 0x752028c48b0d3e 0x70412080b903f6 0xb4c0208838830b 0xd0432988450faa) (w 0x1b820eac28100b6 0x23642e88021042e 0x10b439987d302b6 0x124c39481d50e06)))))) (q (q (q (q (q (w 0x8640d340218d6e 0x192c02880211056 0x22dc137827d0062 0x122c39c83630d3e) (w 0x2002010c497005e 0x12cc1e980b903f2 0x14604686a28063 0x23634c808f0c59)) (q (w 0x7e634b808f0c55 0x85e345808f0c41 0x1a7c245806b0041 0x19ea010c4970916) (w 0x10c433d406b8206 0xa041ec806c8207 0x1ac22c885b0fc2 0x8400181030cea))) (q (q (w 0x124c010802f1136 0x236404c850680d7 0x14408f86148133 0x42446f86148207) (w 0x9f610f86148213 0xfe4161829f0491 0xe643298901021a 0x42413e83cb0c2a)) (q (w 0xd8c37183410206 0x1ac00184a5069e 0x6bc00841038042 0x1804004800f0c82) (w 0xf641f183cb01be 0xcfc226846c81bf 0xa0411d809901be 0x40c46c845910b6)))) (q (q (q (w 0x1cda06fc06b0042 0x1a62081c72d0856 0xda2084c6970856 0x141c26d83cb0076) (w 0x1bf401dc3410faa 0x12941a284310856 0x43603580210006 0x1c8c217803b0df5)) (q (w 0x1ac2528345021a 0xee01080030206 0xc21581190c15 0x464304410d8042) (w 0x692086c0df021a 0x1344108822b011a 0xf642cd83c3089a 0x141c1db84db08c2))) (q (q (w 0x10ac37e83410faa 0x1822046c2810862 0x134411581f9043e 0xf642b283c3089a) (w 0xedc26d84610796 0x1bec1a087d50a0e 0xa040468723085e 0x40c03584a50076)) (q (w 0xc06f81090402 0x18b201dc021005e 0x150408f8537033a 0x9040e087550c16) (w 0xc21586b30c8e 0x1ae010802f0402 0x182400d811f03f1 0x191435880b9030a))))) (q (q (q (q (w 0xec000806b0e4a 0x131406f8109021a 0x1394010802f0006 0x1a8a00dc021005e) (w 0x124c00d402f89ca 0x1824215860a8037 0x6e24b801a8077 0x1ae218842b0df9)) (q (w 0x1ac37d842f0e45 0x23628381f280d7 0xb4c2f5811f015d 0xeec1e1856a81bf) (w 0x6402085d48207 0x4360d181828033 0x68e0de804b08ed 0x6961e083c70c4d))) (q (q (w 0x21fa0d7c3110559 0x20c1b041f9869a 0x92619682ce843f 0x9f605c882f1029) (w 0x170c2a3836d0f25 0x9fe25284b90b96 0x17ca141c29309dd 0x2c428842918172)) (q (w 0xa560f981f5029a 0x1db214bc3d910b5 0x4a214cc01b098a 0x1ec05542a58456) (w 0xe3c19d83f88157 0x416082870c8567 0x8ec32180b904fd 0x7e414182d684ff)))) (q (q (q (w 0x67c22b8861047e 0xfec11e883d0486 0x1f1c2b18105056e 0x154c2e185c906da) (w 0x1a4c2ee85db102a 0x1314136849709d2 0x129400d84950db2 0x135a082c4d30862)) (q (w 0x121c3e741f987c6 0x7e432180b90ba6 0x125400d823d08aa 0x7e41e5827e8487) (w 0x1c3422c885b11b2 0x151c1b687c70486 0x7fc25c85cb0b86 0x125400d81050d86))) (q (q (w 0x1812082c431094a 0x1b0c00d81f9824a 0x1254082871509ca 0xcfc2b541058036) (w 0x113c0dc83d908e6 0x8f422a83b709ae 0x80425c85c30f8e 0x1c343cd80bd0d86)) (q (w 0x10c425280990502 0x125400d81050d5a 0x13940fc86c28133 0x125404c80bd8e2a) (w 0x1bdc38882990036 0x26600d84950e16 0x262082c7ff0c09 0x136a04cc4930916))))))) (q (q (q (q (q (q (w 0xbb42b581f987b2 0x134c0de87950262 0x22121c3410faa 0xabc1fc879107b2) (w 0xd0416a89010eea 0x16ec321427f8c0a 0x82440b86270507 0x11840d5811d0456)) (q (w 0x11343f0813109a2 0xa6412186c304fe 0x47624a801b0132 0xbb40e381ab0505) (w 0x47408181a507c2 0x26414c82430d86 0x181208ec4950036 0xd8c08e86ad03aa))) (q (q (w 0xa6404c84950036 0x125405e801b0f36 0xe5c38840bd8036 0x26424a801b017a) (w 0x8f439740998926 0x67c19140bd886a 0x2f411e883d0a1a 0x1b2421586c6817b)) (q (w 0x1cdc2178706823b 0x1a642178690833f 0x7ac12781f2834b 0xba401e82de838f) (w 0x108c02182ce807b 0x12400e41d58842 0x4dc149808b00be 0x1261ee885a803b)))) (q (q (q (w 0xdda02fc05711e1 0xe3425d41378702 0x90e22d842083d7 0x12e213fc7dd06ad) (w 0x3fe100821901fe 0x116c1b98821059d 0xa0e211842703ee 0xa4e04788c70b49)) (q (w 0x1fc105810701e9 0xeec3b742998226 0x44c1bd8606855f 0xeec08c8099074e) (w 0xaee0fe85fa8227 0x3fa16dc8e705a1 0x18d402886a30dc6 0x9343be40ff8da6))) (q (q (w 0x18f410b86a50d16 0x4cc3eb80ff09ca 0xc04211802b029a 0x134424b806508ce) (w 0xa6406580d901ba 0x216c1bd88e700fe 0x494089827b04ce 0x48c24982a9023e)) (q (w 0xbdc1dd82fd07f2 0x12e2015c2af069e 0x216c2e287190946 0x23c10c8721109a) (w 0x1a52032c20109ca 0x10c41478065092e 0x1b1437c86290e2e 0x49408f84930056))))) (q (q (q (q (w 0x60a015c2af0036 0x239c06882d102be 0x1344227837b06ee 0xbf413d80f1020e) (w 0x1961dd80ef0226 0x4a4032801b0c0d 0xd0c01582af0226 0x17da06cc3bb07f2)) (q (w 0xa6406884d10096 0x9ec1bd88e700fe 0x36400d81130c0e 0x9e2015c02b0776) (w 0x3d4268824f08d6 0x239c03f829901a2 0x44c1fc827b06f6 0xd0c09483bb0242))) (q (q (w 0x19408983bb07f2 0x19425d871c80cb 0xfe41a0802b0036 0x1ffc38e40d98776) (w 0x7ec107812a81df 0x1d1c078c6b70382 0x12ec3cf86cf0c62 0x216c1bd80b10196)) (q (w 0x47c15780ef04ce 0x6c01580d9024a 0x139428d402b85fa 0x125442d86c30e2a) (w 0xbf4032812504ce 0x26438440658056 0xac07fc49501b3 0xeec1fc834100ca)))) (q (q (q (w 0x19624987168057 0x1812089c4950e11 0x3fe01580ff0702 0x3fc1c9838901b1) (w 0x8c409740d98056 0x181c00d860481ff 0x1c74010851a8257 0x4be1ec885c8043)) (q (w 0x8920afc2c106ed 0x218a107c2730962 0xfd40d14217851e 0x12e107804b09a2) (w 0x57e1ed838502bd 0x12e092804b0bed 0x68e2ca801b0ad5 0xaa107c8bf0fd5))) (q (q (w 0xe143a1422587ae 0xe14112886d050a 0xf6c1bc82e68463 0x21b41188759001a) (w 0x1eba118c385044a 0x9ce16483850072 0x9cc164838506f9 0x3c004823105ea)) (q (w 0x33c06682848463 0x22ac12484dc84e7 0x22ac021886e8493 0xaa614383768533) (w 0x1ab2157c4e50ae1 0x1d5a171c6af0036 0x1a52175c3e907ca 0xad416b42ef8132)))))) (q (q (q (q (q (w 0xb441bf423f847e 0xc0e0fe8752856b 0x120c1d487c3080d 0xc26122821106ba) (w 0x239a186c3db11cd 0xfc418430f87ae 0x139c38f431b907e 0x804190c695092e)) (q (w 0x67404787cc8647 0xa4a192c7810a6e 0xd143a482938442 0xb3412143278036) (w 0xca61eb837a8487 0x1d0a195c6e70da5 0x121c01a4331858e 0x7ec3aa43438902))) (q (q (w 0x1144102434d8482 0x21b4160800886a3 0x32406080108583 0xd6602d866a8023) (w 0xdf20d4c1a90305 0xcfc3ab435b8582 0x66c0d4435f8672 0x6a6104847708ea)) (q (w 0xdea1b4c33d1069 0xb6c2db42eb85d6 0xdae1a081a485b7 0xe4c34a80030d25) (w 0x126415643718712 0xab61b0831105ba 0xb3a16ec38b1141 0x1a82167c8ab0532)))) (q (q (q (w 0x4942fc431189ce 0xde609882c086e7 0xfe2062c45f0189 0x7841ee802b06be) (w 0x1e6434f82ef06e2 0xd6434841e1898a 0xfe41c4860486b3 0x40c06c856b067e)) (q (w 0x26438480c507ba 0x139c27287130e2a 0x8240c7810c81b3 0x10405785ea8207) (w 0x2f620980bc815f 0x1b42086c8930e91 0x6c38e418f89ca 0x9418e42098e22))) (q (q (w 0xa1c14282e4804b 0xd7e14d88e485cb 0xaa1b8c48b0041 0xefc159438d87b2) (w 0xcc61c283308567 0x9220d4c1030351 0x10bc39a42498532 0x12dc00142998e0a)) (q (w 0x1cd4215872a873f 0xec61a0885e8757 0xf3e355842f0d65 0x216c46783d90851) (w 0x224a1eac6e709ce 0xfa600d83e7824a 0xfa41f5c4e10c25 0x233c41243f58036))))) (q (q (q (q (w 0x1b4a1fec61510b6 0xb0c007829707aa 0x194c135804f05ca 0xff41cc805b024a) (w 0xb9600d81c307ea 0x6c09283e90655 0xfa6270861487ab 0xff600d83f58c26)) (q (w 0x59443743d587aa 0xd0417283d510be 0xf5627086b885cb 0xf5203bc02d00ed) (w 0x940e144038036 0xb9434240258892 0x22aa202c4e10036 0x3c0068009050e))) (q (q (w 0x704149440790aa 0xd5c110865c8813 0x1d2435180510c6a 0x4cc1d483c50316) (w 0xa7422481c3004a 0x6c24d81d9080e 0xb941a0839f068a 0xd0c1494025880a)) (q (w 0x9414b868680a3 0x3b2012c2e5080a 0x6c3a48615024a 0x23720c5c40301db) (w 0x1a844498685028a 0x138401880d7029a 0xc61cf83450036 0xc601884e50ec1)))) (q (q (q (w 0x3b40c584e10036 0x126c204868a81db 0x126c2fc418b91a2 0x6f423b843f00a2) (w 0x49409085f10bee 0x139c0c540518682 0x7661cf834500a2 0xa243f383a90359)) (q (w 0x240408c83f90562 0xd1400d83990ca6 0x1a1430981ad8682 0xf6400d84a503b2) (w 0x14448340ed81da 0xd1400d80ed0d72 0x22643374051873e 0x141c22588b50372))) (q (q (w 0x3b609783d909b6 0x126c32985cf01bd 0xe6413586850c7e 0xb4a06fc3410c26) (w 0xff424d8653015e 0x3b417e834f06c6 0x2be00d802500a2 0x37c057811f07d1)) (q (w 0x3b41b1834f05fa 0x225c00d802500a2 0xbf402880df01da 0xd8c1a7801b004a) (w 0x2be270873680a3 0x10a414e844110ed 0x23206fc4d708be 0x70c1b4844102ca)))))))) (q (q (q (q (q (q (q (w 0x37c1f08429053a 0x184c092818e81bf 0x1a1402880df0e92 0xc435c40df8036) (w 0x1802018c01b01be 0x24040d68895053a 0x1d2430983630ca6 0x129434280df0062)) (q (w 0x2072018c0250036 0xbb437740df837a 0x1441b480ed8c2a 0x59406f803082cb) (w 0x37e01884e10bee 0x6e40c681c300d9 0x112c3f788b508be 0x62c35288770682))) (q (q (w 0x92a0b2c1250da6 0x1b20c5c29d0892 0x214a0c6c68707c2 0x6340928653065a) (w 0x138427381650316 0xd041cf834506c6 0xe640188051004a 0x139c364402581be)) (q (w 0xc092803a8063 0x139c08e4051804a 0x6c00183ab00a2 0x175c3374051804a) (w 0x1a1434384e710be 0x4763e887f081bf 0x240408e84590655 0xf9c1a080df024a)))) (q (q (q (w 0x5962eb885e81bf 0x138427386150bfa 0xd0400d80df0c26 0x101a012c051004a) (w 0xa5c3f78339067e 0x5d2028c4d308b2 0x11dc19f82ab0046 0x6e422584410282)) (q (w 0x8e02888a500d6 0xcfc41a81bd0061 0x1ac018c7350b36 0x11641244051914a) (w 0x6f427386c081bf 0x1c14031833f106a 0x1ac0288141885e 0xf841ec80df114a))) (q (q (w 0x6c1b188770a0e 0xd3c00180250046 0x6c0a0800280a3 0x22940358031004a) (w 0xb3c012801b0006 0x941b183e107b2 0x1e0a06fc4d70063 0x10bc03141418cd2)) (q (w 0x10bc31640638b36 0x20ac326418b8c4a 0x23c00d85bf09ce 0x63414986d0831b) (w 0xd1400d80030316 0xef40db418d8382 0x63424d81a4831f 0xf3c035839f031e))))) (q (q (q (q (w 0x216c22f806300a2 0x60c13282510062 0xd3c01180df08c2 0xc426d8003004a) (w 0x4640c681a480c7 0xfe41ce849b023e 0xf3c1cf8363096a 0xcfc41a81bd00a2)) (q (w 0x216c452806300d6 0x94001834f0062 0x694047814081bf 0x62c2088133028a) (w 0x37c1d483c5062a 0x1ac1e780630892 0x144018885b114a 0xc60128003068a))) (q (q (w 0x1461b180330d75 0x1441ea83630065 0x1b9c3b040338036 0xcc00d80d709c2) (w 0x1461cf80250062 0x18d400d81210655 0xc40e0839f064e 0x94018803300a2)) (q (w 0xcc09d86a28067 0xce018801b0936 0xcc343801b10fa 0x138437140338062) (w 0xc00d80330f8a 0xa62019c031004a 0xc4019819f09c2 0xe001801b004a)))) (q (q (q (w 0xce19f83390ac9 0x14600580cd0569 0x1b3c36180030d89 0x35e1ee88e680c7) (w 0x18ca06fc3db0de9 0xd14122413b8132 0x51619f84288283 0x62e16f83151115)) (q (w 0x153413881ab02e9 0x53410881e50a7e 0x2840a1818103ba 0x1b4435c824103fe) (w 0xc38f80cb0d0a 0x49408c864d0162 0x4d400187448303 0x51e0a38174831b))) (q (q (w 0x12cc15e80bb0835 0x324060856e8177 0x4541d280f88193 0x204105810706f6) (w 0x63438f80e50222 0x41e0ee849d0e26 0x41c06480dd0301 0x1274389818d0e3e)) (q (w 0x1c4c0c6871f0712 0x1eec0864107893a 0x50c0648389024a 0x1c4c0c6871f020e) (w 0x12443a240c9893a 0x35c19540c98192 0x15bc0c6871f1126 0x32407180a1012a)))))) (q (q (q (q (q (w 0x127438984910e8a 0xd2405b40c9824a 0x2de1ae8357068e 0x38e1c480c10f75) (w 0x71a064c0c90d09 0x123434f410782b6 0xb5421681a50d2e 0xbbc188410d8826)) (q (w 0x1ef43ff869f07ba 0x1a4c1ac82a08223 0xa7400882ea822b 0x19ac018863f0d2a) (w 0x43413581150732 0x1a640d2836b0212 0x463ff869f10b6 0x14fc1b681ed03d1))) (q (q (w 0xa9c1b040318966 0x43602b88848213 0x78208ac057028d 0x139c35082ef018a) (w 0x72434f81110022 0x72434f868b005e 0x1652008c3730bf2 0x10ac032402f867e)) (q (w 0x1344081847280cb 0x8840ab4111889a 0x88c0084147811e 0x63e10788148303) (w 0x181a0cfc4970021 0x127400841a5824a 0x5961a08164835b 0x420dbc7bf0c0d)))) (q (q (q (w 0xd0407d41c38936 0xfcc1f7811081f7 0x1164231885b0b2a 0x55a088c8d9052e) (w 0x3f42d686af0a06 0x1c5c15882d30ec6 0x1c6403284a30926 0x1c84273871f0222)) (q (w 0x3f60d286c509ca 0xa3c25c83250b89 0x4a407e86530df2 0x18a40478679037e) (w 0x4422a84610456 0x40c24b84d9102e 0x125426887090422 0xc8c17983c3089a))) (q (q (w 0x19425184930e2e 0x139c38f81110e32 0x69436284e50e42 0x3cc0fc859481fb) (w 0x134423484d68253 0x40e08183d90776 0x70410c876b03a5 0x16520dfc08f02af)) (q (w 0x3f409481030502 0x139c38f84e50e42 0x165207ec1a50d8a 0x1b12081c3bb0786) (w 0x6a2094c1a50642 0xbc1fc41c787ee 0x113c26881c7071a 0xa04081887709b6))))) (q (q (q (q (w 0x139c38f84e50e42 0x12e2017c1a50d8a 0x19425183230cb2 0x139c38f81110e32) (w 0x69436284e50e42 0x1be414787090252 0x139c38f84930e2e 0x22d438481a50d8a)) (q (w 0x8441158629011e 0xf642ca844d09a2 0x40c24a8709005e 0x1c84273871f0502) (w 0x3f40d286c509ca 0x171425c402f8252 0x128c191819d0a6e 0x1c7c088871900ca))) (q (q (w 0x1b14272872109ce 0x19609481c1034a 0x194314811f0c0d 0xbc032c6af0226) (w 0x69436284e70e3e 0x11841db8064805f 0x1c8438f802f02f2 0x69436284e509ce)) (q (w 0x19604e80a8805f 0x276187830d0019 0x1d92054c3bf0211 0x1c4a07ec4bb096a) (w 0x97a081c71f031a 0x124400840fd81fa 0x4461df87968213 0x114a089c2c505bd)))) (q (q (q (w 0x22d408a810d00be 0x4361a0804b037a 0x21aa094c3dd10ed 0xdd4444419d8472) (w 0x71e42b83850682 0x22220e4c31908a5 0x119423a41d3858e 0x23320ecc34102be)) (q (w 0x12c0cd81c9038e 0x66c24d819c8337 0x48402580eb0112 0xe14086834103a6) (w 0x94c0da81d88113 0x74c4098089049e 0x1c62044c341070a 0xd42075c4a50946))) (q (q (w 0xc33b419b8376 0x41c048419d8cf2 0xa7c179800500ae 0x1814012860680af) (w 0xe6402a840c804b 0x15c0ce4055853e 0xb4a02bc0890682 0x46c17083ed05f2)) (q (w 0x15c1c782b3077e 0x141a082f305ee 0x7c20640578112 0xe3c00483b906c2) (w 0xb0c3a1401f8546 0x11d413a88b28123 0xcbc092811b1016 0x24408680050682))))))) (q (q (q (q (q (q (w 0x22241c782a3003e 0x1c5200fc341071e 0x114a048c7210006 0x6f445a805f022a) (w 0x15c00f819d0096 0x1384048401f8112 0x17e025810300af 0x3cc2ca80030ad5)) (q (w 0x17e02f8257025e 0x59414280fb00d9 0x4bc079800d001e 0xfac076408984ae) (w 0x12c05981bd024a 0x11940ad88dc8123 0x22d42298179032e 0x17dc02581bd106e))) (q (q (w 0x22409282fd0932 0x7c02f8091071e 0x9cc14382de80bf 0xb7a044c0cf019a) (w 0x340078091850a 0x57c04483290582 0xca416040b3870a 0x3b61c280cd101e)) (q (w 0x7c02f83410165 0x2ce1c2887280bf 0x94c0da8451021d 0x7d4179824f005a) (w 0x2cc17a80cd0f76 0xb61c283410826 0xd040cd808910ad 0x2bc39a4089870a)))) (q (q (q (w 0x1e140cd81290096 0x33417a40af870a 0xb601680af019e 0x1c32057c38f0221) (w 0x672059c7190006 0x2bc059819b00ee 0xe3c0ce407780f6 0x21d2066c2cb020e)) (q (w 0xe406680b3071e 0xd0403b82f50082 0xfb418d80d280ef 0x2bc08d812500f6) (w 0x2ce17b82f30566 0xfc01c87d90339 0xfc443d8056807f 0x20d445a819b032a))) (q (q (w 0xfc169819d037a 0xbcc1a080770826 0xfe02580b30206 0x20dc0cd883908c9) (w 0xbcc0de87d30f72 0xfb202bc03f033a 0x15c159811b107e 0xbcc17b802d007e)) (q (w 0x180a00fc01f00be 0x7e00f802d824a 0x58201fc0c90c25 0x20c413c87a30bae) (w 0x17e04c81a480af 0x187a03bc4e30d49 0xa0a059c0350242 0x1a1c0ad84bb072e))))) (q (q (q (q (w 0x1dc209815d11d2 0xb8c06a811b026a 0x3363ff88b9091e 0xe5c1c380190bed) (w 0x6606687ff0976 0x643ff87d30bed 0x11dc21f80b28033 0xd1403b81bd07ee)) (q (w 0x22e409a86af097a 0x19b424584bb02ba 0x6435684130022 0x109200cc491091e) (w 0x185203bc45b059a 0x412059c4bb0736 0x1ffc30340cd891e 0x141420081d6819f))) (q (q (w 0xd42be85730a06 0x1af42f881410442 0x7040908011068a 0x12442468011043a) (w 0x12b406680fd0ffe 0x40c05984bd0032 0x33c066834f0916 0x138c059401991d2)) (q (w 0x643ff85fd11d2 0xf4415c80748033 0x61410a882b079a 0x7ec0e081df0002) (w 0x6424581348003 0xa2c43340199172 0xd340008541075e 0x1e2c2e34001868a)))) (q (q (q (w 0x1d63c080b6806b 0xddc059c14904cd 0xf22066c3dd016f 0xbf417983f9023e) (w 0x12ec1cd85f6819f 0x3ee19f87ca81ab 0x8941ee80c500da 0x139c27286850d0e)) (q (w 0x1b600980d50d06 0x1b603683890bed 0x19e2009c4e70025 0x4c342809900da) (w 0xb6a009c0d50d06 0x2a2036c2fd07ca 0x42054c3930146 0x8b400840d5827a))) (q (q (w 0x43e0ee8010820f 0x4204ac0950021 0x72c24f40a18142 0x4560ed80108223) (w 0x42094c1430021 0x72c0a541358452 0x50e1138010827b 0x1b7a0a4c8330021)) (q (w 0x72c0be414b8396 0x21e043801082bb 0x420b0c1cb0d79 0x72c101409f813e) (w 0x2ae0e580aa82f3 0x42064c0c90021 0x194008403f807e 0x196017871c8023)))))) (q (q (q (q (q (w 0x236a0bec38900d9 0xe142d741858382 0x6961d180f8833b 0x6d604782210ef5) (w 0xbd20ddc3dd0ccd 0x1b4a04dc0a70136 0x123c36784e10376 0x222053c4950da2)) (q (w 0x7c3a24089800e 0x123c4098746838f 0x71a0e4c2d5003e 0x71e025848f05aa) (w 0x71e0e384e10391 0x71c376810d0d05 0x436247838510e6 0x226086808901d9))) (q (q (w 0x1d22076c2070e8d 0x29c24a84e50376 0x22405384e70112 0x29c24781bb01da) (w 0x15ba044c089092a 0x22341be40a7892a 0xe5444340ed8592 0xe5404b82f4821b)) (q (w 0x6ec24a83f4838f 0xcec14d80ed038e 0x123c30880af070a 0xcec14d80ed038e) (w 0xd6a076c0af070a 0xe1404e80d10652 0x3a044c0ed0112 0xe1403d875d0652)))) (q (q (q (w 0xf7c333407b81da 0x202203dc07b0112 0x434142837d01b6 0xe540768385013a) (w 0xa1203dc07b012e 0x1ec04e83610546 0xe9a03dc38501da 0x3c1eb837b00fe)) (q (w 0xe14076815f00f6 0x1fe0de88b480f7 0x3c1c282c10fd1 0x22603d83bf0772) (w 0x3400482870121 0xefc044834102be 0x1ee1c2807b0772 0x2261dd83c30581))) (q (q (w 0x214a00dc01b0319 0x33a048c3bf0772 0x1e0413f409d866a 0x224c19540d18a6e) (w 0x3419b811281b7 0x3b419e803c81db 0x3b61c488a0807b 0xe1c406830f05a1)) (q (w 0x34604780d0821b 0x432089c4e30035 0x1342086c01905fa 0xf1c0b788110312) (w 0x6261e187b282bf 0x1fc0de83790329 0xd041c2822500f6 0xc5a03fc0130926))))) (q (q (q (q (w 0xcc422688b504ee 0xe141128230831b 0x17e03f805e8377 0x61203ac15100e9) (w 0xa3c2f881610612 0x1e043a680790242 0x12e42e585c50a06 0x17c30181fd094e)) (q (w 0x1254092860500f3 0x10bc121860a80ff 0x494301812b00fe 0x494137849500be) (w 0x4ae245872880ff 0x8bc016c05f0059 0x170400c859a830b 0x71c0868610838f))) (q (q (w 0xb40c28125085a 0x6f4098805f00fe 0x124c0c2812b0026 0x1702016c18506e2) (w 0xf7443d405f87ae 0x54c016807880ff 0xb624a81250c0a 0x67a03cc129021d)) (q (w 0x3bc303402d805a 0x185402583ea81df 0x123c308810d84ae 0x54e27086108257) (w 0x436086848d0c21 0x181c1e982b706a9 0x6430584a91172 0x17c41d9828f02c2)))) (q (q (q (w 0x181407e81210212 0x4ac08681530c12 0x18542f9804b0c26 0xea07ec25704aa) (w 0x4a01dc4130932 0x10b410b410d82b6 0x16602c80128257 0x4a094c1290025)) (q (w 0x1e4009415382ea 0x35606a801280f3 0x4a026c04d0025 0x21c009415b82d6) (w 0x4c0de8834810f 0x5c60b8801282d7 0x4a001c0030c09 0xb42cc415982b2))) (q (q (w 0xe242da41758096 0xc040d183dd0552 0x15bc05382fb05ea 0x15bc0ba856d055e) (w 0x29c24585c0814f 0xbec17a856f0602 0x5d62538302814f 0x23ba0c2c1fb0469)) (q (w 0x42c00d41a38402 0x2ee0a880ba8217 0x6a0a8c4a7031d 0x7ec0ab418f836a) (w 0x6d60fd81be82af 0x1732000c0010035 0x5520dfc12b0996 0xa3c00d842d068a))))))))) (q (q (q (q (q (q (q (q (w 0x6e60dc801282ab 0x4a09fc13f0025 0x6cc00941bd837a 0x5a60b480128367) (w 0x4a02dc05b0025 0x5b4009405380a6 0x4e0b9801282db 0x230201dc03b0c09)) (q (w 0x5ce1fd883d0f92 0x29c27381250ad9 0x29c3ff86ec814f 0x1d0a0e3c5b5014f) (w 0x72617f82d3071e 0x6720e5c05b02e1 0x6cc0c1419d8682 0x86c47641838372))) (q (q (w 0x76602d82e683af 0x5aa02fc3db00bd 0x264309416b867e 0x776086855a83b7) (w 0x5c203cc0a100f1 0x4a0d0c1530342 0x5640fb4013821a 0x95c18d805683bf)) (q (w 0x177c11f88ac80af 0x8da0f0c3fb0256 0xf9416e80cb05a2 0xe4225810083cb) (w 0x341f2823710f6 0x119c00580050f4a 0x3400781c6800b 0xf0c1dd80098012)))) (q (q (q (w 0xac43b186088017 0x17ec0ba80b106fe 0x172c2e185470f8e 0x182c10084a30972) (w 0x360358099005e 0xa3c2b280330639 0x11ec1c1400f8512 0x21342e284b908fa)) (q (w 0x8440cc827b001e 0x57c268816101ea 0x98c12e8051089e 0x204411d800d10ee) (w 0x804249806b08aa 0x99c1c4816f033e 0xf7400588cd10b6 0x180c04c802f018a))) (q (q (w 0x2334133838901b2 0xf74062885b0016 0x21e2006c099005e 0x1f1c2b181e1075a) (w 0x170c2e487810e9a 0x8040cf400f8b8a 0x47c31a800f0972 0xe241128855060a)) (q (w 0x1bcc04c802f098a 0x37c41d84e50e6e 0x26401786150712 0xac41bb403389ca) (w 0x3c2b1830705ae 0x3e25c85c50b92 0x3c0ff88a10d75 0x1cdc37984c50712))))) (q (q (q (q (w 0x13941e386351076 0x264017800b07b6 0x1cb401984e50c2a 0x139438386e30666) (w 0x9c40ee83b4801f 0x18d410083250a9e 0x60c08f864f026a 0x4c410883df0356)) (q (w 0x89442a818901f6 0x139404c802f0712 0x139430a838901be 0x1082019c099005e) (w 0xe241bb4051859a 0x142080c3db059a 0xf0c1dd800b022e 0xbc199800f0066))) (q (q (w 0x1192007c4e50132 0xce102846d0366 0x186442a8051889a 0x3c1c282250682) (w 0x124c04c802f0e2a 0x222a08bc00d09ca 0xe1408b83c30112 0x1c54249800f0682)) (q (w 0x3404c802f09ca 0xf7c06e82a4822f 0x11b407d837d08ba 0x222c0c5806f09a2) (w 0xb1c0ce819508ee 0x3c1c28341022e 0x139400687150926 0x3604c802f04da)))) (q (q (q (w 0x1b0c016804b0d59 0x17f407f807e801f 0x2c46682670712 0xbc1ee80c510b6) (w 0x214a037c00d0132 0x1194236407f867e 0x62419f844d02ba 0xe24112811f10a6)) (q (w 0x264017812500de 0xe2406f819f001a 0x11ca06ec099005e 0x342fe40ff8306) (w 0x12c2fd411781ba 0x45c098c02d0097 0x1d40a840dd81ba 0x7f440a824d0b8a))) (q (q (w 0x3b43524075885e 0xc7c1d4808f00ea 0x197c36586d307b6 0x1bc08c863d001e) (w 0x3404c802f0016 0x1b0436480dd033e 0x1d600685fd001a 0xb601681250095)) (q (w 0x196440a404b80ea 0x13b40f9407583fa 0x10c403a86a50352 0x23c24986c70b3e) (w 0x98400786c10096 0x214c0c48211067e 0xe24112800d01be 0x17f40cf8099005e)))))) (q (q (q (q (q (w 0x17f2007c02d001a 0x2c080800d0262 0x264017804b001e 0x15b406085fc801f) (w 0x6740e9837d0072 0xcc1c28341058e 0x8940068853089a 0x26401783850c32)) (q (w 0x36037800f0682 0x340dd818d00a1 0xd0404c802f0c32 0x222a006c06f001e) (w 0xf0c1c283410926 0x264017800f0112 0x512006c495001a 0xe240be88fb0f22))) (q (q (w 0x3406d84e70c26 0x23ec3c8807e801f 0x3c2fe838902fa 0x342007c00d01b6) (w 0x171408f86330b7e 0xea406482010296 0x139c39a84a30532 0x139c06c8613001a)) (q (w 0x33a007c00f001a 0x35c1b7402d8672 0xe24066403387ba 0x3c2fe800d01b6) (w 0xf240f281a0801f 0x1e942068869053e 0xe140ec805b0592 0x27408f80e30682)))) (q (q (q (w 0x3c4668039870a 0x3e00680db07ba 0x3c00684e70c25 0x18a007c00f0bfa) (w 0x12d4007810309ce 0x1ec066400f801a 0x3c00680db0702 0x14624c800e8097)) (q (w 0x8f422a84d701b5 0x170c3e380510e56 0x3ac06482990296 0x1cd4382804b005e) (w 0x68a037c00d09ce 0x8fc09d8289043e 0xc141df80bd023e 0xd9421484870696))) (q (q (w 0x1bc1e583e107b2 0x158c028872b07f6 0x1724281836d0f8e 0xadc0a585cb0b86) (w 0x1cd438282990192 0x3444980db09ce 0xe4c02580eb005e 0xd82028c0f7001e)) (q (w 0x3d403e8007035e 0x214c1d38499041a 0xfe408f8119067e 0x341c980db0f22) (w 0x1c1858090800f 0x144006800f01b6 0x114426a80fe800f 0x1a942dc883902f6))))) (q (q (q (q (w 0x12c01782b704fa 0xf2c36086c9085e 0xcfc05483e30c7a 0x1c1f083d910a6) (w 0x144006800f01b6 0x76a003c00f035a 0x12c017800709ce 0x10a2003c0070bfa)) (q (w 0x199c15983b905fe 0x1c24c84e701b6 0xd7a028c00f001a 0x10a4057861301c2) (w 0x139c02883e107b2 0x3c003838f01b6 0xbfc0484051801a 0x1c24c80db0cce))) (q (q (w 0x1be028800f001a 0x12641c7803d0391 0xf841ec88530536 0x12c003805100de) (w 0x1e00680db001e 0x3e00680db10b6 0x3c1f083dd059d 0x3e00680db000e)) (q (w 0x26c00881570c65 0xefc05780350106 0x1ae40818429071e 0xedc11d83dd07c2) (w 0x1fbc0d588d909ae 0x139c00783410762 0x36c0038459052e 0x5a42114011801a)))) (q (q (q (w 0x12641c7811d05d2 0xec426b83dd00c6 0x1164008800f0682 0x3425a80db000e) (w 0x3e0068612800f 0xf741c080b3026d 0x137419780328023 0xd61ee8381026e)) (q (w 0x3e0038125001d 0x204401ec003005d 0x22f2025c007024a 0x20542e58503028e) (w 0x8c00786050bf6 0x1c092804b04a2 0x23240c08278801f 0x56c0a4805c8047))) (q (q (w 0x48408780ad02c6 0x96406a8107024e 0x1c0de812504a2 0x3c0de8023001e) (w 0x49401e83dd000e 0x46008800f800e 0x8e00381250bf5 0x194401ec2b70c05)) (q (w 0xd9a025c4dd08aa 0xdb402583cb007a 0xa4430584b90b86 0xbc07580230236) (w 0x1c09282bb0022 0xee01d860a8047 0x3c092834f0046 0x151c12d4023800e))))))) (q (q (q (q (q (q (w 0xbc07584b90b96 0xec00382bb0022 0x3c092834f0046 0x6b40074011800e) (w 0xce4004400f8022 0x6f442f83130023 0x3c011c459052e 0x494003400f800e)) (q (w 0x240b581108077 0x3c097825701e6 0xf600684b5000e 0x13e2025c08700ad) (w 0x7417882d9008e 0x169c1e683d10aba 0xadc40382950ca2 0x17c42f083a10c12))) (q (q (w 0x1c407b860d0c16 0x11e144801d81a6 0xd82028c85d000d 0x2ac0a68159008e) (w 0x20e4058880b011a 0x49c12b80eb005e 0x56400e4047800e 0x7d441880b1029a)) (q (w 0x11440cc831d0512 0x46c182801f008e 0x484075802f067e 0x5ac02883f1024e) (w 0x3cc00483bf024a 0x15d4003812f04ae 0xd40b5827900d6 0x3cc004804b007a)))) (q (q (q (w 0x1c0078257025e 0x1c0118007037a 0xec00683f4801f 0x5b2007c00f001b) (w 0x66c0cb800502c6 0x22d40b283dd10f6 0x6f423a846105da 0xb5400f80250682)) (q (w 0x160038125001e 0x241dc83d90ccd 0xbb423a86d50536 0xe3c1a08165037a) (w 0x3c003800500f6 0x14c0e34005801a 0x65c0a94007809a 0x3ec004400d8322))) (q (q (w 0xe4062800a801f 0x682005c3dd119a 0x4a00ec1710086 0x2fc12e80070306) (w 0x4e08681f703e6 0xf74140802b001d 0xe0403d80b6801f 0x28c053401f8092)) (q (w 0x1d1c1ee801e8047 0x9645c8610803f 0x9a40bc402b823e 0x89406f8008805f) (w 0x6ac0da403581f6 0x7d423286b708e6 0x6d42ad86b68073 0x11dc23681ab083e))))) (q (q (q (q (w 0xe6226837d0072 0xee05880cb01e1 0x574017851b0072 0xfcc3258189048e) (w 0xd41ed83df00be 0x134c1c4863104da 0x9401583a9005f 0xae45c82071172)) (q (w 0xcfc004829700d9 0x1d1c47d87910682 0x22e401283890056 0x49401240098752) (w 0x940f580090d9e 0xf0401787468013 0xae3088389001e 0xac3a284e3003d))) (q (q (w 0x17b4030864a803f 0x8cc18f81230232 0x240078747005e 0x18c410c86eb0e72) (w 0xca004c6110712 0x138c3a383dd005a 0x14040f380090e8a 0x61429a853b0a7e)) (q (w 0x18c400f8711011e 0xe240b381fb0382 0x8ca004c6110e66 0x3c3a3802f11c6) (w 0x1adc1c480cb02ce 0x1d1a007c6110012 0x3c3a284e30dd2 0x184400486b702ce)))) (q (q (q (w 0x59c01582068013 0x3e00480490e8e 0x1dc00fc233005d 0x1f6c271814d0e8a) (w 0x1c440c285350a7e 0x1d1c0e081fb001e 0x240ee80490d6e 0x2631881670c22)) (q (w 0x184401d875d003d 0x2403d87110c62 0x1d1c03986cf040e 0x2403d86110016) (w 0x13c0e986ec8017 0xe2c1a0800b025a 0x1842004c6110012 0x22e4004800b823e))) (q (q (w 0x22d2007c0210013 0x3643b81b9001a 0x8a00fc10d03ed 0x53401b4021812e) (w 0x7440b682b900ce 0x2f40d8402387fe 0x1c0c3758729051a 0xf341e880230e8e)) (q (w 0x1642f680690796 0x70439c86eb008a 0x2e412086110e06 0x14842a185a90356) (w 0x22c04284e30a8a 0x1f940c3813303ae 0x7ec1a685410a6e 0x16ec10c80990e8a)))))) (q (q (q (q (q (w 0x1adc0b380a50c96 0x54a011c0090e3a 0x150429b87e50266 0x7ec004871d069a) (w 0x6ac01186b702ce 0x864052864b0b76 0x1adc0b380090e3a 0x5fa011c611034e)) (q (w 0x4cc08e815b065e 0x16ec3f280990356 0x150429b81fb0432 0x76424c81a7069a) (w 0xe6402d834105d2 0x29432586110046 0x2438e86b702ce 0x1c440c781a68047))) (q (q (w 0x29432582410046 0x1c7435b816703f6 0x82011c6110012 0x8c1c980e503be) (w 0xafc0ad402b8c22 0x71443b81b9027e 0x174405484e30e8e 0x1b3c00787450056)) (q (w 0x3e308802300e6 0x6941ec82ad07f1 0x1d1c41c817b01f2 0x2043a2811f09c6) (w 0x14c04b80bf092a 0xe4c08c800f000e 0x1cc36786110046 0x6c0398192800f)))) (q (q (q (w 0x2438e80070e22 0xae08581a6801f 0x3c3a3877f0c96 0x1844011801f0e66) (w 0x1c7438180070e22 0xac399400f8012 0x192c27187470026 0x1844011800f0186)) (q (w 0x1c4400d80730d9e 0x2438e8703000e 0x7c4134813c800f 0x126401081590396) (w 0x1c743a381130e22 0x49436781190012 0x103401186e501ca 0x1c308805b0732))) (q (q (w 0x77c0dc81cc801f 0x2400f800f1072 0xe641a081d90046 0xb4a007c611000e) (w 0x4340f7874701e6 0xa438881710226 0x3c2e880c70546 0x10340ec81250d9e)) (q (w 0x1c1cc834100b6 0x1844004871d0046 0x1c0828391000f 0x4e2468006801f) (w 0x7d200fc11b0521 0x2c400f85fb01fa 0x17f4009860902aa 0x1ffc305800f01de))))) (q (q (q (q (w 0x7e00380190012 0xd1407380010425 0x86c00387ff0c1a 0x3bc007801b003e) (w 0x6fc3f940018012 0x1e043a681cf109a 0x5340b9883d0b4e 0x2c400085fb03ee)) (q (w 0xa3c1fd8155085a 0x7c10d80130c12 0x643ff860b095e 0x3bc00783450036) (w 0x1c12f80070012 0x600280070ffe 0x672003c33f0021 0x40e1400980b6))) (q (q (w 0x4600081ac801f 0x252009c0050e21 0x405040198002 0x860008138803f) (w 0x67a011c0010211 0x408a40298002 0xb600081428057 0x27a017c0010125)) (q (w 0x401f40338002 0xde0008128806b 0x1e201cc00101a9 0x1e9401340018002) (w 0x16c0728019003e 0x71a00fc00f0716 0x143944027806e 0x740608026806f)))) (q (q (q (w 0x76402d801f0592 0x241c4807b0682 0x138c01480348013 0x4940f586ce803f) (w 0x7c0db8005004a 0x4940018166804b 0x94008836300c6 0x82001c023003e)) (q (w 0xda00fc1770a4a 0xa43a24021801e 0x240664025800a 0x1d1c308871d0712) (w 0x260018413000a 0xac4144803101d1 0x76417480b90482 0xecc08c83410c96))) (q (q (w 0xd1408f83990c62 0x9402d80110026 0x1430886b70012 0x2e002800a804f) (w 0x53c00a8443003d 0x20f416c88c10256 0x1f1c25f85610b46 0xecc1a985730af2)) (q (w 0x440098345051e 0x10b415b800b0c62 0x941fd80270e06 0x104c00486610042) (w 0x2e00286b70e72 0xb4c020802b01c9 0xd040ec82ff003a 0x1d1c262800f00b6)))))))) (q (q (q (q (w 0xb543b280030c22 0x241b180250826 0xba00ac0050c22 0x5043f980170766) (w 0x20f40b985a70f02 0x55405d80b503c6 0x10b40088013068a 0xfec00580150e06)) (q (w 0x1adc00480250042 0x1ba43084009800a 0xc00280090e8e 0x16c20a400b80ca) (w 0x20f440f87f2802b 0x18c41d980150e06 0xe40e380330032 0x7dc41c814d02b2))) (q (q (w 0x6c2bf87290ba2 0x1d1c0088013068a 0x71200ac00f0006 0x14c3a3800d00aa) (w 0x2c30880150006 0x22a2006c009000a 0x2c42b981f70f8e 0x3438181550fe6)) (q (w 0x401686310766 0x15fc3948611002a 0x4c00583450036 0x2400287470022) (w 0x1cca000c00f0006 0x1c743a380010092 0x2382004c003000a 0xbfc08e81d500b6)))) (q (w 0x1ccc22c8297000e 0x4410480010e8e 0x14308800906c6 0x59c0118003001e) (w 0x23000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h44 h64 h80 h81 h92 h112 h116 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1407,Z2548,(R Z3927 u12 12)⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),(R Z4029 u20 20)⟩,⟨(R Z694 u16 16),(R u101 Z1898 101),Z3337,Z4109⟩,⟨(R u85 Z1073 85),(R u112 Z2250 112),Z3718,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1519,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3946⟩,⟨Z499,Z1752,(R u57 Z3000 57),Z4048⟩,⟨(R u112 (R u80 Z819 80) 112),(R u37 Z1959 37),Z3465,Z4132⟩,⟨(R u85 Z1156 85),(R u37 Z2284 37),Z3778,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1559,Z2770,Z3968⟩,⟨Z542,Z1796,(R u57 Z3117 57),Z4067⟩,⟨Z922,(R u120 (R u112 Z2054 112) 120),Z3574,Z4160⟩,⟨(R u57 Z1239 57),(R u112 Z2367 112),Z3854,(R u57 Z1239 57)⟩⟩,⟨⟨Z261,Z1597,(R u120 Z2841 120),Z4003⟩,⟨(R u80 Z602 80),Z1866,(R u64 Z3265 64),Z4087⟩,⟨(R Z985 u81 81),(R Z2165 u105 105),Z3656,(R Z985 u81 81)⟩,⟨Z1343,(R u112 Z2416 112),(R Z3895 u12 12),Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1475 85),(R Z2563 u58 58),(R Z3932 u12 12)⟩,⟨Z469,Z1712,(R (R u57 Z2929 57) u58 58),Z4034⟩,⟨Z724,(R u37 Z1907 37),Z3352,Z4114⟩,⟨(R u21 Z1081 21),(R u112 Z2256 112),Z3724,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,(R (R Z2645 u116 116) u123 123),Z3951⟩,⟨Z505,Z1759,(R u57 Z3010 57),Z4052⟩,⟨(R u80 Z824 80),(R u37 Z1972 37),Z3496,Z4145⟩,⟨(R u85 Z1170 85),Z2329,Z3789,(R u85 Z1170 85)⟩⟩,⟨⟨Z154,Z1565,(R u120 Z2791 120),Z3975⟩,⟨Z547,Z1800,(R u64 Z3162 64),Z4072⟩,⟨(R Z930 u81 81),(R u57 Z2074 57),Z3586,Z4167⟩,⟨(R u57 Z1251 57),Z2380,Z3863,(R u57 Z1251 57)⟩⟩,⟨⟨Z308,Z1603,(R u120 Z2889 120),Z4015⟩,⟨Z621,(R Z1870 u116 116),(R u64 (R (R Z3288 u48 48) u56 56) 64),Z4092⟩,⟨Z1021,(R Z2193 u44 44),Z3665,Z1021⟩,⟨Z1364,Z2425,Z3906,Z1364⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1500,(R (R Z2590 u113 113) u116 116),(R Z3937 u12 12)⟩,⟨Z479,Z1727,(R u122 (R u121 Z2976 121) 122),Z4038⟩,⟨(R Z749 u16 16),(R u101 Z1932 101),Z3410,Z4121⟩,⟨(R u85 Z1106 85),(R u112 Z2261 112),Z3749,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1541,Z2661,Z3958⟩,⟨Z512,Z1765,(R u57 Z3014 57),Z4057⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,Z3521,Z4149⟩,⟨Z1213,Z2347,Z3816,Z1213⟩⟩,⟨⟨Z177,Z1583,(R u120 Z2795 120),(R Z3981 u20 20)⟩,⟨Z559,Z1814,(R (R Z3208 u125 125) u128 128),Z4077⟩,⟨Z956,Z2135,Z3619,Z956⟩,⟨(R Z1310 u58 58),Z2400,Z3871,(R Z1310 u58 58)⟩⟩,⟨⟨Z406,(R Z1627 u16 16),(R u120 (R Z2908 u116 116) 120),(R Z4020 u20 20)⟩,⟨Z654,(R u37 (R Z1888 u5 5) 37),Z3321,Z4100⟩,⟨(R (R Z1039 u92 92) u116 116),Z2201,Z3672,(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u112 (R u80 Z2468 80) 112),(R Z3918 u12 12),(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1512,Z2616,Z3941⟩,⟨Z491,Z1735,(R u122 (R u121 Z2980 121) 122),Z4043⟩,⟨(R u112 (R u80 Z810 80) 112),(R u101 Z1939 101),Z3454,Z4126⟩,⟨(R u85 Z1110 85),(R u112 Z2267 112),Z3763,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1551,(R u37 (R u21 Z2720 21) 37),Z3964⟩,⟨Z531,Z1774,(R (R Z3076 u44 44) u58 58),Z4063⟩,⟨(R Z904 u20 20),(R u120 (R u112 Z2045 112) 120),Z3568,Z4156⟩,⟨(R u120 Z1221 120),(R u112 Z2356 112),Z3823,(R u120 Z1221 120)⟩⟩,⟨⟨Z184,Z1588,(R u120 Z2837 120),Z3993⟩,⟨(R u80 Z592 80),(R Z1842 u44 44),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4081⟩,⟨Z970,(R (R Z2141 u44 44) u58 58),Z3637,Z970⟩,⟨(R Z1314 u58 58),(R u112 Z2411 112),Z3881,(R Z1314 u58 58)⟩⟩,⟨⟨Z429,(R (R Z1654 u92 92) u128 128),(R u57 Z2920 57),(R Z4024 u20 20)⟩,⟨(R Z668 u69 69),(R u101 Z1892 101),Z3327,Z4104⟩,⟨(R u85 Z1060 85),(R Z2218 u105 105),Z3712,(R u85 Z1060 85)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R u112 Z2482 112) u128 128),(R Z3923 u12 12),(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1415 u12 12) u20 20),Z2551,(R Z3928 u12 12)⟩,⟨Z459,(R u37 (R u1 Z1678 1) 37),(R u57 Z2926 57),(R Z4031 u20 20)⟩,⟨(R Z697 u16 16),(R u101 (R Z1904 u69 69) 101),Z3339,Z4111⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2251,Z3719,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1527,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3947⟩,⟨Z500,Z1753,(R u57 Z3001 57),Z4049⟩,⟨(R u112 (R u80 Z821 80) 112),(R u37 Z1961 37),Z3467,Z4141⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3780,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1560,Z2771,Z3970⟩,⟨Z544,Z1797,Z3129,Z4068⟩,⟨Z923,(R u120 (R u112 Z2057 112) 120),Z3577,Z4161⟩,⟨(R u57 Z1242 57),(R u112 Z2369 112),Z3858,(R u57 Z1242 57)⟩⟩,⟨⟨Z262,Z1598,Z2849,Z4006⟩,⟨(R u80 Z604 80),(R Z1867 u116 116),(R u64 Z3268 64),Z4088⟩,⟨(R Z988 u81 81),Z2170,Z3658,(R Z988 u81 81)⟩,⟨Z1349,(R u112 Z2418 112),(R Z3900 u20 20),Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),(R Z2565 u58 58),(R Z3933 u12 12)⟩,⟨Z476,Z1723,(R u122 (R u121 Z2973 121) 122),Z4035⟩,⟨Z737,(R u37 Z1908 37),Z3399,Z4116⟩,⟨(R u21 Z1083 21),Z2258,Z3742,(R u21 Z1083 21)⟩⟩,⟨⟨Z87,Z1536,Z2649,Z3953⟩,⟨Z506,Z1760,(R u57 Z3011 57),Z4053⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z3500,Z4146⟩,⟨Z1182,Z2335,Z3791,Z1182⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z1570,(R u120 Z2792 120),Z3978⟩,⟨Z548,Z1801,Z3166,Z4073⟩,⟨(R Z934 u81 81),(R u57 Z2076 57),Z3613,(R Z934 u81 81)⟩,⟨Z1288,Z2382,Z3864,Z1288⟩⟩,⟨⟨Z309,Z1605,(R u120 Z2901 120),(R Z4017 u20 20)⟩,⟨Z622,(R u37 Z1873 37),Z3317,Z4097⟩,⟨(R Z1036 u92 92),(R Z2194 u44 44),Z3666,(R Z1036 u92 92)⟩,⟨Z1365,Z2428,Z3910,Z1365⟩⟩⟩,⟨⟨⟨Z35,Z1501,Z2594,(R Z3938 u12 12)⟩,⟨(R Z480 u12 12),Z1728,(R u122 (R u121 Z2977 121) 122),Z4039⟩,⟨(R u80 Z751 80),(R u101 Z1934 101),Z3412,Z4122⟩,⟨(R u85 Z1107 85),(R u112 Z2262 112),Z3752,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1543,(R u37 (R u21 Z2710 21) 37),Z3959⟩,⟨Z525,Z1770,(R u57 Z3015 57),Z4058⟩,⟨Z883,Z2024,Z3524,Z4151⟩,⟨(R u120 Z1215 120),Z2348,Z3817,(R u120 Z1215 120)⟩⟩,⟨⟨Z181,Z1584,Z2804,Z3983⟩,⟨Z560,Z1817,Z3211,Z4078⟩,⟨(R Z957 u20 20),(R (R Z2138 u44 44) u58 58),Z3620,(R Z957 u20 20)⟩,⟨(R Z1311 u58 58),Z2401,Z3872,(R Z1311 u58 58)⟩⟩,⟨⟨(R u1 Z408 1),(R u80 Z1635 80),(R (R u120 Z2909 120) u128 128),(R Z4021 u20 20)⟩,⟨Z657,(R u101 Z1889 101),Z3322,Z4101⟩,⟨(R (R Z1040 u92 92) u116 116),Z2205,Z3707,(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u112 (R u80 Z2470 80) 112),(R Z3919 u12 12),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1513,Z2618,(R Z3943 u20 20)⟩,⟨Z492,Z1749,(R u122 (R u121 Z2981 121) 122),Z4044⟩,⟨(R u112 (R u80 Z813 80) 112),(R u101 Z1941 101),Z3456,Z4128⟩,⟨(R u85 Z1111 85),(R u112 Z2268 112),Z3774,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1553,(R u101 (R u85 Z2736 85) 101),Z3965⟩,⟨Z532,Z1782,(R (R (R (R Z3103 u92 92) u116 116) u123 123) u128 128),Z4064⟩,⟨(R Z906 u20 20),(R u112 Z2048 112),Z3569,Z4157⟩,⟨(R u120 Z1223 120),(R u112 Z2358 112),Z3830,(R u120 Z1223 120)⟩⟩,⟨⟨Z187,Z1589,(R u120 Z2838 120),Z3995⟩,⟨Z593,(R Z1844 u44 44),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4082⟩,⟨Z971,(R Z2142 u58 58),Z3645,Z971⟩,⟨(R u122 Z1334 122),(R u112 Z2413 112),Z3887,(R u122 Z1334 122)⟩⟩,⟨⟨(R u65 Z434 65),Z1659,(R u57 Z2921 57),(R Z4026 u20 20)⟩,⟨Z671,(R u101 Z1894 101),Z3328,Z4106⟩,⟨(R u85 Z1062 85),(R (R Z2219 u105 105) u123 123),Z3713,(R u85 Z1062 85)⟩,⟨Z1395,(R u57 Z2490 57),(R Z3924 u12 12),Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1456 21),Z2557,(R Z3929 u12 12)⟩,⟨Z465,(R u101 (R u65 Z1692 65) 101),(R u57 Z2927 57),(R Z4032 u20 20)⟩,⟨(R u80 Z698 80),Z1905,Z3341,Z4112⟩,⟨Z1076,(R u112 Z2254 112),Z3721,Z1076⟩⟩,⟨⟨(R u65 Z67 65),Z1530,(R (R Z2643 u113 113) u116 116),Z3949⟩,⟨Z502,Z1754,(R u57 Z3002 57),Z4050⟩,⟨(R u112 (R u80 Z822 80) 112),(R u37 Z1969 37),Z3488,Z4142⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3784,(R u85 Z1166 85)⟩⟩,⟨⟨Z141,Z1561,(R Z2777 u56 56),Z3973⟩,⟨Z545,Z1798,Z3158,Z4069⟩,⟨Z924,(R u57 Z2067 57),Z3578,Z4165⟩,⟨(R u57 Z1245 57),(R u112 Z2370 112),Z3859,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z297 u69 69),Z1599,Z2858,Z4011⟩,⟨(R Z615 u92 92),(R Z1868 u116 116),(R u64 Z3271 64),Z4089⟩,⟨Z1016,(R Z2191 u44 44),Z3661,Z1016⟩,⟨Z1362,Z2420,Z3901,Z1362⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1487 85),(R Z2566 u58 58),(R Z3934 u12 12)⟩,⟨Z477,Z1724,(R u122 (R u121 Z2974 121) 122),Z4036⟩,⟨(R Z745 u16 16),(R u37 Z1910 37),Z3401,Z4117⟩,⟨(R u85 Z1103 85),Z2259,Z3745,(R u85 Z1103 85)⟩⟩,⟨⟨Z88,Z1537,Z2650,Z3954⟩,⟨Z507,Z1761,(R u57 Z3012 57),Z4054⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),Z3505,Z4147⟩,⟨Z1190,Z2336,Z3792,Z1190⟩⟩,⟨⟨Z175,Z1572,(R u120 Z2793 120),Z3979⟩,⟨Z554,Z1808,(R u64 Z3172 64),Z4074⟩,⟨Z936,(R u57 Z2080 57),Z3614,Z936⟩,⟨Z1296,Z2395,Z3866,Z1296⟩⟩,⟨⟨(R Z378 u16 16),Z1606,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z4018 u20 20)⟩,⟨(R Z642 u5 5),(R u37 Z1874 37),Z3318,Z4098⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z2195 u44 44),Z3668,(R (R Z1037 u92 92) u116 116)⟩,⟨Z1366,Z2434,Z3915,Z1366⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1506,Z2610,(R Z3939 u12 12)⟩,⟨Z488,Z1729,(R u122 (R u121 Z2978 121) 122),Z4040⟩,⟨(R u80 Z754 80),(R u101 Z1936 101),Z3427,Z4123⟩,⟨(R u85 Z1108 85),Z2264,Z3756,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1546,(R u37 (R u21 Z2716 21) 37),Z3960⟩,⟨Z528,Z1771,Z3052,Z4059⟩,⟨Z901,(R u112 Z2042 112),Z3563,Z4152⟩,⟨(R u120 Z1217 120),Z2349,Z3818,(R u120 Z1217 120)⟩⟩,⟨⟨Z182,Z1585,Z2806,Z3985⟩,⟨Z561,Z1818,Z3257,Z4079⟩,⟨(R Z959 u20 20),(R Z2139 u44 44),Z3632,(R Z959 u20 20)⟩,⟨(R Z1312 u58 58),(R Z2406 u48 48),Z3875,(R Z1312 u58 58)⟩⟩,⟨⟨(R u1 Z411 1),(R u80 Z1640 80),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z4022 u20 20)⟩,⟨(R Z665 u69 69),(R u101 Z1890 101),Z3323,Z4102⟩,⟨(R (R Z1041 u92 92) u116 116),Z2214,Z3708,(R (R Z1041 u92 92) u116 116)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u112 (R u80 Z2476 80) 112),(R Z3920 u12 12),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z61,Z1514,Z2619,Z3944⟩,⟨Z495,Z1750,(R u122 (R u121 Z2982 121) 122),Z4045⟩,⟨(R u80 Z815 80),Z1957,Z3458,Z4130⟩,⟨(R u85 Z1112 85),Z2273,Z3775,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1556,(R u101 (R u85 Z2742 85) 101),Z3966⟩,⟨(R Z533 u12 12),Z1785,(R u57 Z3106 57),Z4065⟩,⟨Z920,(R u120 Z2049 120),Z3570,Z4158⟩,⟨(R u120 Z1226 120),(R u112 Z2359 112),Z3833,(R u120 Z1226 120)⟩⟩,⟨⟨Z189,Z1592,(R u120 Z2839 120),Z3997⟩,⟨(R u80 Z596 80),Z1857,(R (R Z3261 u125 125) u128 128),Z4083⟩,⟨Z972,(R (R Z2143 u44 44) u58 58),Z3652,Z972⟩,⟨(R (R Z1335 u89 89) u92 92),(R u112 Z2414 112),Z3888,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z2922 57),(R Z4027 u20 20)⟩,⟨Z678,(R u101 Z1895 101),Z3330,Z4107⟩,⟨(R u85 Z1066 85),(R (R Z2220 u105 105) u123 123),Z3715,(R u85 Z1066 85)⟩,⟨Z1398,Z2511,(R Z3925 u12 12),Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1461 21),(R Z2562 u58 58),(R Z3930 u12 12)⟩,⟨Z466,(R u101 (R u65 Z1698 65) 101),(R u57 Z2928 57),(R Z4033 u20 20)⟩,⟨(R u80 Z700 80),(R u37 Z1906 37),Z3345,Z4113⟩,⟨(R u21 Z1077 21),(R u112 Z2255 112),Z3722,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1532,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3950⟩,⟨Z503,Z1756,(R u57 Z3003 57),Z4051⟩,⟨(R u112 (R u80 Z823 80) 112),(R u37 Z1971 37),Z3495,Z4143⟩,⟨(R u85 Z1168 85),(R (R Z2325 u105 105) u125 125),Z3786,(R u85 Z1168 85)⟩⟩,⟨⟨Z148,Z1563,(R u120 Z2790 120),Z3974⟩,⟨Z546,Z1799,(R u64 Z3160 64),Z4071⟩,⟨Z925,(R u57 Z2070 57),Z3579,Z4166⟩,⟨(R u57 Z1248 57),(R u112 Z2371 112),Z3861,(R u57 Z1248 57)⟩⟩,⟨⟨Z305,Z1600,(R u120 Z2888 120),Z4013⟩,⟨Z619,(R Z1869 u116 116),(R u64 Z3277 64),Z4090⟩,⟨Z1018,(R Z2192 u44 44),Z3663,Z1018⟩,⟨Z1363,Z2424,Z3903,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1496 u89 89) u125 125),(R Z2567 u58 58),(R Z3935 u12 12)⟩,⟨Z478,Z1726,(R u122 (R u121 Z2975 121) 122),Z4037⟩,⟨(R Z747 u16 16),Z1931,Z3408,Z4119⟩,⟨(R u85 Z1104 85),(R u112 Z2260 112),Z3746,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z100 1),Z1538,Z2655,Z3955⟩,⟨Z510,Z1763,(R u57 Z3013 57),Z4055⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1996 101),Z3517,Z4148⟩,⟨Z1196,Z2346,Z3810,Z1196⟩⟩,⟨⟨Z176,Z1580,(R u120 Z2794 120),Z3980⟩,⟨Z558,Z1813,(R Z3183 u58 58),Z4076⟩,⟨Z954,Z2117,Z3615,Z954⟩,⟨Z1302,Z2399,Z3868,Z1302⟩⟩,⟨⟨(R u80 Z396 80),(R u64 Z1613 64),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4019 u20 20)⟩,⟨Z651,(R u37 Z1879 37),Z3319,Z4099⟩,⟨(R Z1038 u116 116),Z2196,Z3670,(R Z1038 u116 116)⟩,⟨Z1384,(R u112 (R u80 Z2465 80) 112),Z3916,Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1511,Z2615,Z3940⟩,⟨Z489,Z1732,(R u122 (R u121 Z2979 121) 122),Z4042⟩,⟨(R u112 (R u80 Z807 80) 112),(R u101 Z1937 101),Z3449,Z4125⟩,⟨(R u85 Z1109 85),(R u112 Z2266 112),Z3757,(R u85 Z1109 85)⟩⟩,⟨⟨Z113,Z1547,(R u37 (R u21 Z2719 21) 37),(R Z3963 u20 20)⟩,⟨Z530,Z1773,(R u64 Z3070 64),Z4062⟩,⟨Z903,(R u120 Z2043 120),Z3564,Z4153⟩,⟨Z1219,(R Z2353 u48 48),Z3820,Z1219⟩⟩,⟨⟨Z183,Z1586,(R Z2830 u56 56),Z3987⟩,⟨Z563,(R Z1839 u44 44),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4080⟩,⟨Z967,(R (R Z2140 u44 44) u58 58),Z3635,Z967⟩,⟨(R Z1313 u58 58),(R u112 Z2409 112),Z3876,(R Z1313 u58 58)⟩⟩,⟨⟨(R u1 Z417 1),(R u80 Z1646 80),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R Z4023 u20 20)⟩,⟨(R Z666 u69 69),(R u101 Z1891 101),Z3325,Z4103⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2217 u105 105) u123 123),Z3710,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u112 (R u80 Z2479 80) 112),(R (R Z3922 u12 12) u20 20),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1517,Z2639,Z3945⟩,⟨Z497,Z1751,(R u122 Z2998 122),Z4047⟩,⟨(R u112 (R u80 Z816 80) 112),Z1958,Z3463,Z4131⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3776,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1558,Z2753,Z3967⟩,⟨Z541,Z1788,(R u57 Z3112 57),Z4066⟩,⟨Z921,(R u120 (R u112 Z2051 112) 120),Z3572,Z4159⟩,⟨(R u120 Z1227 120),(R u112 Z2366 112),Z3835,(R u120 Z1227 120)⟩⟩,⟨⟨Z258,Z1595,(R u120 Z2840 120),Z4001⟩,⟨(R u80 Z598 80),(R Z1865 u116 116),(R (R Z3263 u123 123) u125 125),Z4084⟩,⟨Z980,Z2161,Z3653,Z980⟩,⟨Z1341,(R u112 Z2415 112),Z3891,Z1341⟩⟩,⟨⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),(R Z4028 u20 20)⟩,⟨Z681,(R u101 Z1896 101),Z3331,Z4108⟩,⟨(R u85 Z1068 85),(R (R Z2222 u105 105) u123 123),Z3716,(R u85 Z1068 85)⟩,⟨Z1401,Z2541,(R Z3926 u12 12),Z1401⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
