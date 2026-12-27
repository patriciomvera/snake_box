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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362659) (lf 57349) (lf 57349)) (lf 3288703013) (lf 5167947789) (lf 8523849851)) (node (node (lf 918828892453707908) (lf 13423370312) (lf 918828892453707908) (lf 918828892453707908)) (lf 1499191) (lf 12618104419007622332438) (lf 3490073)) (node (lf 84023517546408279781031942) (lf 9298023808194401697948) (lf 14967038111) (lf 3293515)) (node (lf 1581215) (lf 8412670172896167502018) (lf 15906676909) (lf 3416479))) (node (node (node (lf 4630683653) (lf 14362673238) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 6375989319) (lf 8523833439)) (node (node (lf 7674638247921714299016) (lf 17046683715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524279136309) (lf 16711885013) (lf 3162407)) (node (lf 153933104447496) (lf 96114251527134608856891438) (lf 6913040483) (lf 3539287)) (node (lf 95119098552453) (lf 113812943986823) (lf 140203773452495) (lf 9664225296))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 14027448521) (lf 211114689265728)) (node (node (lf 3556941829) (lf 136353669906516) (lf 3556941829) (lf 3556941829)) (lf 12685107355) (lf 68725718605853) (lf 3506485)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 1892455) (lf 3506533)) (node (lf 96218610196615) (lf 12101424440460528091144) (lf 1007715) (lf 13087506460))) (node (node (node (lf 4899086345) (lf 136351656640566) (lf 4899086345) (lf 4899086345)) (lf 3557187603) (lf 51132995625029) (lf 3383707)) (node (node (lf 954862087519248516) (lf 15435915366) (lf 954862087519248516) (lf 954862087519248516)) (lf 68723570745373) (lf 139103053652125) (lf 3506497)) (node (lf 34636696870935) (lf 1613893) (lf 57731273498697) (lf 3482023)) (node (lf 792726454291169416) (lf 647235) (lf 1745077) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 14027432133) (lf 8389615725)) (node (node (lf 43432789811215) (lf 14362894422) (lf 43432789811215) (lf 43432789811215)) (lf 93696104730989123407855638) (lf 122609976533143) (lf 3391773)) (node (lf 100615985488007) (lf 35738356244535) (lf 122610245099679) (lf 3178833)) (node (lf 105563720745104) (lf 47834058006599) (lf 9298226494919463764140) (lf 3359103))) (node (node (node (lf 11074084997) (lf 1925288) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 14027448519) (lf 69826438225983)) (node (node (lf 10403111059) (lf 125357748158536) (lf 10403111059) (lf 10403111059)) (lf 4362543157) (lf 1794139) (lf 3162411)) (node (lf 153935386148872) (lf 106115691372703) (lf 59930162520101) (lf 3277149)) (node (lf 125905424130181) (lf 127008023109831) (lf 16040960177) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 14027432137) (lf 3195139)) (node (node (lf 46731190509573) (lf 126458199326806) (lf 46731190509573) (lf 46731190509573)) (lf 35738222026805) (lf 12839492372788972978204) (lf 3473719)) (node (lf 981871590655615122) (lf 11806208975238779568176) (lf 108203214782563847118798886) (lf 3424615)) (node (lf 127004935774343) (lf 12101532530700077006856) (lf 811059) (lf 125354795368476))) (node (node (node (lf 110512261177481) (lf 13087801408) (lf 110512261177481) (lf 110512261177481)) (lf 29140480991253) (lf 1531270608053633044) (lf 3244301)) (node (node (lf 5838659603) (lf 139653412798566) (lf 5838659603) (lf 5838659603)) (lf 139101174472891) (lf 52232909938719) (lf 3227973)) (node (lf 10551960965571011592206) (lf 46734143692805) (lf 893035) (lf 3539315)) (node (lf 483373) (lf 1679555) (lf 8121147479) (lf 125354929586206)))) (node (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 13758931085) (lf 68727732019261)) (node (node (lf 927837191354310790) (lf 15436636262) (lf 927837191354310790) (lf 927837191354310790)) (lf 105015642742935) (lf 118761685827734) (lf 3408159)) (node (lf 819742003734659206) (lf 69823350956087) (lf 9371950412022486253726) (lf 3424597)) (node (lf 811043) (lf 47833655336967) (lf 69826438094895) (lf 3211649))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 16040845519) (lf 17114579134)) (node (node (lf 3556941843) (lf 136352864600136) (lf 3556941843) (lf 3556941843)) (lf 11511308769138242404404) (lf 8255168603) (lf 3326251)) (node (lf 50029859676187) (lf 105015911309471) (lf 57731139018789) (lf 3342687)) (node (lf 1026919682631073957) (lf 8486430125394151096454) (lf 130857723101360) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (lf 11879686313) (lf 14027399313) (lf 3293443)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 35738221977645) (lf 121510733455517) (lf 3326265)) (node (lf 1286173) (lf 106115624304816) (lf 131407143297191) (lf 3178857)) (node (lf 1035923583082487942) (lf 7969930299079227113608) (lf 2040037) (lf 138548935098396))) (node (node (node (lf 900812294115631236) (lf 125357211287616) (lf 900812294115631236) (lf 900812294115631236)) (lf 11363446580124630417428) (lf 14295802005) (lf 3358995)) (node (node (lf 3691175943) (lf 16913358972) (lf 3691175943) (lf 3691175943)) (lf 106115557138589) (lf 69825364418591) (lf 3375433)) (node (lf 86441664369572064459407374) (lf 97926681079912863791333380) (lf 1941739) (lf 3449251)) (node (lf 1433773) (lf 1794255) (lf 8523800631) (lf 136350046027806)))) (node (node (node (node (lf 2483101701) (lf 1376323) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 1695823) (lf 68726792364093)) (node (node (lf 10035389073414974177288) (lf 16643981379) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12282282134) (lf 14564384969) (lf 3178789)) (node (lf 963870386419851398) (lf 69823216705567) (lf 1810649) (lf 3359063)) (node (lf 55528894275589) (lf 98530627489893313900199942) (lf 16040911055) (lf 11275468816))) (node (node (node (lf 1543577607) (lf 109963242962996) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 44535523123217) (lf 8523849793)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 8254890043) (lf 122060556427418) (lf 3375413)) (node (lf 87421711769747) (lf 140200551833775) (lf 13134550210374361710628) (lf 3375461)) (node (lf 56628540137479) (lf 40136939708425) (lf 1007735) (lf 98966515908636))) (node (node (node (lf 4899020807) (lf 125356540198966) (lf 4899020807) (lf 4899020807)) (lf 12953460905) (lf 5704933395) (lf 3416479)) (node (node (lf 117110136283269) (lf 15772450916) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311901) (lf 14832803997) (lf 3350935)) (node (lf 10478164998020038557708) (lf 680003) (lf 15503769766) (lf 3211631)) (node (lf 97318121824393) (lf 972891882211803272) (lf 2072789) (lf 98966650126366))) (node (node (node (lf 42333143965709) (lf 136352327729216) (lf 42333143965709) (lf 42333143965709)) (lf 12685058213) (lf 52232641372183) (lf 3375385)) (node (node (lf 47832446984211) (lf 139654620758136) (lf 47832446984211) (lf 47832446984211)) (lf 103915996946589) (lf 17114587355) (lf 3162443)) (node (lf 122606218076311) (lf 125908377215173) (lf 68726792429613) (lf 3219847)) (node (lf 1925295) (lf 1679437) (lf 2039929) (lf 12080021539))))) (node (node (node (node (node (lf 548869) (lf 14227767331) (lf 548869) (lf 548869)) (lf 7315267629) (lf 7315628109) (lf 8389615675)) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (lf 34638307680295) (lf 12618104422856248573974) (lf 3522841)) (node (lf 100615985488019) (lf 9298010295745849426076) (lf 17114587343) (lf 3342667)) (node (lf 1286289) (lf 7822338331541218279556) (lf 16980484301) (lf 3441021))) (node (node (node (lf 4630814725) (lf 15302197348) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 7449731143) (lf 8523735135)) (node (node (lf 5570207763) (lf 17047249022) (lf 5570207763) (lf 5570207763)) (lf 4362543159) (lf 136903762026697) (lf 3211559)) (node (lf 153935386165268) (lf 106115691405495) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 125905692598437) (lf 127008023060679) (lf 140203773452463) (lf 13087408144))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 1369129474381430828) (lf 14027448521) (lf 211114689232960)) (node (node (lf 5704425477) (lf 138552693194836) (lf 5704425477) (lf 5704425477)) (lf 12819325083) (lf 68725718556749) (lf 3522869)) (node (lf 120409073901723) (lf 9371806279240076607646) (lf 57731273252903) (lf 3539301)) (node (lf 127005338443943) (lf 99135754491495030974873608) (lf 1007699) (lf 109961632350236))) (node (node (node (lf 9740205138888510980100) (lf 138550679928886) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3959873587) (lf 51132995510293) (lf 3178761)) (node (node (lf 1237015) (lf 15772467302) (lf 1237015) (lf 1237015)) (lf 95507501207548606221221916) (lf 9298154428528259072156) (lf 3522881)) (node (lf 52228882915351) (lf 46734412161093) (lf 66527500755017) (lf 3359091)) (node (lf 92919873962120) (lf 745551) (lf 1135043460841767092) (lf 109961766567966)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 15906513101) (lf 8389615709)) (node (node (lf 43433863667727) (lf 15301640259) (lf 43433863667727) (lf 43433863667727)) (lf 93696104703966975552176150) (lf 122060287959238) (lf 3440925)) (node (lf 118208171532423) (lf 69823350956091) (lf 140202699612319) (lf 3293521)) (node (lf 303139) (lf 56630151028807) (lf 1957999) (lf 3383707))) (node (node (node (lf 13221568645) (lf 16644374648) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 16040730831) (lf 115457101795695841518534718)) (node (node (lf 84672462880915) (lf 126457259802696) (lf 84672462880915) (lf 84672462880915)) (lf 66524816023605) (lf 6376104027) (lf 3244331)) (node (lf 1269787) (lf 140200686117047) (lf 55531981545509) (lf 3342685)) (node (lf 99517413499013) (lf 118211393151111) (lf 15906513073) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 12953460911) (lf 1712333) (lf 3227907)) (node (node (lf 46732801187861) (lf 14362173526) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311931) (lf 14832853205) (lf 3506487)) (node (lf 981886983952629915) (lf 12953575613) (lf 108203214755541699262988326) (lf 3457383)) (node (lf 127005875364007) (lf 110514274869385) (lf 679987) (lf 126454307012636))) (node (node (node (lf 756683911430455428) (lf 109964048269376) (lf 756683911430455428) (lf 756683911430455428)) (lf 33538661720085) (lf 12544200348022960848916) (lf 3244303)) (node (node (lf 2080563207) (lf 16643981419) (lf 2080563207) (lf 2080563207)) (lf 103916399665309) (lf 69825364451359) (lf 3211591)) (node (lf 10551960982613777399830) (lf 55530236715013) (lf 909419) (lf 3252619)) (node (lf 483375) (lf 1794253) (lf 8121147447) (lf 126454441230366)))) (node (node (node (node (lf 106662426886276) (lf 12080971828) (lf 106662426886276) (lf 106662426886276)) (lf 15906250925) (lf 15906611405) (lf 8389501021)) (node (node (lf 1187857) (lf 876611) (lf 1187857) (lf 1187857)) (lf 104465886920854) (lf 122060220711062) (lf 3440927)) (node (lf 963857191810515078) (lf 69823350956079) (lf 1827037) (lf 3473749)) (node (lf 1351717) (lf 56629748359175) (lf 13503516619794991923246) (lf 3244417))) (node (node (node (lf 13221798021) (lf 105565196386356) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 16040714383) (lf 140203706269886)) (node (node (lf 5704425491) (lf 138551887888456) (lf 5704425491) (lf 5704425491)) (lf 1531963) (lf 104576584825608357357961242) (lf 3211569)) (node (lf 10404369013426501156891) (lf 140200551866551) (lf 59930162274341) (lf 3514795)) (node (lf 1026919682631049348) (lf 8486466154191170060422) (lf 130857723101360) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 109963377180726) (lf 13356032135) (lf 13356032135)) (lf 12953460909) (lf 1712273) (lf 3326211)) (node (node (lf 117110136283283) (lf 139652339056726) (lf 117110136283283) (lf 117110136283283)) (lf 35738221977629) (lf 139103053766813) (lf 3178813)) (node (lf 51131384569883) (lf 1597507) (lf 15973802182) (lf 3211625)) (node (lf 1035927981531652230) (lf 936859236700815496) (lf 2040021) (lf 139648446742556))) (node (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 3490067)) (node (node (lf 5838659591) (lf 17046683755) (lf 5838659591) (lf 5838659591)) (lf 139101174472885) (lf 69825364353055) (lf 3408201)) (node (lf 10671579287) (lf 117111747322053) (lf 1958123) (lf 3506553)) (node (lf 1532077) (lf 1925327) (lf 7986798679) (lf 138549069316126)))) (node (node (node (node (lf 4630585349) (lf 1597608) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 5436465223) (lf 14020088513050138345532)) (node (node (lf 10035389090457605734408) (lf 16644595832) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 104465886920854) (lf 16711885015) (lf 3195173)) (node (lf 3825393673) (lf 34638307647519) (lf 1810641) (lf 3408215)) (node (lf 10773132750418740527108) (lf 98531217785703672605851654) (lf 16040911023) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 116560312827956) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 44535388905489) (lf 8523817025)) (node (node (lf 1946329093) (lf 126458065109076) (lf 1946329093) (lf 1946329093)) (lf 4228341787) (lf 1810525) (lf 3391797)) (node (lf 120407194837147) (lf 140200551833759) (lf 13134568224772871192612) (lf 3391845)) (node (lf 10846928735012479320070) (lf 57729259986953) (lf 974947) (lf 100066027552796))) (node (node (node (lf 1140924421) (lf 126456051843126) (lf 1140924421) (lf 1140924421)) (lf 11879653521) (lf 6107619411) (lf 3514795)) (node (node (lf 810733704834072708) (lf 136354743648356) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661785629) (lf 16980353229) (lf 3375425)) (node (lf 12684861595) (lf 811075) (lf 130857387475110) (lf 3244399)) (node (lf 97318121808009) (lf 647245) (lf 2072757) (lf 100066161770526))) (node (node (node (lf 9887797121270329483268) (lf 138551351017536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685058197) (lf 12618104422856248672326) (lf 3408153)) (node (node (lf 47830836371463) (lf 139654889193596) (lf 47830836371463) (lf 47830836371463)) (lf 139100905971869) (lf 14967070879) (lf 3195211)) (node (lf 12953313437) (lf 117111478853765) (lf 13429720636300764741676) (lf 3342715)) (node (lf 1925307) (lf 5436448837) (lf 8121032761) (lf 12214255651))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 7315496973) (lf 114248139091603012690067514)) (node (node (lf 17043571204103) (lf 14228676692) (lf 17043571204103) (lf 17043571204103)) (lf 93694038668630720082395158) (lf 122610110881991) (lf 3244315)) (node (lf 118208171532435) (lf 9298023808193998979228) (lf 17114587295) (lf 3539277)) (node (lf 1581213) (lf 8412670172895966150788) (lf 16980484269) (lf 3506557))) (node (node (node (lf 78582687194285503361908741) (lf 15436415078) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719375) (lf 7449862223) (lf 8523735103)) (node (node (lf 82814444134824463330082835) (lf 116561655005256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 66524816023607) (lf 16711885001) (lf 3227943)) (node (lf 1261038683465875464) (lf 140200686117051) (lf 1876069) (lf 3178845)) (node (lf 99517145063557) (lf 118210990497927) (lf 9372022478413690945710) (lf 109960827043856))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 1369121227842879504) (lf 1712335) (lf 3162371)) (node (node (lf 5704687637) (lf 139652204838996) (lf 5704687637) (lf 5704687637)) (lf 104466222637210) (lf 51132995575837) (lf 3359031)) (node (lf 120409073868947) (lf 1581121) (lf 56631493189671) (lf 3359079)) (node (lf 100616656707719) (lf 12101532526851584983048) (lf 1007667) (lf 116558702215196))) (node (node (node (lf 110512261111943) (lf 139650191573046) (lf 110512261111943) (lf 110512261111943)) (lf 3691405331) (lf 1531274456545771588) (lf 3211529)) (node (node (lf 2080563219) (lf 136354877866086) (lf 2080563219) (lf 2080563219)) (lf 95509714830349899919622172) (lf 1826911) (lf 3547567)) (node (lf 34636696870927) (lf 55530505183301) (lf 66527500738633) (lf 3391859)) (node (lf 96768366002312) (lf 12175328519692063703106) (lf 8523817079) (lf 116558836432926)))) (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 14832738501) (lf 8389615677)) (node (node (lf 9961593105864873598982) (lf 15302418532) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 93696104730989123407757334) (lf 999917878962077846) (lf 3490077)) (node (lf 118209782210711) (lf 35738356211759) (lf 140202699579599) (lf 3375445)) (node (lf 319523) (lf 43435608825863) (lf 69826438291535) (lf 3539327))) (node (node (node (lf 11074117765) (lf 16912810108) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 14966972615) (lf 17114710238)) (node (node (lf 1220629) (lf 13422649416) (lf 1220629) (lf 1220629)) (lf 8120639541) (lf 8255152219) (lf 3260715)) (node (lf 17044376608787) (lf 140200686117039) (lf 59930430971973) (lf 3211615)) (node (lf 125905692565637) (lf 127008023044231) (lf 15973843152) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (lf 106114751766697) (lf 1712329) (lf 3252619)) (node (node (lf 46732801122309) (lf 15772336214) (lf 46732801122309) (lf 46732801122309)) (lf 33539064504349) (lf 16980353243) (lf 3522871)) (node (lf 981886983818403986) (lf 12953575601) (lf 108203214782563847118569510) (lf 3506535)) (node (lf 127005875298439) (lf 119310502125705) (lf 13651140118577370775602) (lf 10469859356))) (node (node (node (lf 900799099506311300) (lf 116561118134336) (lf 900799099506311300) (lf 900799099506311300)) (lf 11363464596172608782372) (lf 1531274456545656852) (lf 3457297)) (node (node (lf 3691241495) (lf 16644923512) (lf 3691241495) (lf 3691241495)) (lf 139100906021021) (lf 69825364418639) (lf 3293511)) (node (lf 10551960982613777399822) (lf 55531042086981) (lf 876643) (lf 3375481)) (node (lf 876591) (lf 1925325) (lf 8523800679) (lf 10604077086)))) (node (node (node (node (lf 1089541) (lf 12215189558) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 15906480269) (lf 8389500989)) (node (node (lf 9346855575561) (lf 1925187) (lf 9346855575561) (lf 9346855575561)) (lf 12752183462) (lf 14564384981) (lf 3490079)) (node (lf 963870386419851410) (lf 69823350956063) (lf 1827033) (lf 3490133)) (node (lf 55528894341157) (lf 56630687948871) (lf 13503584176538449985582) (lf 3309953))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 8781650092566125265038) (lf 140203706269886)) (node (node (lf 29139004465171) (lf 139651399532616) (lf 29139004465171) (lf 29139004465171)) (lf 4228358203) (lf 14832853147) (lf 3244337)) (node (lf 10404369013426366930962) (lf 140200551866527) (lf 13134568226422340206660) (lf 3228003)) (node (lf 1368103) (lf 8486466157489704943750) (lf 15973613744) (lf 10469269532))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 5839167571) (lf 3350935)) (node (node (lf 99516339626117) (lf 126459138850916) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311925) (lf 14832804045) (lf 3277117)) (node (lf 10478020865789331144716) (lf 565315) (lf 15973802150) (lf 3195245)) (node (lf 97318121824421) (lf 972888033719779464) (lf 2039989) (lf 10603487262))) (node (node (node (lf 15944059559941) (lf 12885778496) (lf 15944059559941) (lf 15944059559941)) (lf 11363464596172608667668) (lf 1761367) (lf 3522835)) (node (node (lf 5838921751) (lf 17047576702) (lf 5838921751) (lf 5838921751)) (lf 139101174472877) (lf 12913288357382577569822) (lf 3457353)) (node (lf 12819095707) (lf 125907840344261) (lf 1941613) (lf 3539321)) (node (lf 1925293) (lf 1794243) (lf 7986798647) (lf 139648580960286)))) (node (node (node (node (lf 2483134469) (lf 13423149128) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 6376005711) (lf 139104060407996)) (node (node (lf 11879456905) (lf 16912449603) (lf 11879456905) (lf 11879456905)) (lf 35737953558581) (lf 136903762043081) (lf 3227941)) (node (lf 3825377289) (lf 69823216672799) (lf 1777873) (lf 3473751)) (node (lf 10773348923200854310916) (lf 118211393167559) (lf 17114718415) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 1513254010252525640) (lf 8389599297)) (node (node (lf 3557007381) (lf 14227955796) (lf 3557007381) (lf 3557007381)) (lf 8254906427) (lf 68725718605909) (lf 3424565)) (node (lf 102814874558611) (lf 140200551768223) (lf 13134568226422339960868) (lf 3424613)) (node (lf 10847144907794593103878) (lf 57729259970569) (lf 974931) (lf 105563585773596))) (node (node (node (lf 40133315338245) (lf 12214689846) (lf 40133315338245) (lf 40133315338245)) (lf 3691421747) (lf 5839151123) (lf 3547567)) (node (node (lf 954848892909928580) (lf 138553766936676) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723570810925) (lf 14832738461) (lf 3408193)) (node (lf 8117414155484147122316) (lf 1614019) (lf 130857387475110) (lf 3285391)) (node (lf 792726454291169416) (lf 630851) (lf 1876181) (lf 105563719991326))) (node (node (node (lf 9887797121271134789636) (lf 139650862661696) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12148056213) (lf 12617996332616565440534) (lf 3424537)) (node (lf 47832447049751) (lf 139100905906333) (lf 14967038159) (lf 3244363)) (node (lf 1302685) (lf 125908377247941) (lf 16980484325) (lf 3375485)) (node (lf 128655344124076) (lf 6241755205) (lf 1693419988264484920) (lf 12885426211))))) (node (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 3020201997) (lf 100344827939109294114897932) (lf 2072701)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 93696104730989123407855654) (lf 119311441649815) (lf 3326235)) (node (lf 118209782145171) (lf 1564735) (lf 140202699612375) (lf 3539279)) (node (lf 1581201) (lf 1630279) (lf 15906480301) (lf 3539325))) (node (node (node (lf 10000343173) (lf 1376363) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 100949364644900102929432590) (lf 8523604031)) (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 8120639543) (lf 1117012018962530504) (lf 3309863)) (node (lf 153935386165256) (lf 106115691372719) (lf 57731139264549) (lf 3244381)) (node (lf 125906229469349) (lf 127007083520135) (lf 16040960209) (lf 116557896908816))) (node (node (node (lf 79187223900077411688054791) (lf 136351522422836) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106114751783081) (lf 14027432137) (lf 3187075)) (node (node (lf 29139004465157) (lf 125358687682646) (lf 29139004465157) (lf 29139004465157)) (lf 1548349) (lf 68725718556701) (lf 3408183)) (node (lf 837756402579759250) (lf 4362592317) (lf 108203214782563847118798918) (lf 3408231)) (node (lf 127005875314855) (lf 12101532530700077023240) (lf 811091) (lf 117658213859356))) (node (node (node (lf 110512261111941) (lf 12885450816) (lf 110512261111941) (lf 110512261111941)) (lf 1482805) (lf 1531274456545771540) (lf 3178765)) (node (node (lf 3691175955) (lf 138553901154406) (lf 3691175955) (lf 3691175955)) (lf 106115557187765) (lf 69825364451415) (lf 3178821)) (node (lf 10551816850382935736334) (lf 55531042054213) (lf 1621353597059760200) (lf 3506547)) (node (lf 96768365985928) (lf 1695949) (lf 8121147495) (lf 117658348077086)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 15906480325) (lf 68727732019293)) (node (node (lf 783713206245908614) (lf 15435874371) (lf 783713206245908614) (lf 783713206245908614)) (lf 93696104730988573316399126) (lf 122060287959190) (lf 3522845)) (node (lf 118209782145159) (lf 35738356211743) (lf 140202699579551) (lf 3391829)) (node (lf 417827) (lf 56630687899719) (lf 69826438291503) (lf 3178881))) (node (node (node (lf 13221601413) (lf 17047027838) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 16040714439) (lf 17114710206)) (node (node (lf 1946329107) (lf 15772221512) (lf 1946329107) (lf 1946329107)) (lf 8120705081) (lf 6376087635) (lf 3309867)) (node (lf 32437673631771) (lf 140200686117023) (lf 59930430971941) (lf 3318163)) (node (lf 810742502202318980) (lf 7896134315035445444742) (lf 15973843120) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 97318390276241) (lf 14027399313) (lf 3260675)) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 68723570860085) (lf 14832853149) (lf 3309881)) (node (lf 981886983952621714) (lf 12953559217) (lf 108203214782563297027211302) (lf 3539303)) (node (lf 819750800968704134) (lf 972891882211819716) (lf 2072825) (lf 136349911810076))) (node (node (node (lf 900812294115631238) (lf 117660629778496) (lf 900812294115631238) (lf 900812294115631238)) (lf 11363464596172608782356) (lf 14832804037) (lf 3522833)) (node (node (lf 5838725143) (lf 16912449643) (lf 5838725143) (lf 5838725143)) (lf 106115557138605) (lf 52232641437727) (lf 3342663)) (node (lf 10551960982613777367054) (lf 55531042021381) (lf 1007723) (lf 3408249)) (node (lf 10994736881380318609442) (lf 1695939) (lf 8523800663) (lf 15771877406)))) (node (node (node (node (lf 1409359877) (lf 12886278208) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 8707854109071898083468) (lf 8389369917)) (node (node (lf 26939175837705) (lf 1597547) (lf 26939175837705) (lf 26939175837705)) (lf 12752183446) (lf 119311441764553) (lf 3522847)) (node (lf 963870385950048390) (lf 34638576148511) (lf 1827025) (lf 3539285)) (node (lf 55528357404677) (lf 56630687883271) (lf 17114718439) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 1712209) (lf 8523849849)) (node (node (lf 46731190509587) (lf 117661971955796) (lf 46731190509587) (lf 46731190509587)) (lf 4094124083) (lf 14967070875) (lf 3309873)) (node (lf 10404369013426501148690) (lf 105015642808479) (lf 13134568226422340206628) (lf 3342691)) (node (lf 56628540203047) (lf 1646665) (lf 15839396016) (lf 11275567132))) (node (node (node (lf 1140924423) (lf 117659958689846) (lf 1140924423) (lf 1140924423)) (lf 106114751733905) (lf 6107603027) (lf 3391749)) (node (node (lf 117108525670533) (lf 15301697636) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311917) (lf 16980353237) (lf 3244351)) (node (lf 10478164998020038606868) (lf 581699) (lf 130857387475110) (lf 3162479)) (node (lf 92919941079177) (lf 972891882211819656) (lf 2072805) (lf 11275583518))) (node (node (node (lf 24740957921293) (lf 15772155968) (lf 24740957921293) (lf 24740957921293)) (lf 103915996881045) (lf 65427317907527) (lf 3277079)) (node (node (lf 47830836371475) (lf 138555109113976) (lf 47830836371475) (lf 47830836371475)) (lf 139101174472861) (lf 14967070935) (lf 3490121)) (node (lf 105014032031895) (lf 112713432342661) (lf 68726792429645) (lf 3187075)) (node (lf 1532079) (lf 1053962173398220994) (lf 7986667575) (lf 1376291)))) (node (node (node (node (lf 2483200005) (lf 14228455508) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 7449747535) (lf 2089087)) (node (node (lf 14026940553) (lf 16913031292) (lf 14026940553) (lf 14026940553)) (lf 3825655861) (lf 14564368585) (lf 3309861)) (node (lf 1261038683465875464) (lf 69823216607263) (lf 122060556402896) (lf 3490135)) (node (lf 99517413531813) (lf 127007486189767) (lf 17114718383) (lf 105562780467216))) (node (node (node (lf 4764852231) (lf 125356405981236) (lf 4764852231) (lf 4764852231)) (lf 35737416622097) (lf 1513254010252525584) (lf 211114689265784)) (node (node (lf 5704491029) (lf 15772319828) (lf 5704491029) (lf 5704491029)) (lf 12819341499) (lf 51133398294557) (lf 3473717)) (node (lf 120407060603027) (lf 7084410014100092207262) (lf 129757741613220) (lf 3457381)) (node (lf 100617059377319) (lf 12101532530700077023300) (lf 974899) (lf 10469531676))) (node (node (node (lf 4899020805) (lf 15772074038) (lf 4899020805) (lf 4899020805)) (lf 3959857203) (lf 1744981) (lf 3358983)) (node (node (lf 954862087519248530) (lf 139653278580836) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723570810909) (lf 16980353181) (lf 3440961)) (node (lf 1302559) (lf 1630403) (lf 66527500755045) (lf 3342703)) (node (lf 96768366002340) (lf 745549) (lf 1876149) (lf 10603749406))) (node (node (node (lf 918828892453732493) (lf 13422362691) (lf 918828892453732493) (lf 918828892453732493)) (lf 103366241058964) (lf 12618104422856248672278) (lf 3473689)) (node (lf 47832446984199) (lf 7084401006900703232156) (lf 17114587351) (lf 3260747)) (node (lf 1302673) (lf 125908377182341) (lf 15906676941) (lf 3391869)) (node (lf 1417261) (lf 7315497029) (lf 2040024) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fa302c56f0c09 0x6ae06a81ab05f2 0x23f606a81a504fd 0x7f247fc45508fd) (w 0x1cea480c325065a 0x16f423e49038f02 0x198438c847d8906 0x241609384838cf2)) (q (w 0x974483c0c504dd 0x242e3c587189213 0x19e4486c78b0d89 0x9740918289121f) (w 0x1dfa489c0c51223 0x8dc14d49158f02 0xbf40fe83390c5e 0x67248bc61d05da))) (q (q (w 0x1432286470d32 0x246e07a81229233 0x11fc48ec90b0cf1 0x16fc2e5847e923f) (w 0x248e12e82889243 0x1154233492581fa 0x1e263c58788924f 0x1232494c0fd0901)) (q (w 0x9ba495c4fd073a 0xaa4169892d817a 0x176c47b492f8b96 0x6043f949318baa) (w 0x151a49ac87b1267 0x1e0434449378a42 0x1c643c5870c8d13 0x24ee0c088789273)))) (q (q (q (w 0x1e0436e493d8fe2 0x207c2ec882c927f 0x250e226851e9283 0x11ec4a2c93908d1) (w 0x1d8c2e6494788aa 0x1dc435e47638cc2 0x212c287848e8d7b 0x1c724a4c83d0fb2)) (q (w 0x1ae24a5c74b0ec2 0x253e143894d921a 0xa5a4a8c5c70a71 0x1e0438749538676) (w 0x255e150827092ab 0x25661a4893f0d75 0x256e43e89531099 0x1c424aec3a30921))) (q (q (w 0x11ac34587118ee2 0x17a44a3495f82b2 0x1b7c35e8274928f 0x9340fe46df8692) (w 0x22fc48088c492c3 0x25961b9847292c7 0x21224abc25d12ad 0x25a62ea89678b9e)) (q (w 0x1a324b5c57d0c39 0x1764460465b8cb6 0x20ea4b6c5cf0d1b 0x1c024b7c5db0bb2) (w 0x7bc1f286af0e5e 0x25ce2e7884692e3 0x71414c49758bb6 0x22c42ea883892ef))))) (q (q (q (q (w 0x25ee12c835092f3 0x9fa4bec3a50025 0x1954358497f833e 0x253c4ab46b183de) (w 0x1e043b7494f8542 0x17ac4a749818d76 0x17bc47c494f84ba 0xf5420483d69307)) (q (w 0x261610781fc87ab 0x4a4c3c7810d75 0x160c30e489b9136 0x1b024c5c4e11313) (w 0x263e38a898d8e66 0x264639f87610e25 0xa4a4c9c53908d2 0xccc0fe4995837e))) (q (q (w 0x1c563998714932f 0x79a4bec35f12f9 0x15d430e499984b2 0x26764aa876e9337) (w 0x5523a2c78b0e89 0x147a4cfc6c10cb6 0x172c23449a189b6 0x1abe35781ee9347)) (q (w 0x16b24d2c42f0b49 0x71c14c49a7881e 0x4fe09f84b89353 0x79a4d5c25103cd) (w 0x16da4d6c24d033e 0x1b1a4d7c58504a2 0x97435d82890cb2 0x26c62f589570542)))) (q (q (q (w 0x7923f0c7e10025 0x1af43c149b384b2 0x26d63b887828d7b 0x9ba3bfc93f0efd) (w 0x1dac325493f8b96 0x26e600286ab136f 0xf9400289b70df9 0x26ee12e826c936f)) (q (w 0x1bca4dec76b0df9 0x12e24dfc70f0f02 0xa1a4e0c13b09a6 0xbf40fe49c384ba) (w 0x195432949c585da 0x199c3bb86f88ca7 0x171c29a465587ca 0x1c3c39d8465138f))) (q (q (w 0x1ccc38f473b8cb2 0x21aa4e5c6cb1393 0xfda4e6c87106ce 0x16d42d784290b0e) (w 0x84c2d649cf86be 0x121431649d18b6a 0x272c23e44858bfe 0x24962fb892493a7)) (q (w 0x27562d689d10b11 0x11f44ebc9cb0515 0x1bda4ecc0f504ba 0x197434146f78e66) (w 0x276e1b384648d07 0x1e0a4eec0bf0f71 0x192c00247118e22 0x19ec094464b8c9a)))))) (q (q (q (q (q (w 0x8d411883508c9b 0x9c42e584668f07 0x278621b85ac93bf 0x16bc2da840b0b11) (w 0x20e41b3883e93c7 0x21641b3885293cb 0x1b3632e86cc93cf 0x9c24f4c1c303f9)) (q (w 0x27ae062829f04ba 0x7ba32ec65d0d85 0x1aac0f746c39372 0x20740e388528d57) (w 0x1bf637e83e49373 0x7f2173c2e703f9 0x1ef44f6c2f905d6 0x175442549ef90ee))) (q (q (w 0x142c09d84b893e3 0x27ce02a81288277 0x1aee35d87810cf5 0x20c24fac9030de5) (w 0x20ca4fbc2a90546 0x27e64fb884d053e 0x244a4fdc0c504e1 0x27f62f880ed063a)) (q (w 0x19fc37ac7610de9 0x277606289dc93ff 0x1e62500c9ff0251 0x3b41464a0380c2) (w 0x255433d4a058be2 0x12504c469140f 0x2812322c6470c8a 0x1c3c2334647863a)))) (q (q (q (w 0x242c35c46598cb2 0x246c48e84808e1f 0x281622a85f701ea 0x9744ebc9d70901) (w 0x18ba505c5f701ea 0x281c0914a0d8656 0x119a508c467141f 0x63c4fd4a13940e)) (q (w 0x71c40b4a158316 0x28660e3882e942f 0xa3233ec7710cf9 0xa1250dc5f7061e) (w 0x1f6a142c28d0b7e 0x17c094428d81de 0x287e1b083c0943b 0xa2a4ecc5f713b1))) (q (q (w 0x4a2510c4810b96 0x1b141454a238182 0x263413746618cc2 0x27fc09346c58d02) (w 0x27fe07787e2931b 0x2132512c0ef0fad 0x17dc4eb4a17942e 0x289e4e5848093af)) (q (w 0xb9a147c5f7051e 0x7cc18242e785de 0x115450543018602 0x282e4a6826e860b) (w 0xeba4ecc29f13b1 0x1214316842d094a 0x1544029835f0bfe 0x28a625285fe890b))))) (q (q (q (q (w 0x128446983051189 0x27c41c385ff0936 0xc1624281b510ca 0x2194182829f13e1) (w 0xc162428a19090a 0x1ce2242c0bf1409 0x102c2d749f18f16 0x13c423e440b8b6a)) (q (w 0x171c2a34a19871e 0x2fc3dd4a2b8902 0x28be2638926945b 0x24740904a31817e) (w 0x28d626384669467 0x28de097813112e1 0x44a51cca070241 0xf2251dc009000e))) (q (q (w 0x26d439e49bf937e 0x26d627e848a8e7b 0x124251ec4f70915 0x41c44d4a3f820e) (w 0x290e27f86309483 0x14542484a458656 0x24e42334a478926 0x1c342334a4991fe)) (q (w 0x277438c84c70f16 0x174c41d845511fe 0x14143184a4b8f72 0x293e3418120949b) (w 0x11a2509ca130241 0x256c3ee4a51939a 0xa624adc0e301de 0x9fa529c05100a6)))) (q (q (q (w 0x27d41e24a558326 0x16342c7897093eb 0x163e2e3854a8b1b 0x120252bc1b50a91) (w 0x17cc1c789271272 0x1d342a5492788aa 0xa3c38f85c90e66 0x186a147c5f30902)) (q (w 0x1c7e23587118e22 0x55a4c8c9910a69 0x1d843a54a598262 0x21404386c28e97) (w 0x5ac0b7812f025a 0x23ec27887f2810b 0x38c14c4a5b91a2 0x14f252fc1b514bb))) (q (q (w 0x1c3439c84650c26 0x1cfe3b0873e8a7b 0x6d4530c3870ab1 0x163e2c7848094c7) (w 0xa52532c90b0ed9 0x12542474a678656 0x9c014827e94d3 0x29b603583d694d7)) (q (w 0x230a537c99d08cd 0x27c438c4a718c6e 0xe3c1b384810a72 0x8cc4c247198a42) (w 0x27c60268558930b 0x202539c44d0b69 0x194c0024081882a 0x56403b8a368ca7))))))) (q (q (q (q (q (q (w 0x21c51b82e102ae 0x1a4c0b7816b0112 0x18dc43242e18d16 0x1a4e0e682988d17) (w 0x7422a6c38f0a99 0x18bc14a859f0b2e 0x265e19c899694eb 0x18bc53bc2370529)) (q (w 0x11142da4a798672 0x29f6290854894f7 0x123a53fc3a707ad 0x1b943714a8189fe) (w 0x2a0e4cb82968dc7 0xe3c542c5210a95 0xcac14b4a878be6 0x2a2e22683d69513))) (q (q (w 0x45251cca3908d9 0x37208ac119001a 0x11a206ec00d000e 0x1dc43a441198772) (w 0xbd417481fc8e93 0x2a360658a348ee3 0x2a3e0f881f70605 0x11ea524c4551491)) (q (w 0x1b9434b4a91871e 0x260e2f489828d2f 0x18c2549c3a71515 0x17141448a95860e) (w 0xf944de86e8952f 0xcd431846e986e2 0xd9c46e49bd83fa 0x15cc2d24a999166)))) (q (q (q (w 0xed61af83b48b4b 0xeba1d8c35f0761 0xd741c043af86be 0xe161ae83848703) (w 0x24aa1c1c35d0705 0xd7c1d9492b8932 0x16262b885888767 0x15ea4d2c5731349)) (q (w 0x6340dd457b8ad2 0x6f60c681bc8377 0xe621b8c35506e1 0xd5c1cd439986ae) (w 0x66e0c5819a8737 0x164a2cac56b0b29 0x15b429145938ad6 0x6760c5819c8a47))) (q (q (w 0x2a1a484c29f1211 0x3bc50c4a878ac2 0x286e07e8a1a9433 0x273a4fec29f13f9) (w 0x3d44ad41f583ea 0x244e14f891292b7 0x2a5a2c6c56b0b19 0x175452549cf8b72)) (q (w 0x1c662f987189497 0x1248cc18b1231 0x192400246518ca2 0x1632780048c93) (w 0x11a012c6570049 0x19c405240478cbe 0x195e33980a48c9f 0x7ba052c6750149))))) (q (q (q (q (w 0x1ab40f7465f8d52 0x19c637c83e483df 0xf92339c6fb07c9 0x1c041f246758dfe) (w 0xf9638183e48d53 0x109a203c705080d 0x1c8c25944278e0e 0x1ab639a85228967)) (q (w 0x1732291c7370a45 0x1da42e646f98eca 0x17363b385cc8df7 0x11a302c77b0c09) (w 0x1e2c32740478f16 0x12ce3c584b28c9f 0x1be2012c7810049 0x1d8433646f98f02))) (q (q (w 0x1a0639986808cdb 0x195a34ac7330d29 0x1b9434746578e66 0x19be372866e8d1f) (w 0x1a82052c6e50149 0x1ddc3ab46a18eee 0x197e3bb865e8dcb 0x1a6a338c7770ce1)) (q (w 0x1de43aa469b8ef2 0x19263bc86488dff 0x1a72339c7790ce5 0x1dac352469d8ed6) (w 0x1ab63b586ac8d4b 0x7ba002c75d0009 0x1d7433a41ef8eba 0x1bb639786ec8ceb)))) (q (q (q (w 0x1942380c72f0e15 0x1cbc35446518e5e 0x1a1e36c86868d53 0x4a368c6d90da1) (w 0xd7400943ef87de 0x1b663ff801286bb 0x4a381c8970025 0xd7c009435386a6)) (q (w 0xfa61f4801286bf 0x4a1fac3f50025 0x223400947059036 0x1c2e44080128e0f) (w 0x4a391c8850025 0x227c009472f90d2 0x1cd645180128e67 0x4a39bc8890025))) (q (q (w 0x2244009475590a2 0x1d7641b80128eaf 0x4a3b0c7a30025 0x441fb40138f82) (w 0x2e00583f68023 0x148a007c00f07ed 0x64435643f78322 0x1ab652589688a47)) (q (w 0x1f4238cc5610e31 0x1b0a3b2c2d305aa 0x226a3b3c26104be 0x23b4005800f0022) (w 0xc3c07e82888ed3 0x1dde0e385588ed7 0x3a3bcc6cd0511 0x9ba3bdc4f90a06)))))) (q (q (q (q (q (w 0xaac41847819302 0xe3c420478b854a 0x165c2d747a39072 0x18f415588488f83) (w 0xe4432547ff8bfa 0x206e23f847d08ba 0x20de27784e90d51 0x214646f83671169)) (q (w 0x21a645a856511bd 0x22063f485650fc5 0x221642c856510a5 0x222645c85651149) (w 0x18f4446c63b11f5 0x225e2f488fe9123 0x140c44fc4450a3d 0x20e42b2883e9147))) (q (q (w 0x23742b288b29497 0xdbc03a895e952f 0x984096864e9537 0xa5419989848c9f) (w 0x26160e381e503c6 0xa7412e8a0b1249 0x71c2aa4a9d861e 0x26da550c597153f)) (q (w 0x11b24dbc45908ae 0x28041e44aa3817e 0x2a96503846c9403 0x268c1374aa78252) (w 0x192a554c98712aa 0x13943164aab81ce 0x1b0a557c58b155b 0x14244e046c384c6)))) (q (q (q (w 0x4e408280aa8a13 0x1433b49c1819e 0x99414440058202 0xa5a33bc0e70203) (w 0x143c3184ab18652 0x219419787da9567 0xca419587f4956b 0x3940914ab5956a)) (q (w 0x16f41444ab78166 0x255448684670b96 0x3b4091867b0cf2 0x2aee2e582889573) (w 0x1cba057c0af0ca1 0x2af6005800f0022 0x23d4005800f0e69 0x2b0625d8466957f))) (q (q (w 0xa22555c0f11555 0x1e2433c4ac381da 0x29060878a40958b 0x2b1e1ac835508c9) (w 0x122a564c6710e11 0xcec3184acb8746 0x2b3e2cb862c959b 0x1cca568c32b0c61)) (q (w 0x1cea569c10f020e 0x152a39dc57706da 0x88c53e4ad58086 0xdb44db4223844e) (w 0x89e563846708da 0x2b5256bc4250a8d 0x1a0c3ba4ad58082 0x2b6e2fe812715b3))))) (q (q (q (q (w 0x14d256ec5970b69 0xcac1a84adf8a42 0x2b8e2ed88ee95c3 0x18ca572c4030a69) (w 0x4d40b54ae78b2e 0x154a0f4c1e90642 0x2b52190c5970746 0x2a12574c5e70a42)) (q (w 0xcc1ae4a858bce 0x2bae0e5829a8067 0x2c008800f0e0d 0x2bbe2f38a7c95db) (w 0x124a06cc0d90e65 0x2af2578c29b00a6 0x15b429a4abd90ee 0x3b414545698ad2))) (q (q (w 0x2bd62ce862c95e7 0x155257bc01106bd 0x72c2aa4af98b2e 0x3c39b4afb8b36) (w 0x2bf646680110016 0x124a57fc32706a1 0x29042474b018746 0x2c1608784909607)) (q (w 0xdcc1e84b07874a 0x2c2e4cb86309613 0x18c2586c45708c9 0x1bd41e44b0f9202) (w 0x24043174b118cfe 0xdac1e24b1384a6 0x2c5e2cb840a962b 0x2b2a58cc5971626)))) (q (q (q (w 0x243c3234acb892e 0xf5a323c0ed024e 0xd841e24b1b8746 0x2c7e366874e963b) (w 0x27b4590c33d0c61 0x49c48782849647 0x2c964aa8468921f 0x2afe47a8011157d)) (q (w 0x2c9e18780ed121d 0x2ca6450850f0fbd 0x47a595c10d12a5 0x2fc55c4b2d8cfa) (w 0x94c12581fc965f 0x15cc31688f49663 0x38c1c384929667 0x2cde4818534966b))) (q (q (w 0x2bde1ce83a515ed 0xf3a59cc37707b1 0xf3a59dc3d70056 0x1241e84b3d870a) (w 0x2d062c58a7c967f 0x2d0e1d2810f0919 0x18ba5a2c59d13a9 0x1f9a5a3c59f067a)) (q (w 0xe2c56b4b4981da 0xd942bb853495af 0x2d2e563888286cb 0x2d36076830f0511) (w 0x11925a7c19303c1 0xa2a5a8c7410e2a 0x19445558b538372 0x151a5aac6af0d56)))))))) (q (q (q (q (q (q (q (w 0x165220fc41f0836 0xefc43f47598eb2 0xa525abc35706aa 0x19ec0914b59837e) (w 0x2d76283848a96b7 0x11b25afc2090335 0x2d525b0c36f0186 0xc142aa4b558bea)) (q (w 0x20ba182c61f0aa6 0x18f44164b638c6e 0x20ba5b3c5db16cb 0x171c38f4b698c76) (w 0x170c30d45c18b82 0x1d0438a846a8e3f 0x170430d85350b86 0x2dae2cb8b1288d7))) (q (q (w 0x27c25b6c6371059 0x15fc2db49f18096 0x8dc2a881d096df 0x10b41d84b7180a6) (w 0x158c4124b73891e 0x1b9c1b84b75903a 0x242c47f43718c8a 0x29de11c8a768dcf)) (q (w 0x2dde08181090e09 0x2a8a5bcc5f311fd 0xe3c23e4aa386ce 0x72e0e58a6696f7) (w 0x151a5bec04f03a1 0x1bf25bfc47d1296 0x252c2a54b818d3a 0x2e162f78a489707)))) (q (q (q (w 0x2d8a5c3c5db1059 0x20542ed882d148a 0x2d8e2ea882b054e 0x13942788ad1105d) (w 0x20842f480ef1492 0x1f5c26380bf16c6 0x20b40c281810f6e 0x20542f0881f0bb6)) (q (w 0x2d8e2ea882b054e 0x28ae48587451455 0x4825c4c4a10bfd 0x1e643db8061017e) (w 0x1b9a5c5c187030a 0x2e2c3eb867909e2 0x29225c5c5ef0302 0x7425c6c0ef09e2))) (q (q (w 0x8c614981d18462 0xf1a149ca291039 0x11342db4b8f8de2 0x2e4e2e7882a9723) (w 0x186c2c585750b5d 0x1e243c28b310c56 0xb7c551870d0e2a 0x2e563008829098e)) (q (w 0x2e545cbc1850f6d 0xab441585d3103e 0xc8c195882f060e 0x2d8c409829f102a) (w 0x204c156882b0526 0x1744411429396c6 0x204c156882b0526 0x173c416429396c6))))) (q (q (q (q (w 0x204c156882b0526 0x126c2ff429396c6 0x13c45ccc821172b 0x20bc156882b0526) (w 0x205419487d70656 0xa4e5b18813053e 0x2e62194c99108d1 0xcac41782930bde)) (q (w 0xab4415829f102a 0x20aa149cb631026 0x2d8c40982ad0bfe 0xf1408d84809733) (w 0x29d45c5882e8237 0xa5c14a80e3009e 0x2084252881d0526 0x20542e9881f0936))) (q (q (w 0x204c156882b053e 0x1bd408d429396c6 0x11a438687131216 0xa4c5cc411b88aa) (w 0xaa42ea88128527 0xa4c40b82af1056 0x19dc0db86c28527 0x147a361c2850512)) (q (w 0x119a53ac4fd0882 0xa1a5b1c4ab095e 0x1202143c18d031e 0x1843d04b8b81ea) (w 0xd5c21b84530782 0x24343b643c186aa 0x2e6e55281229733 0x123c05481730221)))) (q (q (q (w 0x48a5cec49b096e 0x2f40914b9f8d06 0x3142e988829743 0x175441a829f0246) (w 0xd5c5c587210d06 0x221c07a85f706b2 0x2e765ce884f1747 0x2e961ac83571715)) (q (w 0x131c5634ba78bee 0x2eae4c7826e9753 0x1efa5d6c59f0c65 0x11a405f8baf830a) (w 0xcbc55c87de9763 0x131c4508631060e 0x2ece05f82a70c6e 0x2ecc5dac5db1139))) (q (q (w 0x2ece25b81850f7e 0x2ece5d985e11105 0x2a040c080a90221 0x273c37c4bb7892a) (w 0x2e2c390871b0d9a 0xd5c5db888701ea 0x17ac25b835b06b2 0x2ecc41a825d054e)) (q (w 0x226431b88a1109e 0x183448449cf973a 0x1c5c386865d0ec6 0x273c44180c508d2) (w 0x17ac1ad835506b2 0x213c5d9883504ba 0x147a4e7cb9d1132 0x21fc5dbc44d0932)))))) (q (q (q (q (q (w 0x221c2eb888b0aca 0x242c3b78ba70bfa 0x314234870d12aa 0xa9c2f5835506b2) (w 0x2eee5c588869773 0x2ee45dec5d91105 0x12d425b89cf113a 0x22644278bb3106a)) (q (w 0xdec23949cf973a 0x159429a40d781ae 0xd542ba857d1116 0x12d45dc4bb386b6) (w 0x21fa5dfc84f096e 0x2efc41a4bc1889a 0x22742ec85db1106 0x22625dfcb9d1132))) (q (q (w 0xd5c4944bc38c7a 0x18f45df492986b2 0x2e7444c89cf10ce 0x2e761cf8552939f) (w 0x13fc4504bbf8b42 0x2f1e31e889c978b 0x222a5e4c63b1141 0x22725e5c5d70aca)) (q (w 0x176444e4bc39786 0x1dbc5e585fc979b 0x16742818632979f 0x24a449c8ac697a3) (w 0x2c1a949298bd6 0x32c1374bd38022 0x2f5e17b861c97ab 0x3b405f84c71735)))) (q (q (q (w 0x6040c287df0f7e 0xa9c1aa85e11106 0x2f662ed889d109e 0x6d45edc25903bd) (w 0x1db43a28a851032 0x17ac1ab855f0bfa 0x1544cc4bdd9116 0x1dcc37b83c51032)) (q (w 0xd541ab85650bfa 0x141431949999116 0x2f860c0814897bf 0x257405481790221) (w 0x21fc44784971596 0x14d45dd85650abe 0x242c3b1873f0c12 0xb7c13786b90d7e))) (q (q (w 0x1efc05e85d9113a 0xd541ac8357030a 0x97415385eb06b6 0x222c5ec8835109e) (w 0x125e59d8b3c82f3 0x2e4422684990b06 0x3b45948b008c13 0xe8c30446bf81c6)) (q (w 0x227443f888f04b2 0x221c40c85650abe 0x24245d385fd0c1a 0x197448587630ede) (w 0x11a438b870d12aa 0x222c0bc8883018a 0x17ac1ad835506b2 0x20d4427825d054e))))) (q (q (q (q (w 0x6040a5417997b2 0x13fc58781f3030a 0x2272580c9cf112a 0x228431b8b298bae) (w 0x2eba580c1791602 0x2ca4306826f017a 0x1c8438d865d0df2 0xd5c58088871716)) (q (w 0xa9c2f5835b06b2 0x2f6441a884f04ba 0xf045e0417982f2 0x5e45e388668783) (w 0x1de63bc87209603 0x2ef2594c5db1601 0x1f7c18780ed1226 0x11a45de41398272))) (q (q (w 0x2f413786c10e2a 0xd6409c87bf05a6 0x2ca441a825d06aa 0x219c42782a70bd6) (w 0x53209ccb0102f2 0x18c4161814f02fa 0x53631d88a109fe 0x11a406285db1069)) (q (w 0x221c5c5871b12aa 0xd541ac8357029a 0x273c2ec88830bd6 0x2c040bc8867109e) (w 0x173c44c41398272 0x2474091414d8272 0xa220bcc481029f 0x97407689cf853e)))) (q (q (q (w 0x2ca6554871a9603 0x18c259ec25b03c9 0x18c20bbc11102ee 0x1bd41e24bc18586) (w 0xd5c24d8bba97b3 0xc745804bbb86b2 0x220c5d48bae97c7 0x18e443385ff0942)) (q (w 0x17fa5d4c71b12aa 0x213c2f88ba91776 0x53444e81391132 0x13fc0548176829b) (w 0x25145d341779502 0x3140bb88871753 0xd541ac85d31106 0x22640a688a1109e))) (q (q (w 0x3144a2414d8272 0x12844438883174e 0x5341aa83590936 0x4e444c884f106a) (w 0x4e609c88990baa 0x5362458051091d 0x3c08583ab0919 0x3426f84db0292)) (q (w 0x5de16a89088217 0x12421d5c6950d95 0x3142344ba7809e 0xc125d7c35506b2) (w 0x1840934bbb8b2e 0x2f9e1e0851e97cb 0x2e8e4278b951745 0x2fa612e829d04dd))))))) (q (q (q (q (q (q (w 0xd541ac80bf1751 0x20d45d78bbc9753 0x2e2c38d89550bb6 0x2ef62f5835706b2) (w 0x2fae4278ba31132 0x2fb625b85010291 0x2ee62ed8bb91069 0x2fb45f7c5d91106)) (q (w 0x14640854bf1801a 0x42e5f68bf1096a 0x14660068895030a 0x42e00688950215) (w 0x2fba5dcc4df1771 0x2fac443810b09be 0x213c09c8ba31132 0x42c27f8bc88217))) (q (q (w 0x226409c851910ce 0x2fac443884f1746 0x5ac1d582888217 0x146612e86f88757) (w 0x2f0e5d1810b1785 0x250a5e4c25d04dd 0x345f084b7096a 0x61409c8bc310ce)) (q (w 0x2f9a5f0cbc310ce 0x184093867f0dea 0x12dc25a81870f42 0x3b40c2887f0292) (w 0x345f081810fbe 0x4e45e18867054e 0x5264278ba31132 0x7cc31b8b0f1141)))) (q (q (q (w 0x225428a8185028e 0x5240c08899113a 0x2e8c0858bc310ce 0x2272085c139001a) (w 0x219c09cc63d177a 0x220c5d487bf030a 0x213c24c849f110e 0x125409c88868293)) (q (w 0x18ec5e28bb88273 0x129c25ac63d113a 0x213c2fc81391106 0x18f45e641398292) (w 0x25545e7889c8f43 0x220c05f84690c7a 0xd6409c87bf0f42 0x213c15385eb06aa))) (q (q (w 0x2ec209cc14910fe 0x2ea6441835506b2 0x20645d982590b6d 0x1bd439f8bb18782) (w 0x2ec25d9c87f0e26 0x1c6c38e89030dea 0x2ea424a88871716 0x17ac1ac83571766)) (q (w 0x219c0a4887f109e 0x96456e4bb18272 0x158c40c888f1767 0x1bd43b683c10bfa) (w 0x2e2c450871d1216 0xd5c24a88870c6e 0x21fc15385eb06b2 0x223c5d988a09773))))) (q (q (q (q (w 0x17f42b186371032 0x255437a876f0782 0x22745dc8ba90e26 0x213c15385eb1762) (w 0x4e4433814910fe 0x52650481228273 0x1efa1e0c35506b2 0x219c05f8887096a)) (q (w 0x242c5d484691716 0xd5c3b7876d12aa 0x213c2f5835506b2 0x13fc28f44b588be) (w 0x14e40c981e29413 0x221c5d2871b1206 0x206454583a500a6 0xd54549888f0abe))) (q (q (w 0x147a5d4c5eb06b6 0x2ed25d8c3b5085a 0x2ed612c88670c7a 0x15d42a88b4f0a75) (w 0xd6c1aa8b910b6a 0x2a2c5da8bb1089a 0x1c6c48184751752 0x20642f5844d174a)) (q (w 0x103c00880328aa3 0x147c5c884f703ce 0x2a2c1ce8895176a 0x1544443844d1032) (w 0x2ed42db45519752 0x11342f08385081e 0x177c44585510056 0x154640c884f0272)))) (q (q (q (w 0xe8c44380f51209 0x147c2af84e5111e 0x178444184b50bfa 0xf641e78055054e) (w 0x17ac1ab844d0aa2 0x177c4458139109e 0x17ac15385fc896b 0x1c04030843e8aa3)) (q (w 0x66c1ee83e10d3e 0x14d45ab83c50412 0x1dcc48186f70a72 0x21fc2b285510ede) (w 0xd5c2ef888b096a 0x213c1ad83550006 0x135c5e3400384ce 0x17f43b789551696))) (q (q (w 0xf7625d85eb054e 0x21fc5ee8acb111d 0x221c1ee88671332 0x2d2c29c8ba50326) (w 0x1db44aa89031216 0xd6c1aa85fd0ede 0xa9c28984bb0bd6 0x176c2c443dd8a4a)) (q (w 0xb9c1a8834303e6 0x16d420985970b36 0x22540c082590b6e 0x18ec35f43e18a36) (w 0x2fc24283c1110e 0x137c26b87bf1106 0x2f1c42782a706ae 0x223c40c83e110ce)))))) (q (q (q (q (q (w 0xf742b2855f10fe 0xe42780030a4a 0xe00185df1115 0x16b21eec00f17a5) (w 0x22541ee43e18b2e 0x12d627b84b887bb 0x2c6a2a8c99d0bf9 0x2e2c44386bf93e6)) (q (w 0xd5c23487170d06 0xa842f5835506b2 0x222c2af888f1106 0x2f2c43f844d0bae) (w 0x2554485876f0bfa 0xd6406284690e1a 0x20d415085eb06aa 0x213c09c80031106))) (q (q (w 0x223e5d584688e03 0x1d8a44ac35506b2 0x11a444a870d0c1a 0xd64380889d018a) (w 0x9742f5835b06aa 0xc41a884f0542 0x1e8443347019106 0x12e23d0c701030a)) (q (w 0x18dc5e6489589f2 0x42c44a88a11333 0x2f45cf410b8e02 0x1f7c5d280fd0e42) (w 0x147c27f8505110e 0x228445183dd0896 0x4e42f5810b1332 0x213c00188350542)))) (q (q (q (w 0x42e3d087bf0e02 0x1f7c58080bd1415 0x16743198181060e 0xb7c43388a10a06) (w 0x22741ee863d0c6e 0x42c26b84cb09aa 0x213c150825d0bd6 0x1efc3808003106a)) (q (w 0x1be436340038f42 0x4e627e862c8217 0x22621eec3110511 0x9b2001c0031746) (w 0x281c092470185aa 0x1efe0c981e68f43 0x5723efc4430b69 0x14fa427c0ad082a))) (q (q (w 0xec424549998326 0x2d2e22683d89597 0x12025a7c1c703c5 0xd641ab85fd14ca) (w 0x8ac2ca4b578bd2 0x9a613486f8973f 0x2e8e2c082511721 0x2bd25d2c4ff0c59)) (q (w 0x85c0d74af58a06 0x85e19d829a835f 0xf3c59d840f0709 0x2ec6062891a9753) (w 0x2d161f384451689 0x1c8a5dac9210515 0x22fc007800b0022 0x2ef64cb862e9773))))) (q (q (q (q (w 0x91c4b04bc384a2 0x166c12485ae92c3 0xed25e2c61d138a 0xf3c1ec842f009a) (w 0x156e2cb855a978f 0x6ea5e5c5db1065 0x2f362a3854b0456 0x2f3e05c80cd0ca5)) (q (w 0x3a25ac4cd0969 0x17f25e9c441088e 0x24841444bdd855a 0x243407a85f717c3) (w 0x1d9c1374be79216 0xa2c02284808ecf 0x1dd43b686cd1216 0x63c3804beb81fe))) (q (q (w 0x177c40347018316 0x2fbe56c85fc97db 0x115438c4bf18246 0x2a1c4a5847c8e33) (w 0xc9c5ac4bf3871e 0x25de087897697eb 0x20325fbc6371019 0x71436c4bf98c7a)) (q (w 0x2ff61b3853897f7 0x20425ffc1910316 0x1ff45448c018c6e 0x20342ed880f0c7a) (w 0x2b640944c038baa 0x69401381e295b3 0x12413e81e2980b 0x29c1488c050db2)))) (q (q (q (w 0x301e31e880e980b 0x157c403853f0afa 0x30262f382af17e2 0x79c60482590ff9) (w 0x20240d28031004e 0xa5402781c70db2 0x300c07180a7180a 0xc605685d5101a)) (q (w 0x301a36cc3271329 0x300e2ea880d0bb6 0x30160e280a90225 0xa5c14a80a917f5) (w 0x67c0fe8323058a 0x202c173827f034a 0xc660187fd0062 0xc40df8a671801))) (q (q (w 0x300c3fe85db101e 0xc63fb85d5101a 0x6342fe8b990515 0x17644014bfb831e) (w 0x30260c087d4980f 0x2aca605c0f50515 0x2bcc14387d5060e 0x1f560c7818d050f)) (q (w 0x2fea559c5970c5d 0x67c0ef4bfb81ea 0x20342b28bec981b 0x17844014bed8baa) (w 0x240c2ef880717fe 0x17ac5f685fd0ede 0x1fec2ea880d054e 0x165c6004bff8062))))))))) (q (q (q (q (q (q (q (q (w 0x175440685db101e 0x2ffc40083a30aa6 0x1fec2f58bfa97ff 0x2fee2ea880d0062) (w 0x165c58b844d13a9 0x203c40586371022 0x9642ea880d0bb6 0x2c5e2ef8c030ffa)) (q (w 0x2c5c4008bed17f5 0xa9c3fb8bff100a 0x175440680310ff6 0x176c31b880e962f) (w 0xa1a5f6c5d5101a 0x63c0c687750d9a 0x157c5fd88050bd6 0x204458b8809100e))) (q (q (w 0x175440682a717da 0x17f42ef80310ff6 0xc43fd85eb054e 0x20242ef88070abe) (w 0xc62ea880d162e 0xa1e2aa842f075d 0x1c0258bc2590fed 0x1c0601887f90552)) (q (w 0x1c045f6c1850ff9 0xab413880bd0f6a 0x261c40185d3101a 0xc43fc818b031e) (w 0x2f40c287b48e03 0x1f7e2ce87de97f7 0xeba5ffc1a103cd 0x15542228c018392)))) (q (q (q (w 0x165c5b585b50aa6 0x18dc31e88110ffa 0x20042b188090fee 0x201a601c4751016) (w 0x20245e3855f06f2 0x2c5c2da43798b2e 0x1ff431b881106f2 0x113440184750c7a)) (q (w 0x200c601849f1806 0xc415687f886f3 0x1dbc1bc85fd162f 0xa7c60543798e02) (w 0xc43fc818f031a 0x20342e988028e03 0xa842fe437986f2 0x9cc308853a9007))) (q (q (w 0x1c4c32e87630e7e 0x63c23487170e1a 0xc43fc81910316 0xd9c51488008a77) (w 0x11542e888070a76 0xde401887f9018a 0x1c5430584668a77 0x285435c86c10ec6)) (q (w 0x31429d880d055a 0x6440c7837908aa 0x16d21bcc0310ff2 0x14ee40585971786) (w 0x23fc3fe80ef1811 0x14ec40886210c76 0x157c4008809089a 0x63c3b1890b0aca))))) (q (q (q (q (w 0x1c043fd84550322 0x261c3b785fd121a 0xc43fc82ad142a 0x203c2eb88068a77) (w 0x184429d87f68c23 0x285229dc80d06f2 0x1fe429d86b9162e 0x203c2e7880d0062)) (q (w 0x167c3b8453b86f2 0x203c29d8c068c23 0x2eec406437986f2 0x20242f788110bd2) (w 0x119a1bcc3790be6 0x2e54402453b931e 0x10ac2d2470186f2 0x1fde2d785b70857))) (q (q (w 0x301a58bca431021 0x1c0440682ad142a 0x187250ac0310ff2 0x265c4e28bc38b0a) (w 0x137c27f86310672 0x300e1bc88051016 0x20445f6c63b17d9 0x300e380880d1806)) (q (w 0x2fb63808bed1019 0x20443ea894d1429 0x300c3fd85eb17da 0x20341568379100a) (w 0x1f5601887f90e02 0x25362c1844b0b6d 0x202424c844d0d7d 0x201c2b2855f1002)))) (q (q (q (w 0x1a041bc88050bae 0x261c3b78bdd0d82 0x17940c5818f04e2 0xab43ea87b5017a) (w 0x1c0440680310ff2 0x15241dd88008d7f 0x20245c885e70a9e 0x1b7c11e85970b0a)) (q (w 0x265c3fe82d30252 0x162c4a787fb148a 0x13fc318862d060e 0x1d140c8880b031a) (w 0x9c436086810d72 0xab43ea87b5017a 0x1fe40c78701101a 0xde4402818b0062))) (q (q (w 0x262a0c7c6bf1022 0x63c407419185ee 0x63c3808bf8831f 0x63c3808bf68a9f) (w 0xde44028b17031f 0x1fec5fd894e86f3 0x62c0c683070656 0xc43fc8701101a)) (q (w 0x62e2c385b68063 0x63c408803106f1 0x148a018c54f0ffa 0xd6c1fb418d86b6) (w 0xd6e2af8a84831f 0x2ba21bcc55f15dd 0x17a42fe43f78abe 0x2d605a864e8a47)))))) (q (q (q (q (q (w 0x2d322a7c5f70ed5 0x17dc5c5464f8546 0x1b7e24c8a748d7f 0x2d12380c29f1761) (w 0x17a452443f387e6 0x1ed62f98a2a8ed7 0x2a6a3eac5f717d5 0x17dc5da47f98192)) (q (w 0x1bc00380708ff7 0x37c00480e080df 0x37e1f68b1880e3 0x226a070c4c30e75) (w 0x2ba1f6c82b00ca 0x11a2057c0310176 0x2abc23d40bb84d2 0x1d1c38d838f0a8e))) (q (q (w 0x1684281862c84d3 0x1cee554876e8b43 0x1e023fecbdd055a 0x9c23c0cbdd055a) (w 0xc41b848018332 0x161412a85b686e3 0x20164c7827484ab 0x1872403c4df0f79)) (q (w 0x242c3fd4809881e 0x3a424047fb921a 0x202e2f9838f08ba 0x2036091891d11fd) (w 0x203e2f485f311c9 0x1484408c38f0a8d 0x253e46c8aec923b 0x2856226849f0a3d)))) (q (q (q (w 0x11fa515c03b0375 0x1cb427a4a7581d2 0xe3c240472d8ce6 0x12f42324a858be6) (w 0xc4329837107ca 0x3e4132828a9537 0x2996532852295d3 0x18dc55f4aed912e)) (q (w 0x17942f5886495df 0x17a42f58856962f 0x21842fb88ce9633 0x13fc2494b459632) (w 0x2e2e1978a4c969b 0x1236024804d0919 0xa125d8c3a31479 0x11fa5dac31d01fa))) (q (q (w 0xe6a5f5c0ef09d2 0xf406186530dde 0xc455b81270246 0x1db4341890b0d7e) (w 0x3bc22a85230eea 0x97c4834bed854e 0x2fde0778126920f 0x28da042c0310109)) (q (w 0xc41704a378062 0x1636018858c85c3 0x1922322c0310c89 0xc44db46498062) (w 0x194e0188652936f 0x1942325c0310c95 0xc435746518062 0x1ac601886b08d5f))))) (q (q (q (q (w 0x197a355c0310d55 0xc40f7465f8062 0x206e018881a83df 0x12113c031044d) (w 0xc44b840058062 0x2aae0188aaa92e3 0x1b0a5aac03116a9 0xc43b346c38062)) (q (w 0xc60188bce8ecf 0x6f25e7c4370b6d 0x16c25fcc6510d4e 0x191433145b18b4a) (w 0x174446e466380c6 0x1aac35281ba97f7 0x17dc07a880c8377 0x160c22485ac8d4b))) (q (q (w 0x301e32983e49807 0x172413985290b81 0x1706083848e8a53 0x1134604c57d0b6d) (w 0x202620688089817 0x18ba401c5eb1005 0xa40ef46118c22 0x179c4744c0f83ca)) (q (w 0x2f43e24c118bca 0x14d260ac0c51827 0x7c48c49f593ea 0x14fa60bc26d04de) (w 0x3bc40641ad835a 0x7241d685589833 0x18d64cb86349837 0x301a5eac2d317a9)))) (q (q (q (w 0x9c1e84c1d86c6 0xa2260fc37b08e6 0x9742fb829f01ea 0x308e12c88289843) (w 0x1dbc32e895513bd 0x11342d649df8eea 0x2362612c5710ae6 0x3140924c278a7e)) (q (w 0x30ae34181249853 0x2df614a8b7d052d 0x1b04616c6811741 0x30c607a87fa985f) (w 0x309a619c0f908fd 0x309e2b8836106ce 0x30d625f84c50df9 0x2a7a19fc505067d))) (q (q (w 0x2aec35f4a9f8ae6 0x1dd436680f51577 0x2cca61bc76d1216 0x2cce61188770c76) (w 0x23d431c85cf11e1 0xeba182c573060a 0x23b261cc49b094a 0x21dc5998305860a)) (q (w 0x18ec1824b339846 0x23d419f862e860b 0x7ec0fc8573060a 0x2a7c5998c2310ee) (w 0x9ac23641f99052 0x9ae2ef88d883f7 0x82e102820b0a6d 0x11ea182c5731749))))))) (q (q (q (q (q (q (w 0x15cc3b6890b155a 0x211219fc8bf08aa 0x17f254fc2ab0bb6 0xc1446685d9067e) (w 0xc14466838f153e 0x23c461288af0ac6 0x179c31d863d11ea 0x7e44718c2310ee)) (q (w 0x1fbc0628c18867f 0x21142728505119a 0x17543168305117e 0xcfc47685730ba6) (w 0x17cc5ca88cc860b 0x23b40fc88e3060a 0xaa44224305867e 0xc143f7c8770baa))) (q (q (w 0xc1619f88ed1846 0xcfc4768c230fdd 0x2a7e55487468fdf 0xb541b38b291509) (w 0xa6447888d901c6 0x211406285cf0ba2 0x23b461188770baa 0x22bc45f8455067e)) (q (w 0x2ab60fc88e3119a 0x15841b389e1077d 0x1bd4610884504d6 0x1afc390871d0d9a) (w 0xe3c556885f0622 0x22fc46688af08aa 0x15cc250849b094a 0x23b461188770ae2)))) (q (q (q (w 0x238c18288f5067e 0x23b42ff87ef03f2 0x534565426b867e 0xe5c07f858e860b) (w 0x1fbe19d8a4c8b1f 0x2e9a42fc10d0925 0x14c1d848f580a6 0xcfc2ea88ec955b)) (q (w 0x309c54f8a869653 0x7540da81f911c6 0x174446c82a904d6 0x21dc2e788f105aa) (w 0x174c45f80c51846 0x2ca4422833f11da 0x7e425288ae83f3 0x23b42ff833f11da))) (q (q (w 0x126c46641f9867e 0xcfc47685ff03f2 0x15cc2d741f99052 0x77a0fcc1f90ae2) (w 0x242c542426b8326 0x15c632886a6867f 0x1cfc29a4573979a 0x46e1b3811a9053)) (q (w 0x211615480c51551 0x1efa43bc0e70245 0x1efe1e4853900aa 0x22be29c8b5f0a69) (w 0x22fe06283671551 0x2c320cdc69f0335 0x12466c367097a 0x2b2421f400584c2))))) (q (q (q (q (w 0x1ff606287fc887f 0x236607480f30ca5 0x2882471c2c70c39 0x3d4476c03d0076) (w 0x2886022865291e3 0x1aba099c2bb0265 0x2f5a185c3130616 0xf2c29f431389be)) (q (w 0x163e0dc858e953f 0x2b26114822d0a91 0x2fc24a8c36712a1 0x2ca62f48b0d81de) (w 0x236432983970901 0xdb457284649667 0x1f4c10b87b296bf 0x1ca426442178f76))) (q (q (w 0x1cac26446758cea 0x120423d88d916c6 0xff41aa876d1216 0x255422a846708d2) (w 0x11341e947298ede 0x2f5e1f184c8974f 0xe1c4f9c9f3174d 0x30960be87d69847)) (q (w 0x1414613c33b0c65 0x23341cd4c3b8b2e 0x1bbe32986ef07ca 0x21f2466c30d0d85) (w 0x30f642687dd0fde 0x30fe26784dd1579 0x1ca439284210ce1 0x11a41fe8b630992)))) (q (q (q (w 0x1dbc4aa845508ce 0x20b45178b968993 0x148c3b789550bb6 0x1c965b388170526) (w 0x205c39280bf172d 0x6d42ac472596ce 0x2d9e0c287c88e53 0x1f4a620c5db10c5)) (q (w 0xdc2621c7bb15a2 0x1ba2622c01b0772 0x494210801b0772 0xff447f8b630902) (w 0x311e22a846708d2 0x212a624c61904e9 0x312e41887d90fde 0x7be17281ef0da9))) (q (q (w 0x23641b8838907c9 0xb961ab80f301d2 0x1b56168819504e9 0x38c40b895316d1) (w 0x3bc3eb80f5102a 0xc4a626c29315da 0x6046264c4f8afa 0xa4c57680ef0fae)) (q (w 0x314646c8bf0989b 0x38c4a94c538bd2 0x13b4240882f18ab 0x205462983e50842) (w 0x1a0c2f4836f1236 0x20643b6890b0eea 0x119c23483fd104e 0x25546268b6308aa)))))) (q (q (q (q (q (w 0x2ca43eb85230ede 0x1c9440980c50526 0x236400d8a2298a7 0x20bc27683e518af) (w 0x38c07a881512a6 0x2ca43eb8c53188e 0x242c3ba86830bd2 0xff441388190eda)) (q (w 0x2d8c22a846708d2 0x255440980c5189a 0x1c9414985230ede 0x13b462883e48e4b) (w 0x2d8c23383fd0bd2 0x1154062846906de 0x2d8e291876f12aa 0x3bc626c1810fad))) (q (q (w 0x314e2ed887a98a3 0x29f262cc44d079d 0x175c41f422d845a 0xe246034c5b9092) (w 0x7342ac4c5d86d2 0xc8c19381fc98bf 0x301a630c1f9052e 0x32606484bf098a)) (q (w 0x318e2b7856d0ec5 0x319631d863710f5 0x2ef2633c5970aa5 0x7e44cb4bbd83f2) (w 0x130c25e86fc932f 0x31ae2be853e98d3 0xdc21edc3db17ad 0x2f5e233846907fa)))) (q (q (q (w 0xae625682b90c09 0x21ec636c5d710e1 0x31c62ed884a98df 0xe4462e4c7391f6) (w 0xb40d74c5d86c6 0x21645688870805b 0x195e07c8656835f 0x20ca63ac5df11b9)) (q (w 0x31de425883115a2 0x40205bc0b70191 0x7e448040c981f2 0x4060fc81fc81f3) (w 0x278a0fec1f9122d 0x7e44e2490183f2 0x27160fc89ec922f 0x2752173c1f905cd))) (q (q (w 0x7e43b849d583f2 0x26f60fc89bc8ee3 0x26124f1c1f91505 0x7e4005498583f2) (w 0x3e0fc800e8017 0x1dea008c1f90021 0x7e4589477b83f2 0x2a0e0fc8b0e93db)) (q (w 0x2cc2587c1f91645 0x7e45b54b1383f2 0x2bde0fc8af69647 0x2582585c1f91615) (w 0x7e45e2496183f2 0x2dae0fc8bd29663 0x27a231ac1f90c69 0x7e430849e983f2))))) (q (q (q (q (w 0x1846005875c83f3 0xb8a5e2c30d0d5d 0x29dc31a420b8416 0x2de05b846885c7) (w 0x18d600580110ea9 0x1d5a5e9c0110e65 0x31e60058011001e 0x2cc1b68b3307c9)) (q (w 0x2d842338465158e 0x21ca63dc5e908aa 0xb9a63ec85b15a2 0x2ad45734c7f8b3e) (w 0x285c19d82949903 0x31f464087dd109a 0x6040c287b29903 0x2c3c4bf8b0a9907))) (q (q (w 0x320c3ee884d0f7a 0x1f6a587c0ad017e 0x6d45338c858302 0x2ad4319858b0a92) (w 0x18cc0da8b40990f 0x1f74426833b052a 0x119c3868745190e 0x14842f48455161e)) (q (w 0x21f2587c4e51902 0x1c9458787f50302 0x1fcc0be87d0961f 0x1abc141822c9903) (w 0x82c30d85790d86 0x191432882630da6 0xc29083970df2 0x245448180f50502)))) (q (q (q (w 0x1bbc47881268417 0x99c2f48c810416 0x1b3407a82810006 0x2d843a287750d06) (w 0x2fc3b6890b0d7e 0x11941b684670166 0xa9c291876f12aa 0x5f43de420b88aa)) (q (w 0x12c4105422d8fba 0x1afc1b684210e5a 0x1db44aa890b08ca 0xc15385230ede) (w 0x82e22a8b0f0502 0x1622052c12d0149 0x16dc1e989ad081e 0x1e72141c259089a))) (q (q (w 0xa0c4298061030e 0x1544858481070e 0x2fc2338a130e1a 0x115456881851886) (w 0x1494258c0ef0bd2 0x31ec5f646d38e4a 0x1db44aa890b13b6 0x24a415385230ede)) (q (w 0x27bc13f46ef88aa 0x295a494c0ad017e 0x11342da81df0b16 0x17a4290892710d6) (w 0x1154233870d0e8a 0x31f40e3855a94af 0x242c240838714ae 0x94449484670e1a)))))))) (q (q (q (q (q (q (q (w 0x115458581f1033e 0x1bbc369884d0bd2 0x13bc39284e501de 0x1202369c20b09d2) (w 0x22d44858283070e 0x119c02a80610e1a 0x61c05f8a130f62 0x17a422a81851886)) (q (w 0x1b4c43e80ef0dde 0x139410584ef09d2 0x1f62105c7250a4a 0x1b4e06289dd02f6) (w 0x2f74494c1810fb1 0x1b4c23389550ede 0x1b4e10585e908aa 0x295e0628a6f17b9))) (q (q (w 0x295c4254a6f9066 0x2fb60c289dc961f 0x2f74621cad11061 0x2fb423389550ede) (w 0x1b4c27784e90dde 0x11541058a6f161e 0x1f52105c4e50bd2 0xc4369c25d0542)) (q (w 0x1f5663f83508ddf 0x1f2249cc9391509 0x82c0c280bf0bbe 0x60456887da98f7) (w 0x31f42ef84b098fb 0x177c46f44b1854e 0x167c53944b18962 0x321e0df82e698ff)))) (q (q (q (w 0x25543b784b10a45 0x139422a8c7b08ce 0x1842258c7250416 0x2fb2308c011001e) (w 0xa9c6214c7b8962 0x25543b7852317ba 0x12c45878c7b08ce 0x12c627285e908aa)) (q (w 0x68c621c5810a7d 0x17a42ef8a6e98f7 0x82c258887108aa 0x12c62ed8bec8417) (w 0x181c1538c4118ed 0x25543b7852315a2 0x1dbc5ee845508ce 0x1154258846712aa))) (q (q (w 0x12c610584e50bd2 0x1fd2644c1850fa5 0x176c5874c8b8302 0x82c2f484550962) (w 0x32362eb88588963 0x1c1600580110e09 0x29ba647c19f1615 0x12c42f484550bb6)) (q (w 0x2d1c4de420b8416 0x2d1e57a8abc8963 0x3012648c0c51061 0x404162829502e6) (w 0x3143ec4c0593c6 0x1bbe22a86ee9927 0x12025e6cad51799 0x3bc5fb8653007a))))) (q (q (q (q (w 0x17a422a82af0166 0x325e2cb89d4992b 0x1202466c8cd0d55 0x3f450d80c91442) (w 0x288639683e5061e 0x2f4e005800f17a5 0x2884274817d0fe5 0x2fc35f87d10842)) (q (w 0x326615285e908aa 0x8464c836d18e9 0x2554485846708ca 0x1dd43b7876d0d9a) (w 0x18f443182a50a46 0x3266001820b08aa 0x1aba2a2c5450379 0x402164c2c905a2))) (q (q (w 0x212219ac33d066a 0x119c31e833d818a 0x32643ff876f12aa 0x326610585e908aa) (w 0x326e3968c9507c9 0x23f264ec63d0415 0x40c0df8733138a 0xcec4a982950212)) (q (w 0x13bc2748c9a993f 0xdb43e88c9f0fe6 0x119c2328b61017e 0x1db434189551216) (w 0xabc29187750ede 0x2274416820b08aa 0x31d464c8c9d11f6 0x3142334b61993a)))) (q (q (q (w 0x1ffc424876f12aa 0x17a422a8c9d16c2 0xe442404b618416 0x13bc2748a208723) (w 0x326629085389443 0x20fa64ec5db16c1 0xdb45104ca1818a 0x175c0be8ca11926)) (q (w 0x2d842f48c9113ba 0x242c3ba86cd0006 0x119c23280210eda 0x1e2c291876f12aa) (w 0x288622a820b193a 0xe42650c58b0c65 0x245c30e40ff81fe 0x2fc44ee84df0723))) (q (q (w 0x265c07782af0b0a 0xce414085e91896 0x265c48b8bc29947 0x255423389dd09be) (w 0x328c15585230ede 0x288422a86310672 0x13941058b61193a 0x17a422a8c9d161e)) (q (w 0x1fcc64f87d08417 0x2c3e0e282949443 0x29925b0c17d0fb5 0x299622a86bf054e) (w 0x299464ecb610f75 0x329635f87ba993f 0x12ac3968421193d 0x327e10584c30006)))))) (q (q (q (q (q (w 0x30c341890b1935 0x148c59487750eda 0xc10584ab055e 0x6144264c9b89de) (w 0x194a64dcc9b194f 0x49c55b80c311e2 0xa9c07e85e91236 0x1db436686831216)) (q (w 0x32a615385230eea 0xc27783e51936 0x326e10584ab0986 0xf9464d8ca90f75) (w 0x12ac2618c9f09de 0x31d264dc0030416 0x21ec2a785c916be 0x1dd43668455030a))) (q (q (w 0x148c3b7890312aa 0x108433a8c81054e 0x326c43187d114ca 0x31d6001820b0956) (w 0x2fc07a82a717e1 0x31d426388631903 0x31d62ed820b0bd2 0x310264dc36f08d1)) (q (w 0x18f44264c9f898e 0x32b631e87bc9957 0x1cba657c5db0fa1 0xb8c6024cb18c7a) (w 0xb8e13f819f132e 0x27bc659c99716b1 0x9440ee4cb585f2 0xa540248997033e)))) (q (q (q (w 0x33c39781c50532 0x11d465a88fd05c6 0xbe465989c4996f 0x32dc39242e385c6) (w 0x31d4272820b098e 0xabc59442f9830a 0x32b431e82f89967 0x82c2638c7515a2)) (q (w 0x27144bf42f989ca 0xb8a4bfc339132e 0x2b4443d8cb3015a 0x11d40a885db1442) (w 0x1fcc62a8bf085c7 0x17a443d8cb3055e 0x32bc05f85db15a2 0x139417c8b8705c6))) (q (q (w 0x32a439642e398ea 0x82c25584c307ca 0x316a17cca650842 0x20cc32785c916be) (w 0x19d40be81850fb2 0x115448d80bf13ba 0x299421084ab0bd2 0x25543ba86830d9a)) (q (w 0xa9c291876f1206 0xb8c105883505f2 0x299631e88329443 0x194c3418057024d) (w 0xf9406180b30eea 0x3bc65987ff055e 0x1f643cd883309de 0x17a40be8183030a))))) (q (q (q (q (w 0x30c64a4b5f906a 0x12ac1f2872d1966 0x12ac5af4b878416 0x131c3dc84c30c0e) (w 0x18c25afc2e30416 0x25541344c559946 0x325621b851e98eb 0x2d7c4248c5518ed)) (q (w 0x13941718a211062 0x2886077812285c7 0x2d7e26184ab0e5a 0x315612482510201) (w 0x4cc32b4ca383c2 0x11a4011864b0192 0x1b4c12e86ef04e2 0x1dcc2f484550542))) (q (q (w 0x25543ba865d0d9a 0x11a2064c6870ede 0x13d41fe87310062 0x1c9a099c4ab0e5a) (w 0x4cc1ed872b0192 0x255422a86d30956 0x5f43dd40c98ede 0x5f40c287dc8267)) (q (w 0xf6c4a987b287b7 0x242c24080e3193a 0x10842f484550eda 0x82c25584c30e5a) (w 0x18f417185e917ba 0xd5430b87fc87b7 0xb8c10585e907b6 0x13d600d812887b7)))) (q (q (q (w 0x1dbc341895508d2 0x2f7415684c90eea 0xb8c2f48455018a 0x13d627a84c88d0f) (w 0x1dbc4aa8baf0d0d 0xb8c2f483db17ba 0x2d7c64d84c887b7 0x1a0c4aa890b188e)) (q (w 0x1dd43b7876d16ae 0x3145ee82ad01de 0xb8c10585e908aa 0x30f21edc3db09de) (w 0x1fbc42d44c998fa 0xc1c31981890b2e 0x1ec11f80930692 0x4dc0aa82070ece))) (q (q (w 0x151c32586690d0a 0x241c13a85c90046 0x13241a282d317aa 0x109424080f301d2) (w 0x2ebc234872d0842 0x1a3c4aa890b0e8a 0x1dbc3b686e30cba 0x11545ee82ad0eea)) (q (w 0x54425584e50bd2 0xf6c26282e30196 0xab458644c98416 0x32c26486878bd2) (w 0x1f5a1edc2e307b6 0x2b4440b44c98fde 0xc17c4727902a 0x1d8a17cc3db0502))))))) (q (q (q (q (q (q (w 0x192430286a30a8a 0x11a406680b90dde 0x120418d831707fa 0x3f449286750516) (w 0x17a417c80c909de 0x1b4c150820b0956 0xa04001825d08aa 0x1dbc4aa87750d9a)) (q (w 0xf6c401876d1216 0x14ac0ce40b985c6 0x191430286990ec6 0x54c16d86570ca6) (w 0x9bc2348023059a 0x2e406584c712ae 0x1db43b9865d12aa 0x97400187750ede))) (q (q (w 0xa0440182a10da6 0x17a422a82e307b6 0x322205cc20b0956 0x32605c820b098e) (w 0x33619b83310201 0x2e4064863d10f9 0xb363bb88e88193 0x31cc06286871915)) (q (w 0xb8e05c80c910fa 0x32417cc5db11f5 0x17a427a43318172 0x22843ba86830192) (w 0x115406284690172 0xabc291876f12aa 0x81c04b807a866f 0x4dc18381550692)))) (q (q (q (w 0x71c33486850536 0x151c00d88e90c96 0x172412f812904ea 0x3a419b8bd505a6) (w 0x109424080e301e6 0x11a41fe8b870842 0xcc442580c51966 0x1a3c4aa890b0e8a)) (q (w 0x1db437186830cba 0xabc29187750ede 0x12ac2f4845505c6 0x2194450882f0416) (w 0x31463841558172 0x148c3ba86831236 0x2e406488fb054e 0x2a244ad40b982aa))) (q (q (w 0x91c1268c048193 0x2bb20aac32b06a2 0xd42103c0f5054e 0x7e6195825903f2) (w 0x18b2105cbcb10f5 0xed4216824d885e 0x169c2cf839085c7 0x14ac15c87628663)) (q (w 0x9c413788010ca6 0x6143cf42b988d2 0x90c0f4808c866f 0x100404c809b044a) (w 0x29ba046c3e507f6 0x115428a8185196e 0x26e0a887250bd2 0xf3c0328aa10769))))) (q (q (q (q (w 0x113404dc09b1696 0x1a5c23a808d0832 0x329c1b087210cde 0x1ad4342866b0dae) (w 0x1194010864b0ca6 0x1c6c4aa8ac708aa 0x47405985e911fe 0x2e43b58aed02a2)) (q (w 0x7141da408d8e4a 0x2cf45d389850fbe 0x26a08ec06904b6 0x2a6c292844d07e6) (w 0xcdc04683e307be 0xd8423a83b7023a 0x1e4c3208607194e 0x8439280b30c96))) (q (q (w 0x2b1c3b5845508ca 0x17a447f871b12aa 0x61443540218172 0x26e5b38870811b) (w 0x177c08ec1851065 0x8404689db0136 0x1c6c4aa845502a2 0x8605c85e911fe)) (q (w 0x9641a88c8714cd 0x28b405f87bd0656 0x1c94010808d93ba 0x2e9a010c0b90ed6) (w 0xa540e381d705c6 0x61465a897f04fe 0x6144e681d782a2 0x2b4653811d0bbe)))) (q (q (q (w 0x8401b808d06c2 0x11943b5872508ea 0x17a447f871b12aa 0x322010c4550172) (w 0x3bc642403781c6 0xdc064c84d011b 0x14f2010c021006f 0x5441058cb514aa)) (q (w 0x118c2ef809b030a 0x26e6538151015a 0x75a0f4c2f102a9 0x2e9a0ebc97f161e) (w 0x33c3978a5300ca 0x177c47e8a5103ae 0x11a41b081e9196a 0x54422a84750136))) (q (q (w 0x26e08e8725194e 0x4763dd8c9f1061 0x299c0df82e702a9 0x1ef42638c5283af) (w 0x14417141d783ae 0x20e40e589e307a2 0x154030877105ea 0x5543cd85170a2a)) (q (w 0x21241b081870242 0x1ee4517846918ee 0x4740eb883313ba 0x242c34189550136) (w 0x11d447f87210e36 0x26e39285e908aa 0x26a08ec0ef1895 0x81c05c8021006e)))))) (q (q (q (q (q (w 0x131c3de40218172 0x26e2d1862e806f 0x1fca0e5c2af15d9 0x31044a985db01de) (w 0x8431e81cb01c6 0x3bc5b041cb8172 0x47457641d78f76 0x8405c81cb055e)) (q (w 0x2da010c0b9040e 0x12fc22a838918ba 0x4760118bd6816f 0x472052c2610149) (w 0x11a423382710572 0xb440ca826c823b 0x55453c87708397 0x90e1568aec83d3))) (q (q (w 0x38c4ad8ab5052d 0x90c064827181de 0x2e410380210172 0xbc606280208573) (w 0x75c05b89f310a5 0xe1c5d787750d06 0x1db4485847b0086 0x11a41b084670bd2)) (q (w 0x148c3b7895508aa 0x75e1558aed01d2 0x1faa19bc9530fe5 0x162c0da81c70a92) (w 0x17244cb8bbd0536 0x1d14155811d0b0a 0x1ddc3f5411d975e 0x1ecc0fe811d071e)))) (q (q (q (w 0x38c39283370fde 0x10c1c387750cba 0x1db4485847b0c7a 0x115423384bb0bd2) (w 0x3bc291876f12aa 0x75c1558aed01d2 0x2e401082b905e2 0xd241838296823b)) (q (w 0x19943578063047e 0x311432486510daa 0x97c13a81290046 0x4745ea82d3016e) (w 0x11a41fe80e903ae 0x1b8c07182f108ce 0x2ebc3ba865d0d06 0x11ec021876f12aa))) (q (q (w 0x17a4291876d1216 0xae41558aed08aa 0x2e410380b90042 0x10e2eb8a508043) (w 0x18e2cb82510b5d 0x18d205bc00f0e09 0xb4448c411d801e 0xc8c08041d78046)) (q (w 0xae61a88aff03fb 0x31cc0c28a310fa5 0x17a447f871b12aa 0xbc60778c8a85a3) (w 0xbc457642d185a2 0x21f405c82d1055a 0xbe431e82d18042 0xb32178c0211096))))) (q (q (q (q (w 0x22d2166c387071e 0x11a41b082cd1846 0x242c23d82f1018a 0x1dbc3b6868312aa) (w 0xabc43285230eea 0x2e42f48455040e 0x861688021105e 0xf1205cc2290379)) (q (w 0x71c14a41bd86d2 0xb46153891a859b 0x24d2178c6370041 0x2f1c53942f98bb6) (w 0xbc417c433784b2 0xe4601084f105f3 0x13c41c889291065 0x61465743918042))) (q (q (w 0x26921edc2f1017e 0xa0c1efc1bf038e 0xa0e12c8a731366 0x2a6414180550241) (w 0x11a42ed88630bbe 0x1c8438d868312aa 0x17a422a80ef11fe 0x1c9401082f90c3e)) (q (w 0x81c1c883db05e2 0xbc462942838722 0x2fb441942838506 0x26cc1ef8ba685e3) (w 0x1841b0883914e6 0x964090846900aa 0x1c8438d868312aa 0x6043ec80ef11fe)))) (w 0x20c417881870f36 0xe441418833040e 0x8430f85e908aa 0x2078e4a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1744450650321683476025132579864580),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(16,4649124500410815144021),(18,126033025614159698469126149),(22,98967322140813),(24,15089819494550180372486),(25,108312969494662),(27,7084252354572056174656),(33,841875698651711579573728051220),(35,124824173590529663033212935),(49,1148547662855119017),(55,109962438246537),(56,116560313417877),(64,1067447680156934276),(66,389300641935207681905832873525591345864708),(70,869294789479546903),(77,140203236245679),(82,1072080858955935917306779172883),(87,1823994134915096582),(90,124824616379946375282081811),(91,119860593524904),(92,1324114369768120326),(93,69292905601647017956311193218529533989),(100,819702965232648215),(102,105015642783903),(107,8117540287063193264261),(108,76170185763930494244798588),(110,116558702747783),(111,140203236368577),(112,15385147564608570695757),(124,140200686117036),(127,103367511400510442348929031),(128,12483674284),(133,11474424317879643684914),(138,117659959279767),(140,102761830983071316857487369),(141,2393581855287655530707271991894036),(142,981897982156128310),(153,100066228879388),(156,140203706212559),(157,1148538865956675741),(159,999920078253432979),(164,3136315825087221776404),(166,122060287959175),(167,188570002440212),(170,9408803354027618656425),(187,11363757346092111814709),(188,35666521781434042225442836),(197,114362968047789),(198,218259904036963),(199,224307217989731),(200,139101979811997),(205,1819482839713095684),(206,1315106069726666756),(213,99517413433477),(214,1062975419295572101),(215,9408866420359413891126),(221,32038674285319895036256262),(222,99135754514013029111234565),(229,93091014645394101443641389),(232,1035925232349929606),(235,2028411816040262799992341643018246),(244,9408979005958293741737),(247,307041168638452088749129302044),(250,1071976571437711533),(252,1148557006153900201),(253,102762089250996398223433765),(254,869299743725306028),(259,36573917221508354666922036),(261,105561438289972),(267,50176177573767325092659228),(273,108203214755541699464142895),(275,6896281739058667973788143892611076),(278,105557411479580),(280,69520245214845237038596230),(289,36573843389496063554920470),(294,140202632405191),(298,139102180974737),(308,8438113780206279505625790856970313),(309,96768366002213),(312,6752075832363795791895),(322,11437260579666835849238),(323,8523359642338588934278),(326,819741999438938135),(327,2109625640725028670359478737354774),(329,1376313),(348,869298094457880748),(356,14905446628856040955950),(358,127006345191593),(360,1261074421956141076),(368,38365811920806453636391324482660539411576364630033),(369,1148544363179597958),(370,2150183033198975158103979327676420),(371,106115557138606),(384,1135012671898681500),(386,8486502191785355886792),(389,14905541226988472623148),(393,139104060186781),(400,140203236450505),(404,267426484283635822124312592404),(408,9408979019704001241245),(410,140200551743647),(411,569517707961677439213285941417),(414,1135006070466060309),(415,15237474523479968129046),(425,80273342496835),(429,13208413748962578186278),(430,108311694327940),(431,109411205955716),(434,107599010100150317097787465),(440,247610980104290664207699984388),(444,13208413752811003355174),(448,1026937276964864197),(449,954875284611965060),(450,1026937276964839556),(460,12027664488512367419398),(461,12027736546106405347334),(469,2393557084698699248605933741490198),(471,963883583378350214),(472,1035941177416278150),(473,1035945575462789254),(474,1035945575865442438),(480,382842805724299284),(490,972890232944377992),(494,767561212105432901075004178454),(496,140203572125904),(498,15053020595190753755202),(500,112709740839044),(502,9150490364358582894712),(503,113809252466820),(505,140204645843151),(506,120406322233476),(507,13208413748962577801223),(515,130567973429475023482552332),(517,15973589168),(527,108203214755541699263078479),(531,130568047225458517709733902),(533,1144045712428376238),(543,32039854998555396720312336),(565,63140865368410444705342629295335899156),(574,1540282755446259734),(577,1265563178176659478),(578,3210116313280453992477),(582,999917878961578119),(587,68916741666351189388239046),(600,140202632118431),(601,124826092304153396034289690),(602,139102919516314),(612,140200014839838),(644,1139531116677685405),(652,126035018231857714196570165),(657,1693419987324821560),(660,51177813389013529809865595747207389204),(669,1391662868097286164),(678,886400735498763035596462563366),(679,93694961046367352297766943),(680,1535794001306517560),(685,140203236311206),(692,1603340298196131908),(696,1328598175166021636),(697,487303957653347351237809703419572113162244),(701,1639370194458083372),(708,1135037413527748780),(710,314470321470415540720478142508),(711,886468435639809360009598787591),(713,1648378493358686254),(714,1648386740299874350),(720,17114652879),(722,1144045712428351662),(728,76775497444674020832575662),(736,999917878961954963),(742,15790962431127678763058),(772,76472970774313388463407280),(776,981897982156111924),(802,1751936540138848260),(803,4685725226540479012872),(804,1769950938648330244),(805,1787965337157812228),(806,228702176837640),(807,11437512786193771020319),(808,1823994134176776196),(809,1842008532686258180),(810,9924825742699498405954),(812,1878051627853299732),(813,3514653),(814,3547445),(815,1751958533056086060),(816,124825944559043676800860182),(817,21763099804354644795244548),(822,3481873),(824,14352044320389790793794),(825,14499618272979467206722),(826,307041169708493860410606764060),(827,11437512784544570728467),(830,3449113),(832,3514649),(833,3547417),(835,4464580488031270854676),(836,3416349),(837,1144014369299832886),(838,139104864895060),(839,3547421),(841,127005875159175),(842,3514655),(843,3547423),(845,3219749),(846,3252517),(848,3186983),(850,3468379745757979664404),(852,14942340130748496445506),(853,1783483730447679532),(854,75261388186638102420684822),(855,1819512527466643500),(856,1842030525603495980),(861,2531609),(862,3121461),(863,1540278906820018231),(865,3456776136663793465658928085261595408219553796),(866,10367340416192292995092),(870,3547447),(872,3350841),(874,93091014645394101443600404),(876,869295345141883030),(879,120960709157065),(881,3547457),(882,3187055),(883,15237542081323005026326),(884,2150183033198643116711202311913476),(886,3318087),(890,3481929),(891,3514697),(892,15385134061506068627506),(893,15938536383717355175986),(894,14610298737421724516418),(895,3219821),(896,1261055730124251189),(897,80273342496875),(899,1026900988382969956),(901,900800198816596040),(903,2810165),(904,12581242475300793319484),(906,3514709),(908,31133566489239492302766102),(911,14020088505352483135548),(913,954843394345042004),(915,1148539962044973110),(916,15503769639),(919,864771401797632064),(921,1134987379439861884),(922,1143994578694602878),(923,963850593599782998),(925,113944394751449094108389396),(926,3121509),(927,3481957),(930,3383655),(932,3449191),(933,3481959),(938,819735405523927094),(939,1035908187637710950),(940,1765480330611507246),(942,810728206269186100),(944,657604719426961424),(945,15237560108916392214578),(946,1134992872366907445),(947,419245489656327940694835022079388746301444),(948,1117012568181407864),(952,139101174472878),(955,127006882062505),(956,103669742742809814099181590),(957,140202699489415),(959,3121473),(960,36574359943351278141587476),(961,106115489980583),(964,3383679),(965,819754096348635193),(976,1535758260735475720),(977,8486403092793753395252),(986,124825649627337670324174870),(991,59157298878584728873828728503410434116),(992,140203572125872),(1002,9408915944018437120176),(1007,140201625723056),(1008,711649014467035166),(1015,17114259615),(1019,1144044063160664238),(1020,250091696365813772688004620293),(1021,124825059254940277282226198),(1022,36574359943365023043649589),(1023,113648325013502753336262721),(1025,1693419987324559413),(1026,12580949705037439074324),(1027,1139532214645030940),(1028,139101979844796),(1029,1540287703248609299),(1030,35666780058377318633226260),(1031,136354877857879),(1032,886400735498763035597200875593),(1037,8052963399303364416785811996065796),(1044,15680218908594258329668),(1051,122407650373614628820762655),(1058,15384967400829850452021),(1063,71636972302900499045367829),(1064,9371972920119111884869),(1071,999917328065290399),(1076,9371972920119112179817),(1083,1261038685680467987),(1088,8412616104406569263134),(1090,8412616117600708796470),(1092,8412670170691841892436),(1094,1144052852139696193),(1095,210474592166844187422956601364),(1096,139654889152577),(1098,140202498285722),(1099,12618117933655130808342),(1101,1116972980930379896),(1103,122060556402895),(1105,140202498261199),(1111,881501563393400308432514744324),(1119,126034243319974085320441909),(1126,296350697882226778267704192570011013355992572542107652),(1132,1842020080779714564),(1137,139104060407869),(1142,6937351642939749885092600691630087),(1144,846844682976043687145092751367),(1146,118761685573767),(1150,846776247090651269),(1151,12618104422856248696854),(1152,1135037963283333292),(1153,3416421),(1154,3468379737511642185736),(1155,11363577188362719002677),(1156,1387155418501275701),(1157,3383639),(1158,3383607),(1159,2287648496958237229064),(1160,35665599327128519897694228),(1161,4353814441452332556310),(1162,3416445),(1163,139100905914525),(1164,30225580658762184805892100),(1165,1261055728178094100),(1166,886400735498763035597402202185),(1167,10367601645863683375126),(1168,1540282755446104086),(1169,93696104730989123407880214),(1170,93694961032856553415680031),(1171,31133234447846165530722324),(1172,106114952101918),(1173,118211393167510),(1174,11363464596172608782365),(1175,1387154319325175837),(1176,12147720312),(1177,138551418126366),(1178,138546787123230),(1179,108203214782563847118823494),(1180,12581143376865792696342),(1181,136350113136704),(1182,136347495432222),(1183,11363568181163262910484),(1184,11275305044),(1185,122060556402889),(1186,1544781406935744532),(1187,36573474423088291454156820),(1188,65288635762665729982627870),(1189,2941271),(1190,16980222128),(1191,1026940575633997924),(1192,107598235323379625314820132),(1193,140200014766230),(1194,3416405),(1195,11363739315200122454036),(1196,11400380605617169432624),(1198,1040450275608436886),(1199,227806659927749087301724176396),(1200,106115355779241),(1201,7822288786995836600404),(1202,8117540287063462060180),(1203,136901278269492),(1204,16711122996),(1205,139103590645948),(1206,16979525716),(1207,16979230772),(1208,262470492037476332793191841836),(1209,139100301492276),(1210,16979525684),(1211,118209782292615),(1212,109959216431156),(1213,106115624304809),(1214,968384434159108228),(1215,77076068480927015890034836),(1216,3088693),(1217,139654620700759),(1218,1148544910854791304),(1219,3416373),(1220,139102986543292),(1221,139101979771037),(1222,180873421045768),(1223,2793781),(1224,12581165904211053658180),(1225,257522057164249056065618214932),(1226,855784546259771542),(1227,140200551833772),(1228,129757741613093),(1229,139102986403949),(1230,3088725),(1231,11400358069474808725516),(1232,1139532766012637389),(1233,1531270607113969684),(1234,1144045712428294318),(1235,130855844028613),(1236,127005875314838),(1237,95119098544264),(1238,869294245496037512),(1239,139102180974761),(1240,36572293687334791498874900),(1241,106114214838408),(1242,118761685901510),(1243,262468981064678267941168398340),(1244,1040441476293132342),(1245,11363464596172743024676),(1246,1148539962448511135),(1247,12581147876616525348872),(1248,968373436358566035),(1249,93696104730989123407880230),(1250,103915996954781),(1251,13134568226422340083780),(1252,3514711),(1253,2810167),(1254,8412616123095850721344),(1255,93696104730988573517824022),(1256,15973613741),(1257,1400671166997774358),(1258,1135037963283595468),(1259,215426352397754669868924583958),(1260,3468379737511575330854),(1261,12544240884268099321929),(1262,98966516178965),(1263,113944653082425120482689044),(1264,15973843025),(1265,140200014872726),(1266,8412616116498780954676),(1267,8412616117598292582454),(1268,1040433780048076967),(1269,1387155418165714980),(1270,140203706032305),(1271,7084401004151520624668),(1272,15503270023),(1273,10331082013667255320596),(1274,267426484283635815526437519368),(1275,100067638255673),(1276,105565331554361),(1277,11363577186163293044772),(1278,572003885611655199),(1279,900806792731754519),(1280,31435023117832312022269960),(1281,92368641007625),(1282,3210116313280453992468),(1283,2793753),(1284,1148538865755807952),(1285,11474145060614866092052),(1286,140203706032311),(1287,187470490812436),(1288,3394583760614619004948),(1289,3394583760612337287176),(1290,122060556378313),(1291,1040437078246555702),(1292,12618144960200697258015),(1293,93694961046367352297668639),(1294,1261048031596412933),(1295,12101951365465422479368),(1296,1261055728177897492),(1297,1261038685546151941),(1298,92369580646423),(1299,11474406286437630132246),(1300,2040009),(1301,1324087980348203017),(1302,819740899793092629),(1304,1531292598621872157),(1305,188567720722440),(1306,12544348966810663755796),(1307,2150128559605231334346751075393563),(1308,3394583752915755892744),(1309,117658348609669),(1310,120411020517574),(1311,972895730301067411),(1312,9150553435095270719608),(1313,17114521790),(1314,140202162528439),(1315,14430027926),(1316,35666780080896418227863572),(1317,8412616116501197168692),(1318,17114316959),(1319,238045743972360),(1320,841868142865338988141386137620),(1321,13356163207),(1323,36574359943368872475377717),(1324,85837127803408787481796628),(1325,9372081014208897974367),(1326,12282282007),(1327,12281241623),(1328,15503507527),(1329,15502729255),(1330,864790092891234356),(1331,140200686051494),(1332,122060220833942),(1333,103366240837765),(1334,534852968530387162199607001220),(1336,1135023662853726292),(1337,15973556400),(1338,12618104422856248672275),(1339,16040517807),(1340,17114259631),(1341,15973605552),(1342,108203214782563847118823462),(1343,8523368653936024158343),(1344,140202229817494),(1345,140202632290476),(1346,12618036865013211799574),(1347,13208332683068834390054),(1348,140200686051478),(1349,118760746303624),(1350,12544348966810663952413),(1351,1135011022027219100),(1352,103367511472574634396368969),(1353,1040450274668380295),(1354,17114579007),(1355,9298185943824139755625),(1356,9298185943824139460677),(1358,26296534923593984560586772),(1359,8707894637619850805385),(1360,140203236188329),(1361,12544240884268099248157),(1362,1265562078530797588),(1363,3394583752918037594120),(1364,126033652947595385855451156),(1365,1787965339640979460),(1366,1035941177416278183),(1367,17113669727),(1368,106115154305174),(1369,17114652862),(1370,869299739899117598),(1371,1261054628666269715),(1372,27808430076882968555806740),(1373,6937351642939749948146846047592470),(1374,981897982156210240),(1375,1144034165945630846),(1376,1531345375045763092),(1377,93696104730989123407855647),(1378,3137817),(1380,108203214755541699262930991),(1381,69521425955105635424600198),(1382,140202632208543),(1383,17114652894),(1384,140202632290487),(1385,9298127387684947132540),(1386,108203214755541699262603271),(1387,886400735277397600364078424137),(1388,207261700096008),(1389,4464643547772104130568),(1390,140203236393136),(1391,13134568226422474448964),(1392,1148524020469522608),(1393,12147720299),(1394,107598235323386772811522116),(1395,140203236507838),(1396,93696104843579114092019731),(1397,1040435979809579158),(1398,36573843389496063554945046),(1399,9371927887426607882361),(1400,8191322747112812363911),(1401,93696104703966975552176159),(1402,2089167),(1403,8043748802220925706372),(1404,17114652838),(1405,15503646895),(1406,981902380337037398),(1407,869298094457880751),(1408,11437512784544503603231),(1409,74961592143371465166717048),(1410,972895730301067399),(1411,972895730502393991),(1412,65289853509026811628535944),(1413,140202632208556),(1416,10367538587771379154952),(1417,12953534641),(1418,99135754586070623149162501),(1419,139650191532151),(1420,117659958976631),(1421,8523368657784785150088),(1422,12101951378659562012680),(1423,2941239),(1424,140202632143007),(1425,140203236270257),(1426,1878047779361161236),(1427,2398328961400494612488),(1428,4464580488031472181268),(1429,140202162446495),(1430,1896046230925115400),(1431,27808430076882968555806749),(1432,9335115477817450897565),(1433,8296352314547516503271453585719300),(1434,122060219670551),(1435,15385071003414905503812),(1436,7969930301278451204229),(1437,972891882211819653),(1439,65289669010057028514799751),(1440,108207678930658481849278502),(1441,8191327264457543311495),(1442,136353804632183),(1443,1148537765438685248),(1444,963857187447693335),(1445,118760746287240),(1446,140202162569366),(1447,1040432130579267720),(1448,1607835650211070020),(1449,767558491468895913001336619015),(1450,3456759802610970293229149224924313600726810628),(1452,104465886994601),(1453,228702176854036),(1454,1148538315999994054),(1457,172883549119465926336102613196005376983093),(1458,138549740380225),(1459,125357278396444),(1460,139649252008001),(1461,119860794826887),(1462,138549740429433),(1463,125908041703600),(1464,131404995559591),(1465,69521204589664904475230342),(1466,1035937876733272169),(1467,824251101457080452),(1468,12618036868861838139414),(1469,12618036868861838041110),(1470,1035932380182200488),(1471,2393596711475411674350242536931350),(1472,10810269458237556883522),(1473,103669742931986839857840166),(1474,38386863175029333870952468),(1476,2040021),(1477,17114341535),(1478,38387748618744871929503764),(1479,15200585535083281694728),(1480,15839338672),(1481,16979918968),(1482,2040023),(1483,12953387036),(1484,3088695),(1485,3394583752918037610516),(1486,130857387548873),(1487,1648386740299874343),(1488,1261038685546323990),(1489,125907571679401),(1490,17114710231),(1491,110514207752328),(1492,71637267500358471861739718),(1493,12580949705037439189012),(1494,140202632265903),(1496,1040451924943102153),(1497,1148544912532709545),(1498,93696436884972440863948831),(1499,122060556394697),(1500,981901280825409620),(1501,17114800359),(1502,140203705950380),(1503,140203236384969),(1504,140202632241307),(1505,139102986404013),(1506,122105418783589787358388268),(1507,72241804197143180798927044),(1508,11363464596172743024660),(1510,7261830582517546880698291272990743),(1511,15839133777),(1512,17114456254),(1513,1135026966690889852),(1514,93090424349583742737989661),(1516,15680200877151237996552),(1517,106114214838436),(1518,1693419988264484917),(1519,140203706007711),(1520,6937351642940008279125071646613526),(1521,11437553347727475515423),(1522,1261048031596429329),(1523,15237433991081979478071),(1524,11363487116369903132692),(1525,12618104421206981230623),(1526,106114952372245),(1527,1265578023664287800),(1528,4464643547772104130580),(1529,31133566520765789206003734),(1530,106115154436265),(1531,1261055728177897480),(1532,30830043577577798159613956),(1533,138555176222820),(1534,107598235323386772274618404),(1535,792728653515522181),(1536,69823362217059870284521639),(1537,139104194502857),(1539,262470492037476332790507159556),(1540,139103590547632),(1541,139103590490288),(1542,815248301188522150),(1543,96768366002309),(1544,139653412757623),(1545,954848888547090453),(1546,116558701961237),(1547,51177306242105847413077436796690907142),(1548,35666780058377318633299988),(1549,127008022798471),(1550,17614096571487847391846150224063021060),(1551,66498890031625530464845957),(1552,1396163717401862197),(1554,11275575326),(1555,1148548761762848927),(1556,10330559518035557924872),(1557,1950089426453561352),(1558,1932075030024527894),(1559,1391643074740068374),(1560,15237433991081576816678),(1561,103367511432038389123571731),(1562,119687567270473414545522717),(1563,113945612322131849819652151),(1564,1121515618052923526),(1565,140203236188319),(1567,995408780232728640),(1569,125907236135076),(1571,3813890259493122472791719146939544997166497812),(1572,762608847153466280123480440852),(1574,12953387038),(1575,139103590424733),(1576,106114147082263),(1578,12483698857),(1579,1012719580152858342397105840151),(1580,118760746303684),(1581,98964368818228),(1583,127006882062471),(1584,106115154411670),(1585,1860051524471373874),(1586,138551351042169),(1587,17114652870),(1588,119688268305299409180672066),(1589,139103590449316),(1590,139101106634816),(1591,105561438584896),(1594,6916933059932404223829747010519113),(1596,1035947774888738918),(1597,125907236135081),(1599,140201222865071),(1600,36574359943366123696087069),(1601,12952256540),(1602,106115086336030),(1604,139650929770524),(1605,139650929770526),(1606,139100435546166),(1607,9408839377326609604773),(1608,819754093932625941),(1609,810734800049782805),(1610,122060556402769),(1611,9408974511706864222412),(1612,13134550211474074664996),(1616,140202632265839),(1617,837762450564874376),(1618,103369872894503000843272220),(1621,864791192402862134),(1622,864776898751701020),(1624,7084207323526202368121),(1625,4464580488032076161044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f2141c6371091 0x15d44fa41fd864e 0xbe61b48c1c85e3 0xe4605980c30ca5) (w 0xf6e2348367188d 0x81e010863b040d 0x99c4ee817d1925 0x25543b78bdc87bf)) (q (w 0xf7c1fdc46907c7 0x13c410385e908aa 0x315c62343df8042 0x81c2f482ad16c6) (w 0x139c1fe83e508c6 0x1a0c1aa802109da 0x242c3b789550eea 0x81c2f48bdd0eda))) (q (q (w 0x17a41038a5707be 0x3141fd43df88aa 0xfee10385e908aa 0x10e31d804318c9) (w 0xd8443582ad13e5 0x11542f4847b070e 0x6044f987e28803 0xd8420082ad01de)) (q (w 0x11542f4847b070e 0x10e1f180428803 0xab457680ef1905 0x242c172847a87c7) (w 0x2f74156876d15da 0xd9c02183e3097e 0x17a422a83b706d2 0x841fe8463040e)))) (q (q (q (w 0x303c0d981de8087 0x1a0c485840085cb 0x17a45ee87750eda 0x10c1218463040e) (w 0xf7c10380210c76 0x17a422a8a5707f6 0x8140ce4021840e 0x210c31b8ae28087)) (q (w 0x152447042078042 0x15b42b581b5038e 0x21d431e8ae28487 0x21744798ad107bf) (w 0x84421820709ca 0x24841218a5c87c7 0x1db437c890b0e8a 0xfee2b6856f0ede))) (q (q (w 0xf7a200ca6707bd 0x272444b80e31512 0xf8c20082430e9a 0x210c41385e910ba) (w 0x81e010820711e6 0x21d40c28c810f99 0x81c01085e90c7a 0x81e010884315c6)) (q (w 0x9744018c630ed9 0x2b3465987ec8487 0x90c42e863b11e6 0x8422a85e9040e) (w 0x13c40c087ec87bf 0xf8c56888f287c7 0x139406283df10ea 0x17a4103824310ba))))) (q (q (q (q (w 0x81a1efc02108aa 0xfec29143e3818a 0x90c42e88270556 0x8422a85e9040e) (w 0x1a1c3f6424387be 0xb7c38843df8302 0x21d21fdca8d098e 0x81c1f1824307be)) (q (w 0xa1c2ac40218042 0x90e37983c4840f 0xb12143c0bf0f9d 0x67c44d81010152) (w 0x7144e2827f11fa 0x25fc14b8295037e 0xf7e01085d511f2 0xf8e1038a530ab1))) (q (q (w 0x1f4a200c36107a5 0x31d44ed4425817e 0x13d62b88a2a8957 0xb9a291cbbb1081) (w 0xff433a453d97ea 0xdb403c895e8a8b 0xed41e9456f898a 0x168e2cd85548ae3)) (q (w 0xfb2302c4cf0ed1 0x23f413f81e3019e 0x167c12489008c6b 0x1996503891a8caf) (w 0x1afa335c45508d2 0x283c51a466f9706 0x28d415186648ceb 0x19963e78455050e)))) (q (q (q (w 0x1ad612c87d50c65 0x276a369c2871421 0x243a36bc4551272 0x1fc2377c0550546) (w 0xc4418788f917be 0x6d411b82350dde 0x271412481e703be 0x1a044e48c468ddf)) (q (w 0x1c1636386cb12aa 0x14e2388c38f1409 0x6d40f1453996a2 0xefc2c589e08e4b) (w 0x48a395c38f123a 0x1cb615180f50d02 0xa3a398cc2b0e41 0x19da147c3970372))) (q (q (w 0xa8c329872d0d96 0x81c00381b28e5b 0x64c392474d841e 0x78c3a681e48ed7) (w 0x1d364c8846483c7 0x264c23480190f41 0xf941c8872d06de 0x3d414785210986)) (q (w 0x5f43f8472d88aa 0x30c2bc86c28f43 0x255448184690a6a 0x1afc390871b0d9a) (w 0x1154147872d072a 0x1b0e29084bd01ea 0x49a3d9c03b17f1 0x8e448b47cd9622)))))) (q (q (q (q (q (w 0x200631c88788fab 0x12ae29084550955 0xa5402483331945 0x226c0e2827d0532) (w 0x23e41ef80cf01aa 0x1f3c0c288790c72 0x2e1248dc021098e 0xa1c49e80ef09e2)) (q (w 0x24e631c8879030a 0x35431a81c51135 0xf7c13e827b019e 0x26ac585427b8042) (w 0x292450984e500aa 0x254c3f8427d88aa 0x323a1efc0e301de 0xa1c524827d09ca))) (q (q (w 0x239436b88b104f6 0x177c55088db101e 0x24e401088f907be 0x218449880211236) (w 0x1d1449b427b8042 0x175413d427d8e1a 0x18d63098b3684f7 0x115429084ab04d2)) (q (w 0x30042aa426986ce 0x23942cb85a10aa6 0x23e423a88b104d2 0x1a92255c0210c72) (w 0x1b0c396846309de 0xa0400185f7097a 0x1bba231c30f0546 0x24da13cc0f504f2)))) (q (q (q (w 0x2e9c1c386bf1296 0x2f042c580ab07da 0x2332361c5f70c5a 0x1ce436685370af2) (w 0x139447f8be70e42 0xd8408082b30d86 0x64c0cf85390cae 0x2cc061864b04fe)) (q (w 0xa3c2318ab9015a 0xc2fb84550a42 0x45415180f511b6 0x5f43f8830f0502) (w 0x199447e84750c0e 0x1374427428f8042 0x16b43528c550586 0x1394539862f13aa))) (q (q (w 0xa3c4728acf0b2e 0x113433282a304f2 0x17dc2ef88db0956 0x8431c88f90c0e) (w 0x1cac2ba874c84f3 0x1c343a283670a42 0x11544ed87130dea 0x9e613c827a851f)) (q (w 0x15435a89ad01f1 0x13942788a1311f2 0x115414380f51492 0x6143e784c70bee) (w 0x9ec13c8879127a 0x2b3c47242798042 0x8413c893084f7 0xe1c2ad88e484f3))))) (q (q (q (q (w 0x243c35f8a85036a 0x1fc433c830f1216 0x1eb4030817d024e 0x3d422a88b10306) (w 0x118e01088f90cca 0x29ca255c4dd0c09 0x14fa29cc59f0492 0x1da2302c57f06ea)) (q (w 0x1c6a32bc4f90a06 0x175413c46358c6a 0x19962e888d484f3 0xf8a35ac1810fd5) (w 0xa3c42083e3838e 0x17443dc883f098e 0x28a441c8475030a 0x24a2361c021108e))) (q (q (w 0x1ab60c286ad09e2 0x1ab2377c83101ea 0x1b0c41880f50bde 0x20cc01088470bde) (w 0x17cc13446ad8c72 0x174441f8bbb1082 0x1ab44258a291072 0x9e44248021108e)) (q (w 0x1b5c31a8a8484d3 0x1843cd46358a42 0x1b0e0c186ad824e 0x168a396c02112e5) (w 0x9a23a6c10113d2 0x1842134c2790e5a 0x2ea13cc4cd09b6 0x2a1438c871b12aa)))) (q (q (q (w 0x2ee290836708aa 0x306238cc0590249 0x17bc23a87f314b6 0x1c54623472d91f6) (w 0x1ae4360890b0d02 0x81a466c909109f 0x3d44664207838e 0x9d435d8122919b)) (q (w 0x246e529835e91fb 0x27aa49cc98f17a9 0x1c14427828b0ed6 0x97414f80c51132) (w 0x130c25e89708ed7 0x14ae29584689297 0x14d24adc63911ed 0xd9c05d86d70c1e))) (q (q (w 0x2a1438d89030a42 0x24e454640bb88aa 0x23e2307c25d053a 0x257e01086d78c72) (w 0x242c5428aa111c9 0x31422a81230cf2 0x1fbc3f849718552 0x21841ef897092e7)) (q (w 0x9a415483b708c6 0xf7e010895f0c3e 0xf403e843d0131 0x1c2436a87ad007e) (w 0x1ba40c1864b0cce 0x13bc2408c690ce2 0x8c49085bf04c2 0x242c336827504de))))))) (q (q (q (q (q (q (w 0x130c25e89871552 0x284433d86790cfe 0x1f3c0be87f10246 0xb5444c84550cea) (w 0x2e4201fc2a9018a 0x25cc430407d8aea 0xf7c01f80f501de 0x23dc010895f04d2)) (q (w 0x1f3a01fc02110f2 0xf7e2638099830a 0x1eb426380611425 0x3bc0c281870f9e) (w 0x8422a81810fe2 0x26221ec269018a 0x115447c860107f6 0x2b4443044638aea))) (q (q (w 0x292414f866789ca 0x6143e784c71422 0x203c0c087f101de 0x29cc5c884630b2e) (w 0x118e12c80c508aa 0x22c2336c4490b6d 0x8447b843d08c6 0x284201fc269007e)) (q (w 0x10f607780c508aa 0x118e4d48109040d 0x11d4438828f10e6 0x18e4435428f8ba2) (w 0x1cac23188e88dd3 0x16fc2e483290aea 0x211444786f30e8e 0x214445a82d50552)))) (q (q (q (w 0x115423a887d11be 0xa3a379c0c50ba2 0x1bcc2f78639006e 0x1c3201bc269007e) (w 0x294407784f10dce 0x17bc22a86390fba 0x2d6a147c269018a 0xb5415480ef108a)) (q (w 0x21f43fa8851018a 0x9a42e88a29051e 0xe1c633428f807e 0x1b9e542848110b6) (w 0x24244478367109d 0x9742fb80c508aa 0x22fc5ad470981ea 0x257e15482d5018a))) (q (q (w 0x257c332814f1509 0x199615480c508aa 0x22fc3a3c747150d 0xa643f487eb036a) (w 0xb5433280e301de 0x98459946658552 0x242c1f2826f06de 0x12f427789871552)) (q (w 0x203433d86790986 0x3bc2f981231422 0x21fc3f188a91156 0x115416a82a90cca) (w 0x2ea332c269018a 0x21c443588730be6 0x9bc2df86e68177 0x19ec33c89871216))))) (q (q (q (q (w 0x1c243ed80ef0246 0x1b9e00180c508aa 0xfc51486390de5 0x18e443246f384d2) (w 0x183c31c87d290ff 0x9a422a86f310fe 0xdc435460f82fa 0x1a0c380884d1452)) (q (w 0x183c3de8a8d0e2e 0xfc134845502fa 0xc1c1a44037851e 0x4a40ac8a4d012e) (w 0x1c5c37186830d1e 0x1eec3ce8a8d098e 0x2422147c2d5018a 0xa3c307c7010d76))) (q (q (w 0x2842147c45505aa 0x1e7626386f381ea 0x27e414787bd109a 0x11543f7817d02fe) (w 0x1992147c0c504ce 0xfc2e88a291776 0x9bc27289208ccb 0x12ec4c3890b0a3e)) (q (w 0x48c508867b0cf2 0x3bc252844d10ff 0x31422a87db10a6 0xaa433286e70c1e) (w 0x199601f826905aa 0x17445148bbb0175 0xa3c33287dd01de 0xde01f8269006e)))) (q (q (q (w 0x148439585750651 0x1bd423188e70177 0x11a438687130e8a 0x174451488b31532) (w 0x17bc22a847517f6 0xe1c1e9428f91f6 0xc44489432980aa 0x17bc147886301ea)) (q (w 0x31415488fb0e5a 0x2f52147c269007e 0x48c3e8867b130e 0x218c12e80f502fa) (w 0x118e06282a90fde 0x11a42e88a291531 0x3bc091867b12aa 0x31414784630fe6))) (q (q (w 0x115401b887b0552 0x216a01bc03f04d2 0x78a147c5f30bee 0x78e0e3820713e2) (w 0x1afa231c0c51199 0x1996485828b14c6 0x244a0f1c5d103c5 0x16042db46e7861e)) (q (w 0x216c5dd88648e57 0x23362ba8bce8e5b 0xb7c1fd85290f7e 0x1bd438b865d098e) (w 0xd9c23487130e7e 0x78c0c287ca8a53 0x1ca6394828a8f7f 0x97407a829f070e)))))) (q (q (q (q (q (w 0x1b343dd87cb194a 0x257e386890b0e2e 0x17bc30085290f7e 0x11541b3846904ce) (w 0xedc23a8259018a 0x16e427288fe92e3 0x23a4294827115a2 0x99c14081e30f7e)) (q (w 0x11a4386890b068a 0x964062845506ce 0x257a294c3b708ea 0x1cb42fb890905be) (w 0x1c5c32e89710a52 0x31422a836708d2 0x14a42f980ba8a53 0x1bd43868745030a))) (q (q (w 0x11541b384690e26 0x1a0c38040bb818a 0x2ec01b45298e2e 0x10aa05dc269007e) (w 0x10ae2d785b714ee 0x187c30083fb0aea 0x2b442728b788b73 0x22ac2dc88b504e2)) (q (w 0x242c484885303c6 0xb7c38b870d0cba 0x11d40c287c3151a 0x9641a2826708aa) (w 0x1ddc1e681e48f7f 0x28a43df43cd838e 0x2ec134803f006e 0x1f2412c85b88177)))) (q (q (q (w 0x115423a81e3030a 0xc7464145b984ce 0x1c14384828905be 0x216412e80f5053e) (w 0x17bc062888b0b72 0xfc01b85d1076e 0x22a22dcc2690176 0x16e4384c5d11452)) (q (w 0x2a122dcc0bb007e 0x21640f188d504e2 0x2a3438685291216 0x115423a81850f92) (w 0x17441db834504ce 0xdc13485b90e12 0x2a1205dc0bb007e 0x78c473893501de))) (q (q (w 0x22cc1a2845508ea 0xa7c5d042719452 0x9c4431852981ea 0x1c5c38686831216) (w 0x61454c87d108d2 0x31413384551452 0x2ec01f80370ba2 0xe54603403784d2)) (q (w 0x1de447f403f872e 0x9bc0eb89fa8177 0x1da20ebc2a9018a 0xa22138c4cd09b6) (w 0xa741ee45b9868e 0x161408043dd84ba 0x1de61848bc48e13 0x278a3dfc5d711b5))))) (q (q (q (q (w 0x964604488b81c6 0x17bc2788c1892bf 0x13a4277854492e3 0x25fe1c3877692e7) (w 0x25cc60c847d101e 0x19e44aa890b08d2 0x3bc0918a110cf6 0x11540a8817d0fe2)) (q (w 0x31444c80370c0e 0x25ce01082690552 0xc2c358823f0691 0x261c37086d5120e) (w 0xaa4062867b0d02 0x16c46c423f85a6 0x1aa411f81230252 0x31422a856f07ca))) (q (q (w 0x139c27682d30552 0x1b860bf87ac8d63 0x1ac63e788990d62 0x1932483c1c70535) (w 0x3141b3884500c2 0x288a4c7c2d30552 0x1aa446c823f00b6 0xb4c2b782a907ca)) (q (w 0x40211fc455018a 0xa6c25c81bf0286 0x241c2d2456f819a 0x241e601894d0492) (w 0x241c3b484fb0add 0x11344d780cd0fde 0x25c18583488adf 0x1a3c09486d502b2)))) (q (q (q (w 0x194437186830cba 0x31423387f90e2e 0x8fa04bc2d30552 0x12ec25f856f0832) (w 0x1eb44c788b1012e 0x38c07480f302fe 0x260c47c86b1101a 0x226401b84550fde)) (q (w 0x1f3c13482a9018a 0x2392185c02112e6 0x12041c3803f0eee 0x2d45ea836f0b7e) (w 0x12fc4c38aa91216 0x1b4c33d8679098a 0xc2c3f880ef1742 0x11544b987cf05a6))) (q (q (w 0xaa406280211132 0x33414d40b584d2 0x8405a88608617 0x2d601b80210f7e) (w 0xaa45ea86bb0e01 0x1b9c3d0456f84ba 0x15bc3e780f50bee 0x9a401080b50da7)) (q (w 0x1c0656888f8816b 0x2e423fcc4e509e2 0x15d430e8907869e 0x65413985c90a6e) (w 0xc6418f81530d5e 0xf94044816f02d2 0x18432986511162 0x240c090805700b6)))))))) (q (q (q (q (q (q (q (w 0x1a0c34b865d014a 0x131425f87210e36 0x11542f78b8511fe 0x1f3c13480c51132) (w 0x3bc0c387ad030a 0x21e40c087f10ff2 0x2260108037016a 0x11d404481e911f1)) (q (w 0xdc01080b510f2 0x16c03083708113 0x2554090846900ae 0x1c8438d8683014a) (w 0x17bc5c288ff098a 0x29607780c508aa 0x8401b80890f7d 0x144c5c287008113))) (q (q (w 0x1fe404481698976 0x3140c087f101de 0x8405a887904d2 0x1abc16d89088113) (w 0x20dc18b831b130e 0x2e8426289130cf6 0x1fc421e81850f9e 0xa7c07a88990302)) (q (w 0x7a610281ee82df 0x2d1414f816f0d49 0x31423a808910c2 0x8405a887904d2) (w 0x9642c282b88113 0x2c9215cc61d03df 0x48c508867b0a8a 0x4d609a8170862f)))) (q (q (q (w 0xde04485cf006d 0x23fa0b8c0cb0fa5 0x13c4626431b8e62 0xbe61aa82f886e3) (w 0x1c06278831d0175 0x1cc614a878316f9 0x155a3c1c5f31021 0xe141e948118b32)) (q (w 0x263e2c280f892e7 0x25544f5853108d1 0x23fc390871b0cba 0x2646062845501ea) (w 0x4924c9c4a510a5 0x28a441c49ab8d76 0xa2c2a18a04935b 0x3d412e829f0e0a))) (q (q (w 0x150c35f49db818a 0x1464363871b0516 0x17cc22a825d053e 0x16642da49e181ea) (w 0x1c0607e870093e7 0x263c2d74a2b84ba 0x263e59185971566 0x29ca517c1fd0529)) (q (w 0x295e5898a558b36 0x20ba52dc96103c9 0x3f405d4a5d931e 0x209205dc2a104ba) (w 0x175c4114a5d94ba 0x263c2eb886894df 0x2b1e2eb87e89537 0x2b3640e8c0b1045))))) (q (q (q (q (w 0x2b8e2f788eb02dd 0x264418d80550ed5 0x31407a829f15c6 0x1dae2f788eb0112) (w 0x3bc27881690571 0x173c3b58861127a 0x5bc4c84169818a 0x55446d8861168a)) (q (w 0x2240b488f90bae 0x173c47584751056 0x3e404d416992ea 0x218204dc77105ea) (w 0x20ac4f4876b145e 0xbcc423809b11f2 0x23940b482f505d2 0x6043f8409b8b9e))) (q (q (w 0x27a64c887be92eb 0x5be475808902de 0xbdc4ee897112e9 0x2032576c5cf05e6) (w 0x2c3e4ca8b0d81c6 0x23ac04489e910c2 0x27a40b7866693d3 0xbd457688f901f2)) (q (w 0x211c17b89dd0ee2 0x2de20b7c5cf05e6 0x38c3fc80551466 0x6fc4ca893d03ca) (w 0x5bc14f886103fa 0x26c2f9882b12c2 0x27743b882e905ea 0x5a4179884705ee)))) (q (q (q (w 0xab4406409b8b9e 0x31440b4c5e9018a 0x32140f78b9082df 0x264412c816901de) (w 0x1b20b4c5e90042 0x794333cc0f0092 0x22144f4c1871352 0x26440b488ab1372)) (q (w 0x96401085e90a4a 0x7bc3528c8c82d3 0x96406282ad1722 0x26e42eb88a89373) (w 0x3c385416982d2 0x1114576c0110016 0x15f44b585b7099a 0x157c4dc894d1152))) (q (q (w 0x840b7825902d2 0xa9c5f686a482d3 0x9645c881ef1062 0x5a60b488131072) (w 0x5a2046c0f50119 0x157c41241698bb6 0x21044c7884a82df 0x21944c7885a9373)) (q (w 0x2c962eb88de9623 0x10e4f580431211 0x26c436385270df1 0x17a431386211842) (w 0x8422a825d01ea 0x2fb427889290a4f 0x146c2db492982d2 0x96464281ef0c3a)))))) (q (q (q (q (q (w 0x5a4278892906e2 0x24a60c08ac686e3 0x13c449485db06e1 0x1a64021437182d2) (w 0x24a60c087e88087 0x204c393855f13b5 0x209c40c882f14ba 0x5a427280210bd2)) (q (w 0x1ad2393c09b06e2 0x19aa4edcc8b131e 0xc479883706da 0x18742c28a830502) (w 0x26e44ed843d0976 0x19043ca84e517da 0xdc40b48607054e 0xdb604d80210abe))) (q (q (w 0x5540f78b911169 0x157c1b682591622 0x26c1b8802108ea 0xff4335436d8e4e) (w 0x13bc274843d0ce6 0x175c56388d7107e 0x181c32081810f22 0xc153836d06e2)) (q (w 0x26c0b48bed0502 0xff62eb88d682d3 0x2c9221eca951841 0xdb40b48c8d02aa) (w 0x1c9c04d837108ea 0x295c41241698bb6 0x21021b6c55f103a 0x26441b8c83914aa)))) (q (q (q (w 0x19ae010855f0bd2 0x1c9e4428a5510b5 0x1c9a172c1bf05c9 0x1494172855f0cd6) (w 0x149c1b8466b8042 0x842af85250e4e 0xdb44b082e50cd6 0xdb64ee80210a4a)) (q (w 0x20fa1b8cb131599 0x197448488391816 0x19ae07a88970e42 0x214a393c2e510b1) (w 0x28cc44b47959816 0x26540f280e300aa 0x16bc11c82370f2a 0x277433587270afa))) (q (q (w 0x235c231883e8cd7 0x22aa4edc2810006 0x15b44f04a339816 0xa9c01085e908c6) (w 0x20e2231c2810006 0x166c51984631816 0x18844ed857d0b5e 0x1b2231c5e9054e)) (q (w 0x303c024809f1816 0x7f40df899503ca 0x1c9c2be87950b6e 0x2c3a04fc66b08c6) (w 0x1aec13a446383fa 0xdc44b0809e8cd7 0xbd4163877106da 0x27e17982f705d2))))) (q (q (q (q (w 0xb421b6c55f1371 0xb4648486c10d02 0x2584172836d1622 0x84292855f14ba) (w 0x20e429c884a85cb 0x27743b882d11026 0xdb616382f305ee 0x20541b8c59f1779)) (q (w 0x302c45a4795905e 0x26e62be85af0b3e 0x9d41e088f3109d 0xab423184e515a2) (w 0x7f44ca80e30bd2 0x25844dc87268783 0x1dc4172836d0f2a 0x277417482f5058e))) (q (q (w 0x5a404f82f305ee 0x2b8c4c8409f8136 0x5a647580890bde 0x5a443081c713d1) (w 0xedc2b088e504b2 0x1daa044c8eb0112 0x1fe405241698b9e 0x61c49e87cf0f5a)) (q (w 0x2240b48861030a 0x173c44c88471056 0xeec4a34089813e 0xa9c010831b077a) (w 0x15b437c40a581ea 0x188461086c70e0a 0x31412e80a50c4e 0x842b285ef08aa)))) (q (q (q (w 0xa0400180f5054e 0xb962eb8a4a82d3 0x38c07789a90d69 0x158c2f78c8d101a) (w 0xbde010856514de 0x15f42db851b12d5 0x1dc42cd86b48637 0x24a42be85af0636)) (q (w 0x5a417b84f104b2 0x29bc17282ad018a 0x22401085650ac6 0x2262ed809f076e) (w 0x2a6c382843d11d1 0x29400184e507fa 0xab42f4828101ea 0x15942b182e5018a))) (q (q (w 0xedc044809b0042 0x55447440a5813e 0x11d40528a9b191a 0x2242b28a6f0ac6) (w 0x26c010809f076e 0x55606282d0814b 0x32341e081bf04d5 0xba43b8896102aa)) (q (w 0x31405282c705ea 0x2242b28a6f05ca 0x26c010809f076e 0x149c4c840898bb6) (w 0x26e06280210bd2 0x17a404fcb0d0615 0x2962e7808910f2 0x22405289710fb9))))))) (q (q (q (q (q (q (w 0x26c42680c5055a 0x2962e7808910f2 0x2af20b4c39f1021 0x2af2135c4cd09b6) (w 0x18742c181730972 0x1f74185816904d6 0x26bc05284e509e2 0x26c4268a17089a)) (q (w 0x205c419855f10e6 0x21ac2e788790042 0x26e0448c6d0112 0x26c052c56518d9) (w 0x2242e788790042 0x5a629882748137 0x1c6c32e826b9552 0xc2c3ee42d18e42))) (q (q (w 0x1202172c0e301de 0x26bc16882e512fe 0x5544268a17089a 0x157c43982ad018a) (w 0x205c41985e908aa 0xb1c2e788790042 0x31b4044886b0136 0x17a405d409b8112)) (q (w 0xb961508bc88177 0x2ef4031c58500c5 0x165c2728991109a 0x17a42af8873159e) (w 0x26c43e88171066 0x173c43c8021014a 0x2243038c6f0112 0x26e22189f28113)))) (q (q (q (w 0x2afa044c5db0111 0x12e2052c5970b32 0x16645ce42e98282 0x245c17e837085ef) (w 0xc3c52687d885fb 0x272c23f431b860e 0xdc62f98a9086db 0x2f5217fc2bf05fd)) (q (w 0x1b4c43043bb84ba 0x2ec21dec0890fde 0x141c24943c18932 0x10f62fb8ae887fb) (w 0x26da1eec5f107b9 0x116c5f5446386b2 0x15f62f9891c8a4f 0x30da07fc5f701fd))) (q (q (w 0x17dc2c746218bee 0x15161aa85448b1f 0x1b9a01fc357007d 0x17dc38046b581da) (w 0x1c062f78a2a8dcf 0x2dfa304cc0b0c11 0x17dc47847278be6 0x1a1e05e86868ed7)) (q (w 0x15f23cac5f31665 0x2fc4b8457d8ac2 0x20461b384688ff3 0x1a9628f84e50d49) (w 0x16b2427c0610251 0x12fc11f48f1978e 0xe540bf87ad012e 0x203423d80e901e6))))) (q (q (q (q (w 0x226422a86b105a2 0x203c47288eb016a 0x1fc40be87cf05a6 0x2245c982a912e2) (w 0x173c3df85cf108e 0xc2c3588b0c812f 0x23e44b887f102fa 0xaa40e38aa11306)) (q (w 0x23ac04486d310c2 0x139460c40e98b9e 0xef44cb86310fe2 0x3a4407809711f2) (w 0x1b4c43085d711b6 0x224154844d135e 0x25e2e788471726 0x27a074c36f1551))) (q (q (w 0x1eb4358845304aa 0x1a0c0e3884f02fa 0x20442b0871711ca 0x22405a82a908aa) (w 0x1fbc47c898311d6 0x173c369409f8b9e 0x27c3f840b58112 0x204438b86831442)) (q (w 0x2d443085d711b6 0x2e4c15480971162 0x173c42384550112 0x27e58f854a812f) (w 0x25a05ac6610cf1 0x2fc3db40978bb6 0x19bc2e489d681e7 0x2ed211fc0f50bee)))) (q (q (q (w 0x17dc27880fd06da 0x5c60b8884a84ab 0xdb642080cb0f95 0xdbe41f80cb0f91) (w 0x2cc21dec0bf0f95 0x31404b46618b06 0x25e2ed85cf108e 0x208a0b7c16f1045)) (q (w 0x1ac640e866f8aca 0x300c57a84f9016d 0x20740b78597159e 0x2da404b80210cde) (w 0x1b4e2eb80970112 0x18e5598063132d 0x212a3dfc0c51095 0x24763c582ab00c6))) (q (q (w 0x38c0a78a610901 0x17a422a81c70616 0x25c369844d135e 0x5541a38912829f) (w 0x17a40a7886501ea 0x11a20a7c0970112 0x261c4aa82d302d2 0x3bc510867b062e)) (q (w 0x306427784e908aa 0x212c3df814f0fea 0x237c47988a110d2 0x247401085e90c0e) (w 0x53e04b80890da6 0x443f080bb0eb9 0x139408e877b0016 0x16b205dc4f90a0a)))))) (q (q (q (q (q (w 0x18c05d844b0b06 0x165c5678af5060e 0x1b4c04b814f1566 0x237c2af88e88177) (w 0x20fc2af8840829f 0x1394445847e82d3 0x11344d789970c62 0x15942af88ab0617)) (q (w 0x25c01085e908aa 0xc2c45443178da6 0x115418b88d50ac6 0x840a786d30bd2) (w 0x15bc3e5430b812e 0x2242af885b02fa 0xc5e3f780970042 0x3d44ed87050b71))) (q (q (w 0x216412e88d7018a 0x17a43f78003062e 0x2ec0b482ab029e 0xc5e04b80890042) (w 0xb1c48b836d05a1 0x31e426d85830c3a 0x2ef4318859f09f2 0x22ac22689af132e)) (q (w 0xb4657a85650abe 0x187448b836f1831 0x13e44a784db0b06 0x2ef4318859f09ca) (w 0x22a422689af132e 0xb4446a87e90ac6 0x1b4c2f4830b15ea 0x2ec0b482ab029e)))) (q (q (q (w 0xc5c04b80890042 0x216c35a87ea85a3 0x22401085e90abe 0x1ad442c430b812e) (w 0xc5c168830b0fd2 0x842f480bb02d2 0x22431d80970112 0x18ec4254089812e)) (q (w 0x2262eb80888177 0x222168c0ef1421 0x157c45540898bb6 0x158c46a430b8aca) (w 0x1f8218bc30b1152 0x265c14a436d8022 0x48a277c1c706df 0x120c091456f923e))) (q (q (w 0x9d40cc87668907 0x136c5dc45b98daa 0x289409146d3899a 0x81c02887768dab) (w 0x303c10c81b2840f 0x8cc08047bf83be 0x222e22689ae8467 0x244e12c81ef0b6d)) (q (w 0x9ba164c2c90b71 0x113c1ec491d84be 0x247e068889a889f 0xd72494c0bd0f6d) (w 0xdfc1be800f0022 0xab4154887886fb 0x251e12e864e86ff 0xa324b8c2fd1315))))) (q (q (q (q (w 0x3ec40d428d81ea 0x117461940fb8c96 0x16dc2c281fc92ff 0x1aec172499186a2) (w 0xeba4dbc2a10246 0x2484137442d885a 0x19ec33c89871216 0x6d43df49218246)) (q (w 0x272e22189129373 0x308414f8c2d0d95 0x274c49249db81fa 0x2f824e9c31d01fa) (w 0x1dd43b686cd1216 0x19224f0c5e90bfa 0x18445849e986d6 0x7cc1a149f38f5a))) (q (q (w 0xc744ed434383e2 0x6d40718bf293b7 0x4a2512c295052e 0xa7c432466b8cd6) (w 0x26364c683c69457 0x275c14585c7013d 0x2b3a04fc23f0b96 0xc744f0423f89f2)) (q (w 0x15ba519c0fd09e2 0x181c4a0456f89e2 0x2a1a52ac0891283 0x242c3a2847d14be) (w 0xa9c5194a57871e 0x297605e82e49467 0x147a4e9c4f113a5 0x1dac3284a5f8896)))) (q (q (q (w 0x20ca3b5c0b10182 0x2482530c2ad055e 0x1dac3574a9181de 0x2fc4093830d0612) (w 0x97407a8c210396 0x1dd432e86830d9a 0x17a42fe876d1216 0xc2605e884e8397)) (q (w 0x1e7a186c9170311 0x3d404f476b909e 0x1ed41838ca0813f 0x188607a876d0c42) (w 0x147a06dc0a701b5 0x308254dc49f088e 0x263c45d4a0b9416 0x1f9407e89e0958f))) (q (q (w 0x27a41df49e1860e 0x165456b841f12fe 0x15f4543858f0456 0x1bdc563838f0a42) (w 0x1db43b9890b0e8a 0x1e443c788030dca 0xd142ed86411076 0x2242ec88830c0e)) (q (w 0x163e30f85650bd2 0x2a122cac5050c59 0x1f9407e854f0b96 0x2242be858b0b2a) (w 0x13944f046418bb2 0x165c5678ab30b2a 0x242c3a286411176 0x17f43ba876d0d9a))))))))) (q (q (q (q (q (q (q (q (w 0x2242c7886d054a 0xa962b285e90bb2 0x28cc2c7c1810fc9 0xa94462863b10da) (w 0xa962b280890bb2 0x13e42d9844b1771 0x2ef4316858504a2 0x1db43a2857d0b16)) (q (w 0x7e443682ab0bfa 0x18c57a88bb12de 0xa9442a85650bd2 0x20ea031c5d90112) (w 0x1f943e286870bb6 0x18ec4368181030a 0x2242ec8063118a 0x22944608a550aca))) (q (q (w 0x18e04485d91172 0x243448583871575 0x49c0da86790aae 0x7e607a85f7121e) (w 0x11f2031c5cf00c5 0x1db4310890b09ca 0x175c03142a581ea 0x155e27c863080c7)) (q (w 0x258c4a687df1772 0x11344d7861f04b2 0x22f444181ca8c43 0x188443682a11172) (w 0x1764044806314aa 0xbf434387c48c43 0x13e45dc85830c3a 0x2bd431887e50da6)))) (q (q (q (w 0x188442a87ef132e 0x11344d785d90112 0x2ee2310ca5500c6 0x2b3c2cb84f91806) (w 0x18844b746418b42 0x18c32088bb0abe 0x18862ec80891172 0x1db43a289b906f1)) (q (w 0x9642f4826717ba 0x21521bcc8b90abe 0x6044c887e51466 0x157c1bc883b05e6) (w 0x162c5c8844d1172 0x18ec436825914e6 0x18c52a8621118a 0x1f12179c0890bb2))) (q (q (w 0x6043f289db030a 0x20ec3b881ef10aa 0xbcc45d85db0b36 0x21b412c8b9114e6) (w 0x176431088c50c76 0xbce52a80630112 0x2241798a291181 0x18e2eb80630bb2)) (q (w 0xbce1ab835908f5 0x3de40d80f701f5 0x3ee2b5857d11c1 0x2a1c339822b0eb1) (w 0x1ca207dc0fb0afa 0xa92115c38708f2 0x1bb43534357871e 0xde602d803e86b3))))) (q (q (q (q (w 0x11e6439855f10e1 0x188647485631169 0x190642085631071 0x19ce52d83230529) (w 0xf72372cc4d102d 0x1341e743dd81ea 0x1e8c15246ed87b2 0xab405e8bf08e53)) (q (w 0x1e3e02f8b148eb3 0x15ca40dc45d14e9 0x28722b9c38f1016 0x1a8c3538649015e) (w 0x242c3a2857292c7 0x1d402e80248ae7 0x960cc836b018e 0x17627f84990915))) (q (q (w 0x2b3a063c32b1565 0x23cc465836b89fe 0x222c47748e191c2 0x21d431e88271616) (w 0x2ffa445c4ff148a 0x9341d8499180ce 0x1504245814d1116 0x13d2445c85d09fe)) (q (w 0x38c5f881270186 0x217c3f68ab70926 0x151c2a483870726 0x1dd43b686830e8a) (w 0x15ac0f682af0bfa 0x179c42e88930ada 0x291443a41ed8ac6 0x126445e88ad03da)))) (q (q (q (w 0x217427f888b092a 0x7b647088f31196 0x232c0f68b9511d5 0x2c008870283db) (w 0x38c14d44f5801e 0x222e24a848a8ad7 0x210a449c5d91179 0x240c3b78bdd0bb6)) (q (w 0x16ca470c3670ad2 0x238444949b994ee 0x2b642fe4893915a 0x235c2b2889291c3) (w 0x26e2449c8ad0bae 0x160c30e8771069e 0x13f428984f709ea 0x13d41ce8b3a91af))) (q (q (w 0x170426684db0e06 0x126446b8b430a3e 0x23bc43a8893089a 0x23ac2f286370c76) (w 0x16642a944f5972a 0x232c27a81ec9127 0x24fc23341ed90ba 0x1ee202807a89eb)) (q (w 0x11ea1ffc3ff0af5 0x101620f841d0b8e 0x16642438a53075d 0x11ee2aa85590532) (w 0x15542a98053039d 0x9bc35e861a839f 0x121e16f80cb098e 0xf6a2bdc5f117c5)))))) (q (q (q (q (q (w 0x115434087151392 0x32c5d58a8c87b7 0xb040ad81468d7b 0x250a160c1730152) (w 0x5cc247485d899a 0x22446788cb896a 0x22da46bc5ff0d1a 0x232e03185d91196)) (q (w 0x24fe2f28a4d11a5 0x2fc030856511c1 0x1f1c45388c7055e 0x24fc43787a9089a) (w 0x12e40b98175091e 0x235c03188cb0bae 0x147c0be818102fe 0x3b45f84173899a))) (q (q (w 0x232e0a683b082eb 0x31446bc5e511c1 0x234c15780610aca 0x1ea445388c7107a) (w 0x2bec080493f90de 0x122c0a681110762 0x56c30e8585091e 0x5cc1f884b50282)) (q (w 0x18b24a1c4cd027e 0x250c044893f0662 0x21740b981890bb6 0x133428f84530bae) (w 0xc8c2d583508663 0xb0408881470c3a 0x12d4247814d0152 0x13340c281730a3e)))) (q (q (q (w 0x15941b38a008b57 0x20f415688a700c2 0x27742d587a9118e 0x114c19885db030a) (w 0x133428f84370bae 0x622198c85d0112 0x133428f84530b56 0x233a0b9c94302e6)) (q (w 0xcc404481730bfe 0xcc6266851f089a 0x17642d5c063116d 0x11340b9833110bb) (w 0xf1a0b9c4cd0a3e 0x1a0c37b8127166a 0x18c2198c7750ee6 0x179442a88c50672))) (q (q (w 0x194a19ccbdd1006 0x288c1f280e501d6 0xcc421c843b024e 0x22f425388a500c2) (w 0xcc63ba86831106 0x72c4628b0b10a9 0xcc424c88b70c76 0x22f42fc81010672)) (q (w 0x18742c282ad1106 0x22e40c2815b10da 0x176c41d81730952 0x175c0a087a7099a) (w 0x50425a85aa8283 0x16aa0a0c7e50306 0x22e20a0c1410a12 0x72e2af815b8bae))))) (q (q (q (q (w 0x1264198c5d71111 0x5cc0a08063116e 0x97400241418bb2 0x23843c0803900be) (w 0x231a002c2ad17e2 0x12a62b283398bae 0x2312284c5d9116d 0x16ae18383150c62)) (q (w 0x17944b780bd0009 0xc1c2d58631118a 0xcc444188a508ea 0xd2411185b8800b) (w 0x19743a281290072 0x2f43ac86e30d06 0x17f44b787750eda 0x2b3c45c88bb0bce))) (q (q (w 0x1431d88c50bae 0xabc1988883117a 0x14169896e800b 0x17ac0768758800b) (w 0x29145c588550fca 0x1840c387a68b57 0x16ac46285e511c2 0x176c41d80bd055a)) (q (w 0xcc4452800510da 0x217424c84950f8a 0x1ff2002c1730282 0x303c149414185a6) (w 0xabc153884c8b57 0x1dc41608994927f 0xa6a4a1c2b90696 0x43c578499580a6)))) (q (q (q (w 0xe040d8803507ea 0x7cc161807f0bae 0x40201ac3eb028e 0x2f0a03fc1fd15d6) (w 0xec403f81b185ea 0x3405481450926 0x1c44a1806f006a 0xfc40c08187030a)) (q (w 0x125425a84cd0bb6 0xd627b81730932 0x1be41d80891079 0x2302038c2ad119d) (w 0x1bc0388089055a 0xd42ed85cf0bb2 0xe64211854880df 0x1a9c37581b5179a))) (q (q (w 0x1d1432886490532 0xe402d80e301ca 0x17f44708bf10eda 0xa042f3855f0a42) (w 0xd343df861c80b7 0x175c0e382950696 0x23244ee805a80ff 0x221c3f387a9118e)) (q (w 0x22442e405b916e 0x16e2ec85d700b6 0x25e467809712d9 0x22402d807f1041) (w 0x13342ed809710ba 0x1bc0c38181006a 0x2b4202dc5cf076e 0x12a446b407f89f2))))))) (q (q (q (q (q (q (w 0xbd42e788ce85eb 0x229c05e806111a6 0x176c41e87c70f52 0x1bc0c3807f006a) (w 0x1e9c03088a4806b 0x17bc077856e80df 0x16c031803485eb 0xe742454035830a)) (q (w 0x61460988e080b7 0x2ee44e583808733 0xfba1c0c0351012 0xe741e88b4300ce) (w 0xf4627e85c10882 0xab403788890731 0xf4436982b88733 0x61c1c083990932))) (q (q (w 0x20ec52288c50bca 0xae62eb85cf1182 0xd2e1a58b590ee1 0x41c63042b98572) (w 0x22dc2ed82b88703 0xae603189410bb2 0x16ca1ccc36715bd 0x1c447043d1885e)) (q (w 0x187428d891280e3 0x20820f7c34b03de 0x7bc15c834b8112 0x13f424c805a8847) (w 0x11061a7861c80b7 0x12a62e781ef1055 0x208c55185e50aa1 0xa4c3db882f103a)))) (q (q (q (w 0x29140f782b90d62 0x137c25d84a90846 0x11a42ba89c68a93 0xb1c4aa89030c3a) (w 0xd9c2fe87fd0ede 0x20bc40e88230bca 0xa4c4ee86b11026 0x12a415c8423148a)) (q (w 0x6140f785490bb6 0x12a6501881c8573 0x316215cc5d70571 0x44005835d15ee) (w 0x25322a4c499001e 0x110626d85830882 0x7bc01a805b016e 0x207a01ac4230572))) (q (q (w 0x2245dc41ef8696 0x2e644e142b995fa 0x133426d80b68697 0x154627b81728847) (w 0x31622b7c1810221 0x2bdc1ae86a78932 0xf5a375c4990aa2 0x2dac00784fd091a)) (q (w 0x12642a88af70dd6 0x126402483d48dd7 0x126424843d5874a 0x1bac1f483d5074a) (w 0x4ea1eac0110016 0x41c1ae413b89a2 0xb7c52e44d1821e 0x319c21686328dd7))))) (q (q (q (q (w 0x49c00b81228ee3 0x6e41cb809e802f 0x65c29b47a78bee 0x319c0298af8832f) (w 0xec01e854a90bb 0x1cd201dc3f7024e 0x22442a403d8c76 0x13ec002454b90ae)) (q (w 0x221e31c88c289f7 0x242c3da8aaf08f9 0x1bc0c187c49113 0x1fbc3f28bf71742) (w 0x15841db88890cf2 0x235e154838f1172 0x61c3a7806f149d 0x6d43e28a87017a))) (q (q (w 0x235c4368a67030a 0x3ea3a7c8b9076e 0x1d141b28a85095e 0x19e420e89031216) (w 0x2414093898d0cf6 0xe3c2b085210a82 0x1d3c2ea883a883b 0x3bc3f787e4895f)) (q (w 0x17540f144af895e 0x12bc45d881f0e9f 0xdc2257c475076e 0x2fca273c45b09ce) (w 0x49a392c8bb0e4a 0x96c436806f0552 0x18e4436406f84b2 0x173c461818111af)))) (q (q (q (w 0x250623a8a3b1227 0x1c940d9825103c9 0x42402487e509e2 0x22e44a08723038a) (w 0x175440f84af118a 0x11d41db874f01c6 0x244c3f24725903e 0x6d45f984f11227)) (q (w 0x244a4a0c8bb0532 0x1c944d4894101de 0x207c25788c51172 0x21b42e788868e4b) (w 0x16ba443c1031562 0x162c33c806f0f7e 0x2fcc3938a57036a 0x221c3f280ef09e2))) (q (q (w 0x22e41db8521071e 0x20ec40f84af118a 0x1d3a037c7250baa 0x158403744af88ea) (w 0xedc40f84af1176 0x10242d8406f9172 0x974505440987ce 0x14342838610895f)) (q (w 0x1c96031883c8a1b 0xefe20f838b077d 0x124a443c3b11115 0x10a41d849138762) (w 0x248e15089229283 0x29a2387c70f0d7d 0x15bc247494389fe 0xfc427b88868adf)))))) (q (q (q (q (q (w 0x10bc1958632910f 0x15be27f83b10ade 0x1cca4c6c99b0a69 0x30c328499b8c6e) (w 0x9744e749b98166 0x273e50388109397 0x5324f0c4fd0299 0x18c47b49e989ee)) (q (w 0x2a240278a669403 0x176c31e88d09407 0x282e1558a07907a 0x261c5ea80cb1345) (w 0x2c432449a392aa 0x2b241118348943b 0x1d143ba86e30a42 0x1c3c48442238eda))) (q (q (w 0x314548470f88aa 0x1af616f86bc9447 0x28ce044845511f6 0x2554481895108c9) (w 0x1642f9857292a3 0x1284462457380be 0x295647c8a4f8bfe 0x1fda449c3a91125)) (q (w 0x6cc0f8820f0432 0x6e405a81268fef 0x3b461740b580b2 0x295e05e82ad12ae) (w 0xab45d080e318c1 0x2e4442788b494b7 0x296c10c81870f62 0x9d4360868104b2)))) (q (q (q (w 0x2f401a88fb05be 0x219252dc2ad0326 0x64c3fa8a5b14ae 0x296e1d489b494af) (w 0x212a52ec4f7091d 0x6143e98a570bc2 0x20bc31e887d0302 0x23ea52ac8c514aa)) (q (w 0x29564628a550bb2 0x263252bc89110f9 0x211423482c70b8e 0x23e253ac9551206) (w 0xe8c62c4a8d8c7a 0x17142e583fa955f 0x1af42e18486958f 0x2492564c2ad158e))) (q (q (w 0x19b2492c30f053a 0xe740054acd8b0e 0x298c23e4ad995ee 0x298e07a890b1862) (w 0x42a048c23b0121 0x8ee132843d08ba 0x124221ec2390201 0x112c308445d95b2)) (q (w 0x41c3ae4ae3888a 0x158441c4ae9821e 0x20ec4218a2904d2 0x2bae2e8883f0ba6) (w 0x2e5441e88411026 0x16d410e843c95e3 0xa0a21ec2bf0b6e 0x29a257bc4750e4a))))) (q (q (q (q (w 0xe4c1e24afb821a 0x16b412585a48727 0x2eec57588408497 0x2bae2ff849b107a) (w 0x2bc42f781e30ddd 0x126c41e8aeb1096 0x211c1db82930bfe 0x1bbe1d68b0483c7)) (q (w 0x78e42381e31359 0x211a192c3251625 0x3b44a44aeb972a 0x1584291494981c6) (w 0x210c2e88269107e 0x20ec42388391026 0x211c2528aeb107a 0x211c2ff88470ba6))) (q (q (w 0x92e12585b695e3 0x6043dc87f90fb1 0x78c2e9883b030a 0x20f44238af11096) (w 0x11245b741e395d6 0xf041b9861095d7 0x5a2578ca5b155e 0x2bc624a8af10bba)) (q (w 0x2bc657885dd1495 0x242465c8cb16b9 0x16432540918866 0x21741d7443380be) (w 0x2c363208b0598ce 0x20ca587c63d1091 0x259c588c1e30c72 0x2b5656a8b52962b)))) (q (q (q (w 0x165c601850d159d 0x211c0b480bb0e4a 0x1822286c60712ce 0x2bc4286883304b2) (w 0x5a439283a31026 0x175c3038967108e 0x100620084648a1b 0x1f620ddc0450375)) (q (w 0x2c7e0c089dd02ea 0x17ac28685d91076 0x211c01a8831054e 0x14360c2860712ce) (w 0x113424c82790a3d 0x18ec41942798e4a 0x259c423850d164b 0x253456c450d8c0e))) (q (q (w 0x2bd427f82789663 0x9e6392850d1096 0x134c30e82e90e11 0x143648b898b0c22) (w 0x119209cc59d0271 0xa62232c0c308c6 0x18dc5884709820e 0xa0a588c2791092)) (q (w 0x13543084b338bb2 0x174c5998846966b 0x2cde2c689369667 0x147c2268acf1281) (w 0x125427f888b029a 0x2cd259ecb331096 0xfdc2dc4b358996 0x2f43ac865d0e8a)))))))) (q (q (q (q (q (q (w 0x1f143ba876d0446 0x187416389170bfa 0x22e44b785830556 0x142eb81cb1772) (w 0x2e9427f86d30472 0x18c45b8a430272 0x18f431d88c3118a 0x72e2f38883117a)) (q (w 0xbe01784110705 0x1012111c0c11439 0x84411944058836 0x12a40924211857e) (w 0x20f405e87c68467 0x2f43568838857f 0x3ee2a080fa8823 0x39607280eb0c95))) (q (q (w 0x317a20dc63b10f5 0x115435e43ad875a 0x211c010883c8953 0x22446745b99076) (w 0xb420b464b9182 0x132c26a80b6805b 0x1b342fb88ec8d5b 0x1b4e3b6890b0eea)) (q (w 0xd661cd83590171 0x24da1cdc0bd0251 0xd6e2f3835b173e 0xa2a441c5430509) (w 0x2042476c2890172 0x1a7c32289b908b2 0x1a7e02c805f0d32 0x11b24b7c2ad1851)))) (q (q (q (w 0x13543b4446588ca 0x289c1424a1d8996 0x25a513c45501ea 0x83403d4b438b9e) (w 0x8362808afa80f7 0x2a6a0b9c4f902e5 0x17dc4bf4a9b89aa 0x2abe24c8aae92ff)) (q (w 0x10f2499c0351265 0x1141ac443d8422 0xd6614f84ae808b 0x1012204c40f0811) (w 0xd9c4a844058be6 0x8ee2fb823a895f 0x27a07bc2f301ed 0x21743b8409f8be6))) (q (q (w 0x1dc62fa8ad485e7 0x75a05ac0f10169 0x11dc11541d786aa 0xd562b783b28457) (w 0x29d201dc55f0075 0x158c47343b3818a 0x17ec01044779166 0x239c2af88dc8adf)) (q (w 0x7f44b08c0c8bf7 0x25460e382cd0646 0x216a4b0c44d15b9 0x11253ac8530ac6) (w 0x1c6c35f88970842 0x119a022c0f508aa 0x261c4aa89090c2e 0x1c141458289008a))))) (q (q (q (q (w 0x11542f480c504ba 0xca4240442181ea 0x19ec22a85e912de 0x75457c43298e36) (w 0x1084432489795ba 0x22442588f311f6 0x22414144218006 0x189c0228c3092df)) (q (w 0x27ac4d886b9130e 0x218a022c0c501ea 0x25bc02286278c6e 0xb32022c5410112) (w 0x11463282cd83fa 0x21f256ac3b70112 0x23ec2108a8d059a 0x64c0d1889715aa))) (q (q (w 0xedc2b780890bf2 0x177c2a08525089a 0x2a345ed887c912f 0x22455081c711f6) (w 0x4744ec8610951b 0x8fc1c381b509ca 0x319c57c8acf177e 0x15bc2fc8a8d0842)) (q (w 0x177c2a08525076e 0x189a210c8970c0a 0x1c1447649d98112 0x18dc0ce88ef0002) (w 0x3d40aa825d040a 0x189c06280890bd2 0x224001896f008a 0x1a843a9869b0ade)))) (q (q (q (w 0x8429285670ea2 0x10842ef8541076e 0x71c5ed8c648003 0x22444b84210002) (w 0x15fc01686048003 0x116129872a805b 0x18dc04480011059 0x159e1af8c668843)) (q (w 0x2afc008800f0016 0x119c16f88048d37 0x23ec42581710fa6 0x64c25d84dd07c2) (w 0xdd42bf8605005a 0x2242ef82f70d36 0x4226856f08aa 0x2b1c35e402d8842))) (q (q (w 0xb411f882e82e3 0x19d2000c0010842 0x21f40c287d3084a 0x23ec2b784551122) (w 0xb643280fd0112 0x5f43e984250f39 0x22447d856f08aa 0xb6432802d0fea)) (q (w 0x69c5ed40fd93b2 0x6d44248c65105a 0x22431b82550e02 0x24d212ac56f08aa) (w 0x22412ac2550c76 0xb601680fd0c6e 0x55407ec6171421 0x11542ef89dd0f72)))))) (q (q (q (q (q (w 0x284217bc0f50ade 0x115417b84c7017e 0x19d217bc0f50ade 0xbda1dec7cb077a) (w 0x2a5414242f7830a 0xa163828a050a86 0x21d407a85250bd2 0x20ca1f0c63d0042)) (q (w 0x21cc1f080c50bbe 0x42b7863d05ee 0xf8601684f90006 0xa14210c5df0679) (w 0xf8447788e701ea 0x15bc01080890bd2 0x13e400180010a4a 0x2b0444a4285805a))) (q (q (w 0x1d5433d814512aa 0x1540338065024a 0x113463d83d30202 0x11540a441458a72) (w 0x28c43dd41498ade 0x1c6c4268955030a 0x11542f484810c7a 0x5121f0c08910c6)) (q (w 0x614516814906c2 0xf841c3863d109a 0x218c016856f08aa 0xb614288150112) (w 0x218c016863d0191 0x205a016c089050a 0x16045c8825116ca 0x1fc27c8631132e)))) (q (q (q (w 0x51631b88e88193 0x10943fa84c705a1 0x21f40c281810fa6 0x115404486371122) (w 0x1fe43e841498ade 0x22443d81851266 0x524142c8fb1122 0x324016856f0112)) (q (w 0x2c2a016c089005a 0x16745e9837518f6 0x7541b740c98c5a 0xdd43028aeb18f6) (w 0xa14064850317a6 0x224416802d0ade 0x32412a88628193 0x220c50241498112))) (q (q (w 0x16742818633060e 0xd1c610425581ea 0x964424887b02aa 0x2f4c3028aeb034e) (w 0x108407a870504aa 0x324431814911f6 0x23bc44e88e7105a 0x15bc01080890bd2)) (q (w 0x32601680010a4a 0x18f432e89eb1065 0x32ac22a86bf0e42 0x9640ed83d3070e) (w 0x18140d3819306ea 0xca430b86588293 0x177c3088155018a 0x2c00780f506ba))))) (q (q (q (q (w 0x11543ef811d0022 0x3242268aeb005a 0x55406280fc823b 0x219407a85df1096) (w 0x3242b78455023a 0x18f45a3887c81fb 0x3240a48259005a 0x205a07ec0fd089a)) (q (w 0x2054064863d05ee 0x3f6064863701fa 0x9441078605016d 0x16044e88b910b3a) (w 0x526585811d889a 0x5c20aac0891121 0x16dc42587d30aea 0x21f412c85df030a))) (q (q (w 0x11342b7845502aa 0xa5a0aac82f0192 0x14143bd80110226 0x75414a41db8a06) (w 0x5240ed860515d6 0x16b428a8bc683ab 0x75405b83750afe 0x4740a48503132e)) (q (w 0x4226847502aa 0x32431b80fd005a 0xb62bf88f08003 0x512064c63d10e5) (w 0x8404485fb07e6 0xb9c4bd40fd8002 0x6143e58ac91082 0x18dc0a7859f01f2)))) (q (q (w 0x29cc04485fb0b0e 0x5bc12c85b70aea 0x47622680210002 0x60414681850779) (w 0x7c410e85a515c2 0x115407e811d0b12 0x16dc04485fb0ade 0x5bc12c8a73089a)) (q (w 0x1fa207ec0010042 0x131c05f818105a2 0x2242fd856f08aa 0x8407e855f0002) (w 0x8407e855f16ce 0xfd8002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1031434823707320405),(1,1491011),(2,1139532766213251156),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,153935386165253),(16,66527433515093),(18,126034243265919892595023877),(22,569521637044405188499600908484),(23,116561655931021),(24,15089819494550180372486),(25,108312969494662),(26,16980123831),(27,761166618121920597),(29,7261795921103657763597280992493575),(30,9371603588666186735681),(31,262474421489161483201370275844),(33,117277168147375130702946308),(34,125908041605293),(35,124824173590529663033212935),(45,14430101705),(46,140202162593990),(49,2072663),(55,75264044941172009836642377),(56,5030567456616788351262146936602632),(61,1207024624592855044),(62,13490323565),(63,140202430963895),(64,1067447680156934276),(66,389300641935207681905832873525591345864708),(68,16979255381),(70,106115086606359),(72,131402243891334),(75,139104865665144),(76,136352394838044),(77,127007486189744),(79,31435871731111196956745766),(82,1076487319165960318),(87,1823994134915096582),(90,35667112036704307636486151),(91,119860593524904),(92,1324114369768120326),(93,1144013269519310900),(99,140203236270263),(100,1035933475801079910),(102,105015642783903),(107,8117540287063193264261),(108,76170185763930494244798588),(109,810733704968315012),(110,116558702747783),(111,140203236368577),(112,15385147564608570695757),(114,1787965338030366724),(116,1032472521277169157950679449605),(121,92369446412309),(123,983027758704023976658424029188),(124,140200686117036),(125,59485508650031222213458178638443257922),(126,8486407603542488178773),(127,12617964804669790674951),(128,12483674284),(133,11474424317879643684914),(138,117659959279767),(140,102761830983071316857487369),(141,2393581855287655530707271991894036),(153,100066228879388),(154,389329884951174371177438964367626783047694),(156,17114521807),(157,1148538315798208669),(159,999920078253432979),(160,299617156656046268773912977437),(162,1144040757578899558),(166,122060287959175),(167,9371981942711529709673),(173,139102448812116),(180,8486529193585601749044),(183,1035953269896061033),(184,37782916742528135034478621),(185,140204712878296),(186,36574359943349079252394004),(187,11363757346092111814709),(188,35666521781434042225442836),(197,114362968047789),(198,218259904036963),(199,224307217989731),(200,139101979811997),(203,107598382910851810972770309),(205,1819482839713095684),(206,1315106069726666756),(213,99517413433477),(214,1062975419295572101),(215,9408866420359413891126),(216,139102986444973),(221,32039153918684608174850087),(222,99135754514013029111234565),(229,954829648368926785),(231,1071983717122425000),(232,1035925232349929606),(235,6247229771624791176886891294375942),(241,106114952658996),(244,307041168638452088749129244700),(246,7181353014),(247,139102583947432),(250,1071976571437711533),(252,71939609054679745908105224),(253,102762089250996398223433765),(254,106115691372716),(259,8523359642337515217047),(261,105561438289972),(262,118211795673247),(264,12819341489),(267,50176177573767325092659228),(273,1769950940997263366),(275,6896281739058667973788143892611076),(277,767592643328291741481113673778),(278,105557411479580),(280,69520245214845237038596230),(281,84632186827337432043798548),(285,36875853451928594498764819),(287,17114652891),(289,15348159483824466067464),(293,9372008965414309183681),(294,140202632405191),(308,6235476935654773530676),(309,8458527407524975751061204246110228),(312,1139547059999326328),(316,139101711269940),(317,1148554259320471654),(318,103065280049201673126322246),(321,1135006070667681844),(323,1116978477548609557),(326,100066162040855),(327,126456051982423),(329,1376313),(338,933483862479563845810486968375),(348,9335034403677772824780),(351,963869286773473301),(352,12684845207),(356,549947482372259778042607226537179384807430),(358,1040437629076996265),(368,38365811920806453636391324482660539411576364630033),(369,1148544363179597958),(370,11363739317949035880468),(371,106115557138606),(372,999920078253678749),(376,586815014419263926450411569160),(377,9408911461311141445822),(378,4685864852973542432788),(380,262470492295739760873408970758),(382,1148557005885464733),(383,7084410015749225414812),(384,1135012671898681500),(386,8486502191785355886792),(388,10330505474840029536273),(389,1035937873579024485),(390,9334917296341015314576),(393,139104060186781),(395,1035953272043544681),(397,9408650161263154225204),(400,140203236450505),(402,140200686117041),(408,9335007374377319473236),(410,140200551743647),(411,569517707961677439213285941417),(412,139102583029846),(414,1135006070466060309),(415,15237474523479968129046),(417,1144019320927789214),(421,113945612209534162084208678),(425,80273342496835),(426,631418941240066050558459527302),(427,933483862479563845810688294967),(428,3210012724991399206932),(429,7424248318090267605799171332358214),(430,108311694327940),(431,109411205955716),(434,107599010100150317097787465),(437,17114652887),(438,65894058146376852752597022),(440,12618036868861838114889),(444,2150190460839210870385625299820553),(446,1031444175731146949),(447,136352327213109),(448,968380035039068307),(449,954875284611965060),(450,1026937276964839556),(456,1842018981268070406),(457,99135754595077822269685767),(460,107598382910852910686052425),(461,1261038685546323976),(469,2393557084698699248605933741490198),(470,127008022913159),(471,963883583378350214),(472,1035941177416278150),(473,8458391268877382425687335111237685),(474,1035945575865442438),(477,93090424349583742872231965),(479,7261914762440218286556985017573444),(480,127008291610825),(486,8523373153686153199785),(488,1062963875161890992),(490,9335034404227125969097),(493,71282244860768930182929207437413236756),(494,11437553330685716389941),(495,9150454324015550668885),(497,1040449175090028713),(498,15053020595190753755202),(500,112709740839044),(502,9150490364358582894712),(503,113809252466820),(505,140204645843151),(506,120406322233476),(507,13208413748962577801223),(509,37783433354946641343717405),(510,1148538315932745878),(511,1639370194458026028),(512,841862098273161452778913701970),(514,108211478896886720404004943),(515,130567973429475023482552332),(516,9371981930071911170222),(517,15973589168),(520,693306874932270101072296722453),(525,1135012667737473145),(526,20937876489859058136833828507609120776),(527,108203214755541699263078479),(529,139103053660328),(530,1144000075715485717),(531,130568047225458517709733902),(533,1144044063160721584),(534,1004420378071195782),(537,1787969188669833225),(542,13960208573),(543,32039854998555396720312336),(544,16980222145),(551,972888033585143944),(558,8043753311868068372630),(561,32039670540121858879045636),(562,841831266642862133021472489478),(565,63140865368410444705342629295335899156),(571,9298194951023394496617),(572,8486529200182671515712),(573,1040450824357470374),(574,1540282755446259734),(577,3468379737511642185748),(578,3210116313280453992477),(579,309521886043722871594081992733),(582,999917878961578119),(587,68916741666351189388239046),(596,37782141979262745380798493),(597,1117014217448464504),(599,126034354072506568654004260),(600,140202632118431),(601,124826092304153396034289690),(602,139102919516314),(612,140200014839838),(616,968382234062151812),(627,12618144960200965808201),(631,1148544910854815913),(634,841892317396752661897848201236),(637,1139531112919277652),(644,139102582915156),(646,76472749372834513304133684),(652,126035018231857714196570165),(657,1148554806257565748),(659,1540295949854367775),(660,1261055728110968861),(661,102762421355449467036540948),(669,1391662868097286164),(670,869298644213735593),(674,37480611536681379444596764),(676,981902930092851401),(677,1139528367697477686),(678,886400735498763035596462563366),(679,93694961046367352297766943),(680,139102919524567),(683,17114554558),(685,140203236311206),(691,1148544908371476612),(692,1603340298196131908),(693,104465886920727),(695,66526292647993),(696,569517103277397695814928760966),(697,8376892688969767052955846305038345),(701,1396185707164639263),(702,13208364209366677250121),(708,1135037413527748780),(710,314470321470415540720478142508),(711,116561185243166),(713,1648378493358686254),(714,17114710175),(720,17114652879),(721,15503581350),(722,1144045712428351662),(725,96768164405305),(728,76775497444674020832575662),(732,9150548947440507879476),(736,999917878961954963),(742,15790962431127678763058),(765,9298194966416557285481),(772,9335020891778640822448),(775,391859900852396085),(776,981897982156111924),(784,9371981927318366920809),(787,1135007170179309622),(794,20771297059784266967696001725559767062),(800,8486403092796035375156),(802,1751936540138848260),(803,4685725226540479012872),(804,1769950938648330244),(805,1139547059529613432),(806,228702176837640),(807,11437512786193771020319),(808,1823994134176776196),(809,1842008532686258180),(810,9924825742699498405954),(811,1148554259388268664),(813,3514653),(814,3547445),(815,1751958533056086060),(816,9335092953770993459357),(817,21763099804354644795244548),(818,68627683401337378628117576483844014102),(819,60452784995845011122815113),(821,2213861519563753160712),(822,129756131041456),(823,1026913082138239049),(824,14352044320389790793794),(825,869295344739205256),(827,11437512784544570728467),(830,3449113),(832,3514649),(833,3547417),(835,4464580488031270854685),(836,3416349),(837,1144014369299832886),(838,139104864895060),(839,3547421),(841,127005875159175),(842,3514655),(843,3547423),(845,1040451374516109438),(846,3252517),(847,102769504914180970155360265),(850,544758906954063905494806224916),(851,118210990489796),(852,14942340130748496445506),(853,1783483730447679532),(854,121510330745000),(855,1819512527466643500),(856,1026930677478531177),(858,4353814443101599997983),(861,2531609),(862,37782068178775651660480541),(863,1540278906820018231),(865,84631448907995855098118166),(866,10367340416192292995092),(870,3547447),(872,3350841),(873,113944468484379442357018631),(874,10330933372882004672532),(875,1144050653183541313),(876,869295345141883030),(879,120960709157065),(880,136350113136656),(881,3547457),(882,11274813470),(883,38386604889070060102369311),(884,900825487114215496),(885,11363757365882650009629),(886,972891882211803271),(887,1040450275608289415),(889,27808503967456348542001172),(890,3481929),(891,3514697),(892,15385134061506068627506),(893,15938536383717355175986),(894,14610298737421724516418),(895,3219821),(896,38386604889070060102393887),(897,80273342496875),(899,1026900988382969956),(900,118209782268051),(901,900800198816596040),(903,3210116313280722427957),(904,31133049971391630970118164),(906,3514709),(908,10330505474837949087751),(911,14020088505352483135548),(913,954843394345042004),(914,139102583685172),(915,272378244514564324466885181462),(916,513188183124590286357315335819218926362676),(918,1121496371229933622),(919,864771401797632064),(920,8486371573100698853544),(921,1134987379439861884),(922,1143994578694602878),(923,963850593599782998),(925,113944394751449094108389396),(926,3121509),(927,3481957),(930,3383655),(931,15348154995619142377510),(932,3449191),(933,3481959),(934,127006076666025),(935,9187518997882446733481),(938,819735405523927094),(939,1035908187637710950),(940,4464643547771902861334),(942,810728206269186100),(944,657604719426961424),(945,15237560108916392214578),(946,1134992872366907445),(947,419245489656327940694835022079388746301444),(948,1117012568181407864),(949,84631891571306829508444180),(952,7261870192367526728186649626689543),(955,127006882062505),(956,14905446628856175190060),(959,3121473),(960,36574359943351278141587476),(961,108202919607636519910301769),(964,3383679),(965,819754096348635193),(967,12101532542244949114885),(970,1012738319093439253098075930628),(976,136349978918942),(977,8486403092793753395252),(979,3837386685925720252423),(985,30830043577577798159638532),(986,124825649627337670324174870),(991,8744783610621226983590),(992,140203572125872),(998,31435023117832312022286344),(1002,1139542110183596189),(1007,140201625723056),(1008,711649014467035166),(1015,17114259615),(1019,9371981942715153948804),(1020,4685864854622809874461),(1021,124825059254940277282226198),(1022,36574359943365023043649589),(1023,113648325013502753336262721),(1024,1116998269227999352),(1025,1693419987324559413),(1027,1139532214645030940),(1028,139101979844796),(1029,1540287703248609299),(1030,35666780058377318633226260),(1031,136354877857879),(1032,12544240880419607224340),(1037,1540295950055694355),(1044,15680218908594258329668),(1051,122407650373614628820762655),(1058,15384967400829850452021),(1063,1261048031596412945),(1064,9371972920119111884869),(1070,17114652807),(1071,999917328065290399),(1076,9371972920119112179817),(1083,1261038685680467987),(1087,35893374842817547650710225214138138644),(1088,8412616104406569263134),(1090,8412616117600708796470),(1091,8486488680436583694470),(1092,124830999183119046094143510),(1093,122060220833990),(1094,1144052852139696193),(1095,210474592166844187422956601364),(1096,139654889152577),(1097,15503909071),(1098,140202498285722),(1101,1116972980930379896),(1103,122060556402895),(1105,140202498261199),(1111,881501563393400308432514744324),(1119,126034243319974085320441909),(1125,631418941461512557183219908808),(1126,11812053073),(1131,954868682642661460),(1132,1842020080779714564),(1136,4464643547772104114184),(1137,139104060407869),(1146,118761685573767),(1150,2213861519563753177108),(1151,12618104422856248696854),(1152,1135037963283333292),(1153,3416421),(1154,3468379737511642185736),(1155,129755862540477),(1156,1387155418501275701),(1157,3383639),(1158,3383607),(1159,2287648496958237229064),(1160,35665599327128519897694228),(1161,69521425950597087591841926),(1162,3416445),(1163,139100905914525),(1164,30225580658762184805892100),(1165,109413689081988),(1166,11363464597822077575188),(1167,74961259836229473207877752),(1168,28412966764659378592333844),(1169,93696215663658443332821014),(1170,11437373174605322559519),(1171,31133234447846165530722324),(1172,92369446150165),(1173,118211393167510),(1174,11363464596172608782365),(1175,1387154319325175837),(1176,12147720312),(1178,138546787123230),(1179,108203214782563847118823494),(1180,103064062361404433429315613),(1181,136350113136704),(1182,136347495432222),(1183,105565331071033),(1184,1035942826683719814),(1185,140202162692246),(1186,1544781406935744532),(1187,11437512786193771044895),(1188,65288635654557346612805655),(1189,2535563671855448907461402672087084),(1190,16980222128),(1191,1026940575633997924),(1192,1040437629077069993),(1193,140200014766230),(1194,3416405),(1195,11363739315200122454036),(1196,11400380605617169432624),(1197,1135043454063018049),(1198,1040450275608436886),(1199,1139536613766340777),(1200,140203236335792),(1201,730469250679269289357985595398),(1202,8117540287063462060180),(1203,136901278269492),(1204,16711122996),(1205,139103590645948),(1206,16979525716),(1208,1148557006959206557),(1209,564564738657337360201624387716),(1210,136352394838046),(1211,118209782292615),(1212,109959216431156),(1213,106115624304809),(1214,968384434159108228),(1215,1540282755446136851),(1216,3088693),(1217,139654620700759),(1218,1148544910854791304),(1219,3416373),(1220,139102986543292),(1221,139101979771037),(1222,881489780646695507367008419908),(1223,140204712976577),(1224,905320293735932037),(1225,1121515616441270326),(1226,896320791733518471),(1227,140200551833772),(1228,129757741613093),(1229,9297816612371348578425),(1230,3088725),(1231,11400358069474808725516),(1232,1139532766012637389),(1233,126033652947598134634520605),(1234,1144045712428294318),(1235,130855844028613),(1236,127005875314838),(1237,1391643072659619848),(1238,136901277843508),(1239,139102180974761),(1240,36572293687334791498874900),(1241,106114214838408),(1242,118761685901510),(1243,4464382312055480434708),(1244,1824004582758588422),(1245,11363464596172743024676),(1246,1148539962448511135),(1247,12581147876616525348872),(1248,968373436358566035),(1249,93696104730989123407880230),(1250,103915996954781),(1251,13134568226422340083780),(1252,3514711),(1253,11437512784544503603222),(1254,8412616123095850721344),(1255,10367525079721880133652),(1256,15973613741),(1257,38386604821516065691836447),(1258,1135037963283595468),(1259,215426352397754669868924583958),(1261,4685864838129934131229),(1262,98966516178965),(1263,113944653082425120482689044),(1264,118761685901447),(1265,140200014872726),(1266,8412616116498780954676),(1267,8412616117598292582454),(1268,120411020517511),(1269,1387155418165714980),(1270,140203706032305),(1271,7084401004151520624668),(1272,15503270023),(1273,1117002668415320073),(1274,267426484283635815526437519368),(1275,100067638255673),(1276,105565331554361),(1277,11363577186163293044772),(1278,572003885611655199),(1279,900806792731754519),(1280,136347764326487),(1281,140200686051463),(1282,3210116313280453992468),(1283,963836846482661428),(1284,1148538865755807952),(1285,963836846482661433),(1286,140203706032311),(1287,187470490812436),(1288,3394583760614619004948),(1289,3394583760612337287176),(1290,122060556378313),(1291,1040437078246555702),(1292,12618144960200697258015),(1293,93694961046367352297668639),(1294,1117014217918627960),(1295,12101951365465422479368),(1296,1261055728177897492),(1297,28412966877251568501432351),(1298,57430728403952156759744585),(1299,292180146544188141653901893670),(1300,2040009),(1301,1144014369366417461),(1303,106115154411686),(1304,1531292598621872157),(1305,628911624330407346051429580829),(1306,12544348966810663755796),(1307,2150128559605231334346751075393563),(1308,3394583752915755892744),(1309,117658348609669),(1310,120411020517574),(1311,972895730301067411),(1312,9150553435095270719608),(1313,17114521790),(1314,140202162528439),(1315,14430027926),(1316,35666780080896418227863572),(1317,8412616116501197168692),(1318,17114316959),(1319,139654687866964),(1320,841868142865338988141386137620),(1321,13356163207),(1322,139649050722388),(1323,1144052856703139961),(1324,85837127803408787481796628),(1325,127008090284239),(1326,120411020517526),(1327,122060556402893),(1328,105565196853305),(1329,15238050988080897654839),(1330,864790092891234356),(1331,140200686051494),(1332,122060220833942),(1333,103366240837765),(1334,534852968530387162199607001220),(1335,16979918948),(1336,1135023662853726292),(1337,15973556400),(1338,8486403093895547002934),(1339,16040517807),(1340,17114259631),(1341,15973605552),(1342,108203214782563847118823462),(1343,8523368653936024158343),(1344,140202229817494),(1345,140202632290476),(1346,12618036865013211799574),(1347,13208332683068834390054),(1348,140200686051478),(1349,118760746303624),(1351,1135011022027219100),(1352,28412966764659378592407572),(1353,1040450274668380295),(1355,9298185943824139755625),(1356,9298185943824139460677),(1357,122060086550729),(1358,26296534923593984560586772),(1359,8707894637619850805385),(1361,12544240884268099248157),(1362,1265562078530797588),(1363,3394583752918037594120),(1364,126033652947595385855451156),(1365,1787965339640979460),(1366,1035941177416278183),(1367,127008023060676),(1368,106115154305174),(1369,17114652862),(1370,869299739899117598),(1371,1261054628666269715),(1372,27808430076882968555806740),(1373,6937351642939749948146846047592470),(1374,981897982156210240),(1375,1144034165945630846),(1377,93696104730989123407855647),(1378,3137817),(1380,4612231013361632321565),(1381,69521425955105635424600198),(1382,112713432170669),(1383,17114652894),(1384,140202632290487),(1385,9298127387684947132540),(1387,886400735277397600364078424137),(1388,981902929958609095),(1389,4464643547772104130568),(1390,140203236393136),(1391,13134568226422474448964),(1392,1148524020469522608),(1393,119860794654772),(1394,107598235323386772811522116),(1395,140203236507838),(1396,7932924209393097015348),(1398,981897982156275784),(1399,9371927887426607882361),(1400,7933059317379904643124),(1401,93696104703966975552176159),(1402,2089167),(1403,810717760035938356),(1404,17114652838),(1406,981902380337037398),(1407,869298094457880751),(1408,11437512784544503603231),(1409,74961592143371465166717048),(1410,1148544912935469256),(1411,972895730502393991),(1412,65289853509026811628535944),(1413,140202632208556),(1414,631414105167852700117377032244),(1415,1135006070264569908),(1416,110512999227444),(1417,12953534641),(1418,1121495271785562164),(1419,139650191532151),(1420,117659958976631),(1421,8523368657784785150088),(1422,12101951378659562012680),(1423,32071276618313619351462666625259855924),(1424,140202632143007),(1425,140203236270257),(1426,864790093025452084),(1427,2398328961400494612488),(1428,4464580488031472181268),(1429,140202162446495),(1430,1896046230925115400),(1431,27808430076882968555806749),(1432,9335034404226790383792),(1433,117110068994100),(1434,995412629463138356),(1435,3992006273587599942546798654649728043707744300),(1436,7969930301278451204229),(1437,972891882211819653),(1438,990910129817157684),(1439,65289669010057028514799751),(1440,108207678930658481849278502),(1441,16980295800),(1444,963857187447693335),(1445,118760746287240),(1446,140202162569366),(1447,1040432130579267720),(1450,3456759802610970293229149224924313600726810628),(1462,138549740429433),(1463,125908041703600),(1464,131404995559591),(1465,69521204589664904475230342),(1466,1035937876733272169),(1467,824251101457080452),(1469,12618036868861838041110),(1470,1035932380182200488),(1472,10810269458237556883522),(1474,38386863175029333870952468),(1476,2040021),(1478,38387748618744871929503764),(1479,15200585535083281694728),(1480,15839338672),(1482,2040023),(1483,12953387036),(1484,3088695),(1485,3394583752918037610516),(1488,1261038685546323990),(1489,125907571679401),(1490,17114710231),(1492,71637267500358471861739718),(1494,140202632265903),(1497,1148544912532709545),(1499,122060556394697),(1500,981901280825409620),(1501,17114800359),(1502,140203705950380),(1505,139102986404013),(1507,72241804197143180798927044),(1510,7261830582517546880698291272990743),(1512,17114456254),(1513,1135026966690889852),(1514,93090424349583742737989661),(1516,15680200877151237996552),(1517,106114214838436),(1518,1693419988264484917),(1522,1261048031596429329),(1523,15237433991081979478071),(1524,11363487116369903132692),(1527,1265578023664287800),(1528,4464643547772104130580),(1531,1261055728177897480),(1532,30830043577577798159613956),(1534,107598235323386772274618404),(1543,96768366002309),(1544,139653412757623),(1545,954848888547090453),(1546,116558701961237),(1547,51177306242105847413077436796690907142),(1549,127008022798471),(1551,66498890031625530464845957),(1552,1396163717401862197),(1554,11275575326),(1555,1148548761762848927),(1562,119687567270473414545522717),(1564,1121515618052923526),(1565,140203236188319),(1567,995408780232728640),(1569,125907236135076),(1572,762608847153466280123480440852),(1574,12953387038),(1575,139103590424733),(1578,12483698857),(1580,118760746303684),(1581,98964368818228),(1584,106115154411670),(1586,138551351042169),(1587,17114652870),(1588,119688268305299409180672066),(1589,139103590449316),(1596,1035947774888738918),(1597,125907236135081),(1599,140201222865071),(1601,12952256540),(1604,139650929770524),(1608,819754093932625941),(1610,122060556402769),(1611,9408974511706864222412),(1612,13134550211474074664996),(1622,864776898751701020),(1624,7084207323526202368121),(1625,4464580488032076161044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec07e863d08f1 0x3f600080890042 0x18f456e8b23102d 0x275208ec82d105e) (w 0x2c8c56e4149934e 0x25440468a1082ab 0x131c05f8ac91096 0x322404488fb08aa)) (q (w 0x96456e85b70aea 0x23607e844d0ade 0x2fc0ae8cad0fa1 0xb0c146880d015a) (w 0x104c3178997087a 0x31542728505082a 0x2b3c4ea85ad13a2 0x23452b859715ba))) (q (q (w 0x15bc04485e9023a 0x607e8001089a 0x1f4405f82f51269 0x18ec6328455030a) (w 0x22400086370ade 0x1114225869a8003 0x187c2cb823f13a2 0xe0c01581e6811b)) (q (w 0x31ec0d185b70896 0x2dd418b82510b02 0x964064408d811a 0x239c63c844b16de) (w 0x3f65ba83170193 0x21aa08ec59705e5 0x112c5b782590c7a 0x5762b188b315da)))) (q (q (q (w 0x4745ba831701fa 0x2c2c4cb850309f2 0x4046808908ea 0x8207ec45f0042) (w 0x324000808902ba 0x2240108b75062e 0x140c27c8b050002 0x10d2064c00108ea)) (q (w 0x324316411d888a 0x75629d895682bb 0x76e63c856315d9 0x83e3e185630f95) (w 0x1d9431e8a9d0fe5 0x21ea12ac0cb0112 0x8410782550d7a 0x95612e84550112))) (q (q (w 0x1902142c4cf05d1 0x15bc14282550bbe 0x76c07e8a75062e 0x3e40648acf0b3a) (w 0x5742cf8101066a 0x84000845f011a 0x147a0aec0c90c62 0x112c23a85f9094e)) (q (w 0x422f80c902ba 0x190406581d483b7 0x83c29f8193034e 0x76c25d84dd081a) (w 0xc5c53a815d0afe 0x3f40648acf16ea 0x326000802108aa 0x3f623a83e310c9))))) (q (q (q (q (w 0x3f4313847507c5 0x224449a40fd8112 0x3f404487010c6e 0x5762b780010192) (w 0x1f4c044818514ad 0x32412e856f1466 0x406480fd02ba 0x3f4141884a81fb)) (q (w 0x3f606480890bbe 0x3f4417808916da 0x18dc43440fd8192 0x8404480fd152e) (w 0x11da07ec0c90002 0x3f40aec6210c6e 0x8404480010192 0x8612c86b08003))) (q (q (w 0x224c1e083750a91 0x11144a740c9955e 0x22445c40fd8896 0x3c41c841d5918e) (w 0x21da0edc129024e 0x17c02c86530722 0x80429b41db83b6 0x97414f826e84ab)) (q (w 0x340838912850b 0x21b4000886e8587 0xb7c49642d190f2 0xadc15a828885e7) (w 0xade27f814c856b 0xbd626584d515d9 0x227a17bc0631191 0xcd663c832989fa)))) (q (q (q (w 0x23940c2863b10e5 0xbdc27f88e90b9e 0x154419a84df14be 0xc5a19ac2f709be) (w 0x16f44e743478bae 0xabc03088e1109e 0x3142ed884086df 0x21cc2eb88d506de)) (q (w 0x125445d8347030a 0x126445581830f56 0x173c47282f7066a 0xa6e087829a85ef) (w 0x2ae219ac0631059 0x10cc1c9436f860e 0x11641df86fd08c6 0x2a121bac5bd08ae))) (q (q (w 0xcf21c8c455128a 0x174c46185f91262 0xe445ca88d08727 0x230c45985d11532) (w 0xef61c98a290ba6 0x242c531822b0d7d 0xa7c38b870d0d9a 0x1154431881104ba)) (q (w 0x22cc5ca88d1040e 0x174446e89691452 0x2042115c5d31186 0x8ac47343c188aa) (w 0x8ae4168393077a 0xe4e2b08a291165 0xf0436586650e19 0x22cc19e829f07b6)))))) (q (q (q (q (q (w 0x17e4498889d11de 0x230c22a85d111ba 0x17dc4b4825d0ba6 0x26a44318a2911a2) (w 0x8ac5ca83bd11ce 0xe4c01b422b905a 0x3d443189a911ce 0x8ac0718b9511a2)) (q (w 0x17442e988dd1186 0x2042115c82d11de 0x103424b4393818a 0xaf437c43bd879e) (w 0x191413180a30cee 0x82445786990cbe 0x148464c8adf003e 0x154545401f9206))) (q (q (w 0x71c1e6847a8147 0x2f6c60787f6857b 0x23da1e6c25914ce 0x79a1f0c22b0002) (w 0x142c31843e38352 0x108601c86d2881b 0x119c22b845905f1 0x100c23142f988da)) (q (w 0x100e1b3846d1022 0x162221ac1c70ce5 0x2c3a20ac21f082a 0x2eec42544a78e4a) (w 0x17e40f188330c72 0xc6c513450b92ce 0x27dc1db850b0f46 0x174c41d88310bee)))) (q (q (q (w 0x20cc4b386391096 0x28a29cc5f903c6 0xc6c513890f070e 0x20ec29c8839094a) (w 0x17dc07a89f70ba6 0x20cc31c884b1062 0x28e4b385f903c6 0x17dc486890b1575)) (q (w 0x14ee53b8b7c8a73 0x26b22b7c5f91629 0x1ee2291c523071e 0x27dc4b38a310d86) (w 0x3d42fc81e31066 0x1c8438d89550d06 0x15bc42585230d7e 0x20c42e9883b08aa))) (q (q (w 0xb5c12083488c0b 0x198c14482630d5e 0x5c18d89b90166 0x6dc3028a05024e) (w 0x1a0c28588410372 0x1c8405186e30d9a 0x15bc42585230d7e 0x20c44fb80f50bee)) (q (w 0x20cc4b388351086 0x20ec22a85f903c6 0x158442040a38ba6 0x28a44d6883f0e9e) (w 0x20ec13480a30ba2 0x204c23a88430ba6 0x28c5ca883c8147 0x78e4dc86ae8147))))) (q (q (q (q (w 0x2cb2134c0671671 0x2bdc425431b80aa 0x26a2285c0a3108e 0x1c24607875d021e) (w 0x211c59281c704b2 0x212c285883d0146 0xac0d6450b9026 0x93c1098a9f00da)) (q (w 0x13bc0d181df169e 0x6b60e3877700a2 0x93e0e3825103bd 0x299c2f48a6115b5) (w 0x1243ae8107107a 0x38c051884700aa 0x71c12781a1130a 0x142c4d481ad1496))) (q (q (w 0x142c27780a3108e 0x21245338a64835b 0x28c42381ad04f2 0x22ba0d6c1c70a16) (w 0x204402f869f0b8e 0x6b4409424f8252 0x2554481824e835b 0x2fc3ba876f0d06)) (q (w 0x1ee441d89e50bfa 0x143415785d90bae 0x190427f859f18b6 0x1c945d281391072) (w 0x18ec424884b04f2 0x21042f388350c7a 0x13be0518847035a 0x20f2285c02f0441)))) (q (q (q (w 0x148e1c387a31116 0x20ea1f1c06707c5 0x2ba441e80010bba 0x2e8c0fe83e3052e) (w 0x13bc41982590c82 0x211c0d6881302d2 0x3bc23e456f8146 0x184420985b68c0b)) (q (w 0x2c2c31982530b3a 0x1fc571832b0a26 0xd442486371096 0x28c42384ef1066) (w 0x15bc52285b88c43 0x211c42486371096 0x13bc41980350146 0x1bc458e84168b73))) (q (q (w 0x167403087b50c22 0x148c10e821b0b16 0x285458586331072 0x15bc19581ad1082) (w 0x61c3cd807f15c6 0x18dc425825915c2 0x28c42380351092 0x16e459e883d01de)) (q (w 0x20cc0c087d90c42 0xdcc5e3452389de 0x21042c587270f46 0x20fc290862f107a) (w 0x140c28a861116de 0x20f4077852309ca 0x210412c85b9167a 0x2b8c2b7832b035a))))))) (q (q (q (q (q (q (w 0x212431b884b00fe 0x18840518847006a 0x13bc41981810fb2 0x87c04041ad9026) (w 0x13fc5f3883c8103 0x87e0d6883109ca 0x93a277cba50e49 0x20e441d89dd13ca)) (q (w 0x176428685250abe 0x20d44248c5b04f2 0x211c0d688330f16 0x13fc2ce859f0146) (w 0x240c4aa87750d06 0x299442342798ede 0x12c0e9450d8146 0x210428682788097))) (q (q (w 0x157c31e8c5a84f3 0x1e2c41885eb0bfa 0x9e40518847035a 0x211a13cc8411066) (w 0x20cc13c80a3094e 0x129e2778b0e84f3 0x28c423883304f2 0x28c42388330176)) (q (w 0x28c59288468177 0x212c2cb84a684f3 0x211c41980bb04f2 0x190439440bb8146) (w 0x20c40518847054e 0x104213cc841035a 0x2fc43dc805b0d06 0x6140c38b350eea)))) (q (q (q (w 0x125459e85fd1292 0xa9c2f5847515e2 0x6b441880a3108e 0x16744f685b48823) (w 0x2ec28d8b35094f 0x2ec22284a689df 0x28545678278894f 0x1a8c01f80b884f3)) (q (w 0x1844324845b07f2 0x25fc3fd847d08fe 0x9e427284f9043e 0x210c56d80170842) (w 0x3d427784a7106a 0x1a0c05d8411107a 0x17f43b6890b0eea 0x20c42f5884b054e))) (q (q (w 0x5e0518847035a 0x2e60518b0d108d 0x37c1b9802d02d1 0x127c50a84f90c22) (w 0x129c00b80b9089a 0x2ec425841109de 0x5a200bc0a3108e 0x2ec541808d1746)) (q (w 0x441e84ff159e 0xb605188471076 0xb405cc185163d 0x212c00b883b1026) (w 0x211c15380bb0bd6 0x5e0d688310146 0xa9c05d85eb0171 0x6b441880a3108e))))) (q (q (q (q (w 0xb600b8b331076 0xa0a05ccb11002d 0x28c4238a4b0bae 0x5e05c802d002e) (w 0x2b6a016c0f10e31 0x112c57e40a380c2 0x2ee4c788c88173 0xce20b4c59d15f9)) (q (w 0x8442d941ad8abe 0x208210fc5830c3a 0xc9431942799766 0xa0e281859d0fbe) (w 0x21745738a730859 0xc962cb8b2318ce 0x5a0e7c597039d 0xd2c40142e785ce))) (q (q (w 0x2ee0d680ba8673 0x27f41a5c5db002d 0x2fc5f880bb11a6 0xa9c58c81850f8e) (w 0x215c0c087e701da 0x2cba05dc509006a 0x5a208c2a7098e 0x261c37584218bc2)) (q (w 0x3b415381230cf6 0x552216c411116e 0x10b442b4155889a 0xc1c31b88d30656) (w 0x6143e381810fce 0xafa216c0bb11a2 0x104445b842d0bc2 0x234c183832b10ae)))) (q (q (q (w 0x1f9c0c287c70c6e 0x10b605d88d10302 0x2a6c31984cb02d1 0xdcc57e4169942a) (w 0x13e4289850308e6 0x28a0b4c49f02d2 0x22dc0b488a70ac6 0x18dc46980ad017e)) (q (w 0x61c3d481850f8e 0x3b415385e7085a 0x2ec46881810fce 0x11fe2ef801682d3) (w 0x19ec46389870dd6 0x1f1c5f881230abe 0x3b415385e7030a 0x23440c087e702d2))) (q (q (w 0x113419b41698176 0x2c2c2078515066f 0x2b843ef821d15fa 0x150441082591722) (w 0x234c0b4885700fe 0x129e05d88d10c6e 0x14f400b82bf00e1 0x184410825915c2)) (q (w 0x215c25388a70ac6 0x234c2fc85e702d2 0x61c3d481850c6e 0x9e2038c0bb11a2) (w 0x1c44648ae70a2e 0x234431b88d3085a 0x144c10f40718176 0x16845678afd0a2e)))))) (q (q (q (q (q (w 0x5a6559823f0b2e 0x245c410825b0311 0x8443178a4d0b3e 0x234426d85830c3a) (w 0x21bc31d88d30c7a 0x155c57e421f80e2 0x16a4316427997a2 0x84427c84cd0c3a)) (q (w 0xb4c4ac826e857f 0x2bd457e442d84ba 0x234c10f8279057e 0x21bc31e88d10c76) (w 0x136c57e421f80e2 0x281c4374279899a 0x147421e42bf80e2 0x5cc05c851e887b))) (q (q (w 0x18c42c2861d087a 0x234c57a82791616 0x21bc31e88d10c76 0x1cec2fe40b980e2) (w 0x23240d685e71416 0x234c31e88d102d2 0xafc038886f0c76 0x231c4538367116e)) (q (w 0x21bc31e88d10bae 0x32c5c888b700e2 0x187416389170f8e 0x2e427c8afd0b06) (w 0x2bd413c85d9116e 0x18ec469863d11a2 0xafc10f807110de 0x32e3b785fc8173)))) (q (q (q (w 0x179c5058bd5130e 0x23440b488c9035a 0x21bc31d88d30c7a 0x5ce15f825d00e2) (w 0x1f1c0be86b50fcd 0x5a446485e702e6 0x18ec469863d11a2 0x142415f807110de)) (q (w 0x234405c816990ae 0x2e6038886f0c7a 0x7c42cf8bbd02d1 0x18f446988d10172) (w 0x2e6038886f0c76 0x2bf2002c4f90009 0x3620b4c4f90a06 0x17ac5f740d381a6))) (q (q (w 0x27a44f0800e81b3 0x23441f088c282e7 0x87e1ff846c835b 0x9e617986bb0735) (w 0x3bc15fc0c51709 0x1f8c45388b509e2 0x14540c08b9515a2 0x131c2e988a50bfe)) (q (w 0xa1442985d3114a 0x22ca1cdc0bd05be 0x229a1cdc39b0b9e 0x1b043408529172a) (w 0x14b45a085ae87ff 0x16f42e1861b0aea 0x131c2368a35036a 0xaf445288ab079a))))) (q (q (q (q (w 0xb7c1ff88530ba6 0x1c543c385cf1166 0x1ae4360865d0e8a 0x96413385250736) (w 0x22a215ec0bd0bfe 0x1f0a15ec2bd0ba2 0x207415e839b830a 0xf3626387ba857b)) (q (w 0x5a15eca290579 0xaf615e83ff8baa 0xa2415a822903d1 0x13544b241e98516) (w 0xe861d083ce856b 0xf8c13489910b11 0x113401a82591722 0x10f627f8b0a84d3))) (q (q (w 0x2cea253ca8f16f9 0x318424c844d0912 0x104e209858889df 0x16d2284c3a31675) (w 0x1436226805b0b4a 0x13f436f888b09c5 0x104c2778bb689c7 0x129a277c035043a)) (q (w 0x1cc448384ef0bbe 0x11342848185006a 0x1432253c49904d2 0x129c19183271626) (w 0x113424c8509148a 0xfc41ce84e2894f 0x277460944e387ce 0x179c46444ef802e)))) (q (q (q (w 0x94c56645098bd2 0x2084000881e8a1b 0x19c21a85708a27 0x144c1bb83e7000e) (w 0xed21bbc4a7089a 0x60460f851101be 0xddc24f8a9b09aa 0x1c22683e707d6)) (q (w 0x9c5a540df894e 0x127c00584cb08e6 0xe7c62c402786f6 0x16d41a6823086ef) (w 0x113421781811476 0x9c1bb8269000e 0x127c59d849f06f6 0x3144ef4027889a))) (q (q (w 0x234c00088c48463 0x26441f18588869b 0x144c01a82591722 0x9e25380df004e) (w 0x37e2ba83611331 0x6b41a6c6370699 0x1f121bdc03506ef 0x2ee21cfc7c70002)) (q (w 0x1fc5e88afd0002 0x2da1bdc37b0656 0x440aa835d066e 0xcac03f8bd1001e) (w 0xd45778bd2866f 0x1b521f1c49f066e 0x17a42fe87750d06 0x27542cc816e88e7)))))))) (q (q (q (q (q (q (q (w 0x5c05e84730bba 0x1edc22680350bc2 0x2852239c1850302 0x26c2188bc708de) (w 0x1134239825914e6 0x26e1bd83e3093e 0x8642d281c717b5 0x29cc5c8858903e2)) (q (w 0x29b21f1c03504b2 0x120a0e6c1cd16e2 0x11c405580e31252 0xfd403580171696) (w 0x15641c383a70bc2 0x285425b84e5030a 0xf8c01a89d5039a 0x132c0c383f10bba))) (q (q (w 0x127c19b844d093e 0x92c0f88588839b 0xd44ea81cd0b4a 0xfc424f8337089a) (w 0x26e1bd809b0bba 0x1fc2ee83e31041 0x18dc46841cd87e2 0x2f4219bc8d3006a)) (q (w 0x73457e83370656 0x26e013837b0136 0x7362f082ad002d 0x96410e8ae10699) (w 0x162219bc035035a 0xab400b83370bbe 0xa4c12c8b91039a 0xf3a04dc0350136)))) (q (q (q (w 0x43c08384d106be 0xcde1ae83ce839b 0x297456c800f0022 0xdee24c805b039a) (w 0x41c51f8a5d15b1 0x11341bd43e38932 0x2c1a04dc0270136 0x161c2d8437b8932)) (q (w 0xc8c0fe83271626 0x41c540829707ce 0x11342a0837b07d2 0x73463043278932) (w 0x73624c844d0a1a 0x10f401a814511cd 0x51624c895d0a1a 0x514087810707d1))) (q (q (w 0x127c15a4145864e 0x232400088ba856b 0x14341668512864f 0xdee05382b5064e) (w 0x2a4c21a849f0a25 0xc9c24f8b088863 0xfa402880490862 0x44a1bdc44d06f6)) (q (w 0x60405385111406 0xfac1f38a9b056a 0x1244d98512814f 0x2a0c1a6404f809e) (w 0x2e442868ba90a2a 0xed4289825916de 0x11341bd8541009e 0xd405381ad07ce))))) (q (q (q (q (w 0x14344f185a4809f 0x9644d486d914e6 0x29e027851307ce 0x2a6c0c08a890a21) (w 0xfac0a2804f014e 0x9e013809b07ce 0x1082027c6371169 0x9645b783170d0e)) (q (w 0x112c0c287c3103a 0x199a04dc7e3114e 0x9644d48435038e 0x60404d8187103a) (w 0xcac027409b804e 0x1fc5e88aec814f 0xd445980a7009e 0x207204dc0270136))) (q (q (w 0x12e40a381f3059a 0x2bb444384f70b82 0x12540b9820d05ea 0x222c1aa804e814f) (w 0x29c27e8a5b0b82 0x125401a88b302e6 0x13fc02740a7830a 0x29c22584d50a3e)) (q (w 0x9c459809b092a 0x291445a404f806a 0x229c01a88b30c6e 0x9c02788a50002) (w 0x26e2f081ac809f 0xd444bd8b2303a1 0x18c05d40a794ce 0x99c27788fc8177)))) (q (q (q (w 0x7460318856828b 0x305a0f9c6391099 0x2292106c26f0162 0x6143dd406f80de) (w 0x11a217ac3fb059b 0x279c4e38c9113ce 0xdcc05b434d90b2 0x10c631c822a86f7)) (q (w 0x30e41f3844513a9 0x10d62ff85d10aa6 0xf02037c06f116d 0x207441080c5141e) (w 0x1d3c03782931046 0x5c2ff8a290936 0x38c2e985d10baa 0x11bc5ca811688df))) (q (q (w 0x11ea08bc0070012 0x20bc0e385ff1452 0x11be2a0872d1776 0x4540c0822b03e6) (w 0x4565ca85d30a96 0x6143eb87f90f6d 0x28a40378639102e 0x208424d8b770526)) (q (w 0x28a4115849b040e 0x11bc08a85cf0bfe 0x4562e985d1022e 0x18e43eb8ab1102d) (w 0x1c343c4862b09e2 0x20742f780c50782 0x18042c588211046 0xa5c4178435060e)))))) (q (q (q (q (q (w 0x126c03789a90d26 0x17fc5dd8a290456 0x174c08a85d10b9e 0xbd208ac5d5002e) (w 0x96428e85b70aea 0x215c300845503e6 0x17fc3968b950456 0x150400b88150b9e)) (q (w 0x17542e9811510aa 0xb540c2887c822b 0xf6c3e986c11212 0x28ac07a80c51466) (w 0x17dc47982810006 0x5c12e808907c2 0x45425288b50baa 0x293c5ca85ff11a6))) (q (q (w 0x7ce10e8588822f 0x45a103c2290f65 0x173c11542298c72 0xc463482f885eb) (w 0x255428c818f031a 0x29fa018c2810006 0xd9c40f418d93e2 0x3d45a4418f903a)) (q (w 0x21b4044886e886b 0x6b424e88b288df 0x11c425188b288e3 0x11ce270866088e3) (w 0x208223dc29f1221 0x8aa241c81f0e1e 0xa7c12e85cf04f2 0x270a24ec11507fe)))) (q (q (q (w 0x4dc0f582bb17f2 0x3c455581570d0a 0x2f4140800301da 0x196c35c890d05be) (w 0xa7c12e82f30d82 0xa2c10389ca826f 0x115c22c801b026e 0x131c35e846d0b7a)) (q (w 0x2f414080030a82 0x1b0438a86b9121a 0xffc14f825d05e6 0x2e5445b4137822a) (w 0x173c115849d026e 0x6143e341378ba6 0x8a209bcb95026e 0x208412d845315ba))) (q (q (w 0x1b04340884f0f52 0xa7c45b80c51212 0xb5451488a7022a 0x23441ff813710de) (w 0x4de2e985cf172a 0xa7c09186bb0509 0x2f44d582f2840f 0x1f1416f82068453)) (q (w 0x6b215dc26709de 0x4dc23a85cf0ba6 0x49408c8480893b 0x1734341871b0e2a) (w 0x31422a86fb0df2 0x9742b685d3117a 0x45407a85f7053e 0x48a08cc13707fe))))) (q (q (q (q (w 0xffc08a80f5053e 0x5ec43644a3826e 0x3142778639094f 0x45c1ff82670946) (w 0x1f12251c5d3093a 0x13b401844a7894e 0x115440888ff01fe 0xbcc1ee84a7018a)) (q (w 0x261c4aa890d1216 0x174c251867b0cf2 0xffc14f825d0a82 0x46408a80f50bee) (w 0x4dc24e81170c02 0xc415e86e88063 0xc608b849d1452 0x3fe3f186e71149))) (q (q (w 0x1b9c36583dd0fb9 0xa0400180c507b6 0x3d42fb829f04ba 0x162c2a943dd91ae) (w 0x1b341c3878d0c56 0x15ec18e84f113a6 0xa7c30085f70fca 0x127408b80310ba6)) (q (w 0x128e08a83ff026e 0x115437386bd1905 0x3fc08c83dd0946 0x28a414f825d0ba6) (w 0x18041ff8115026e 0x2eec018849d022e 0xb8c02981e08063 0x2e445e38ba90796)))) (q (q (q (w 0xd240c9823d14e6 0x24344c386db04da 0x974492830f0d8e 0xd6207fc44d08ea) (w 0x5f452684ef060e 0x8ac16a80ff0fca 0x21b425285d10b9e 0x5c2e98031114a)) (q (w 0x81a07fc2bd0baa 0xf8406280f505aa 0x139440641158112 0x11341f98c3f0a3e) (w 0x21ac3de84a50ba2 0xf8422a86bd022a 0x3d407f80c50112 0x5c12e82bd0bee))) (q (q (w 0x261c13540ff8baa 0x1fbc3f18a210cf6 0x31415480ff10a6 0x229c454803705aa) (w 0x11c445688a510d6 0x17fc2e78a290ba2 0x5c2e982bd172a 0x93418240378baa)) (q (w 0x13fc08bc48b01ff 0x4de28a8ad08233 0x126c45380890861 0x21ac5c488a50bfe) (w 0xdc15e8a29116a 0x786082848e806f 0x131c49380ef0991 0xc441280890456))))))) (q (q (q (q (q (q (w 0x3bc612424d818a 0x1a0c0c1823284d7 0x1edc13584810e42 0x11542f98293049a) (w 0xc4412838f076e 0x14ec5064233818a 0x462126c0310656 0xaf41db80310936)) (q (w 0x1b0432f804284d7 0xf6c0db818f06d2 0xb3c16e89d70722 0x120c22a83e1018a) (w 0xa4c40c881f03de 0x9742fa83b7104e 0x10e410838f01ea 0xa4c2e98485103d))) (q (q (w 0x209415e8821071e 0x20520f7cb970062 0x7be13581ef049a 0x20bc14987f9172d) (w 0x20842e9881f03de 0xd1437285ff0936 0x31e0638b7483df 0x49602f80c10249)) (q (w 0x28a0bac5eb02e9 0x1b94126c5e901de 0x125441083450526 0x9ae3cc81ef1056) (w 0x2be40e782350649 0x9aa063cb75018e 0x20ac24a80c7030e 0x73e40e882f03de)))) (q (q (q (w 0x8d62f580ed0145 0x1fc11f881516ea 0x61c3cc8c4d0526 0x7bc415881d105e) (w 0x2084063824c84d7 0x61c3cc8c4d0526 0x7bc415881d105e 0x2dd42cb81f4818f)) (q (w 0x205412985eb0146 0x122c5228a8301c6 0x9ac06384ff1286 0xa4c0e781870f32) (w 0x207441781ef1056 0x8d456888148147 0x2a0c046881d0526 0x207c000882109fe))) (q (q (w 0x28c41781ef1056 0x6dc0dc81e28147 0x28c0c38798818f 0x5ba051c3450dca) (w 0x5d427f8a83008a 0xa4c00080f31042 0x13c40a844d02aa 0x6141a286e5076e)) (q (w 0x7bc415882f0146 0x2edc27186ac808b 0x17740b741cf89fe 0x2dc15a80ad1652) (w 0xa0c3568a1509f2 0x207c2ec81cf1042 0x5543728185008a 0xd14149882f0146))))) (q (q (q (q (w 0xcd2022c1ef1056 0x20ac02288210c6e 0xdec55740a383de 0x177450a816f09ee) (w 0xd2c416416f8d5a 0x5bc40f841113fa 0x28c0c087d7063a 0x20ac0138815008a)) (q (w 0x5be0c287b703de 0x179414980f317e1 0x73e0f7882b008a 0x207c02285d916d9) (w 0x2054076816f039e 0x1f5c0f7882b004e 0x1aa013c1850302 0xe7459d83d7091a))) (q (q (w 0x1264013818709fa 0x27ea013c44d0146 0x19742e485c70a56 0x3143b789550eea) (w 0x28e4498b7480d7 0x18e44178a290231 0xc424d85cf105a 0x20520b7c1ef102e)) (q (w 0x175400b82330086 0x20740188825103e 0x205c31c882f1452 0x20840f78063105a) (w 0x2682021c16f0ba6 0x4e405b816f8896 0x20b4417855109fe 0x10c415863d0c76)))) (q (q (q (w 0x3642b28a6e839f 0x1b943cc80ed17ca 0x9c40a881d030e 0x11431b882d006a) (w 0x20ac14981cf102e 0x76c1f240278086 0xb417c84c5097e 0xa4c40c87b701e6)) (q (w 0x25540c28419104e 0x17f43ba876f0d06 0x205440e82930146 0x240c4c640a3806a) (w 0x1e043b782c701e7 0x3145ee806b031e 0x5c411866f04ba 0x2dc26685db0bae))) (q (q (w 0xd440a84410146 0xa4c2f2863b102e 0x125440f8499103a 0x28e021882b004e) (w 0x208c00b818f0765 0x108c40f85d70bb6 0x2dd42f385fd0ede 0x205c09c8597104a)) (q (w 0x28c4178045174a 0x9c24a84990526 0x205a013c0431056 0x11631e8637008a) (w 0x20b403180271041 0x9e021882b008a 0x12c2021cb81115d 0x141c46540458a1e)))))) (q (q (q (q (q (w 0x67c00b40a387e2 0x63e0d58016816f 0x5a0cfc2ef002d 0x35400b41ab84fe) (w 0x33e067801681ab 0x5a0e7c2670bc5 0x99c18141a5834a 0x78e175801683b7)) (q (w 0x6ca0d3c1a7002d 0x99c18041b384ce 0x8ce13b801683df 0x5a126c2fb002d) (w 0x99c4fc426b9262 0x9de4f7801684db 0x5a13fc9c5002d 0x270400b428394d6))) (q (q (w 0xb7613387fe8527 0x2772175c53d002d 0x99c53042ef84ce 0xbfe13382fe85f7) (w 0x36a180c2670f7d 0x99c19e40db84ce 0x26e04d80168607 0xd3200bc0d3002d)) (q (w 0x172c4fd40d384ce 0x6600d801908d2 0x22ea00dc0b9119d 0xdb2133c8c10062) (w 0x2322182c00f0016 0x2c6a192c2670112 0x4b432243358932 0xdfc510433d8d32)))) (q (q (q (w 0xd6606b891e869b 0xda656f873d08d5 0x28521b6c4f71429 0x18dc46d437b89fe) (w 0x237c2ec88dd0ba6 0xfa21c8c37b0bba 0x21f21cec0d701a2 0x174c43c863706f6)) (q (w 0x7321e5c5d910f6 0x13c47b40098012 0xf6e52288f8839b 0xf761db804f0ba6) (w 0xd42e983b70399 0x73431b83dc839b 0x226c134882a839b 0x174c24c8b07039a))) (q (q (w 0x2600483e2839b 0x256c47c41cd839a 0x18ec1bd88fa84d3 0x18f40e683cb0bb2) (w 0xdec13481cd0796 0x7342ec83cb0ba6 0xf2e2ec8732839b 0xf762ec863711cd)) (q (w 0xf761ee837b11d1 0xdb636f836d0a91 0x2abc2e983dd11c9 0x12421b6c36d06e6) (w 0x2cda1eec3a5167e 0x654098812f0e96 0x3b44d883ab0d92 0x1fcc3e8831d0af6))))) (q (q (q (q (w 0x9742af85e70c6e 0x92c0da830087c7 0x20bc486825915e6 0x18f4375887d0d72) (w 0xf8c47d87f50fa6 0x92e2f3854104ba 0x92c180c68b10c5 0x1cd2125c003055a)) (q (w 0x176406b80d11336 0x111c1b983dd056a 0x36a068c37b0932 0x2a6a06bc491183e) (w 0x35c1c3824b0a02 0xfe41f381cd0bba 0xdec05684210bb2 0xad424c84470722))) (q (q (w 0x24f2068c0d106da 0x1ae4486857b0c72 0x1f3c14f825d05e6 0x23dc47c886106b2) (w 0x174c2ec81cd01a2 0xdcc1ee837b0842 0x34615a8499088e 0x34606884e51535)) (q (w 0x5cc0888a5d08b9 0x35e06881cd0932 0x35e06b85011429 0x12e206dc6370e69) (w 0x4427b848f0152 0x1264068805b01ae 0x35e12c8b9081a3 0x4424c8ad91369)))) (q (q (q (w 0x5ce06884d50996 0x3c005835f066d 0x13540b9844d00b6 0x34624c80d10996) (w 0x5ce26684db15b1 0x2a020e6c0bb04cd 0x80c12a424b8932 0x974150828a8407)) (q (w 0xa2e04483e084ab 0x51433d85311551 0x31920a2cba117e2 0x21f401888790bb2) (w 0xcda1accacf066f 0x132c55e433789fe 0xcdc1ac436d89aa 0x18dc2eb887a866f))) (q (q (w 0x13fc43e803110f2 0xbfc2b5814486b3 0x160c30e87bd058e 0x21c463289af08e6) (w 0xbec22585e506b2 0x27f450b884d018a 0x1f7427e84f7157a 0x21b427f887d0a02)) (q (w 0x5160188879066e 0x21e40a284db18c9 0x2af427f887d0062 0x82a0a2c4fd09ee) (w 0xc443c81450c6e 0x51640b84ff10fa 0x48a105c39f0f9d 0x255427a42fb8d8a))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c23342ff930e 0x1b0432e87150f0e 0xd662048384866f 0x295a1bdc4630725) (w 0x110c1d0438598ca 0x11243764391801e 0x10d442b43918722 0x3d41034393851a)) (q (w 0x1460288994873f 0x213a040c0810141 0x8044dd43a1818a 0x31462482308403) (w 0xec21eec7750cba 0xf8624d8a3d13d2 0xf8e27584f307c9 0xa2a204c2410cc5))) (q (q (w 0xfc41f044118c72 0xd8c5c043e18062 0x11b4011819d08ae 0x2554062823108ce) (w 0x10449140238ede 0x1f5430e40419386 0x67626f8ba51486 0x7ee4aa81fb095d)) (q (w 0xfdc06189b90335 0x18720cdcbe5109e 0x18642364231849a 0x115405f86f2849b) (w 0x93a1b1c28b098e 0x136c4c4424f817e 0x200c4c0895687e3 0x5d6153817487ef)))) (q (q (q (w 0x24da211c08900e1 0x2cc45d444318e92 0x154406880d704b2 0x9c2eb844d0932) (w 0x2e441a7880881af 0xf521a7caaf0b06 0xd421eac4990aa2 0x2ec04b43438686)) (q (w 0x9c1db80d7006e 0x2ee1238026806f 0x35e4588b7b119d 0x11ea123c5cf11b5) (w 0x18c447283070bea 0x3b44fe88f90b42 0x230427e80c512ea 0x10d62e785d90c96))) (q (q (w 0x3052220c5d90b1d 0x15942208175030a 0x17640ad85d9086a 0x1106222895e82b7) (w 0x100a221c52514de 0x25544818535005a 0x1dbc03581990d06 0xd9c2fe83f70eea)) (q (w 0xa7c3f687e91102 0xdea016c0c50bd6 0x6640fd856915ca 0x240c4aa836700d6) (w 0x60401641fb8ede 0x56c01b84190886 0x166453d402d886a 0x11041bdc3170042))))) (q (q (q (q (w 0x10d401b856514de 0x56c062802d02ea 0x12b428c402d886a 0x89c29a84610a8a) (w 0x15d4454806b0332 0x7a41898c4f01e2 0x9743c084190f86 0x25543ba86cd07ee)) (q (w 0xa7c2fe876f1206 0x31421a85eb115a 0x181c1a285d9114a 0x89a0adc037005a) (w 0x39c5558919186a 0x23843ac80390032 0x81432e895502b6 0x1e041fb87750ede))) (q (q (w 0x97414080030bfa 0x22b42f5829f0832 0xb445280c5086a 0xdea016c5d9006e) (w 0xdc21a802d0bae 0xe64fe87e2805b 0x13fc318808d01f1 0x229c22f8039116a)) (q (w 0x22c40c080370112 0x253201cc0370b9e 0x15442ee8aed0042 0x8603188a7092a) (w 0x860108b891161 0xdc01080391149 0x27f44404021805a 0x21a40d8874d0286)))) (q (q (q (w 0x253c4c784cd096a 0x159401680370bae 0x840138259129a 0xdc1988037068e) (w 0xe421181cc8073 0xe62ec80210ac6 0x56e3b4803118f1 0x1d340a189fd0fe1)) (q (w 0x6c44728acf11f2 0x133427b83e1096a 0x17642b0826702b6 0xdc01680210072) (w 0x91c0138259129a 0xe45a185d70072 0xe627b87688043 0x2a0a0a1c9fd1181))) (q (q (w 0x50c49e415b89fe 0x6c40ad88f9068a 0x17645a1802d04e2 0x305417241438b9e) (w 0x160c0c8861d058e 0x17f43ba865d09b6 0x50c01085eb0542 0x1f942bd88c48323)) (q (w 0x165dc84fb000a 0x1fa41b3806b0a69 0x5d43b789030fc6 0xdc30e896b0aea) (w 0x197448482c7018a 0x17ac15085fd0eea 0xc1201bc1430042 0xb401b84cd02ea)))))) (q (q (q (q (q (w 0x60406281430042 0x1dd43668191000a 0x17ac010802d0bfa 0x162ec81430542) (w 0x860318b89119d 0xdd2002c0050695 0x2a8c408805f098a 0x1d1437b87150252)) (q (w 0x1d0c39c87410d06 0x2fc1b385210ac2 0x11bc5c48878805b 0xe840bf87a8806f) (w 0x1f9c1d9867b0287 0xa741b385f50d6a 0x24e43e341918ac2 0x64425d84df08da))) (q (q (w 0x18c45b8367018a 0x7543258031064a 0x1401b829d0042 0x7ea010c34b04ba) (w 0xd9c45f89eb077e 0x1dcc37b865d0ede 0x14843ba86cd0ee2 0xde3b6874504ba)) (q (w 0x8603180b90041 0x9a0c8cc1b004d 0x71c01341998346 0x71e2b083988347) (w 0x39e07380f10c89 0x3c642a800110ad 0x1dba010c5d70041 0x1c443741cd85fe)))) (q (q (q (w 0x6960d2802680e3 0x1c1a0eac1e7004d 0x9a0f3c56508fe 0x72401340b7816e) (w 0x69e0d380268393 0x9a0eec1dd004d 0x2dc07c41c38386 0x79e0f3870a83d3)) (q (w 0x2dba0fdc2eb004d 0x9a102c02704b2 0x10a42da42279366 0x319c2cb8b051646) (w 0x8861298220848f 0x94e43d82af0245 0x9a138c977004d 0x166408e41c5838a))) (q (q (w 0x29d4123868a823b 0x1d520e8c1d110c6 0x1cba123c035000a 0xd7c123805d007a) (w 0xae457685cf1136 0xfbc1f483f50796 0xd7c02e42a18e66 0x15942eb870685cb)) (q (w 0x179c0628bf085d7 0x2d3456780e30eae 0xfd415c835f09fe 0xf2c39183ef07d2) (w 0x1cbc15582a105d6 0x1cbc01e8733048e 0x1da201ec733048e 0x1ccc1fa803d0b9e))))) (q (q (q (q (w 0x5a201ec3ef07d2 0x28c4145416989fe 0xa862f58922848f 0x95215cc29d0775) (w 0x137c11842558bd6 0x1062f580408463 0x1822175c2a306c5 0x17dc513430581a2)) (q (w 0xc962f583388627 0xd6a05ac5f50169 0xa7421643318abe 0x660618018853b) (w 0x18d201dc5210075 0xd9c145856108aa 0x94612880268673 0x9a0d0c1a1004d))) (q (q (w 0x964013425784ae 0x96e12d802684b3 0x9a124c249004d 0x1a401341d983b2) (w 0x196032802680d3 0x9a0dfc1bf004d 0x6a401341c18382 0x19e03380268353)) (q (w 0x9a0efc1df004d 0x17d400f402783ca 0x1ccc01e834a803f 0x4c0bd872e807b) (w 0x3143c082df05aa 0x1d5439185eb04ba 0x11fc280885f0bba 0x5ee3f0835f007a)))) (q (q (q (w 0x158c3ab8c6701b5 0xf41ae86a70e16 0x226a0bdc17b06be 0x5ee0bd81e58ba2) (w 0xd1e21e81111699 0x310a1adc6370079 0xd6c39a83470332 0x5ec0af835f06ba)) (q (w 0xd1e0d1855882f7 0x1d520bdc17b03c9 0xabc153872f009e 0xd7c353870a83cb) (w 0x18f401e436386ba 0x1c1c2b2836286eb 0xeee0d18af88733 0x200c2f387550eae))) (q (q (w 0xf431b87350bfa 0xf2e0bd8399055a 0x1d5c39a83210e15 0x16f42f385e51022) (w 0xf862b387348643 0xd9c0e3824d117d 0xfa64818955018a 0xf74299824d0ff9)) (q (w 0x1dbc4aa82ad018a 0x14d41b38362849b 0x25544818321049a 0xe641e5876f00d6) (w 0x1c1c062803d055a 0x2e5444d417b82f6 0x174c391417b82f6 0xdd444d424d82f6))))))) (q (q (q (q (q (q (w 0xd6c44d4321849a 0xdac39a4399849a 0xd5444543998732 0x36c24a80d109fe) (w 0x1c8c190872f0732 0x93444d803d02f6 0x141454887e081b7 0x36c39b86370e6a)) (q (w 0xf416f80bd09ca 0x4c2e9889b055a 0xe7c3aa417b830a 0x226c31b873515a2) (w 0x4c2e980bd05be 0x1cdc01e817b030a 0x174c44d417b81b6 0x5ec397803d0c7a))) (q (q (w 0x9360c0872e82f7 0x174438385610235 0x17cc0bd8723018a 0xc43ab82bd071e) (w 0x1f8208dc0db0e6e 0xce407180ef1562 0x36c39b85d10e0e 0xc43ab817b0e46)) (q (w 0x28143aa4321857a 0xaf41c7811b0642 0x1c8c06280db0e6e 0x46e018875702f6) (w 0xb5406d860f0e6d 0xc8601e817b0e46 0xe3c38685730485 0xf04290836707d2)))) (q (q (q (w 0x1c1c38582438ac2 0xaa419085d11452 0xc43ab811b0e5e 0x1c8c062803d06a6) (w 0x46e06d873702f6 0x1c8c06d80010e6d 0x46c44d40db82f6 0x226c1ff80db81b6)) (q (w 0x1cd417281e68237 0xf406d8adb0c6e 0x1f820bdc11b0bd6 0xb960bd80ed049a) (w 0xb941888a4d0e69 0xc1c0bd80ed0fc2 0x9341ba811a82f7 0x5ec48780ed0fc2))) (q (q (w 0x9361ad811a82f7 0x250c00f83670e45 0x1dd43b780e30d9a 0x17f44708adb0e0e) (w 0x6dc0dc856308fe 0x17ac06d870306a6 0x93439a817b0236 0x165c1af855c803f)) (q (w 0x93439a801f0eae 0x7e1b1817b036a 0x13fc31e8ad10e5d 0x46c01e86370e6a) (w 0x1d8200fc01f0eaa 0x1cbc1b18061030e 0x46c01e801f0c7a 0x5ee06d8420803f))))) (q (q (q (q (w 0xf140718387148d 0x1c4c34186f50242 0x2fc263846d0e2e 0x6143b0801300c2) (w 0xedc0f3803d030e 0x1c8c1b382af0e5e 0x11fc38381e502f6 0x4e06d811b003e)) (q (w 0x4c39b80010235 0x5ee12683e0803f 0x79608d855f0eae 0x18a422d8ad701f5) (w 0x3d429c86bf08fa 0x1d143c1838f1216 0x1e543af41e78a42 0x1d1407d833108b6))) (q (q (w 0x3ee485880b071e 0x10fc1f288d917c9 0xf1c20f80fb09ce 0xd943c781e70ae6) (w 0x1a0c3818353071e 0x242c3b789030eea 0x14843b986f70e8a 0x17f43b6817b0eae)) (q (w 0x1cdc2f4803d03ca 0x32c20f3c11b0026 0x127c62c42e5809e 0x1c8c1ae83870623) (w 0xa940f3870b003e 0x5ec3ab824d0e6a 0x1cdc2f481e50bfa 0x1d5200fc11b0026)))) (q (q (q (w 0xf40f3801f05ca 0xed4188401f8236 0x7c383417b87e6 0x2a240c08112803f) (w 0x1d5439786370e6a 0xf400f82a7055e 0x36c23f80130236 0xf60d181dc803f)) (q (w 0x2242089c55908ed 0x94443d829b132e 0x6b4032802704b2 0x96420d411b8bba) (w 0x23ec0d1802703cb 0x68c1d3855b00ca 0x46e0e2811b0bf6 0x79e128819903b9))) (q (q (w 0x79c02881fd0835 0x44c57c804d11f6 0x71408d8a9708ee 0x6a40f281dc809b) (w 0x2be447d829915a6 0x14fc2d481de80a3 0x46e56980290056 0x964630819903bd)) (q (w 0x79638480128353 0x14408d81a90709 0x2be42aa842f075e 0x14654b84770226) (w 0x17740d6806703c9 0x89c21e83848227 0x17740d6811303ce 0x265c446411380a2)))))) (q (q (q (q (q (w 0x46e027887b052a 0xe120d4c2190f81 0x9441db81a9009e 0x17ec02883b70236) (w 0x2ef2028c1df0226 0x94412c83850b2e 0x14608985fb00a2 0x268a089c44d0669)) (q (w 0x60c47087d10772 0xe843d7876f0606 0x46e5ee87750d06 0x98402c89631799) (w 0x94c5ea88e10b92 0x1a0c181889d10f6 0x1db43a287750cba 0x6a615685e70bfa))) (q (q (w 0x1840f2c1830f5d 0xab42f3830311c2 0x6f20d4c1a90fa2 0x25543ba865d0032) (w 0x663b986f70ede 0x2962026c04d00a1 0x402028c7cf050e 0x2fa20dec2510492)) (q (w 0xd9c1b441e785aa 0x13f401c424d898e 0x160c25a87688073 0x94e31c85b711ee) (w 0x2aa102c44b0409 0x24344a3413d827a 0x23d40e9429b8d72 0xc465b9849085cb)))) (q (q (q (w 0x2472013c1a3004d 0x8440ef4321859e 0x65429b4211852a 0x10a41e843318af2) (w 0xcac50180a6866b 0xd4e05f8174814f 0x1704082884d0fba 0x6840ee4105891e)) (q (w 0x2f741bf81cc8343 0xa9c11a41cd8bf2 0x1242c0897286ab 0x3c28383fd1506) (w 0x169c006800712fa 0x1940e28226801b 0xd6e05b81de8093 0x29c1a881d301f2))) (q (q (w 0x17ea1aec25905ce 0x7a40d5435f8bba 0x70c2d141e986a2 0x3c00880128387) (w 0x4e26d84cd0016 0xd8e42c89e70765 0x314234867703ad 0xe1c2a389370b8e)) (q (w 0xa8402080e30926 0x25543a2836304ba 0x1dbc3b686cd0cba 0xaac2f385fd0eea) (w 0xd9c2f5814083af 0xbdc46a885b0f96 0xc5c03180b903ae 0x72e0e588ba8283))))) (q (q (q (q (w 0xd9c4a780fd082d 0x16f444740fd86c2 0x2aa43b785fd0b7e 0xb1c10d84b501fa) (w 0x67430e82ef028e 0x1fbc19982c30b0a 0x290c18381411616 0xaac2eb83170b16)) (q (w 0x2edc5678ba50696 0x2e409c84ff0026 0x38c5f840fd80c6 0x1d1449b8387169a) (w 0x179c06285fd0eda 0x2e942c588a91156 0x72c07e82ab062e 0x4c5db85d70696))) (q (q (w 0x2e427f8139159e 0x15d411840fd80c6 0xecc12781c70fa6 0x1dbc34189551206) (w 0x228415785fd0eea 0x506608863b11d2 0xabc2fe899d1545 0x18ec25d84df0fa6)) (q (w 0x214446f81411822 0x50631d88b510d2 0x16dc38985751051 0x16f4229825b1022) (w 0x213c2fe87b10b76 0x3141d9867b0ede 0x22d41a582af0c76 0xea42a9419d8c76)))) (q (q (q (w 0x136c2668013014a 0x21444348141033a 0x18ec46f80630172 0x16b412485a4814b) (w 0x6762c181418cda 0x154422686df157e 0x2e446280a50932 0x3f431d85d700c6)) (q (w 0x136c0b9849683af 0x113424c81d70437 0x18ec46285d7014a 0x75e07e80630172) (w 0x5bc2cd85010619 0xef404e861d0b5a 0x44c5d485b7092e 0x126422681d70746))) (q (q (w 0x3f446285d7014a 0x18c05c83450c76 0x21c400281ae813b 0x21cc01a885a814b) (w 0x8a07ec5e70bd6 0xd442a402385b6 0x2c2a089c86d000a 0x213416381af9786)) (q (w 0xdfc5ee80370ffa 0x17e44358873139a 0xde56785d7062e 0x29401b81b102b5) (w 0x3f45db85d70696 0x13fc09c8acf0026 0x27408980630172 0x2960de85b2806f)))))))) (q (q (q (q (q (q (w 0x21642ba88e3117d 0x255448185d701a6 0x214c1568bdd0ede 0x2a8c01140d38696) (w 0x2f743b7895505fe 0x1ac0794023855a 0x1ff45ee82c70ede 0x175c43889cd0aca)) (q (w 0xdc43e85e5055a 0xd2c04e811310d6 0x2c5c44280d280d7 0x1ac00280350bae) (w 0x1ae01b809d0226 0x21c42f285650045 0x21f443a886b100e 0x1eea069c4bb10ce))) (q (q (w 0xc58b88530046 0x1401a837b03da 0x27408982ef01a6 0x10642eb84df0976) (w 0x2e401b806b0026 0x2eda009c34b00c6 0x2af42c18141028a 0x126436f8551013a)) (q (w 0x4c22680630172 0xd3c0ce4023806e 0x2e436f802307aa 0xdc009844d00c6) (w 0x11342eb84968047 0x4c0b984db0932 0x176401180630172 0x46c15c81a88027)))) (q (q (q (w 0x213c3d781830fa2 0x1dd4341865d0606 0x4c2f382ab05ba 0x9442db40238c7a) (w 0x7943e840378b02 0x18f444e824f0336 0x25543ba86830026 0x71c104876d0e8a)) (q (w 0x1dbc481852117fa 0x2a642f382af0bfa 0x18f4459847f11ba 0x22cc23b80230026) (w 0x4c31e81cb11ce 0x213407687dc8047 0x48c01b843d008a 0x1daa031c013070a))) (q (q (w 0xfa4438806308a6 0x2f743ba876f0d06 0x4c43d82ad018a 0x2d32031c5630bce) (w 0x63c00f891b021e 0x195403d406b8f7a 0x55c0ac8131003a 0x326456f8615017e)) (q (w 0x1bd439f83bf06ca 0x1c34389868f0e8a 0x62455180930e2e 0x24e2908151098e) (w 0x9dc03580cf0355 0x7c405b80930f7a 0x24fc5958b0b0fba 0x21d4433838509fe))))) (q (q (q (q (w 0x158c2f3801310f6 0xefc309846480d7 0x1d1437b803b15be 0x1a0c4aa890301c2) (w 0x1dd43b7876d0ee6 0x21c4290806b0bfa 0x21ec43a847f139a 0x18c2b185e70026)) (q (w 0x8c436887310d6 0xee0d3853e8047 0x55c00e81310085 0x326456f861502b2) (w 0x1d1437a873f077e 0x1c5c38687130d1e 0x2b2a00ec52108da 0xd92021c4ff056e))) (q (q (w 0x2a8c389801d0e7e 0x17200ec521017e 0x2edc26e84cf15b2 0x38c125405d89fe) (w 0x1f4405f85e717e2 0x18e009838500ba 0x18c4431836f0fe5 0x17ec01b843d008a)) (q (w 0x1743e880bf00c6 0x18f40e588e7055e 0x8c5db84bb089a 0x18e009838509fe) (w 0x38c3de892b187d 0x12ec0e68bf105be 0x1f72035c0c5055a 0x114318884d06de)))) (q (q (q (w 0x1ac23c8037087a 0x12ec22682ad018a 0x21ec1c284ff176e 0x1ae43985e70026) (w 0x524236858b04f9 0x7c0338b4b06c2 0xe943de80bf020a 0xfcc1de8c3f070e)) (q (w 0x2edc25d844d0932 0x179c009838509fe 0x24e23f887110da 0x1ac049847f08f1) (w 0x8c031886d10e6 0x6b431e82d08047 0x8e00985f90046 0xe1424a80d10231))) (q (q (w 0x17f2031c0230026 0x14241c2806b86ae 0x18f447380630172 0x2b6a049c2af0026) (w 0xe1204ec2af01de 0x1eba05fc0130fde 0x274030803708a6 0xe1458580bf0fe6)) (q (w 0x18f403180b90a12 0x309c3f9409d8026 0x15cc2be8bf70b16 0x1dd43b686830e8a) (w 0x27446e85fd0a42 0x18c28480b9070a 0x218c15788e7113a 0x24e31e80130126)))))) (q (q (q (w 0x1814485876d0bf9 0x24c27285050fe6 0x22cc23b838f055e 0x4c1c2863d11ce) (w 0x24e03180b90a12 0x158c426893f00d5 0x1844448b8e813b 0xdc21b84530f3e)) (q (w 0xe3c05f87dd01de 0x21cc04e8b0b0ac6 0x18c05c850910d6 0x2fe00983850126) (w 0x1e3c1e3840501f5 0x1d142b986f706ca 0x1db43b989031216 0x14842b1838f0ede))) (w 0x1a7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,1491011),(2,16980123703),(4,968384433756758163),(5,119860593524869),(6,42373990448388032404462050999583383687),(7,119860593524871),(8,119860593524883),(9,2072697),(11,9298118361792853803060),(12,933438224828762001422569349125),(13,16644751446),(14,93546884545834172276678915279097506189336269165944861),(15,9798992004),(16,139102582808631),(17,126458065846393),(18,126034243265919892595023877),(19,127005875372168),(22,7241082702925541322193142832103453),(23,116561655931021),(24,2040039),(25,108312969494662),(26,16980123831),(27,15369633965),(28,1117015317564457080),(29,129757741613108),(30,1040432131049029768),(31,262474421489161483201370275844),(32,93696215411453565665189895),(33,9408875424267852431560),(34,140202162356383),(35,124824173590529663033212935),(36,110513872101511),(37,1035927981531652233),(38,9297983263149210411113),(39,106115153993800),(40,5760818392849094546946796638666783),(45,14430101705),(46,140202162593949),(49,126458267172985),(50,13490004103),(51,13490004101),(52,13490069641),(53,5172314066087832085450562180939831),(55,75264044950195159594098772),(56,117655865049152),(61,1207024624592855044),(62,13490323565),(63,140202430963895),(64,586846449257846766231025156228),(66,389300641935207681905832873525591345864708),(68,16979255381),(70,9408794350675647471721),(72,131402243891334),(73,1035937878343884865),(75,139104865665144),(76,136352394838044),(77,138552827412532),(78,5172489872916850980144962219876416),(79,31435871731111196956745766),(81,9408875425917187055816),(82,130857723101370),(83,140200686092471),(87,1823994134915096582),(90,3800358072746982653959),(91,11611185204),(92,14362288214),(93,12953460911),(95,8486533720280275615865),(99,2150190459327278751542655389589525),(100,127008962699465),(101,1873563973359304760),(102,105015642783903),(103,86321663205428),(104,14430150857),(105,62642425194495804248937926906876543030),(106,86321663090740),(107,846825948168123464490605592598),(108,1265578022724370487),(109,80273342496821),(110,116558702747783),(111,125901396811813),(112,15385147564608570695757),(114,1787965338030366724),(115,1751936542622015492),(116,1032472521277169157950679449605),(120,963886880704634934),(123,983027758704023976658424029188),(124,140200686117036),(127,77077507502624395243356359),(128,12483674284),(133,11474424317879643684914),(137,139102448681024),(138,391859901187940405),(139,9408875427566454497480),(142,1040453573606424718),(146,10330505474840029478917),(153,100066228879388),(154,389329884951174371177438964367626783047694),(155,140202296746167),(156,17114521807),(157,1148538315798208669),(158,842259452048605331),(159,999920078253432979),(161,693311105397614308346091208757),(164,1135037963283595461),(166,122060287959175),(167,9371981942711529709673),(170,140203236335809),(174,9372081023007809544297),(180,140202699489366),(183,139103120851149),(184,37782916742528135034478621),(186,544992733207715860),(187,11363757346092111814709),(188,35666521781434042225442836),(189,5172638440232623096791319073816710),(197,114362968047789),(198,1040450275138674823),(199,95118292983860),(200,15503908999),(203,107598382910851810972770309),(204,15369347237),(207,106115557072948),(208,792728653314195589),(209,15503646887),(210,11074052148),(211,15369281588),(213,103365100077108),(214,138552828133500),(215,9408979010358152233143),(217,1026915284114505781),(221,32039153918684608174850087),(222,1523889),(223,12282355879),(224,11745419399),(225,1892527),(226,12282290311),(227,13134568225872584286281),(228,15503515783),(231,1135043460841766965),(232,64684910916306936429092918),(234,11812503688),(236,11879637129),(237,9298010295745312423989),(238,96768164659336),(239,11812520100),(240,999917878961758355),(241,103916399468596),(243,11363757335096324431892),(244,9408708775685859213364),(247,1135012671898484789),(249,1135037413527748797),(250,1071976571437711533),(252,71939609054679745908105224),(253,106115557154868),(254,106115691372716),(256,93089501971847110858252333),(257,13134550210374361554989),(258,15369609409),(259,270246217768943636),(261,1117010369560412188),(262,6247229765882061451791679296471046),(263,8486403079601895841820),(264,103916131106980),(267,50176177573767325092659228),(269,626466576804554229272777720009),(271,901323111316264702221071253524),(272,8707732500884695056524),(273,1769950940997263366),(275,12953370760),(276,37780998137011687167016968),(277,16913473660),(278,105557411479580),(281,103914923008052),(282,36573843294903426936463377),(285,36875853451928594498764819),(287,17114652891),(289,170158299319653759751572497932286956052500),(291,186922815889437),(293,140202162593942),(294,20771378191899166632367094494142898196),(296,1450157),(297,5030569958794250449894415698690113),(298,11437526291494960676886),(299,12953460881),(300,1581233),(301,1450129),(307,116556286443604),(308,1144052860461187137),(309,8322482228),(310,105565330546741),(312,14429905031),(316,4611938249146934468616),(317,1148554259320471654),(319,103915527053364),(321,103363288014900),(322,1387141674270367764),(323,1116978477548609557),(325,8322211925),(326,100066162040855),(327,126456051982423),(329,968361341596360756),(333,11400619298046351941663),(334,19647332212729983858352148),(336,11437526295343385714710),(338,933483862479563845810486968375),(346,117111747322004),(348,11363577191111229612061),(349,64078824386722480240631830),(350,16711688264),(351,38386863175029333871206422),(352,12684845207),(353,69521425950597087592112275),(356,549947482372259778042607226537179384807430),(358,106115086336028),(360,1117010369560707136),(368,38365811920806453636391324482660539411576364630033),(369,1148544363179597958),(370,8486475169635620995239),(371,106115557081140),(372,999920078253678749),(373,391859901187940381),(376,586815014419263926450411569160),(377,11363757330148387864605),(378,2039932),(380,841831266642862133021270769670),(381,2213861519564692701204),(382,1148557005885464733),(383,126033911278573611454472212),(384,1144052856032010294),(385,1134975281522974741),(386,1139528916715225264),(388,10330505474840029536273),(389,1035937873579024485),(392,8486475169636828758150),(393,26297272838396777708576806),(395,1035953272043544681),(397,1896090763427758100),(400,11363757331797856657428),(402,36573843245363831035568166),(403,1035945576267456614),(404,120960776331471),(408,107599010100150317097590829),(410,129756265242800),(411,93394131737687874129592340),(412,3800484190580992712726),(414,88556251396616849887117316),(415,15237474523479968129046),(417,76773910835518201797124254),(419,15503769783),(421,2072628),(422,84633957822823562935001108),(425,4464580486931893444637),(426,4464580480334823677969),(427,933483862479563845810688294967),(428,628943061604271189872566714500),(429,96768634437684),(430,9408875411620716658740),(431,9298194958170220077161),(437,17114652887),(438,995412629463236672),(440,12618036868861838114889),(443,1144052858180239481),(444,2150190460839210870385625299820553),(446,1031444175731146949),(448,968380035039068307),(449,954875284611965060),(450,139654889734265),(456,981903479513055367),(457,117659959279639),(461,109964115378204),(462,544758907139062834766384636038),(463,391846156621488148),(464,10330559527381608341521),(469,2393557084698699248605933741490198),(470,127008022913159),(472,1035941177416278150),(473,8458391268877382425687335111237685),(474,1035945575865442438),(477,17114652855),(478,68916926151808524284928198),(486,6715317473097865142326),(493,9150553440594976292984),(495,9150454324015550668885),(497,123315119551120690450546719),(500,1032479775496354295908254810165),(502,9150490364358582894712),(504,16980222140),(505,140204645843151),(509,37783433354946641343717405),(511,2039860),(512,841862098273161452778913701970),(515,130567973429475023482552332),(516,1460496919194958493049315842375684),(517,15973589168),(518,140202430939295),(520,69824827531329),(521,1135037413527888044),(522,138554371768461),(526,20937876489859058136833828507609120776),(528,1744948),(530,1144000075715485717),(531,130568047225458517709733902),(533,1144044063160721584),(536,127243796441494256620445766),(537,1787969188669833225),(542,140202162446508),(551,972888033585143944),(562,841831266642862133021472489478),(571,9298194951023394496617),(573,4353710854812477866004),(575,1876020),(579,309521886043722871594081992733),(596,37782141979262745380798493),(597,1117014217448464504),(600,140202632118431),(601,124826092304153396034289690),(644,126458199482487),(645,584371778990724007074964283556),(646,112713432309933),(659,1540295949854367775),(668,124824800923965350285336598),(678,886400735498763035596462563366),(679,93694961046367352297766943),(680,139102919524567),(685,140203236311206),(697,8376892688969767052955846305038345),(701,1396185707164639263),(702,13208364209366677250121),(708,1135037413527748780),(710,314470321470415540720478142508),(713,1648378493358686254),(714,17114710175),(722,1144045712428351662),(725,96768164405305),(736,999917878961954963),(765,9298194966416557285481),(770,1540282755446259743),(802,1751936540138848260),(803,4685725226540479012872),(805,1139547059529613432),(806,228702176837640),(807,11437512786193771020319),(808,1823994134176776196),(811,1148554259388268664),(814,3547445),(817,21763099804354644795244548),(821,2213861519563753160712),(824,14352044320389790793794),(827,11437512784544570728467),(830,3449113),(832,3514649),(833,3547417),(835,4464580488031270854685),(836,3416349),(838,139104864895060),(839,3547421),(842,3514655),(843,3547423),(846,3252517),(850,544758906954063905494806224916),(852,14942340130748496445506),(853,1783483730447679532),(855,1819512527466643500),(858,4353814443101599997983),(870,3547447),(872,3350841),(875,1144050653183541313),(880,136350113136656),(885,11363757365882650009629),(887,1040450275608289415),(890,3481929),(894,14610298737421724516418),(895,3219821),(896,38386604889070060102393887),(900,118209782268051),(904,31133049971391630970118164),(906,3514709),(927,3481957),(930,3383655),(931,15348154995619142377510),(933,3481959),(940,4464643547771902861334),(945,15237560108916392214578),(947,419245489656327940694835022079388746301444),(948,1117012568181407864),(956,14905446628856175190060),(959,3121473),(961,108202919607636519910301769),(964,3383679),(976,136349978918942),(979,3837386685925720252423),(986,124825649627337670324174870),(998,31435023117832312022286344),(1007,140201625723056),(1015,17114259615),(1024,1116998269227999352),(1025,1693419987324559413),(1031,136354877857879),(1037,1540295950055694355),(1051,122407650373614628820762655),(1058,15384967400829850452021),(1064,9371972920119111884869),(1076,9371972920119112179817),(1087,35893374842817547650710225214138138644),(1093,122060220833990),(1098,140202498285722),(1105,140202498261199),(1111,881501563393400308432514744324),(1119,126034243319974085320441909),(1126,11812053073),(1136,4464643547772104114184),(1152,1135037963283333292),(1153,3416421),(1154,3468379737511642185736),(1157,3383639),(1158,3383607),(1162,3416445),(1168,28412966764659378592333844),(1170,11437373174605322559519),(1171,31133234447846165530722324),(1175,1387154319325175837),(1178,138546787123230),(1179,108203214782563847118823494),(1181,136350113136704),(1182,136347495432222),(1184,1035942826683719814),(1187,11437512786193771044895),(1189,2535563671855448907461402672087084),(1190,16980222128),(1193,140200014766230),(1194,3416405),(1197,1135043454063018049),(1200,140203236335792),(1206,16979525716),(1208,1148557006959206557),(1212,109959216431156),(1214,968384434159108228),(1217,139654620700759),(1219,3416373),(1221,139101979771037),(1225,1121515616441270326),(1227,140200551833772),(1231,11400358069474808725516),(1234,1144045712428294318),(1243,4464382312055480434708),(1245,11363464596172743024676),(1246,1148539962448511135),(1247,12581147876616525348872),(1252,3514711),(1254,8412616123095850721344),(1256,15973613741),(1257,38386604821516065691836447),(1261,4685864838129934131229),(1265,140200014872726),(1272,15503270023),(1273,1117002668415320073),(1274,267426484283635815526437519368),(1278,572003885611655199),(1279,900806792731754519),(1280,136347764326487),(1282,3210116313280453992468),(1284,1148538865755807952),(1285,963836846482661433),(1288,3394583760614619004948),(1289,3394583760612337287176),(1290,122060556378313),(1292,12618144960200697258015),(1293,93694961046367352297668639),(1294,1117014217918627960),(1295,12101951365465422479368),(1296,1261055728177897492),(1297,28412966877251568501432351),(1298,57430728403952156759744585),(1300,2040009),(1303,106115154411686),(1307,2150128559605231334346751075393563),(1308,3394583752915755892744),(1312,9150553435095270719608),(1313,17114521790),(1315,14430027926),(1316,35666780080896418227863572),(1320,841868142865338988141386137620),(1321,13356163207),(1322,139649050722388),(1332,122060220833942),(1336,1135023662853726292),(1338,8486403093895547002934),(1340,17114259631),(1342,108203214782563847118823462),(1345,140202632290476),(1347,13208332683068834390054),(1352,28412966764659378592407572),(1355,9298185943824139755625),(1356,9298185943824139460677),(1357,122060086550729),(1361,12544240884268099248157),(1362,1265562078530797588),(1363,3394583752918037594120),(1364,126033652947595385855451156),(1366,1035941177416278183),(1369,17114652862),(1370,869299739899117598),(1371,1261054628666269715),(1372,27808430076882968555806740),(1374,981897982156210240),(1377,93696104730989123407855647),(1378,3137817),(1380,4612231013361632321565),(1382,112713432170669),(1383,17114652894),(1384,140202632290487),(1385,9298127387684947132540),(1388,981902929958609095),(1389,4464643547772104130568),(1390,140203236393136),(1391,13134568226422474448964),(1407,869298094457880751),(1408,11437512784544503603231),(1409,74961592143371465166717048),(1410,1148544912935469256),(1413,140202632208556),(1424,140202632143007),(1427,2398328961400494612488),(1429,140202162446495),(1445,118760746287240),(1446,140202162569366),(1450,3456759802610970293229149224924313600726810628),(1476,2040021),(1478,38387748618744871929503764),(1480,15839338672),(1482,2040023),(1484,3088695),(1485,3394583752918037610516),(1492,71637267500358471861739718),(1494,140202632265903),(1499,122060556394697),(1502,140203705950380),(1507,72241804197143180798927044),(1512,17114456254),(1513,1135026966690889852),(1514,93090424349583742737989661),(1516,15680200877151237996552),(1518,1693419988264484917),(1522,1261048031596429329),(1523,15237433991081979478071),(1531,1261055728177897480),(1544,139653412757623),(1546,116558701961237),(1547,51177306242105847413077436796690907142),(1552,1396163717401862197),(1565,140203236188319),(1567,995408780232728640),(1569,125907236135076),(1584,106115154411670),(1586,138551351042169),(1589,139103590449316),(1599,140201222865071),(1601,12952256540),(1610,122060556402769),(1611,9408974511706864222412),(1625,4464580488032076161044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c40698bdd0841 0x219c0118c65017e 0x21ec04e82810ac6 0x1424049886b10e6) (w 0x4c1c280630172 0xdf42bf803a817f 0x265c2c380a48077 0x15f4512858b0666)) (q (w 0x1db45ee803b10e2 0x112c38e890b0e96 0x13e43ee8abd0c0a 0x2fc27285050a06) (w 0x21cc1c78563013a 0x4c1c2809310d6 0x18c28480b90046 0x132c1f98bd28077))) (q (q (w 0x18f41c28a151536 0x8c009803b0bba 0xad40568cb28127 0x140c27c87f317a6) (w 0x18f41af80930a0a 0xec03180b9070a 0xdb2049c0130046 0x17741c28a1507e6)) (q (w 0x24c01180130076 0x127c1c8817a813b 0x13e455e83730bba 0xec049809d0a06) (w 0x4c1c2802300c6 0x4c1c28acf0047 0x140c27f8b048077 0x4c1c280230076)))) (q (q (q (w 0x5c14e87d08077 0xad40c680ad073a 0x6b45e9849f09aa 0xc1c27f850310c6) (w 0x8f4559862d177a 0xec226896113a2 0x8c2cb823f0c7a 0x155200bc013070a)) (q (w 0x127c0a483d903b2 0x18b427f82d10bba 0x5c01d844d12c2 0x17e41c280230b2e) (w 0x5d449a40178026 0x4c46188630606 0xbe2011c017068a 0xee06282850c2e))) (q (q (w 0x18e4018b991601 0x222a049c613038d 0x27627f849501fe 0x29615382a50bf9) (w 0x222c319842f0085 0x8a05fc4ff092a 0x36a011c01308ee 0x36e0058011001e)) (q (w 0x21642f383e90195 0x3c2065c85510b6 0x2e4284832700d6 0x5a2035c2ad1486) (w 0x81445d8a830002 0x1ac18b8563011a 0x290c05c406b802e 0x1ae03588a50002))))) (q (q (q (q (w 0xbc55482c70441 0x17f429f876f06c2 0x32c2f381990b02 0xab442a80c510b6) (w 0xe2c00c8b548197 0x31401d81b70642 0x19dc3f687e50fd6 0x19744aa80411586)) (q (w 0x200c3ba876f0d9a 0x32c2f5825d064a 0xc1c0118003055a 0x3e404681ff065e) (w 0x18a00cc01700d6 0x22ac42987e30bce 0x3e4197808d0032 0x6600b806b060e))) (q (q (w 0x8e47386eb0f95 0xd4201dc5050fc9 0x1b2020cbad05ce 0x74c0ee80638506) (w 0x61c0c281ab01ba 0x3e419680b7033e 0x10400c801704b2 0x13fc00b801904b2)) (q (w 0xe3c2b180a48033 0xc9c0788001114a 0x6600c80b90a12 0xbcc10b4041813a) (w 0xe4c07785c90276 0x1ed43c181b501c6 0x13e4319858b0a9a 0xe3c42c820501b6)))) (q (q (q (w 0x218c429885b01a6 0x19745e880030c3e 0x17f43b687450eea 0x5c00c82ad0172) (w 0x1ae02085090026 0xd5c45986eb0735 0x1dd432e80170026 0x2340c28022811b)) (q (w 0x1dd432e80170026 0x2e428485fd00d6 0x81a011c2ad0082 0xb7c07a806b817a) (w 0xd7c53a8185041e 0x6402080b90046 0xb32011c013002e 0x1b346108ab50d0e))) (q (q (w 0x142430f85fd0eea 0xc1c15680410172 0x21c357408d802e 0x101c0b58167106e) (w 0x1e9416786150c2e 0x158c10688ad0fc6 0x22ac5f287aa810f 0x15c04a8086813b)) (q (w 0x1f8c3d2812702ce 0x2254095809d0ac6 0x261c34086950996 0x1b2c36680db06c2) (w 0x1114229853f0d8e 0xdc2c082a1086e 0x97407a82050332 0x7441af83170616)))))) (q (q (q (q (q (w 0x3e419781ff011a 0xc1568023060e 0x2e400980170032 0x108400c40238082) (w 0x2c00f40198046 0x1114005c011001e 0x96456e840b001f 0x64008c597047e)) (q (w 0x161c2d94019802e 0x8140e740238896 0x1fc1958bd10016 0x4c2fc80170032) (w 0x15e0fd80a68083 0x1d6456d80610f2d 0x13c14b80e3055a 0xcac0c381850a12))) (q (q (w 0x2fc1028317002e 0x2f4400580570082 0x5c00c832b00fe 0x57200cc0170022) (w 0xdda020c0190026 0x29c446240578026 0x18dc45940878026 0x23600c8013116a)) (q (w 0x1fd204ac0130601 0x27631b842502ea 0x1eba052c1870f61 0x23400987f3046a) (w 0x8d43d840bf854e 0x61c05f86370fea 0x5c153808d0302 0x61c3d740bf8032)))) (q (q (q (w 0x6405f80948197 0xc2406540bf8082 0x1dd434181850fa2 0x5c00982ad17ba) (w 0x10400c8c11011a 0x1f4c18480a48197 0x32c31b8017030a 0x2f743ba8683055a)) (q (w 0x64608808d0082 0x2ab41788334814b 0x32e14c8a47070e 0xa44569828303b9) (w 0x7f429080b70196 0x11fc1a888dd1532 0x104043825903f6 0x1ebc030809b11ce))) (q (q (w 0x23400980bf030e 0x108400c8017014a 0x214400e40bf814a 0x21c263847f11be) (w 0x228404680411822 0x6143e988e911e6 0x5c05281810fea 0x108400c80bf0c6e)) (q (w 0xac0ea401d814a 0x11ea015c53f0706 0x1f44076831d017a 0x5c1a28185126a) (w 0x6400988fb0bca 0x1f4405e88e08083 0x9c0c2804d00aa 0x96402088630346))))) (q (q (q (q (w 0x1794156801d002e 0x10600c801311f6 0x24340ee81b504a9 0x1bac11486b900aa) (w 0x9e2026c25d055a 0x61c3e987b100c2 0x5c04a825d030a 0x18dc156808d0032)) (q (w 0x2f433540a58082 0x1543e9819305be 0x68c113818503be 0x6400b8259014a) (w 0x10431b82ad003a 0x77c0d38a968083 0x191c5f281b501b2 0x29603082a701da))) (q (q (w 0x7ec01383ad00c5 0x61c3d780a510c6 0x23ec04d81810fe6 0x7400c808d0026) (w 0x18e020801704b2 0x21940d1835b145d 0x1ec423f886906aa 0x18dc0c087f5030e)) (q (w 0x74046825900c6 0x6600c80170082 0x218c42a8ac90f75 0x340e981de803b) (w 0x13fc541850d0432 0x167c3ef8b9102aa 0x3622682590b6a 0x6b41c980010575)))) (q (q (q (w 0x15d400e800d0172 0x4c12c804f1722 0x6040c28019076e 0x13e450a4001802e) (w 0x2f1c1b9800b0996 0x55412c87df0b6a 0x4068849f089a 0x1fca000c019002e)) (q (w 0x26da00ec8fb13fa 0x1fd43e980ed05be 0x21c60a801d0c6e 0x13c04a8181030a) (w 0x5c00c83b70026 0x276c3e8401d8002 0x132020c8fb0fe6 0x29543e9839304b2))) (q (q (w 0x34405c80410c6e 0x641db804f012a 0x4c00b81850302 0x600e845f0002) (w 0x6140f480dd06b9 0x442da859f05ce 0x400c844d04b2 0xd4c3e8401d802e)) (q (w 0x2540438345126a 0x641db8013009e 0x27400b8185003a 0x13c04a80870302) (w 0x61400e8019076e 0x11fc2fd4041802e 0x4e02080130002 0x69c0ef823705c9))))))) (q (q (q (q (q (q (w 0x12640098637029e 0x41db804f00ae 0x113400b82590b6a 0x4e00e80410032) (w 0x4c06483a31751 0x113400b82591722 0x6400e80570932 0x4c00084208027)) (q (w 0x84c10c81d48003 0x2f44206800a8027 0x141c26981ae802f 0x4e44b882fd0016) (w 0x95c03481d48033 0x10663f82e6803b 0x1d8a026c5970b29 0x45a027c26508b2))) (q (q (w 0x15e1b5849501a2 0x14fa031c1a30ab5 0x16040cc8221005e 0xd840c98c6a805f) (w 0x22fc554827511b6 0x14fa043c987018a 0x9442c081990a16 0x2560668296811b)) (q (w 0x1a3204dc5f50d69 0x2765ca895b172a 0x29647c84ff00ad 0x2765ca88c1013a) (w 0x262c17681bd1299 0x2e62a883290ed2 0xe8405fc1830f59 0x472069c2a90197)))) (q (q (q (w 0x5f4005808f0752 0x6440c1810105d2 0x239401c85850386 0xb1c2b083f10c3a) (w 0x34c33d80870766 0x22c42eb88db06ce 0x12ec15480b90932 0x2e544ad8b95013a)) (q (w 0x64c1b08c42811f 0xfa4335884511b6 0x6421e88f705aa 0xdac472809b10c2) (w 0x1eb44f983a10cf6 0xaa402e81831162 0x23e40be87f1018a 0x665ca809d011e))) (q (q (w 0x9a40c4825b1299 0xd1427f85010072 0x1544194800a811f 0x15c36b409d82de) (w 0x27447b84c71182 0x2e5400c808f0f9e 0x1cc4cf408f8976 0x20c11280a10592)) (q (w 0x94a039c2d302da 0x13cc1a480730256 0x15434886dd062a 0xe843d6825b08a6) (w 0x106402c8ab70ca2 0x4a402f80e50dfa 0x23dc043867b0246 0x226415480bd05a6))))) (q (q (q (q (w 0x3943c9863f11d6 0x1eb402f817f0fe2 0x236c09183a10252 0x23dc04385d70cf6) (w 0x22c425f84c5098e 0x23c24a84991182 0x2f415482d31132 0x665ca80190f9e)) (q (w 0x112c005823f0145 0x2e50488a3089a 0x1ce09483e90cf5 0x9ba041c0bb15fd) (w 0x1b1c1d5898702a6 0x17c42bd80ed063a 0x278a043c0bd04ba 0xd4430408f9482))) (q (q (w 0xc8c1a84005800a 0x2a40a382c10222 0x1da4534814d0972 0x60428f83290896) (w 0x1f3c26388c1092a 0x96400288f70976 0xd60c2801910f2 0x6ea04ec01910f2)) (q (w 0x29f449b862b063e 0x97c3a287890b1a 0x4a413c81950cf2 0xb7c05e86010cd6) (w 0x240c19840a38bda 0x2ee159867b0b1a 0x3661888a530921 0x226447580870145)))) (q (q (q (w 0x1fc426083f909ca 0x1f3c0c389f30a02 0x23e41db800511ee 0x81446d88e50ac2) (w 0x6443c809d0072 0x76c05d81208147 0x7f4630835101c6 0x14841fc858b0046)) (q (w 0x6d418382948047 0x1d143c48a7d0c56 0x8c09085ed0cf2 0x218406c80e30c02) (w 0x23942b080a3053e 0x139447c82591132 0x2f401c820511b6 0x61c4f9809d0982))) (q (q (w 0x1f3c26388c1092a 0x6443c800511ee 0x68c5174023876e 0x218414f80868147) (w 0x8c2db85870146 0x6443c82590f9e 0x14043f884e511f2 0x61404e80390896)) (q (w 0xd2011c01910f2 0x6443c802309fe 0x3441ef88c08047 0x22c201ac00511ee) (w 0x6443c80350046 0x19c0d04019972a 0x24342bd893c8047 0x23dc12e82f30d72)))))) (q (q (q (q (q (w 0xd614f8879000a 0x2304551821f066d 0x2a0c02b86ff03fe 0x23e432184ff0f22) (w 0xbcc3608715006a 0x23dc00c80bd05be 0xa7c12e8879000a 0xd645888790132)) (q (w 0x325202bc1a30b55 0x14bc19a83c3143a 0x9d430d85750a66 0x19fc4c389150dea) (w 0x177408f88db0cf6 0x29a444580e3070e 0x2f445882590032 0x23dc0c287cf05be))) (q (q (w 0x61c4f98495000a 0x10e4213408790f2 0x28dc3b3809d871a 0x189418f816500ee) (w 0x94170815702b2 0x1a0c33e8689130e 0xb7c05e811f0cf6 0x38c0c58c608147)) (q (w 0x17741fc88db0146 0x21c27280390a2e 0x61c3f887ad13e6 0x226447580190302) (w 0x6143e788b104b2 0x23dc300803510c2 0xc22043c879000a 0x21c46082ff0cf6)))) (q (q (q (w 0xb7c05e88b10032 0x1447b81850f9e 0x21e43c81870f5a 0x1d1404286230a8d) (w 0x1e1c3be83070d2e 0x7cc30d81ff06a2 0xf9c19a85750826 0x17b429085610a3e)) (q (w 0x236c47289410762 0xe1c00a85dd00ae 0x222c0a68b0301c6 0x22c444c88eb14d2) (w 0x61c3d681850f9e 0x1447b860104b2 0x21624a81810fe2 0x1abc51b809d0ca1))) (q (q (w 0xc7c0b2812d00ee 0x55c0ac86250632 0x19f4344802505c2 0x9616f867b0d06) (w 0x9c377805700d9 0x94090409d892a 0x236c04e80d901c6 0x139401c85dd07f2)) (q (w 0x23ac00c8495010a 0xb7c05e88b11132 0x1eb44f9800511ee 0x6143e78259030e) (w 0x218404381810fe2 0x186a012c879006a 0x2454139846d01be 0x19ec2e5898712aa))))) (q (q (q (q (w 0xaa01cc1211426 0x31840178581042a 0x964102803901c6 0x16fc29782728057) (w 0x164421c862b0792 0x1e407286ab0dfa 0x5840b1807500ee 0x564028861b025e)) (q (w 0x1bd43c2812102ae 0x1a0c32e868f0f12 0x1c5c38687130e2a 0xac46d8aa306ce) (w 0x6043f880251182 0x226447580190c02 0x23dc16f80bd1162 0x61c3d689f3000a))) (q (q (w 0xd443081850f9e 0xd443083db10f2 0x1804243402590f2 0x3412e829f11f2) (w 0x230400288f710c2 0x6143e7857501a2 0x21e401282591722 0x7540198b4a801b)) (q (w 0x24015c01f00ce 0x9424c800d0092 0x18e4004c87904b2 0x1fc2012c0a5001b) (w 0x11447288610136 0x18e447c836b087a 0x7bc01288c1011a 0x241a285d711ee)))) (q (q (q (w 0x1ec2b08ade805f 0x10cc01e866911ca 0x96c43082610326 0xae45ea827502b2) (w 0x1544f9805f00c2 0x2a9c32e868f0e7e 0x2a8c1b387170e26 0x2f445882a91132)) (q (w 0x9447b403385a6 0x236c01988c112da 0x2400c87cf005e 0x136400586d6804b) (w 0x32a017c009092a 0x31417f80338cf6 0x23dc16a802f1182 0x2415480190bae))) (q (q (w 0x34a01ac0251162 0x23040628367154a 0x6600480190bb2 0xbc46088bf0065) (w 0x236c00c88f705aa 0x241548025006a 0x2b6418240199162 0x9624c8551129a)) (q (w 0x624280821b176d 0x11342eb802504b6 0x12640688009068a 0x17d414d40258032) (w 0x11443087f103ce 0x3447c8037087a 0x113447b80c911ca 0x34446080c5004a)))))))) (q (q (q (q (q (q (q (w 0x256a006c0190012 0xaa017c009004a 0x26f40f0803384a2 0x24344a387f11642) (w 0x21840f385f50d72 0xdac47284ff11ee 0x23e400583bd074a 0x113424c800d005e)) (q (w 0x34446080c5004a 0xca012c0190012 0xe94012843d0b82 0x23e427f800b077a) (w 0x1264226800d005e 0x2e2006c01901a2 0x3400c849909be 0x3402e88f912b6))) (q (q (w 0x11b2004c0190012 0xbfc326400d937e 0x113a00cc0c505a6 0x2e54004402580d2) (w 0x77c02581d48013 0xce4f98120805f 0xd60048a01119d 0xbec33c85cb067d)) (q (w 0xb541548345069a 0xe600488cf01de 0x1aa01ec009012d 0x3bc04c804b85be) (w 0x1447b893b0fe2 0x1ae00488cf10f2 0x35c47c84e515a1 0xcc33c890b1432)))) (q (q (q (w 0x6140c387cf017a 0x3bc472806b10c2 0x24467893b0fe2 0x4d203ac8791162) (w 0x1d6c2c981eb045e 0x206c31580f70d0a 0x27243c681250a4e 0x1b2c36686790d2a)) (q (w 0xc742bd838917ce 0x3bc14f89d30096 0x1b203bc4f10c02 0x61c0ef802913e2) (w 0x1dc43081a3004e 0x150400888f91306 0x24467825900ea 0x1447b893b0fe2))) (q (q (w 0xfea013c8b110f2 0x2b14315402988aa 0xd4402a83070242 0xdcc2c481f30026) (w 0x23042ee849f178e 0x3bc30084f10052 0x233c407800511ee 0x162c5c885750012)) (q (w 0x964013844d0b6a 0x21e40c287cf017a 0xf3a03ac93b0fe2 0x8742078a830a2a) (w 0x1f7c05383b50ed2 0x2e4403a88f900fe 0x21e400482590092 0x1ac4308027089a))))) (q (q (q (q (w 0x77c10c81b28093 0x23040d180570bba 0xb7c01488611242 0x180407780bd0096) (w 0x23e4278800511ee 0x233c49d87f102aa 0x9645c885750012 0x26443c80270092)) (q (w 0xb7c490402790f2 0x236a024c0ef017a 0x112c2c580370afa 0xcec47280170c66) (w 0x18e447c804d1616 0x139445886790e8a 0x1f3c05e839f10c2 0xd416a8009119e))) (q (q (w 0xc243704017804e 0x1f3c45882a9002e 0x9ec47c4017804e 0x5c3f886390072) (w 0xd445887cf017a 0xd200bc4e5004e 0xe647c80270c72 0x287a025c17d002d)) (q (w 0x16040cc853f086e 0xe3c20e88db006e 0x7d42ad404d9132 0x23940d18597047e) (w 0x21845858251009a 0x19fc48686f5124a 0x3bc4588bf70cf2 0x9c154863911f2)))) (q (q (q (w 0x13601a8009119e 0x1fc4026818313e5 0x5e27280170096 0xdc44728c3b0dad) (w 0x19e44c3890b125e 0x4a43f888610cf6 0x1f3c05e8049073e 0x2445882a9119e)) (q (w 0x5c013803505aa 0x18c430404b82fa 0xe3c48688e5124a 0x241447c8679070e) (w 0x1fc4077863917ee 0x22c415488cf0096 0x5c01380350012 0x1240bf87f08097))) (q (q (w 0x2415488cf0f9e 0x27cc00b8027006a 0x12c4f981830096 0x192c26b8a14802f) (w 0x5c272895b0097 0x12a026c009004e 0x15e27280170012 0x177450a83f31439)) (q (w 0x19ec4aa82471182 0xaa400488cf0252 0x18e05e8017004e 0x2c2c12880131721) (w 0x18c03ac05500d7 0x24467839f10c2 0x2f401382d3002e 0x13447c805700c7)))))) (q (q (q (q (q (w 0x23da02bc4e50f9e 0xfb2025c4e50096 0x19c2558769027e 0xdc12883f3159a) (w 0x2184585844d00d6 0x181c27288cf073e 0x5c02b804b05aa 0x13447c80270012)) (q (w 0x12e26c8a14806f 0x12c46080c5006d 0xde00b84e500ae 0x1fc401c850500c5) (w 0xaa400488cf0092 0x23dc01387cf006e 0x2a443f8403d807a 0xaa400488cf02fa))) (q (q (w 0xd416a803d006e 0x195c0254027804e 0x3144608039056a 0x5c01e8027015a) (w 0x23dc0028878802f 0xd65c48112804f 0x12a201bc2f5002d 0x173c468403984da)) (q (w 0x254c081801e807b 0xf12024c9530212 0x2e2400b404b8ae6 0x15e00488b7009b) (w 0x131c03088cd0019 0xd9c2b082df049a 0x61c46387c70f52 0xaf412c85d1030a)))) (q (q (q (w 0xf401888c910de 0x5c02b80c50012 0x2401e863900c7 0x1a040a14077802e) (w 0x5dc04d86c10fce 0x18c15480311192 0x5c0048057007a 0x278c00985b680f7)) (q (w 0x1ea4071845304b6 0x19ec02a80610246 0x174446383e900e6 0x1dc469807b10ae) (w 0xaa406280311192 0x2401e805700c6 0x28a44534013802e 0x4e00480170026))) (q (q (w 0xd600b80350455 0x1ba01ec2df1905 0xb7c1cf40578ba2 0x21540c28c150f8a) (w 0x17fc51484a100ae 0x15e00b80130012 0xd402b8b8910d9 0xf41cf4035802e)) (q (w 0x314145829f0e02 0xafc0c283cc807b 0x6043ed828d09e2 0xf6009803d0516) (w 0xd9c2b0806113e9 0x1f243cb838f0a42 0x10ac2ba80290f96 0xf40c285d1030e))))) (q (q (q (q (w 0xa2c018861f0c02 0x5c15e82590026 0xe7c493885a8053 0x31414582df098e) (w 0xd44183847a807b 0xb34062839f058e 0xa3c0c0828d007a 0x184178403d8062)) (q (w 0x10ac1c785210ac2 0x23a446f88510f62 0xf42e88187026e 0x17fc12c83b70052) (w 0x4c00b8031057a 0x974254822c8053 0x9b4009828b109a 0x15e0628710807b))) (q (q (w 0x17441f98c3f0d49 0x15c43584a5089a 0x1ef401e870110fa 0x2134136825d0952) (w 0x4c062828b0112 0xa400b803110e6 0x15cc5ec403d806a 0x15843868713071e)) (q (w 0x2734528886b0a42 0xa042e88a2910e2 0xa44338873007a 0x31422a80170062) (w 0x912014c013006a 0x2f9460b8a87036e 0x19e435c874b0692 0x308429c86c90db6)))) (q (q (q (w 0x2d41c780f50ef2 0x8201ac2a904ba 0x8041a440218012 0xf629c86db0d72) (w 0xc1c187803b0c61 0x19443598035007a 0x81c06080b10446 0x3d412e82a9016a)) (q (w 0x23141c788bd05aa 0x8ac02688bb0c72 0xc400180290042 0xb8a010c013002e) (w 0x8f41eb81dd00a6 0x2fdc1a4819300aa 0x261c34086db1376 0xc3c36386cb121a))) (q (q (w 0x30540be87e50c9e 0x2431c8207118a 0x974018828f0552 0xa416a801301ea) (w 0x22942268017094a 0x860108037009a 0x86010804d10a9 0x17442e984a500dd)) (q (w 0x5c00480210bfe 0xa420880128043 0x158442c40358042 0x1724386808d0ae6) (w 0xe412381ef0032 0xaa41a28151098e 0xc145808908be 0x2c844de8133076e))))))) (q (q (q (q (q (q (w 0xe3c0bc83930a0a 0x31422a82a90012 0xa3c08a886510b6 0x4c01480210062) (w 0x5c2004c017006a 0x12c43dd825100fa 0x21fa00cc50502fa 0x264c2268019051a)) (q (w 0x1154154800910a6 0x219414582d5018a 0xa40108017022a 0xfa004c0350026) (w 0x13a413084c301d2 0xbec50881790cf6 0x237a00cca211446 0xa2c45088e90486))) (q (q (w 0x22fc33d4037818a 0xaa43f588d51442 0xe614582d5018a 0x1fa40da83e90e8d) (w 0xa2c07180ef0532 0xec2f981788077 0xdc3f78039071e 0x31422a82a90062)) (q (w 0x27fc00c40378502 0x22d42f987ef0fc6 0xdc45588ad1152 0xaa401880351452) (w 0xa2c16a80c508aa 0x174401480130042 0x44a004c0170012 0x400440138112)))) (q (q (q (w 0x3e225800e8013 0xd0200bc2590b69 0x1c2409e8297037e 0x86004847e8033) (w 0x1082014c2a310c1 0x446040358012 0xe6004818e806f 0x6aa01dc009033d)) (q (w 0x24158403d8012 0x14e00483fe809b 0x78a02bc0090695 0x2411940638012) (w 0x1ce004826a80df 0x9fa03bc00912f1 0x24141407b8012 0x1fe004829280fb))) (q (q (w 0x33a042c009115d 0x2406a40878012 0x23600481a48113 0x10204bc009016d) (w 0x240fd40418012 0x226044801e8013 0x2661518b270fe1 0x6dc063894b1421)) (q (w 0x49c20483488137 0x30c05986810db6 0x2ae406386cb121a 0x183430586030512) (w 0x6e418782a30b8a 0x28e18787a0813b 0x5c017823703bd 0x2e54460402f84b2))))) (q (q (q (q (w 0x26c1ca8a04814b 0x3d422a828b018e 0x2b600088788137 0xa5c00f80390199) (w 0xe6138810d00fe 0x1fe03281c1044d 0x25c0468381003d 0x72411340b184e2)) (q (w 0x21c04440b380ca 0x1fc1ac83d2810f 0x1c03283a50166 0x20203fc02104b2) (w 0x1fc2db808d0122 0x1a4228801d0b6a 0x80c122401d84b2 0x22600088da8103))) (q (q (w 0x84000805311b5 0x5e22680168167 0xf201dc03b0685 0x7c0de808d00c6) (w 0x62031c0870056 0x18e0438063020e 0x18a05ac3a3068d 0x18e24c82710c3e)) (q (w 0xb8205bc00100e5 0xe8c27288e50862 0x2ea45db83f9070e 0x162c3d684130b12) (w 0x5c00e803b1722 0x17c4303861f04b2 0x126447582810006 0x6143e784c7089a)))) (q (q (q (w 0x1fc418e80d11182 0x2da05cc0210302 0x38423240bb8c72 0xd9c55340bd92aa) (w 0x290400c801e8183 0x200200cc271010e 0x30e00080b7030a 0x2400b80830b49)) (q (w 0x5e05a861f00b6 0x30202dc63910f2 0x1f3c4608287098e 0x61c4f980350107) (w 0x22c431c8879016b 0xc6c170405b80b6 0xfe420784e51696 0xa1c26387ad0a3e))) (q (q (w 0x230400e84130b12 0x34424c844d1722 0x226447586070c3e 0x8412c87cf0fe2) (w 0x7405a88b0803b 0x3b430f82590076 0x218431c8879063a 0x200200ec05b0fe2)) (q (w 0x4061801d0302 0x765ca80b3016e 0x740008053119d 0x16e1578072803b) (w 0x61402d805710f5 0x16e0c280ad0c72 0x1c5c34181870065 0x131c05c88b11546)))))) (q (q (q (q (q (w 0x23dc01a80a5050e 0xa8c0768879000a 0x1fc402d87cf10c2 0x2b640080728067) (w 0x1aa409884570965 0x10ec21c870d07c6 0xa1c263800d08da 0x1b443d689f306ce)) (q (w 0x61c03b80a50d9e 0xd1401a8017009a 0xa040398601015a 0x22643f887cf0066) (w 0x2cc02d800111d6 0x4056400d803a 0x1c2006c00d0302 0x34019c8cf1416))) (q (q (w 0x842006c053003a 0x158401e88e50346 0x6404388b1011a 0x218401c827100c6) (w 0x187c0c288790546 0xd4403780aa8033 0xbc0fb82390296 0xfac1d189a50912)) (q (w 0x104c2c48ba9176e 0x113403f802b1722 0xec48080d10932 0xe601082590c3e) (w 0xa1c26383671471 0xd401dc7cf1182 0xe4458818713e6 0x3b443c800511ee)))) (q (q (q (w 0x643f888610546 0x75403e806c800b 0x2c40048017030e 0x1413880ad04b2) (w 0x12640f0802a800b 0x239412885611162 0x43414c81a3012a 0x21e4151886104e2)) (q (w 0x400285010302 0x2e54006801d0166 0x23242b088a6800b 0x1401980311452) (w 0x1600e80b3001a 0x2e32006c2af0051 0x23043f88287098e 0x6140c0820b0002))) (q (q (w 0xd400982d1035a 0x2ec00285ef08ea 0x84044400580a6 0x402b88f68027) (w 0x6606888ce802f 0x4467805d11f1 0x1054050401d800a 0x96c0a485b70122)) (q (w 0x11340c48069004a 0x74c01140258042 0x114590897d04a2 0xef41d2802503c2) (w 0x126427f844d0016 0xd1400c801d0042 0x23e400b86070a82 0x2e0028001119e))))) (q (q (q (q (w 0x1254021802107e5 0x2c00b86070a82 0x1400088f9119e 0x240c04980bc8033) (w 0x1f3433d81b90872 0x15840308be5164e 0x4c05f80ed06ce 0x5c430800d11d6)) (q (w 0x6401b800b1162 0x7600087a10002 0x2e6c04280e70d31 0xa1c01684c700be) (w 0xd9c00e87cf0106 0x22c42b08019006e 0x447588610016 0x5c2908003001a))) (q (q (w 0xd401b400b8026 0xc4c11d83788033 0xc3c0af88eb0132 0x150c0cb803e803b) (w 0x1b7429c804f1206 0x148412083490db6 0x98c085854e8047 0x7401180258136)) (q (w 0x12f430584c30c26 0x115407a85210c2e 0x150440788eb061e 0xe1c4aa8400803b) (w 0x26418986c700aa 0xc3c0af84551436 0xb2c16b809a8047 0x186c3bf83488053)))) (q (q (q (w 0xa401285790482 0x148400e8023013a 0xc3c22a83b701ea 0x3401a8037089a) (w 0x150440788eb10c2 0x40018013002e 0xbac3e780bf0016 0x21840058035006e)) (q (w 0xbac3e787a10002 0x44308035006e 0x1adc040401d8016 0x1f3c16c80af0692) (w 0x2f9409187ad0306 0x14e436d86790e72 0x5c2908003061e 0x27c0db80f50f4e))) (q (q (w 0x1584005800d071e 0x2184009801d1162 0x18420e40238002 0x8c3f886e1000a) (w 0x3407a801d1162 0x5c005800110c2 0x23a001c0030026 0x1447c8097011a)) (q (w 0x21c03d803c8017 0x94419a82c28027 0x9342ba84ff169a 0x278c12588b10ac2) (w 0xa1c46d8a41003e 0x2c00987cf05b2 0x6c02b88f704e2 0x23e401a803714f2))))))))) (q (q (q (q (q (w 0x142a080030002 0x13fc03540178042 0x23e400b801b00ce 0x7600280030002) (w 0xe2c0758059008d 0x1aac33886450116 0x4b409786990d3a 0x1cfc0288157010a)) (q (w 0x1c3438985770d1e 0xd9c551824d0e2e 0x7fc00e88b10ac2 0x23ac14c89e3036a) (w 0x1fc446d85211132 0x131c16c82871656 0x9c400580130f9e 0x29e400d805711ee))) (q (q (w 0x447c8035006e 0x1400b80150006 0xcf404240238042 0x164347873f02ae) (w 0x2a8c01d87170e26 0x74458856106ce 0x5c00a802301c6 0x1f3c14382d9098e)) (q (w 0x15c47b800b0026 0x6c59582710fe2 0xdc53c85211132 0x236c00188f9006a) (w 0x2e01080050002 0xa6404b81c50025 0x77200bca7913c6 0xccc4cb8097037a)))) (q (q (q (w 0x22c40e28065052a 0xdc46d800b0672 0x400188f9006a 0x40200dc021000a) (w 0x2a404b8997058a 0x5c00d801f0026 0x1fc40778a7900f6 0x400188f90092)) (q (w 0x1d200bc0050016 0x131c5248a1309ca 0x22c400b87cf050e 0x1243f880ef0672) (w 0x1154145880f11b6 0x447c8035006e 0x1400585410006 0x1e433140178042))) (q (q (w 0x284c240803f072e 0x23ac0778051025a 0x11542a0880f1132 0x5640ab870d1216) (w 0x131c12387170d1e 0x6e143828b0f9e 0x38c52484e500d5 0x19c00d87f112a6)) (q (w 0xa1c00a880f076e 0x1f3c14584c705b2 0x5c003808d0026 0x23e401a803714f2) (w 0x2c2a080030002 0xd9c0254015800a 0x544588561071e 0x91c38687130dea))))) (q (q (q (w 0x1c04680130f9e 0xd401b800b002e 0x236c47c852114f2 0xc14080011132) (w 0x325a001c021000a 0x165c11f800f0816 0xdac47240078042 0x446788f90006)) (q (w 0x14545a5400b800a 0x7e4567805513e6 0x1c051814904b6 0x1f3c2cb823f001e) (w 0x99c325800d05d6 0x23940058475006a 0xc00088f910c2 0x2392003c0050042))) (q (q (w 0x1c00088f90776 0xe02980050006 0x16002800111f1 0xbc1a8809701f1) (w 0x4412c844d0082 0x14001800110f2 0x22c44f9803a800f 0x236c49e80ed000e)) (q (w 0x6140c3802710c2 0x117c000800310f2 0x29a003c0210032 0x443c80070012) (w 0x298003000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3993,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u57 Z3106 57)⟩,⟨⟨(R Z298 u69 69),Z4080,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1341,(R Z2194 u44 44),Z3437⟩,⟨Z538,Z1549,(R u112 Z2415 112),Z3668⟩,⟨(R u112 (R u80 Z813 80) 112),Z1759,(R u120 Z2792 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u37 Z1969 37),(R u64 Z3214 64)⟩,⟨⟨Z402,Z4101,Z402,Z402⟩,Z1398,(R u112 Z2261 112),Z3498⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1575,(R u57 Z2490 57),Z3724⟩,⟨Z921,Z1798,Z2849,Z3904⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,(R u112 Z2042 112),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨(R u12 Z473 12),Z4121,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u85 Z1481 85),Z2339,Z3569⟩,⟨Z654,Z1603,Z2594,Z3782⟩,⟨Z968,(R Z1840 u44 44),(R u57 Z2923 57),Z3948⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4062,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u57 Z1245 57),Z2122,Z3341⟩,⟨⟨(R Z511 u76 76),Z4148,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1520,Z2375,Z3618⟩,⟨Z736,Z1712,Z2650,Z3830⟩,⟨(R Z1038 u116 116),(R u37 Z1878 37),(R u122 (R u121 Z2982 121) 122),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u101 Z1932 101),(R u64 Z3160 64)⟩,⟨⟨Z309,Z4084,Z309,Z309⟩,Z1364,Z2214,Z3452⟩,⟨Z555,Z1554,Z2421,Z3689⟩,⟨(R u80 (R Z824 u76 76) 80),Z1770,Z2804,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4029 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u101 Z1985 101),Z3231⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u12 Z1406 12),Z2276,Z3517⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z1585,Z2548,Z3746⟩,⟨Z925,Z1808,(R u120 Z2889 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1215 120),(R u120 Z2049 120),Z3319⟩,⟨⟨Z477,Z4126,Z477,Z477⟩,Z1501,(R Z2353 u48 48),Z3577⟩,⟨(R Z666 u69 69),(R Z1627 u16 16),Z2616,Z3787⟩,⟨Z972,(R Z1844 u44 44),(R u57 Z2927 57),Z3953⟩⟩,⟨⟨⟨Z186,Z4066,Z186,Z186⟩,Z1296,(R (R Z2141 u44 44) u58 58),Z3375⟩,⟨⟨(R u12 Z516 12),Z4153,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1530,Z2395,Z3635⟩,⟨(R Z746 u16 16),Z1727,(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨(R u21 Z1046 21),(R u101 Z1890 101),(R u57 Z3002 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),(R u101 Z1938 101),Z3167⟩,⟨⟨(R Z352 u69 69),Z4090,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1384,(R (R Z2220 u105 105) u123 123),Z3462⟩,⟨(R Z559 u76 76),Z1560,Z2434,Z3710⟩,⟨(R u21 (R u1 Z849 1) 21),Z1774,Z2826,Z3888⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u12 Z462 12),Z4111,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1416 u20 20),(R u37 Z2290 37),Z3525⟩,⟨Z622,Z1591,Z2557,Z3757⟩,⟨(R Z931 u81 81),Z1814,(R u120 (R Z2908 u116 116) 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1221 120),(R u120 Z2056 120),Z3325⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,Z1511,Z2362,Z3587⟩,⟨Z671,(R (R Z1654 u92 92) u128 128),Z2639,Z3793⟩,⟨(R Z985 u81 81),Z1866,(R u122 (R u121 Z2974 121) 122),Z3959⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4071,(R Z193 u76 76),(R Z193 u76 76)⟩,(R Z1312 u58 58),(R u122 Z2163 122),Z3401⟩,⟨⟨(R u12 Z520 12),Z4159,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1538,Z2401,Z3652⟩,⟨Z750,Z1735,(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),(R u57 Z3012 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4020 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),Z1958,Z3178⟩,⟨⟨(R Z375 u16 16),Z4097,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u112 Z2254 112),Z3488⟩,⟨(R Z563 u76 76),Z1569,(R u112 (R u80 Z2474 80) 112),Z3716⟩,⟨Z903,Z1787,(R u120 Z2838 120),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4038,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),Z2018,(R u64 Z3268 64)⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R u21 Z1456 21),(R (R Z2325 u105 105) u125 125),Z3563⟩,⟨Z645,Z1597,(R Z2565 u58 58),Z3775⟩,⟨Z956,Z1822,(R u57 Z2919 57),Z3944⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4057,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u120 Z1226 120),(R u57 Z2074 57),Z3331⟩,⟨⟨Z505,Z4143,Z505,Z505⟩,Z1516,(R u112 Z2368 112),Z3613⟩,⟨(R Z697 u16 16),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3820⟩,⟨Z1021,(R Z1870 u116 116),(R u122 (R u121 Z2978 121) 122),Z3964⟩⟩,⟨⟨⟨Z262,Z4076,Z262,Z262⟩,(R u122 Z1332 122),Z2188,Z3432⟩,⟨⟨Z528,Z4166,Z528,Z528⟩,Z1543,(R u112 Z2411 112),Z3661⟩,⟨Z763,Z1752,Z2771,Z3868⟩,⟨(R u85 Z1068 85),Z1905,Z3052,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3995,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1080 21),(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨⟨Z300,Z4081,Z300,Z300⟩,Z1352,(R Z2195 u44 44),Z3439⟩,⟨Z550,Z1551,(R u112 Z2416 112),Z3670⟩,⟨(R u112 (R u80 Z818 80) 112),Z1760,(R u120 Z2793 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R u64 Z3219 64)⟩,⟨⟨(R u1 Z415 1),Z4102,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u12 Z1400 12),Z2263,Z3500⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z1580,Z2511,Z3733⟩,⟨Z922,Z1799,Z2850,Z3905⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1204 u20 20) u56 56),(R u120 Z2043 120),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨(R u12 Z474 12),Z4122,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1487 85),Z2346,Z3570⟩,⟨Z660,Z1605,Z2604,Z3783⟩,⟨Z969,Z1841,(R u57 Z2924 57),Z3949⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4063,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u57 Z1248 57),Z2135,Z3351⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,Z1521,Z2380,Z3619⟩,⟨Z737,Z1723,Z2655,Z3833⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1879 37),(R u122 Z2998 122),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u64 Z3161 64)⟩,⟨⟨Z320,Z4087,Z320,Z320⟩,Z1365,(R (R Z2217 u105 105) u123 123),Z3454⟩,⟨Z556,Z1557,Z2424,Z3694⟩,⟨(R u21 (R u1 Z836 1) 21),Z1771,Z2806,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4031 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R u101 Z1987 101),Z3237⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4107,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1407,(R u37 Z2278 37),Z3521⟩,⟨Z618,Z1586,Z2551,Z3749⟩,⟨Z926,Z1809,(R u120 Z2901 120),Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1217 120),(R u120 (R u112 Z2051 112) 120),Z3321⟩,⟨⟨Z478,Z4127,Z478,Z478⟩,Z1504,(R u112 Z2356 112),Z3578⟩,⟨(R Z668 u69 69),(R u80 Z1635 80),Z2618,Z3789⟩,⟨Z980,Z1848,(R u57 Z2928 57),Z3954⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4067,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1305,(R Z2142 u58 58),Z3385⟩,⟨⟨(R u12 Z517 12),Z4156,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1532,Z2398,Z3644⟩,⟨(R Z747 u16 16),Z1728,(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨(R u21 Z1050 21),(R u101 Z1891 101),(R u57 Z3003 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4017 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1106 85),(R u101 Z1939 101),(R u64 Z3172 64)⟩,⟨⟨Z353,Z4091,Z353,Z353⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2222 u105 105) u123 123),Z3463⟩,⟨(R Z560 u76 76),Z1562,(R u112 (R u80 Z2465 80) 112),Z3712⟩,⟨Z883,Z1775,(R Z2829 u56 56),Z3889⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u12 Z463 12),Z4112,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1447,Z2299,Z3546⟩,⟨(R Z642 u5 5),Z1592,Z2560,Z3763⟩,⟨(R Z934 u81 81),Z1815,(R (R u120 Z2909 120) u128 128),Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1223 120),(R u120 (R u112 Z2057 112) 120),Z3327⟩,⟨⟨Z495,Z4132,Z495,Z495⟩,Z1512,Z2365,Z3598⟩,⟨Z681,Z1659,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3794⟩,⟨(R Z988 u81 81),(R Z1867 u116 116),(R u122 (R u121 Z2975 121) 122),Z3960⟩⟩,⟨⟨⟨Z247,Z4072,Z247,Z247⟩,(R Z1313 u58 58),(R Z2165 u105 105),Z3408⟩,⟨⟨(R u12 Z521 12),Z4160,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1539,Z2402,Z3653⟩,⟨(R u80 Z751 80),Z1749,(R u101 (R u85 Z2742 85) 101),Z3863⟩,⟨(R u85 Z1062 85),(R u101 Z1896 101),(R u57 Z3013 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4021 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R Z3183 u58 58)⟩,⟨⟨(R Z379 u16 16),Z4098,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1393 u89 89) u123 123),(R u112 Z2255 112),Z3489⟩,⟨(R u12 Z573 12),Z1570,(R u112 (R u80 Z2476 80) 112),Z3718⟩,⟨(R Z904 u20 20),Z1788,(R u120 Z2839 120),Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4039,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),Z2024,(R u64 Z3271 64)⟩,⟨⟨(R u12 Z470 12),Z4117,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u21 Z1461 21),Z2329,Z3564⟩,⟨Z648,Z1598,(R Z2566 u58 58),Z3776⟩,⟨(R Z957 u20 20),Z1828,(R u57 Z2920 57),Z3945⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4058,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1227 120),(R u57 Z2076 57),Z3337⟩,⟨⟨(R Z506 u76 76),Z4145,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1517,(R u112 Z2369 112),Z3614⟩,⟨(R u80 Z700 80),(R u37 (R u1 Z1678 1) 37),(R (R Z2645 u116 116) u123 123),Z3821⟩,⟨Z1027,(R u37 Z1873 37),(R u122 (R u121 Z2979 121) 122),Z3965⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4077,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u122 Z1333 122),(R Z2191 u44 44),Z3433⟩,⟨⟨Z530,Z4167,Z530,Z530⟩,Z1545,(R u112 Z2412 112),Z3663⟩,⟨(R u80 Z806 80),Z1753,(R Z2776 u56 56),Z3872⟩,⟨(R u85 Z1073 85),(R u37 Z1906 37),(R u64 Z3070 64),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),(R u37 Z1915 37),Z3129⟩,⟨⟨Z305,Z4082,Z305,Z305⟩,Z1362,Z2201,Z3445⟩,⟨Z551,Z1552,(R u112 Z2418 112),Z3679⟩,⟨(R u112 (R u80 Z819 80) 112),Z1763,(R u120 Z2794 120),Z3878⟩⟩,⟨⟨⟨Z61,(R Z4027 u20 20),Z61,Z61⟩,(R u21 Z1132 21),(R u37 Z1972 37),(R u64 Z3220 64)⟩,⟨⟨Z429,Z4103,Z429,Z429⟩,Z1401,(R u112 Z2266 112),Z3501⟩,⟨(R (R u12 Z589 12) u44 44),Z1583,Z2541,Z3742⟩,⟨Z923,Z1800,Z2858,Z3906⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1205 u20 20) u56 56),(R u120 (R u112 Z2045 112) 120),Z3317⟩,⟨⟨(R u12 Z475 12),Z4123,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R Z1496 u89 89) u125 125),Z2347,Z3572⟩,⟨Z663,Z1606,Z2610,Z3784⟩,⟨Z970,(R Z1842 u44 44),(R u57 Z2925 57),Z3950⟩⟩,⟨⟨⟨Z177,Z4064,Z177,Z177⟩,(R u57 Z1251 57),(R (R Z2138 u44 44) u58 58),Z3352⟩,⟨⟨(R u12 Z513 12),Z4151,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1524,Z2382,Z3620⟩,⟨Z738,Z1724,Z2661,Z3835⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),(R u57 Z3000 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1086 21),(R u101 Z1936 101),(R u64 Z3162 64)⟩,⟨⟨(R Z326 u5 5),Z4088,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1366,(R Z2218 u105 105),Z3456⟩,⟨Z557,Z1558,Z2425,Z3707⟩,⟨(R u21 (R u1 Z842 1) 21),Z1772,Z2823,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4032 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,(R u12 Z1410 12),(R u37 Z2284 37),Z3522⟩,⟨Z619,Z1588,Z2553,Z3752⟩,⟨Z928,Z1811,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4050,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1219,(R u120 (R u112 Z2054 112) 120),Z3322⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,Z1506,(R u112 Z2358 112),Z3579⟩,⟨(R Z669 u69 69),(R u80 Z1640 80),Z2619,Z3791⟩,⟨Z982,Z1853,(R (R u57 Z2929 57) u58 58),Z3955⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4068,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1310 u58 58),(R (R Z2143 u44 44) u58 58),Z3395⟩,⟨⟨(R u12 Z518 12),Z4157,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1536,Z2399,Z3649⟩,⟨(R Z748 u16 16),Z1729,(R u37 (R u21 Z2719 21) 37),Z3858⟩,⟨(R u21 Z1052 21),(R u101 Z1892 101),(R u57 Z3010 57),Z3975⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4018 u20 20),Z35,Z35⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u64 Z3173 64)⟩,⟨⟨Z354,Z4092,Z354,Z354⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u112 Z2250 112),Z3465⟩,⟨(R Z561 u76 76),Z1563,(R u112 (R u80 Z2468 80) 112),Z3713⟩,⟨Z901,Z1782,(R Z2830 u56 56),Z3891⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,(R u85 Z1166 85),Z2009,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z465,Z4113,Z465,Z465⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3547⟩,⟨(R Z643 u5 5),Z1595,(R Z2562 u58 58),Z3769⟩,⟨Z936,Z1817,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3941⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,(R u120 Z1224 120),(R u57 Z2067 57),Z3328⟩,⟨⟨Z502,Z4141,Z502,Z502⟩,Z1513,(R u112 Z2366 112),Z3602⟩,⟨(R Z692 u16 16),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3811⟩,⟨Z1016,(R Z1868 u116 116),(R u122 (R u121 Z2976 121) 122),Z3961⟩⟩,⟨⟨⟨Z258,Z4073,Z258,Z258⟩,(R Z1314 u58 58),Z2170,Z3410⟩,⟨⟨(R u12 Z522 12),Z4161,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1541,(R Z2406 u48 48),Z3656⟩,⟨(R u80 Z753 80),Z1750,Z2753,Z3864⟩,⟨(R u85 Z1064 85),(R u101 Z1898 101),(R u57 Z3014 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4022 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u80 Z396 80),Z4099,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1395,Z2257,Z3491⟩,⟨(R u12 Z579 12),Z1572,(R u112 (R u80 Z2479 80) 112),Z3721⟩,⟨(R Z906 u20 20),Z1796,(R u120 Z2840 120),Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R (R Z2032 u48 48) u56 56),(R u64 Z3277 64)⟩,⟨⟨(R u12 Z471 12),Z4118,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1462 21),Z2335,Z3566⟩,⟨Z650,Z1599,(R Z2567 u58 58),Z3778⟩,⟨(R Z959 u20 20),Z1834,(R u57 Z2921 57),Z3946⟩⟩,⟨⟨⟨Z154,Z4059,Z154,Z154⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3339⟩,⟨⟨(R Z507 u76 76),Z4146,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1518,(R u112 Z2370 112),Z3615⟩,⟨Z722,(R u101 (R u65 Z1692 65) 101),(R (R Z2646 u113 113) u123 123),Z3823⟩,⟨(R Z1036 u92 92),(R u37 Z1874 37),(R u122 (R u121 Z2980 121) 122),Z3966⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4078,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u122 Z1334 122),(R Z2192 u44 44),Z3434⟩,⟨Z531,Z1546,(R u112 Z2413 112),Z3665⟩,⟨(R u112 (R u80 Z807 80) 112),Z1755,(R u120 Z2790 120),Z3873⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),(R (R Z3076 u44 44) u58 58),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1082 21),Z1931,Z3158⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,Z1363,Z2205,Z3449⟩,⟨Z554,Z1553,Z2420,Z3688⟩,⟨(R u112 (R u80 Z823 80) 112),Z1765,(R u120 Z2795 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4028 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),Z1983,(R u64 Z3221 64)⟩,⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u12 Z1404 12),(R Z2273 u76 76),Z3505⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z1584,Z2545,Z3745⟩,⟨Z924,Z1801,(R u120 Z2888 120),Z3907⟩⟩,⟨⟨⟨Z113,Z4047,Z113,Z113⟩,Z1213,(R u112 Z2048 112),Z3318⟩,⟨⟨Z476,Z4125,Z476,Z476⟩,Z1500,Z2348,Z3574⟩,⟨(R Z665 u69 69),(R u64 Z1610 64),Z2615,Z3786⟩,⟨Z971,(R Z1843 u44 44),(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨Z183,Z4065,Z183,Z183⟩,Z1288,(R (R Z2140 u44 44) u58 58),Z3372⟩,⟨⟨(R u12 Z515 12),Z4152,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1527,Z2394,Z3632⟩,⟨(R Z745 u16 16),Z1726,(R (R Z2670 u20 20) u56 56),Z3840⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1889 101),(R u57 Z3001 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R u101 Z1937 101),Z3166⟩,⟨⟨(R Z347 u69 69),Z4089,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1367,(R (R Z2219 u105 105) u123 123),Z3458⟩,⟨Z558,Z1559,Z2427,Z3708⟩,⟨(R u21 (R u1 Z847 1) 21),Z1773,Z2824,Z3887⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4033 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),(R u101 Z1996 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u12 Z460 12),Z4109,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u12 Z1413 12),(R u37 Z2287 37),Z3524⟩,⟨Z621,Z1589,Z2554,Z3756⟩,⟨(R Z930 u81 81),Z1813,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1220,(R u112 Z2055 112),Z3323⟩,⟨⟨Z491,Z4130,Z491,Z491⟩,Z1507,(R u112 Z2359 112),Z3586⟩,⟨(R Z670 u69 69),(R u80 Z1646 80),Z2620,Z3792⟩,⟨(R Z983 u81 81),(R Z1865 u116 116),(R u122 (R u121 Z2973 121) 122),Z3958⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4069,(R Z192 u76 76),(R Z192 u76 76)⟩,(R Z1311 u58 58),(R u122 Z2160 122),Z3399⟩,⟨⟨(R u12 Z519 12),Z4158,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1537,Z2400,Z3651⟩,⟨(R Z749 u16 16),Z1732,(R u37 (R u21 Z2720 21) 37),Z3859⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),(R u57 Z3011 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4019 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),Z1957,(R u64 Z3174 64)⟩,⟨⟨Z365,Z4093,Z365,Z365⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2251,Z3467⟩,⟨(R Z562 u76 76),Z1565,(R u112 (R u80 Z2470 80) 112),Z3715⟩,⟨Z902,Z1785,(R u120 Z2837 120),Z3896⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,(R u85 Z1168 85),Z2011,(R u64 Z3265 64)⟩,⟨⟨Z466,Z4114,Z466,Z466⟩,(R u21 Z1452 21),(R u101 Z2317 101),Z3550⟩,⟨(R Z644 u5 5),Z1596,(R Z2563 u58 58),Z3774⟩,⟨Z954,Z1818,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4055,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1225,(R u57 Z2070 57),Z3330⟩,⟨⟨Z503,Z4142,Z503,Z503⟩,Z1515,(R u112 Z2367 112),Z3609⟩,⟨(R Z694 u16 16),(R u37 (R u1 Z1672 1) 37),(R (R Z2643 u113 113) u116 116),Z3818⟩,⟨Z1018,(R Z1869 u116 116),(R u122 (R u121 Z2977 121) 122),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z261,Z4074,Z261,Z261⟩,Z1331,Z2187,Z3427⟩,⟨⟨Z525,Z4165,Z525,Z525⟩,Z1542,(R u112 Z2409 112),Z3658⟩,⟨Z762,Z1751,Z2770,Z3866⟩,⟨(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z3015 57),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4023 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u37 Z1961 37),Z3211⟩,⟨⟨(R u80 Z397 80),Z4100,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u12 Z1397 12),(R u112 Z2260 112),Z3495⟩,⟨(R (R u12 Z586 12) u16 16),Z1573,(R (R u112 Z2482 112) u128 128),Z3722⟩,⟨Z920,Z1797,(R u120 Z2841 120),Z3903⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1190,(R (R Z2035 u48 48) u56 56),(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩,⟨⟨(R u12 Z472 12),Z4119,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u85 Z1475 85),Z2336,Z3568⟩,⟨Z651,Z1600,(R (R Z2590 u113 113) u116 116),Z3780⟩,⟨Z967,(R Z1839 u44 44),(R u57 Z2922 57),Z3947⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4060,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u57 Z1242 57),Z2117,Z3340⟩,⟨⟨(R Z508 u76 76),Z4147,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1519,(R u112 Z2371 112),Z3616⟩,⟨Z724,(R u101 (R u65 Z1698 65) 101),Z2649,Z3825⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1875 37),(R u122 (R u121 Z2981 121) 122),Z3967⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4079,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1335 u89 89) u92 92),(R Z2193 u44 44),Z3436⟩,⟨Z532,Z1547,(R u112 Z2414 112),Z3666⟩,⟨(R u112 (R u80 Z812 80) 112),Z1758,(R u120 Z2791 120),Z3874⟩,⟨Z1076,(R u37 Z1911 37),(R (R (R (R Z3103 u92 92) u116 116) u123 123) u128 128),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
