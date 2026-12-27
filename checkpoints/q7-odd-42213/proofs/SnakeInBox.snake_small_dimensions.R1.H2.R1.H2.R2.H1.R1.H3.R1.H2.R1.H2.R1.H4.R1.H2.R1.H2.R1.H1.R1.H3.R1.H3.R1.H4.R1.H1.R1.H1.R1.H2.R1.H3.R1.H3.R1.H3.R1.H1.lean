import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8855234388183685070992) (lf 14967070875) (lf 9445881521099734106302)) (node (node (lf 10671546503) (lf 131956428636256) (lf 10671546503) (lf 10671546503)) (lf 35738356146207) (lf 141302345375905) (lf 3473717)) (node (lf 1466531) (lf 1630279) (lf 2056427) (lf 3408241)) (node (lf 1417261) (lf 14966972615) (lf 13651140117477859147826) (lf 10603626526))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 1499191) (lf 1135030266232520908) (lf 141304224751841)) (node (node (lf 32437673631771) (lf 16108052592) (lf 32437673631771) (lf 32437673631771)) (lf 106115691307167) (lf 1062977070778040484) (lf 3178821)) (node (lf 30239724216359) (lf 15638077637) (lf 139104127590605) (lf 3441021)) (node (lf 15906218125) (lf 132506252353743) (lf 16712130791) (lf 426019))) (node (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 12819341499) (lf 123710025162959) (lf 3260675)) (node (lf 7010483411371519295630) (lf 1441187619047702560) (lf 9076870067985174806694) (lf 3490135)) (node (lf 8486322024707362447522) (lf 1925327) (lf 132507192058031) (lf 100065222246416)) (node (lf 16040452263) (lf 6107586579) (lf 8523849851) (lf 1335403))) (node (node (node (lf 26940249612297) (lf 16913031292) (lf 26940249612297) (lf 26940249612297)) (lf 68723839311917) (lf 9371954918370892693662) (lf 3227941)) (node (lf 10805829777) (lf 1153027620231053472) (lf 16175145189) (lf 3391845)) (node (lf 1044931881915957412) (lf 13758931085) (lf 141303419314353) (lf 12214255644)) (node (lf 106114751783081) (lf 12617996332616565440534) (lf 14020088509751603462204) (lf 123156577386536)))) (node (node (node (node (lf 2483101701) (lf 2031668) (lf 2483101701) (lf 2483101701)) (lf 3959857203) (lf 68725987057755) (lf 9408965512754617893054)) (node (node (lf 14429642887) (lf 126459138850916) (lf 14429642887) (lf 14429642887)) (lf 69823216705591) (lf 1153045214564843680) (lf 3408183)) (node (lf 55528357437477) (lf 14430101703) (lf 62129722662957) (lf 3539313)) (node (lf 4094009381) (lf 14966972559) (lf 2023603) (lf 13087522846))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1396146124410372118) (lf 53332690001999) (lf 141304224555201)) (node (node (lf 14631026843) (lf 16913358972) (lf 14631026843) (lf 14631026843)) (lf 140200551866551) (lf 1892455) (lf 3211591)) (node (lf 56628540203047) (lf 127556637982856) (lf 9298226494919463764140) (lf 3359103)) (node (lf 7449485359) (lf 16174948557) (lf 17114783959) (lf 12885426211))) (node (node (node (lf 13691388045) (lf 15301640259) (lf 13691388045) (lf 13691388045)) (lf 16845856923) (lf 140202833862815) (lf 3416479)) (node (lf 8191210140077751713934) (lf 106115691421873) (lf 62129454243881) (lf 3342681)) (node (lf 26940786663461) (lf 1679437) (lf 140203773452495) (lf 117657408552976)) (node (lf 35737416622121) (lf 1810643) (lf 8523833403) (lf 2031651))) (node (node (node (lf 7674566190327676371080) (lf 125358687682646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570810909) (lf 53332690051153) (lf 3424553)) (node (lf 123708011454623) (lf 581699) (lf 15638241449) (lf 3359079)) (node (lf 385069) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 14362001436)) (node (lf 132503030849681) (lf 1108007568553951382) (lf 1153060609606779068) (lf 15771959336)))) (node (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (lf 12550856883) (lf 68725987057693) (lf 141304359002305)) (node (node (lf 118209782210711) (lf 138553766936676) (lf 118209782210711) (lf 118209782210711)) (lf 69823216672799) (lf 8634112179769926238370) (lf 3522871)) (node (lf 55528894341157) (lf 14430036103) (lf 68726792429613) (lf 3539315)) (node (lf 12685025453) (lf 53331750412305) (lf 1859795) (lf 126454441230366))) (node (node (node (lf 92918464454791) (lf 125357211287616) (lf 92918464454791) (lf 92918464454791)) (lf 855784546461073558) (lf 53332689936415) (lf 141303419248833)) (node (node (lf 10478164998020239958042) (lf 138554572243056) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 140200551833759) (lf 13208364209916567142438) (lf 3244363)) (node (lf 96218610196615) (lf 745551) (lf 62129856897071) (lf 3473791)) (node (lf 7449600047) (lf 132505178579089) (lf 16577650871) (lf 14362001443))) (node (node (node (lf 96216999387271) (lf 1925187) (lf 96216999387271) (lf 96216999387271)) (lf 68723839311931) (lf 140202699579599) (lf 3383707)) (node (lf 53328528793629) (lf 106115557105825) (lf 15638257893) (lf 3318163)) (node (lf 10920940892388331913224) (lf 6241755205) (lf 9372022478413690945710) (lf 16644177936)) (node (lf 35737416605713) (lf 1761367) (lf 16980598971) (lf 17046683683))) (node (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 138551150198956) (lf 6510321697) (lf 3244331)) (node (lf 123708011454609) (lf 1630403) (lf 16712016041) (lf 3506535)) (node (lf 1532077) (lf 7449747535) (lf 1007733) (lf 1925148)) (node (lf 106114751766673) (lf 23086235734) (lf 1720444884832075870) (lf 139649252048936)))) (node (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 1387172460931489842) (lf 15101305037) (lf 141304358904033)) (node (node (lf 10805764233) (lf 16644882534) (lf 10805764233) (lf 10805764233)) (lf 140200686117051) (lf 107598678076773038304280612) (lf 3473729)) (node (lf 94569275629730) (lf 127008023044231) (lf 132507057823917) (lf 3219847)) (node (lf 11611185293) (lf 12396716465226540220432) (lf 8389566565) (lf 138549069316126))) (node (node (node (lf 11342585993) (lf 131954281152576) (lf 11342585993) (lf 11342585993)) (lf 1107989974220062870) (lf 69825364418591) (lf 3162371)) (node (node (lf 86441664369572614550798358) (lf 139654889193596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1581121) (lf 9076870068535266394278) (lf 3359063)) (node (lf 100617059360903) (lf 1794253) (lf 69826438291503) (lf 86871082516496)) (node (lf 11879702671) (lf 132506252353681) (lf 17181909238) (lf 15301640227))) (node (node (node (lf 113810124955783) (lf 16107724912) (lf 113810124955783) (lf 113810124955783)) (lf 35738221977645) (lf 9371954918371161194702) (lf 3522845)) (node (lf 35736342732817) (lf 869299194305052832) (lf 16712016103) (lf 3490145)) (node (lf 128104984289447) (lf 14832771277) (lf 13577312605488510992432) (lf 286748)) (node (lf 62125695639569) (lf 6376054807) (lf 14020088513050675347548) (lf 105564391079976))) (node (node (node (lf 47832446984211) (lf 125359358771296) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956091) (lf 123710025212065) (lf 3178801)) (node (lf 417827) (lf 1459208065340948484) (lf 1007723) (lf 3211631)) (node (lf 1925295) (lf 14027448519) (lf 1007667) (lf 17046683676)) (node (lf 132504104607913) (lf 8255135771) (lf 14093884496544365527102) (lf 1597492))))) (node (node (node (node (node (lf 1335431) (lf 876596) (lf 1335431) (lf 1335431)) (lf 8855301943827497320592) (lf 16846119067) (lf 9445881521099733975230)) (node (node (lf 12282224791) (lf 16644833376) (lf 12282224791) (lf 12282224791)) (lf 69823350956079) (lf 1153045214564942032) (lf 3506485)) (node (lf 1859747) (lf 56630687948871) (lf 1941613) (lf 3441009)) (node (lf 3288703013) (lf 16040714439) (lf 2056439) (lf 100066161770526))) (node (node (node (lf 11208417415) (lf 16644489270) (lf 11208417415) (lf 11208417415)) (lf 34638307581975) (lf 1826911) (lf 141304224751809)) (node (node (lf 50029859676187) (lf 2031723) (lf 50029859676187) (lf 50029859676187)) (lf 140200686117039) (lf 1044961022799544484) (lf 3227973)) (node (lf 56628003282983) (lf 14027366537) (lf 139104127590573) (lf 3473789)) (node (lf 8707709976289488437388) (lf 123709085573265) (lf 16712130775) (lf 1335348))) (node (node (node (lf 24740957921293) (lf 14362894422) (lf 24740957921293) (lf 24740957921293)) (lf 12685107355) (lf 140202833862871) (lf 3293443)) (node (lf 8191075032088930599054) (lf 11806208975238779502624) (lf 1908841) (lf 3539287)) (node (lf 8486285992611741450374) (lf 1794243) (lf 140203907735759) (lf 105562780467216)) (node (lf 16040583343) (lf 1761491) (lf 8389615707) (lf 1925283))) (node (node (node (lf 44533509398537) (lf 17046683715) (lf 44533509398537) (lf 44533509398537)) (lf 68723839311901) (lf 9371950412022486253726) (lf 3227943)) (node (lf 12953329823) (lf 1153027620096835744) (lf 132506789388457) (lf 3424613)) (node (lf 1044928033423917192) (lf 15906611405) (lf 141303419117745) (lf 12885426204)) (node (lf 132503030849705) (lf 118211661586583) (lf 141304224768221) (lf 125355600674856)))) (node (node (node (node (lf 4630585349) (lf 16912449588) (lf 4630585349) (lf 4630585349)) (lf 3557187603) (lf 53332555816989) (lf 141304359002361)) (node (node (lf 14429905047) (lf 15772450916) (lf 14429905047) (lf 14429905047)) (lf 69823216705567) (lf 1153045214430625952) (lf 3424567)) (node (lf 29139809902597) (lf 15503843527) (lf 68727060930637) (lf 3359091)) (node (lf 7315234853) (lf 16040714383) (lf 2056419) (lf 117658348077086))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 1396149973036613654) (lf 69825498701911) (lf 141303956250849)) (node (node (lf 14631256219) (lf 17046683755) (lf 14631256219) (lf 14631256219)) (lf 140200551866527) (lf 13208364209916567371846) (lf 3227975)) (node (lf 56628540137479) (lf 127557309087880) (lf 1957999) (lf 3383707)) (node (lf 4228243495) (lf 14027432081) (lf 17114783927) (lf 12886237248))) (node (node (node (lf 13691617421) (lf 15302418532) (lf 13691617421) (lf 13691617421)) (lf 9224227824150620029082) (lf 140202699612375) (lf 3449251)) (node (lf 1318945) (lf 106115691421857) (lf 62129454227497) (lf 3359067)) (node (lf 10920940892388331929636) (lf 5436448837) (lf 140203773452463) (lf 126453501706256)) (node (lf 62125695688745) (lf 1728709) (lf 8255135803) (lf 2031779))) (node (node (node (lf 7674638247921714299016) (lf 126458199326806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139101174472891) (lf 53332690051105) (lf 3457321)) (node (lf 12953329809) (lf 680003) (lf 16712081641) (lf 3408231)) (node (lf 10994736881380318609442) (lf 1695823) (lf 9445818464107209818288) (lf 15033171996)) (node (lf 106114751766697) (lf 1108003719927611542) (lf 1139548160517701820) (lf 131952670539816)))) (node (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (lf 33538661834789) (lf 15101305051) (lf 141304358969585)) (node (node (lf 118209782145159) (lf 139653278580836) (lf 118209782145159) (lf 118209782145159)) (lf 69823216607263) (lf 1876069) (lf 3375425)) (node (lf 55528894275589) (lf 15503777927) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 11879686285) (lf 62128917192781) (lf 1859763) (lf 15771877406))) (node (node (node (lf 9731907719) (lf 126456722931776) (lf 9731907719) (lf 9731907719)) (lf 1107989974220161190) (lf 69825498701855) (lf 9482770506747171700928)) (node (node (lf 10478164998020239958028) (lf 139654083887216) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 140200551768223) (lf 13208364209366475784230) (lf 3293515)) (node (lf 100616656707719) (lf 12175328519692063703106) (lf 69826572574799) (lf 3506559)) (node (lf 91277957943850287122137102) (lf 16175079633) (lf 141303956300009) (lf 14362632278))) (node (node (node (lf 96217938927759) (lf 1597547) (lf 96217938927759) (lf 96217938927759)) (lf 33539064504349) (lf 122609976598687) (lf 3277079)) (node (lf 35736342749201) (lf 141300197728433) (lf 136905372803303) (lf 3375457)) (node (lf 97318121824421) (lf 7315497029) (lf 1974385) (lf 138548129792016)) (node (lf 62126769446957) (lf 5839151175) (lf 17114816731) (lf 17046986878))) (node (node (node (lf 1812127763) (lf 16644751446) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 6510223393) (lf 3309867)) (node (lf 1008911880453079184) (lf 1728707) (lf 893035) (lf 3539303)) (node (lf 1925293) (lf 6375989319) (lf 958515) (lf 16107044892)) (node (lf 132504104607917) (lf 2818144) (lf 1720444884832075838) (lf 12214255668)))) (node (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 1387172460461703204) (lf 16980386013) (lf 141304358904001)) (node (node (lf 1319049) (lf 138553901154406) (lf 1319049) (lf 1319049)) (lf 106115691372719) (lf 107598678058756990325784612) (lf 3506497)) (node (lf 125355601207458) (lf 8486466157489704943750) (lf 139104396091597) (lf 3375485)) (node (lf 15906218149) (lf 15101206735) (lf 8389566517) (lf 139648580960286))) (node (node (node (lf 1187977) (lf 16644571200) (lf 1187977) (lf 1187977)) (lf 9076653868811560468630) (lf 123710025195735) (lf 3187075)) (node (lf 86441664369572614550765582) (lf 35738356260913) (lf 8781695141208057757862) (lf 3408215)) (node (lf 127005875364007) (lf 1925325) (lf 110620845065368920025317422) (lf 10939924496)) (node (lf 16040468655) (lf 8855446076609906966672) (lf 16712122600) (lf 15302156388))) (node (node (node (lf 927837190414786694) (lf 2031683) (lf 927837190414786694) (lf 927837190414786694)) (lf 35738221977629) (lf 8265145767599913156766) (lf 3490079)) (node (lf 53328528777233) (lf 1153027620231151792) (lf 136904835915945) (lf 3514795)) (node (lf 128104984289445) (lf 15906513101) (lf 13577312605488242360368) (lf 1335324)) (node (lf 62126769446929) (lf 5839052823) (lf 14020088513050675347516) (lf 11274838056))) (node (node (node (lf 47832447049751) (lf 126458870415456) (lf 47832447049751) (lf 47832447049751)) (lf 35738356211759) (lf 141302345490593) (lf 3375413)) (node (lf 811043) (lf 1679557) (lf 1941739) (lf 3285391)) (node (lf 1532067) (lf 14966989007) (lf 811091) (lf 10603487262)) (node (lf 132503030800529) (lf 104576584825608357357961242) (lf 141304358756543) (lf 14362001460))))) (node (node (node (node (node (lf 1597575) (lf 1925172) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 9224371956933029675162) (lf 9445881521099197104318)) (node (node (lf 14429708439) (lf 138553498501216) (lf 14429708439) (lf 14429708439)) (lf 69823350956063) (lf 1013431976714698912) (lf 3522869)) (node (lf 1351717) (lf 56630687883271) (lf 68727060930661) (lf 3457393)) (node (lf 4094042157) (lf 13893165199) (lf 2023651) (lf 105563719991326))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 1396149973036711974) (lf 53332690034775) (lf 141304224686305)) (node (node (lf 10404369013426501148690) (lf 2031851) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117023) (lf 1062975421309026468) (lf 3293509)) (node (lf 30239321546759) (lf 127557309087940) (lf 8855504637150434525356) (lf 3506557)) (node (lf 3288719399) (lf 132505178595473) (lf 16712130743) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 15033172035) (lf 42333143965709) (lf 42333143965709)) (lf 12819325107) (lf 140202833862863) (lf 3326211)) (node (lf 8191210140627843104910) (lf 1441187619047604256) (lf 62129454243941) (lf 3178841)) (node (lf 8486322024707295297670) (lf 1925339) (lf 140203907735727) (lf 9664225296)) (node (lf 16040452239) (lf 1794259) (lf 8389615675) (lf 16107044899))) (node (node (node (lf 114910844690577) (lf 17047249022) (lf 114910844690577) (lf 114910844690577)) (lf 33538661785629) (lf 1843297) (lf 3375401)) (node (lf 15100813471) (lf 1597507) (lf 16712016101) (lf 3457381)) (node (lf 1044931881915957384) (lf 14832738445) (lf 9445818464107210014928) (lf 548892)) (node (lf 106114751783057) (lf 1108007568553951430) (lf 1153060609606910172) (lf 126455112319016)))) (node (node (node (node (lf 1105927) (lf 17046683700) (lf 1105927) (lf 1105927)) (lf 3959873587) (lf 68725987057741) (lf 141304359002353)) (node (node (lf 100615985488007) (lf 131956697071716) (lf 100615985488007) (lf 100615985488007)) (lf 34638307647519) (lf 6913040483) (lf 3473719)) (node (lf 55528894308389) (lf 13893165191) (lf 68727060930605) (lf 3391859)) (node (lf 7315365933) (lf 1712209) (lf 2056403) (lf 123155906297886))) (node (node (node (lf 22541129293829) (lf 117660629778496) (lf 22541129293829) (lf 22541129293829)) (lf 11437260579116744491030) (lf 53332690001951) (lf 141303956250817)) (node (node (lf 119859250970779) (lf 17047576702) (lf 119859250970779) (lf 119859250970779)) (lf 105015642808479) (lf 13208364209916567371814) (lf 3162443)) (node (lf 88858040197222780681601030) (lf 127557309071496) (lf 69826572574823) (lf 3408255)) (node (lf 3154436111) (lf 132506252353741) (lf 16577781975) (lf 1335363))) (node (node (node (lf 25840603766799) (lf 15435874371) (lf 25840603766799) (lf 25840603766799)) (lf 1548349) (lf 122610245099679) (lf 3514795)) (node (lf 18144022470673) (lf 106115691323553) (lf 132506789404901) (lf 3490139)) (node (lf 10920940888539839889416) (lf 6241787981) (lf 8855513644349823500462) (lf 15771762704)) (node (lf 35737416605737) (lf 1810629) (lf 17114833147) (lf 16912449571))) (node (node (node (lf 7674638256168252850316) (lf 14362173526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 139101174472877) (lf 6510338081) (lf 3522857)) (node (lf 15100813457) (lf 811075) (lf 136905372803241) (lf 3424615)) (node (lf 1433773) (lf 5436465223) (lf 9445818464106941382832) (lf 15301640220)) (node (lf 97318390276241) (lf 1108007568553853078) (lf 1153060608667254972) (lf 16644374568)))) (node (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 1387141674136125476) (lf 139103322218715) (lf 141304358969569)) (node (node (lf 963870386419851398) (lf 15772467302) (lf 963870386419851398) (lf 963870386419851398)) (lf 106115691405495) (lf 59930430971941) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 139104396091621) (lf 3449251)) (node (lf 15906250925) (lf 53331750395921) (lf 1728691) (lf 131951999451166))) (node (node (node (lf 11342520455) (lf 12885778496) (lf 11342520455) (lf 11342520455)) (lf 1107989974220161174) (lf 69825364451415) (lf 9482770506746634698944)) (node (node (lf 1302559) (lf 16913465468) (lf 1302559) (lf 1302559)) (lf 9371810785588751483038) (lf 128108608413863) (lf 3342667)) (node (lf 127005875314855) (lf 1695949) (lf 69826572574767) (lf 3539327)) (node (lf 11879702695) (lf 15101206673) (lf 140754200477928) (lf 15033172003))) (node (node (node (lf 113810124972175) (lf 1925315) (lf 113810124972175) (lf 113810124972175)) (lf 68723570860085) (lf 140202699579551) (lf 3293467)) (node (lf 53328528793617) (lf 141300197728417) (lf 16175145191) (lf 3408225)) (node (lf 92919941079177) (lf 7315628109) (lf 62129856946225) (lf 139647641436176)) (node (lf 35737416572945) (lf 5839151127) (lf 17114816699) (lf 11274715176))) (node (node (node (lf 5570224147) (lf 138552827412566) (lf 5570224147) (lf 5570224147)) (lf 35738356244535) (lf 12986944728738600452128) (lf 3326251)) (node (lf 303139) (lf 1859779) (lf 909419) (lf 3178861)) (node (lf 1433763) (lf 7449731143) (lf 1007715) (lf 2031644)) (node (lf 132503030833297) (lf 1794139) (lf 1720444884831944766) (lf 12885426228)))) (node (node (node (node (lf 10134610055) (lf 12214689846) (lf 10134610055) (lf 10134610055)) (lf 11363716799950764785700) (lf 139103322218701) (lf 141304358772929)) (node (node (lf 10738647176) (lf 139653412798566) (lf 10738647176) (lf 10738647176)) (lf 106115691372703) (lf 130307766132933) (lf 3522881)) (node (lf 125355869642914) (lf 15638077639) (lf 139104396091565) (lf 3391869)) (node (lf 12684992653) (lf 16174948559) (lf 7852564533) (lf 11274616867))) (node (node (node (lf 11342585993) (lf 138551351017536) (lf 11342585993) (lf 11342585993)) (lf 8254906427) (lf 140202833862875) (lf 3227907)) (node (lf 105014166282395) (lf 11806208975238779502624) (lf 9076843046387410583718) (lf 3424599)) (node (lf 127005875298439) (lf 1695939) (lf 140203907735783) (lf 92368640737296)) (node (lf 12819226791) (lf 1728595) (lf 17181909224) (lf 15435874339))) (node (node (node (lf 927837191354318991) (lf 2031811) (lf 927837191354318991) (lf 927837191354318991)) (lf 68723839311925) (lf 9371954918371161194654) (lf 3522847)) (node (lf 53330676293661) (lf 1153027620231151776) (lf 15638257833) (lf 3539297)) (node (lf 128104984289417) (lf 14832738501) (lf 13577312604388730732592) (lf 11274616860)) (node (lf 91880723694654925561987088) (lf 47834326425623) (lf 14020088513050675216444) (lf 13087604776))) (node (node (node (lf 47832446984199) (lf 15033262176) (lf 47832446984199) (lf 47832446984199)) (lf 35738356211743) (lf 141302345474257) (lf 3391797)) (node (lf 1351843) (lf 15369609413) (lf 1958123) (lf 3342703)) (node (lf 1925307) (lf 16040730831) (lf 811059) (lf 10940039198)) (node (lf 132504104607889) (lf 14967087323) (lf 140203773386943) (lf 15033172020))))) (node (node (node (node (node (lf 13020446854) (lf 16107044916) (lf 13020446854) (lf 13020446854)) (lf 3691421747) (lf 1810525) (lf 9445881518900173848766)) (node (node (lf 12282159239) (lf 139653010145376) (lf 12282159239) (lf 12282159239)) (lf 34638576148511) (lf 1153045214564941984) (lf 3359031)) (node (lf 29140078370853) (lf 12027664488512300269574) (lf 62129722662989) (lf 3482023)) (node (lf 7315267629) (lf 16040845519) (lf 2023635) (lf 10603749406))) (node (node (node (lf 13356032135) (lf 139650191573046) (lf 13356032135) (lf 13356032135)) (lf 1396149973036711958) (lf 69825498701915) (lf 141304224686273)) (node (node (lf 12483543195) (lf 16912449643) (lf 12483543195) (lf 12483543195)) (lf 105015911309471) (lf 1062977070777794724) (lf 3342661)) (node (lf 56628540153895) (lf 114362498449544) (lf 9298240007368015970476) (lf 3539325)) (node (lf 4228259887) (lf 15101206733) (lf 17114783975) (lf 12215148598))) (node (node (node (lf 112711552868493) (lf 15033983072) (lf 112711552868493) (lf 112711552868493)) (lf 12819325083) (lf 123710025097375) (lf 3350935)) (node (lf 8191210140627843072142) (lf 1441187618913386528) (lf 57731273498665) (lf 3293529)) (node (lf 1384489) (lf 1053962173398220994) (lf 132507191861423) (lf 13087408144)) (node (lf 1450033) (lf 14698602707) (lf 8523833435) (lf 16107462768))) (node (node (node (lf 6493974569610265067656) (lf 123159664394326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570810925) (lf 6510338141) (lf 3408169)) (node (lf 123705863954577) (lf 565315) (lf 136904835899561) (lf 3539301)) (node (lf 1044931881915941000) (lf 15906480269) (lf 9445818464107210014896) (lf 1597468)) (node (lf 132504104607919) (lf 999917328870719638) (lf 1153060609606910140) (lf 11275165736)))) (node (node (node (node (lf 1543577607) (lf 105565330604086) (lf 1543577607) (lf 1543577607)) (lf 3691405331) (lf 53332555702301) (lf 141304359002337)) (node (node (lf 118208171532423) (lf 16644866148) (lf 118208171532423) (lf 118208171532423)) (lf 69823216672815) (lf 15504023779) (lf 3506487)) (node (lf 55528088969221) (lf 15503909063) (lf 68726792429645) (lf 3473779)) (node (lf 11879686309) (lf 62128917192783) (lf 2056371) (lf 125354929586206))) (node (node (node (lf 9731907719) (lf 123158187999296) (lf 9731907719) (lf 9731907719)) (lf 105015642742935) (lf 69825498701903) (lf 141303956119745)) (node (node (lf 51131384569883) (lf 16644964464) (lf 51131384569883) (lf 51131384569883)) (lf 140200551833775) (lf 13208337187768711561254) (lf 3195211)) (node (lf 100617059377319) (lf 745549) (lf 62129856897103) (lf 3441023)) (node (lf 4228243471) (lf 123709085556881) (lf 16577781943) (lf 1597603))) (node (node (node (lf 87420906365063) (lf 15436636262) (lf 87420906365063) (lf 87420906365063)) (lf 35738222026805) (lf 140202699612319) (lf 3547567)) (node (lf 35736342749213) (lf 141300197744817) (lf 136904835916005) (lf 3539291)) (node (lf 10920940892388331929608) (lf 7315529805) (lf 9372026984762365821102) (lf 131951059927056)) (node (lf 62125695672361) (lf 14765670596) (lf 16980599003) (lf 16912769148))) (node (node (node (lf 7674638256168252850312) (lf 15772336214) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105565801365676) (lf 6510321745) (lf 3162411)) (node (lf 15101075617) (lf 1614019) (lf 16175145129) (lf 3457383)) (node (lf 1417379) (lf 6376005711) (lf 9445818463007429755056) (lf 15435874332)) (node (lf 132503030833321) (lf 2818134) (lf 2089087) (lf 138549740404776)))) (node (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 11363716799950764785700) (lf 16980353243) (lf 141304358969537)) (node (node (lf 1319063) (lf 131956831289446) (lf 1319063) (lf 1319063)) (lf 106115691405471) (lf 107598678076773038304280644) (lf 3440961)) (node (lf 125905692598437) (lf 127007486173319) (lf 132507057823949) (lf 3187075)) (node (lf 12684992677) (lf 62128917192721) (lf 1126035161941164210) (lf 16644292638))) (node (node (node (lf 1122439) (lf 15772155968) (lf 1122439) (lf 1122439)) (lf 1107986125593821334) (lf 69825364418639) (lf 9482761497348356702400)) (node (node (lf 34636696870935) (lf 17047683198) (lf 34636696870935) (lf 34636696870935)) (lf 9371806279240076607646) (lf 9076870068535266394310) (lf 3178833)) (node (lf 127004935774343) (lf 1679555) (lf 69826438291535) (lf 9663905808)) (node (lf 12819243183) (lf 16174948497) (lf 140754200477928) (lf 15033720928))) (node (node (node (lf 96217938911367) (lf 16107044931) (lf 96217938911367) (lf 96217938911367)) (lf 68723570860061) (lf 140202699514015) (lf 3490077)) (node (lf 53330676293663) (lf 141300197630113) (lf 132506789404841) (lf 3473761)) (node (lf 128104447402149) (lf 14027432133) (lf 13577312605488510992464) (lf 10603446300)) (node (lf 62126769446953) (lf 6376054855) (lf 2072701) (lf 100066832859176))) (node (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 35738356244511) (lf 141302345490653) (lf 3457327)) (node (lf 319523) (lf 1613893) (lf 876643) (lf 3309933)) (node (lf 1532079) (lf 7449862223) (lf 1007699) (lf 16912449564)) (node (lf 106114751733905) (lf 6376104027) (lf 1720444884026638398) (lf 548916)))) (node (node (node (node (lf 11208351879) (lf 15772074038) (lf 11208351879) (lf 11208351879)) (lf 1387172460931489828) (lf 16980353229) (lf 141304224751857)) (node (node (lf 1269787) (lf 16107044971) (lf 1269787) (lf 1269787)) (lf 140200686117047) (lf 1062977070778040516) (lf 3547567)) (node (lf 1368103) (lf 15637995657) (lf 132507057627309) (lf 3416479)) (node (lf 15906349229) (lf 14027448465) (lf 17114800375) (lf 11275624488))) (node (node (node (lf 1384585) (lf 139650862661696) (lf 1384585) (lf 1384585)) (lf 8254873627) (lf 123710025195679) (lf 3252619)) (node (lf 122608365609119) (lf 1441187619047702576) (lf 9076870068535266164902) (lf 3473751)) (node (lf 6715398561535624495238) (lf 1794255) (lf 132507192058063) (lf 9664102416)) (node (lf 11745419407) (lf 6107619411) (lf 2056315) (lf 15436374118))) (node (node (node (lf 927837191354310790) (lf 16912449603) (lf 927837191354310790) (lf 927837191354310790)) (lf 35738221912093) (lf 9371954918371161129118) (lf 3178789)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 136905372803301) (lf 3375461)) (node (lf 792726454291169416) (lf 15906480325) (lf 141303419363565) (lf 426012)) (node (lf 91882494649641645491191824) (lf 52232641372183) (lf 14020088513050138345532) (lf 117659019165736))) (node (node (node (lf 10256777031044682629126) (lf 15772418144) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 69823350956087) (lf 141302345474209) (lf 3424565)) (node (lf 1368227) (lf 1876165) (lf 1925347) (lf 3375473)) (node (lf 1053944579064430754) (lf 14027448463) (lf 679987) (lf 92369580261406)) (node (lf 8855301943827497320616) (lf 14832853147) (lf 9445881521099734106334) (lf 15301640244))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ee067827d0581 0x8c611885890471 0xa4411cc5c10be9 0xa64151817e917b) (w 0x22fe2bb85f48533 0x1b82460c61d0915 0x230e38086e18e3e 0x23162d4845107c9)) (q (w 0x1a1a35cc72b0d71 0x10cc45e48c78e56 0x232e38f871c9193 0x48411248cd8daa) (w 0x19c408a816b051e 0x18f431d863f0cbe 0x17ca31cc0010c72 0x15e4113463b8a5a))) (q (q (w 0x1cbc347865f8bea 0x1af4360864b0c9a 0x111c21f83468c97 0x23461038226919f) (w 0x17342f248d380f6 0x2142d483e891ab 0x2366395872891af 0x17742fa88db8e36)) (q (w 0x1a46ec5c10872 0x161c1f648df8102 0x110418483e787ce 0x238e465870091c3) (w 0x2aa472c5570bb2 0x188441748e78422 0x18bc41e48e98c46 0x272474c8e9110a)))) (q (q (q (w 0xa840bf48eb81ca 0x38c04e4297852e 0x23b624684aa8543 0x23be2e686110bd1) (w 0x220c3cb80e91075 0x23ce38f869491e3 0x16f42cf84eb1165 0x182c41e48f58b72)) (q (w 0x188c41f48f78c2e 0x1aba47cc8f71172 0x38c3c648fb8e32 0x23fe04e88fd81de) (w 0x302480c3b30905 0x17342f44903854a 0x19443858580920b 0x241e2d085ba8e17))) (q (q (w 0x1874243490989b2 0x243630585b49217 0x20ba33fc7150cfd 0x3943c248ff91fe) (w 0x23fe04e88ff01de 0x20ea487c3110051 0x23e445a88b70c22 0x2446463867a91f3)) (q (w 0x16f2489c2b10461 0xac411a491589e2 0x13a424f49178b56 0x1b6636d86d89233) (w 0xaf448dc8f30cf9 0x1b6423a491d842a 0xfe411f80a4923f 0x8fe36a8474814b))))) (q (q (q (q (w 0x240a1fcc30f07d5 0xbec1e7490381c6 0x248e2e685e69243 0x16a422a831107d9) (w 0x249613f85f487db 0x1c6a493c72b0d25 0x231c34949298e56 0x1a5c33f821e9257)) (q (w 0x247648e82bd0ae6 0x5fa496c4eb0b79 0x6b4112492f83d6 0x1a1c11241ad835e) (w 0x24c61d9848a835f 0x852499c2070429 0x21da10ac21f0ae6 0x16e410fc59f0b46))) (q (q (w 0x24de39586fe926b 0x16942dd49398dd2 0x195a49ec4f11277 0x1b44359464d8c9a) (w 0x195e0b583330ce6 0x16e249fc5a30b71 0x13c42dd49418b4a 0x25160fc82da9287)) (q (w 0x8d24a3c311000d 0xa94170494984e6 0x191c33a494b81c6 0x16ac11a467582d6) (w 0x253e0998230929b 0x235a4a8c5d102fd 0xd5c19548d788aa 0x63c0bf49538652)))) (q (q (q (w 0x255e38f867c92ab 0x21763e5885d000d 0x5fa4acc31107d5 0x249c39442a98552) (w 0xb1a4adc2c5124f 0x3bc3fa495d9236 0xbc44a3495f8ffa 0x219c077882c928f)) (q (w 0x3f407f816292c3 0x259628185ec92c7 0x1b7c4b3c72b0dd1 0x25ae2e385f492d3) (w 0x25b62c38595046d 0x8da4b7c5cf0809 0x81411b49718b56 0x19ce339816a92e7))) (q (q (w 0x12224bac59f0b71 0x1ca24bbc0e50892 0xffc2434729926e 0x25e639485f2926f) (w 0xe041fe835d068d 0x1a1aec4890916 0x2241c0c77d0f12 0x237c3c5477d810a)) (q (w 0x1df63be87b31086 0x8da3c4c4110165 0x3fc08087a70b62 0x13bc0fc816491bf) (w 0x25f649582c092f7 0x1c8233fc67f0e41 0x19fc2ee497f8e2a 0x8524c1c2151303)))))) (q (q (q (q (q (w 0x261608681d712ba 0x8624c3c4110bb9 0x36c23a49899236 0x263601d809c9317) (w 0x1c6a4c7c3c307d1 0x11c42ee4991918e 0x1cac349871b0582 0x170413f82250d0e)) (q (w 0x17744c882249327 0x165a4c8c5c104fe 0x9fc11245e38bc6 0x9fc4be8224932b) (w 0x23ce479871c932f 0x1c7c33349998582 0x85c0a5899b8cfa 0x267608681d70996))) (q (q (w 0x267e12e859b1325 0x128a25ac4b5120d 0x260410b49a185fe 0x166c13484111303) (w 0xccc47d86f89347 0x1c5435e46f98a76 0x23ee12d82c68d7b 0x1a2a4d2c5cd0bfd)) (q (w 0x894345c72f0e2a 0x1c4c31e49a78bea 0x149a4d4c0010ce2 0x26ae24f84a30336) (w 0x1772334c7150cd1 0x8a24d6c6490e3a 0x85a4d7c6510d0e 0x15d424c49b1840e)))) (q (q (q (w 0x26d6290849e9367 0x126a4dbc2070449 0x191c32249b9821a 0x165e10885968c8b) (w 0x52a323c6db0d81 0x26ee26586c1821a 0x26da4dec21102fd 0x17042ee49bf84fe)) (q (w 0x10cc14889a69383 0x26642ee49c38b82 0x271648d82c09333 0x147c1a349c78432) (w 0xbc42b6856706f2 0x15b40ca85649393 0x27362ea817e9397 0xb1c4e7c8f30bb5))) (q (q (w 0x176a4e8c25d0b36 0x14144e845558aaa 0x18f400049d383ae 0x19440d7463d8c7e) (w 0x6f40da82da835f 0x15b41ad85288c7f 0xd4c2ec45298ace 0x4ec4de82348ca3)) (q (w 0x193c33649bd81fe 0x275632786908cdb 0x193c34249d7844a 0x26a64d4816a93b3) (w 0x892338c67102d5 0x15d424b49db8afa 0x1ac6358833293bb 0x1c124efc8f30bc1))))) (q (q (q (q (w 0x278636b87058e0e 0x278e30586131161 0x278c45c861f1165 0x26ee0eb89ba93cb) (w 0x1a742ae864f0e11 0x279e2bc85f48c9f 0x2732335c7070cd5 0x98c16049cd8a02)) (q (w 0x27ae2e6860093d3 0x26624f6c2070451 0x17044cb827f0ae6 0x27c6158860893df) (w 0x17724bec97d136d 0x27d610c89f38af2 0x1926324867d0e3a 0x19f63ef842b0fe1))) (q (q (w 0x166c392868313e9 0x27d639586648e3b 0x9f44db46878d0e 0x27164e2821693ef) (w 0x270a4fcc5050bb1 0x99c2ed49fb840e 0x75416349fd8a1a 0x2806134876293ff)) (q (w 0x280e2f887290ab1 0x16d2502c9110431 0xa142fa4a078b42 0x20c11a4a098872) (w 0x28362be84989417 0x1c5434286e30436 0x1a1639387210d3e 0x15620dfc1bf00bd)))) (q (q (q (w 0x14c037497992f2 0x283e29685f080a7 0x284605080a30cad 0x17c4509c7290ab5) (w 0x285e38a872e942b 0xad250cc62f0b71 0x24fa50dc16d02e2 0x25fc3714a1d8c5e)) (q (w 0xf9250fc5db12ff 0x10ec1f24a218882 0xf0c1f54a23878e 0x289e2248602944b) (w 0x12b42ed89290dd1 0x16ea494c48d0a0a 0x16644944a2989ca 0x28ae2d085b89253))) (q (q (w 0x153a516c62f0b79 0x14e432b454f8706 0x1c543814a2f8a6e 0x50a381c6ed0ab2) (w 0x16544b68235037a 0xa3c21a86569463 0xdbc1a7850d0512 0x156c2ac85f30be2)) (q (w 0x1cac38a86ff0e5e 0x49c25886e90dda 0x12b21b7c52d0b82 0x28ce28287038e06) (w 0x24a251ac0190139 0x28ca494c5c10a5a 0x22f2519c48d0a5a 0x15fc1f04a378872))))))) (q (q (q (q (q (q (w 0x15fe34686bf045a 0x1a342fc85790459 0x1bbc38a87070e5e 0x230c2ac45f98dda) (w 0x28ee2ba84aa9473 0xa4403d84390afd 0x15f4348822c8aff 0x17e439a84ad0d3e)) (q (w 0xa4403d8439146e 0x1a461d3848a8bf3 0x1c543714a3d883a 0x28fe27588a08dc7) (w 0x1bb2520c5030bcd 0x170450a4a17942e 0x20144678780942b 0x7cc14b48cf8ff2))) (q (q (w 0x1bba521c2dd05c6 0xe8424446ef8e0e 0x291e04588de948b 0x176a374c9f50dd1) (w 0x10e43cc49f58a0a 0x1b92524c8751172 0x133c2dd46e58e0e 0x7cc0bf4a4b8b42)) (q (w 0xb7417182950536 0x293e14a817e949b 0x29462d5829f0465 0x4fa51ac0231469) (w 0x4fe0de822f0046 0x25520dec5150bcd 0xd9c02541b7836e 0xd9e3228000845f)))) (q (q (q (w 0x2c405980431421 0x10ec1f34043819a 0x93413982dc8c8b 0x294e09e823692ab) (w 0x17e252ac1d90ea1 0xabc15445f98a5a 0x295e1c684888553 0xb0c52cc9270bed)) (q (w 0x12342564a5b8a5a 0x1ccc32383e094bb 0x10e41428a5a8c8f 0x297e13982308e67) (w 0x7543a74a61823e 0x1a7c34e4a6383ae 0x299639a82c30d3b 0x25024e6c9cd0c01))) (q (q (w 0x7644584a678c5e 0x1c543764a698ea6 0x1c561108a468ddb 0x291e136826b02fd) (w 0x29ae0b6817704e1 0x6ee52381bb13d5 0x29b628289df0585 0x29be3a181d91071)) (q (w 0x179232ec69f0cb9 0x17045044a71893a 0x2824142895a9413 0x18142c1860692b7) (w 0x181e21c82388c0b 0x4fa00fc01f037d 0x3fc0a0413f81fe 0x6fe27e85508283))))) (q (q (q (q (w 0x153218dc2f10635 0xbd4248454d89fa 0x51607f81448923 0x14920a1c0ff0285) (w 0x13ec293452589f6 0x46607e81188a4f 0x47208dc0fd0235 0x168c2da411d81fa)) (q (w 0x29ce2d285b68aa3 0x6da53ac5a30b75 0x13f42a741b781fa 0x29de315892c8a9f) (w 0x4b2289c4f30a25 0xba4183412d81ee 0xbe617382f8860f 0x45229dc4f50a75))) (q (q (w 0x23c1f6411581ea 0x282e2d28a0a87db 0x26f21aec2ef06b9 0x5cc4e449bd8b5e) (w 0x1a162ce86849393 0x24a2519c4c51465 0x161c5184929898a 0x29b62cc8a6c9463)) (q (w 0x28ba0ddc2d30375 0x13241b74a2f89ea 0x18e607a863886df 0x2321c6430001) (w 0x19bc0b540018c82 0x6ce33b81b282d7 0xcca320c6ad0665 0x1acc199466f8d5e)))) (q (q (q (w 0xcce35a83328cef 0xfea356c6cb07f5 0x1b3c1fd46af8d9a 0x1ace386858087f7) (w 0x160235ac7110b01 0x1cac35645818e1e 0x1ace38f86b28d5b 0x196a0d9c7070365)) (q (w 0x1b6c357465b8db6 0x196634f86588d5f 0x19020b5c71702d5 0x1c6433746418e2e) (w 0x198638986608cdf 0x1a8a331c7130cc5 0x1c4c355469f8e26 0x637d80008d47))) (q (q (w 0x1a9232ac6d10ca9 0x1b4436346a58da2 0x190e36886428d57 0x1a33bc6d10ced) (w 0xcf400346c790aa 0xbce1798006867b 0x1a177c2ef000d 0xb9400346cb90a6)) (q (w 0xbc6178800685cb 0x1a17ac2f5000d 0xd0c0034337866e 0x1b363ee80068687) (w 0x1a367c84b000d 0x218400346d19056 0x1bee43280068db7 0x1a383c859000d)))))) (q (q (q (q (q (w 0x204c003470d9086 0x1c4642780068e1f 0x1a389c847000d 0x1d1c00347178ff2) (w 0x1e3b380068e33 0xd1a38fc7af068d 0x1f0c38f4005800a 0x1b1e3e186c6868f)) (q (w 0x1b2a248c1030921 0x1eb417246cb8f82 0xbd608182f485cb 0x1b3a366c79f0d99) (w 0x1eac36846cf8f76 0x1b6e3e786da8da3 0x1c1a37dc7d30df5 0x1ecc38647078f8e))) (q (q (w 0x1c3e3d3870e8e1b 0x1c4a388c7bf0e21 0x1e8c38b47138f6e 0x1c6639d87188e2f) (w 0x8c2003c75b000d 0x16744ce471f937a 0x6ee16481ba8e57 0xb264ec82070431)) (q (w 0x9f4469892b0579 0x96c12e87768e77 0x82c10489a88e8f 0x85410c810b0413) (w 0x2294002885c8417 0x1a5437084988eb7 0x14144e982c70aea 0x1d9e265859d021a)))) (q (q (q (w 0x21723d5c08705dd 0x283410b47af810e 0x1c9c39089d90dc6 0x132c28285db0f83) (w 0x89a3eec59b021a 0x27d23fcc27d00f6 0x275411348138b32 0x81c1488a370e6a)) (q (w 0xeb42b2482b80f6 0x67c2f445658a2e 0x1762423c5251087 0x232c05c8813015e) (w 0x28dc39a872d0cba 0x14142e084390522 0x58c0c7811c9097 0x214e154894c909f))) (q (q (w 0x13cc0c383530cad 0x200242ac4990936 0x209a42cc8070a5a 0x1fe2430c28504fa) (w 0x98c3af47f9840e 0x211c2f2486584ba 0x17341e7835f108f 0x212a4cec41b11aa)) (q (w 0x96c39d484b8b32 0x81c50288d28e77 0x1b324dec27d1353 0x21c38b49d3810e) (w 0x281612d88ba93eb 0x283634086e50931 0x132c3ee82170aea 0x29e6282810d0b3a))))) (q (q (q (q (w 0x291c0dd82a305c1 0x25764ae82168377 0xb740f281f1149d 0xa6c17041e585c6) (w 0x6ee0dd82dc949f 0x1d9e0eb825d0ecd 0x1f763ee857914f1 0x190408786a105f1)) (q (w 0x10341c78499092e 0x17842ae85750b86 0x1b8446587051026 0x132c16386950d32) (w 0x43e0eb85050b32 0x17b42f4819512a1 0x1a862e686028c83 0x12b24a8c27305b1))) (q (q (w 0x29e6246852d024e 0xcce1c783930665 0x155a53dc58f0bd5 0x49c52e4a7d8a0e) (w 0x2a060eb82c694ff 0x2a0e27984f50ab1 0x2a1607b80f50295 0x1492543c4cb111d)) (q (w 0x112c3ad4a8986c6 0xd840f8804a9517 0x7c6034806f064e 0xc9a1b0c127095d) (w 0xd8c2f44a8d861a 0x2a3e18488c486c7 0x1d6a548c41f1241 0xfa4549c453089a)))) (q (q (q (w 0xf0c54885b10122 0x2a5e00286d0952b 0x8a254cc5790449 0x18443504125824a) (w 0x123429684aa9537 0x2a7e14585f4953b 0x3d407d84990f71 0x2a8e32e80b89543)) (q (w 0x1b4c4ea88d90cbd 0x141424b4aa58dba 0xb9c176884910be 0x13e42ed88a6954f) (w 0x170440948a789e6 0x2aae27c85d89553 0xf9a556c08f12b1 0x17142ee4aaf88a6))) (q (q (w 0x217212bc2571563 0x1844491408f811e 0x2ad604883ea9567 0x77e0ef816b0cf1) (w 0x2ade17c83670d4d 0x126255cc60d1349 0x13cc5554abb89ee 0x6160c285e09557)) (q (w 0x2972558c2511561 0xbe20d2c1a9034a 0x123424b4abd8696 0xcc41978398957f) (w 0x13e427a85f0865f 0x13e62798aba8663 0xb024eec9dd0bb5 0x1b3a128c25104ee)))))))) (q (q (q (q (q (q (q (w 0x61c0c24abb800a 0x2b0613985f4830b 0xf9a561c0fd05dd 0x20dc54b4ac58846) (w 0x2b161808ac4952f 0x248a563c5c90be5 0x18344824ac98a3a 0x19dc37b85129597)) (q (w 0x14ee37e853a959b 0x4ee2a0813b0971 0x150643780050e19 0x16c4188809307d5) (w 0x1bf634e82c08127 0x17da567ca590589 0x196c05d4ad1942e 0x23c54983e68177))) (q (q (w 0x89c2bc8924811f 0x2732549c8c711b2 0x186c0f981e70532 0x2b4e20f875a939b) (w 0x125a56ac8d90be9 0xd2c2ec8ad792fe 0x12ba1a5c5990a1e 0x12342638a7f06ea)) (q (w 0xc041f34375824e 0xe741d4875a95b3 0x2b762e885e695b7 0x2b7e3cc84331171) (w 0x16e2570c4d30b75 0x145614ae38c26 0x2b964ea86f29587 0x266620882631331)))) (q (q (q (w 0x19da4e7c9cf0581 0x1ac2573c42f084e 0x1992213c42f084e 0x184c2a841af835e) (w 0x2bae305892295d3 0x2bb60f981e702fd 0x1c1a577c62d127d 0x89a578c8a1000a)) (q (w 0x11d2579c693118e 0x2bd62ae89e193c2 0x98428689df058d 0x2a4e13f8a9293bf) (w 0x2bde19589530775 0x28c2248c4ff0921 0xf8e11083e311be 0x2baa46fc1c30a99))) (q (q (w 0x9345204a3186c6 0x29740a485589483 0x17c257cc7050932 0x15143004afb8b82) (w 0x146c20f88d495fb 0x10cc1428ace8a37 0x2c06376869695ff 0x2c0e2cf86130b69)) (q (w 0xb12486c59f1219 0x188c2dc4b019602 0x2c1e0d282c4960b 0x892009c013060d) (w 0x12aa183c27b0252 0x592584c37106da 0x112c1f24b0b823e 0x12dc25a84b8961b))))) (q (q (q (q (w 0x2c3e12e85da896b 0x13ac588c62d0b79 0x2c5602580709627 0x111c58bc39b0911) (w 0x14b42e088e49633 0x2c76359872c9637 0x280e29685c11405 0x2c7e2cf854d0c01)) (q (w 0x204a590c6210b71 0x25d2591c72d1196 0x1ec4254b258c2a 0x64c1b2804a9097) (w 0xc9a1b2c06900de 0x17044bc4b27879a 0x16ac4f549798a0a 0x2cae00c86cc9653))) (q (q (w 0x1792596c5a51641 0x16ac0dd4b2f8a2a 0x2bb452741bb853e 0x2936526826b148e) (w 0x2732527c5af14a5 0x8724e6c5a70a7a 0x185c4ba4a5393b2 0x233646684749663)) (q (w 0x9742828ad70bc1 0x22c1f44ad78b3a 0x2cd609c82309667 0x8e42e089ad0e59) (w 0x6ea4d6c41104d2 0x18444f541bb8c22 0x29363138a4c966f 0xfaa59cc61f0b71)))) (q (q (q (w 0x27259dc08b12da 0xdc1794b2b9656 0x2cfe040809c967b 0x17da5a0c02f01c2) (w 0x186c4a54b438a5a 0x2d1e1568a0a968b 0x184c2dbc4df0b6d 0x2d2e01181429693)) (q (w 0x12d25a6c11f0461 0x2d3e2d084cf091e 0x155a5a8c19505b5 0x1ca62968a0f0e52) (w 0xf3a5a9c2f7079d 0x167c3504b558786 0x2d6617f83ce96af 0x17ca5adc0e905c5))) (q (q (w 0x131424c4b5d942e 0x6141634b5f891a 0xecc244418584c2 0x3dc07c822496c3) (w 0x2d9613f886296c7 0x121a5b3c25d0fb9 0x2dae0778b698c5e 0x1cd432e82910171)) (q (w 0x20a25b6c8c90866 0x121c5b4861516ca 0x10e432583e096cb 0xafc2aa85f28c97) (w 0x1c2c34a872d0e36 0xbac103825d0d66 0x155613f85c105da 0x191a5a7c52b169d)))))) (q (q (q (q (q (w 0xba403d8a090872 0x1514302464785d6 0x2dc61da848496df 0x1524185c30b096d) (w 0x14f42ff4b738b4e 0x2a8c3614b758b4e 0x2a8e1e188d68d87 0x1ec17582e90c95)) (q (w 0xba436183e08c97 0xdfc06346c385d6 0x16b41f54b778912 0x127c0cd811896f3) (w 0xfe25bec9a116f7 0xba41b043f98b5a 0x115c3024b7f85da 0x13644264b818a86))) (q (q (w 0xbb417389b89707 0x2e164ec86e69373 0x2c0a5c3c30907d5 0x182c5ab4b8989d6) (w 0x2e2e581886296af 0xb12579caf30581 0x17044924b8d83aa 0x167c30a85b4971f)) (q (w 0x170458e8b8e9723 0x2e5627285b49727 0x18ec5cbca170955 0x2e6617682e90a5a) (w 0x2e6e4248599154d 0x17045cc884d1496 0x2c944314b9d90be 0x14b45cb8a0e973f)))) (q (q (q (w 0x2e5e2e082ed05d2 0x1b0a5d0ca7710ad 0x281a361c2910872 0x25a45bf4a07899e) (w 0xf0c1f24aa7954e 0xf9401283e89747 0x2e9e2d183c3174b 0x1a3a5d4c4c91731)) (q (w 0x2244ac465b8cb6 0x12aa4acc3c30b46 0x218c296827f15a2 0x188c30588571052) (w 0x2eae17682e90c3e 0x16d25d6c95905c9 0x28925d7c5a30c56 0x14542504bb18b46))) (q (q (w 0x125c46185569767 0x15562cd8554892f 0x18b442f8b8f1051 0xeb400248c38c3e) (w 0x121c245840106f6 0x9241238b1e976b 0xdec056846302ee 0x121c2458bb50802)) (q (w 0x92620080a8815b 0x237e2ff88df0c05 0x1b0c4314b1f8b3e 0xecc0028403163e) (w 0x92424183a70736 0x27c42880ad0196 0x21043c3807b108a 0x2b41ff80a8815b))))) (q (q (q (q (w 0x217c3238828815b 0x1854310862f10c6 0x21144208787015a 0x20a42aa87f6815b) (w 0x18bc431885f10ae 0x92630a86210c56 0x24543ed8ba91741 0x28b2201c27f0b82)) (q (w 0x130c2de455589d6 0x215c29684ab0d87 0x166c2c086ef0aaa 0xbb417582e9040e) (w 0x100c41487f70b82 0x1bcc4ea89948807 0x14b45d484b30af2 0x9fc09382ed05d2))) (q (q (w 0x211412485bc8aab 0xffc5b445819022 0x2c6451e80050802 0x15543ed4b6981d2) (w 0x160427584f110ae 0x100c42f8b691052 0x211412480ad10a2 0xb945d68909109a)) (q (w 0x2c6458f44039022 0x2d5c2da80bd09d6 0x1606224859f0b9a 0x215c3ed8599154d) (w 0x139427584f11092 0x16d4553c85f0986 0x100c431859f0b02 0xb9442280ad0492)))) (q (q (q (w 0x24244268811175a 0x100e17f849e815b 0xa8441489bb0fed 0x1bcc33680370102) (w 0x215c3ed812716fe 0x139427584f11092 0x204417285bd0986 0x2dfa2c0c909109a)) (q (w 0xf8435f86ef0d86 0x1ec17482eb085a 0x1b0e48a87da8d7f 0x21042c087870d7e) (w 0x24244268811175a 0x10ac5c74581815a 0x217c31188288d7f 0x283c2fb85c104fe))) (q (q (w 0x20a258fc42b0a5a 0x32c07181c7159e 0x88c04e878702ca 0x12cc03b807b023e) (w 0x1cbc35e86ed07c2 0xbac174852d163e 0x862111c42b05da 0x2194259c2070b36)) (q (w 0x1cd44ec87f70d7b 0x18b4461885f1052 0x10ac11188570c3e 0x13c42dd859f10c6) (w 0x26dc3fb4b69806e 0x20a439a827f13aa 0x10ac093862d1186 0x2c7c50b8b7e9187))))))) (q (q (q (q (q (q (w 0x230e46188570992 0x167c3058aa70b75 0x2da43ed88c310c6 0x242442680ad0b02) (w 0xb944088bad1082 0x16061e18a90815b 0x89a461c3130651 0x1d9232dc0b90cb6)) (q (w 0x255c10c4b1f84c6 0x24de200893696d3 0xfe2056c0ad10b5 0x141724ba98786) (w 0x2b7628a8adc975b 0x58a428c8511759 0x21425d6c09d0046 0x18125dac43b0882))) (q (q (w 0x21425dbc37b06fa 0x21425dcc447087e 0xfc1954bbb8736 0x2efe04088ea977b) (w 0xd6c1e7858d0bc9 0xf144b74bc186ae 0xc6a5e1cbc110a2 0xc942d18bc5806e)) (q (w 0x213455385bb065a 0x130c5ce4bc79212 0x168c34a85bb0dc2 0x76c13188410586) (w 0x1d143b2827f0c8e 0x218c42f88570f0e 0x32c07280ed1052 0x2dac30a86210c56)))) (q (q (q (w 0x191e20c8483090a 0x122c49f80e508c5 0x118e5928339066a 0x131442482fd178d) (w 0x2e742618907109a 0x217c5c7872d0dc2 0x18ac42b8423066a 0x118c317882904fe)) (q (w 0x2c9443186470832 0x106432384630c42 0x2482231c81110b6 0x2e6442b46478786) (w 0x130c26c84eb109a 0x191e20c86468e8b 0x81c3b2c27f044d 0x2e762de885a9733))) (q (q (w 0x12225cfcb9f10b5 0x15fc3c380e91772 0xba42aa81271052 0x1bbc49f88410d86) (w 0xba45cf852d0956 0x118c42d881105da 0x2e745c18b9d0986 0x118e42d8ba110b6)) (q (w 0x216c23182491021 0x118e20984048493 0x2d942e087450b75 0x15fe30a848110c6) (w 0x15fa361caa71705 0x175c36185b508fa 0x11f6124885b1022 0x2b42c1858708c5))))) (q (q (q (q (w 0x118e1248bbb08fa 0x106c5dd833f1785 0x217c3108249015a 0x192a056c85b08c6) (w 0x10fc43187870522 0xdec4208851087a 0x92440880ad176a 0x118e26d85ba815b)) (q (w 0x217a23ec3591781 0xe9c056457f9736 0x16744dc40ad8492 0x1b84325c7f70493) (w 0x21344248b7f0dd6 0x13c426c84e50fb6 0x1d162de84c31022 0x2132428c1d70ab5))) (q (q (w 0x217c26184d9172e 0x185c431842b0c46 0x26e605688450e8a 0x13243ed803f0445) (w 0x16844268b970447 0x217c21589b90b76 0x211430b862310c6 0x26e64088745015a)) (q (w 0x168442682231755 0x26e42f786350856 0x1d1405688450aa6 0x2132111c5bb1022) (w 0x88c26184d91756 0x21142f7842b0c6a 0x20443a28553015a 0x97410b42239372)))) (q (q (q (w 0x204436185ba9373 0x88c431860b0b3e 0x155443142238e8a 0x188c305884d1052) (w 0x250c36184d90fb6 0x13c453a45558b76 0x1d142aa88108d87 0x88e11188410b46)) (q (w 0x215c2aac4eb0b75 0x2e4a3a2c5a30446 0x211417682eb0856 0x166c4088207015a) (w 0x88c42b84eb1716 0x2b63fb87451082 0x215c3a2c61f1259 0x2b6056885f0446))) (q (q (w 0x13ac0568b111051 0x15b2056c22310ae 0xdf42b34223873a 0x37416048118ade) (w 0xdc1bd8326954f 0x216a5b2c08907ce 0x24c17240ad815a 0x2dfe1e383e885cb)) (q (w 0x263e2d8808b131d 0xcb25c5c59116f9 0xdc04e4b938766 0x216a5cdc087172f) (w 0x2e7627280ad1276 0xb9605683c305c9 0x15725cecb9d10b5 0x17925cfc5eb0a06)))))) (q (q (q (q (q (w 0x2e862e685150c1a 0x153a5d5c60b0b71 0x10b41f04bb58c2e 0x8dc15880770f0e) (w 0x2b417582e90466 0x1fdc2038ad685d7 0x47c1758595079e 0x213435c8967095e)) (q (w 0x15fc41484d90dbe 0xba45d5861710be 0x130c42482ed05ce 0xb9e05685a50b72) (w 0x250c370864b0fb5 0x21241748a9d0dd6 0x16ec17388630986 0x2e0c5ce80ad0b4a))) (q (q (w 0x216c05685a50b76 0xbae2d2855485cf 0x215c42d8555815a 0xb9442042e785ce) (w 0xa7c11842e585ce 0x1c8c58f881285cf 0x20a42e0857f0dca 0x18bc261886310ae)) (q (w 0x16e42dd8b250c56 0x217c2d28b9d1092 0x2b41728845165a 0x106c1e742e590b6) (w 0x6400d8b3a8aff 0x26e4414464b8b62 0x2eac598820510be 0x2a7408f8863046e)))) (q (q (q (w 0x1b7c4ec8967095e 0x1674124810d0dce 0x1eac3ed884d0fee 0x250c26184d91092) (w 0x155442b85bb05fe 0xb9417687ad05d2 0x926056885b0b4a 0xb962d284ed0b75)) (q (w 0x28a2174cb511245 0xfc04e42ed8b4a 0x6660cc81188aab 0xbca3c3c5ab13e1) (w 0x16b41f383e90632 0x1eb60f0892e8f57 0xc9419683831789 0xa2414786569053))) (q (q (w 0x21360cb81189093 0x91c05548578942 0xe6c1d3800490bf 0x24be1548b2890c7) (w 0x17940cf824102fd 0x82410c49f18bd2 0x16a41e38b0c8413 0x217e42f80c2878f)) (q (w 0x261e2e08269130d 0x248256bc2670bb9 0x49408a49218832 0x19c4321866100fa) (w 0x62c2f041158ce6 0x7141c5854c8cc3 0x99c3308216961b 0x2a12330c8cb12ae))))) (q (q (q (q (w 0x26e258fc9950d0e 0x2c7a4dcc0f501f2 0x1a4c15f4b1f83ae 0x26e62cd89b89653) (w 0x126259dc4f102c9 0x13ac3e24b518a0a 0x2e7604583ea9707 0xb025dcc52d0959)) (q (w 0x22c5d44bbb819e 0xee4076806e9783 0x2f160eb8a849787 0x3dc256852d1705) (w 0x1f425c1c4c301f6 0x3e407b899512ea 0x14f42d389ea978f 0x2f165e2879c9793))) (q (q (w 0x1ea43e88b1f0f89 0x3dc311860b0c3e 0x2b442564b1f81f2 0x2f2e34585f295a3) (w 0x24fa5e6c4e714e9 0x108c5074bcf8c2e 0x2f4e07782e097a3 0x1ef42e0842b141d)) (q (w 0x2f562cf85a10fa2 0x2f5e3e886170f51 0x17c45078b4f0f79 0x3ec07b8bb897b3) (w 0x170421585f097b7 0x1ee42828aa097bb 0x186c29e852897bf 0x87413487588a53)))) (q (q (q (w 0x1e842cd80f501f2 0x1f125f1c95717c3 0x13b43dc8aa10a0a 0x1e842cd84c309ce) (w 0x26e64dc87a09543 0x2f7e3d0859b17bd 0x18b43da8bd50f89 0x88e2a1822297ab)) (q (w 0x26e25f2c59f0b75 0x2f6c3de4be792ae 0x2f6e2cf85a10fa2 0x1ef44dd8b8317ad) (w 0x139426c879d0f72 0x16ec3d080f71286 0x1bac3338bdb0b72 0x2b825ebc7c917c6))) (q (q (w 0x26fc3d44bdb8b42 0x16f42d2862d0f4a 0x2f6c3de8b830b76 0x2f5c3e28b890fa2) (w 0x1bac34487a101ee 0x2f525ebc7c917c6 0x1f444df87a9145a 0x16f42d2859f0f4a)) (q (w 0x1f245eb84c30b76 0x3dc5f186890e5a 0x9344b24bd58f42 0x26fc51687a892cb) (w 0x93410a867b118e 0x167c2f487a50fa2 0x106c2da85830b4a 0x1e8407a80f70c42))))))))) (q (q (q (q (q (q (q (q (w 0x16f25ebcbd50f9a 0x2f6e5ea87cd0c46 0x15c410b825b0eb1 0x9fc34489a712ae) (w 0x1e943e8842b132a 0x3e407b85a50b3e 0x2f5c3da87a101ea 0x2f8e2da8bdb0f52)) (q (w 0x269c4ab85710435 0x3dc4ca827f0d12 0x2fa63d080f501f2 0x10ac5f4893b0f49) (w 0x1f345f1860b0fa2 0x1ea45eb87b517aa 0x27643794bd797b6 0x1ef42ce8b830436))) (q (q (w 0x3e427384db0f72 0x2e0e5eb87a101ea 0x15c42ce8bd90f71 0x19944ab88d90436) (w 0x1e740eb8a850cce 0x1f143d4842b1706 0x2eac59c8b050fa2 0x3d407c8b2d0f6a)) (q (w 0x130c5ea87cd0f42 0x2f5a5c1c5a517ae 0x276410d4bd989e2 0x2f8e2c385b897b7) (w 0x2f1e2618b1f178d 0x2f1c3d480e305c1 0x9cc03d81c70ef6 0x19ac5b18229150a)))) (q (q (q (w 0x86c33d8681118e 0x2c7c07a80f901ee 0x2e0c3d28bd90f3a 0x2f5c2618bd50f9a) (w 0x1ee23bdc7a10b3a 0x1dee5eb877b09ca 0x122a3d2c545148d 0x2d644234b1f86f6)) (q (w 0x1dee3bd87c896c7 0x1d625c1c1950a49 0x1ed43e885c11346 0x187c31586130f9a) (w 0x1ed63d080f501f2 0x1ec43da84eb0aa1 0x294c37945518ef6 0x14b412d84ad0f6b))) (q (q (w 0x1ef43e887a90b3a 0x136c30586230f72 0x3e407b893f09ce 0x1f143d080fb01ea) (w 0x1ec43ac84c30aa2 0x1a0410a40f98ef6 0x96c54287b98cd6 0x1e7458287a903ae)) (q (w 0x1e8407a875901f2 0x1ec42a887c50b46 0x1f3207ac4c30ef6 0x2f1207cc0f51372) (w 0x3e434086e51542 0x15443e28be70cce 0x3e607a87cd0986 0x2f7c2678bb90f79))))) (q (q (q (q (w 0x19ec34089670dca 0x15443e280fb01ee 0x2cc43e88be10986 0x3d43e680f90f52) (w 0x1dec3d885a30b76 0x15bc1be81be81eb 0x3d43e440f78ace 0x3b41dc848881eb)) (q (w 0xf3c190848281f3 0x71c12682e281f7 0x154650b8a0e8643 0x2f223acc9af0cf5) (w 0x167c5d5477b8c1a 0x12d62d084b48f3b 0x2a723d0c4c914f1 0x33c39d47a9898a))) (q (q (w 0x1ec62e68a308e77 0x26723dec59b130d 0x3744cc47c58c1e 0xd2e1a6834a8f93) (w 0x27721a6c0d715fd 0x74c4ef47cd8b32 0x117419f84608fa3 0x12ec2c284be88bb)) (q (w 0x12ee2cf8b4888c3 0x1ec225fc4c714fd 0x166c4d647b18c16 0x4342ce849a930f) (w 0x81c5ed4999891a 0x6c40d7814a933b 0x12fc09384c7034a 0x199c4ab821a834b)))) (q (q (q (w 0x6be08682070b3a 0x1264005835305f1 0x5344ce86e70936 0x167433986a5035e) (w 0x6942468127098e 0x12fc27a810d040e 0xf0435a41a581ea 0x1a7c17c41af8b96)) (q (w 0x2ada1e0c3530d62 0x61c0d283c1035e 0x1b9c24d849906a6 0x884056859d133a) (w 0x52c25f84f506ea 0x131c257814d0022 0x4607a848d024e 0x6be28e81f50add))) (q (q (w 0x167410d8b850935 0xf064ed84ac86eb 0x2aea0d4c1a9034e 0x2ac06445cb9116) (w 0x1e410782288d3f 0x10cc2168876841f 0x1e2c215879a8d63 0x36c3ab46b18d62)) (q (w 0x35439b46b58e72 0x267a35ac6b501a2 0x1438c4739840e 0x2c7c243474d8e9a) (w 0x267e1528a26933b 0x26b6011802707cd 0x26be00b801b07cd 0x195a4dcca130bed)))))) (q (q (q (q (q (w 0x126c24c83530a12 0xc3c511435381ea 0x1ec11549db8b5a 0x10d42f849dd8522) (w 0x10dc32b49df8b8e 0x16d221ac0f5086a 0x284221bc5a30c3e 0x3d40214a1181ea)) (q (w 0xdbe07a836e8087 0x82a509c0f5145d 0x3d442a420b81ea 0x607a800090ab) (w 0x18f21b3c0f506cd 0x3d4321463d81ea 0x19ce07a86728c87 0x19c233ac0f50ce9))) (q (q (w 0x3d40b5467181ea 0x195e07a865682d7 0x21220efc0f503bd 0x3d4104484981ea) (w 0x3d607a81148413 0x24ea08ac3fd08b5 0x168c59c4a2389ce 0x16ec2d0881a944f)) (q (w 0x35c4e34a2f9276 0x10cc2fa857113ce 0x13b42de4a31850a 0x4343ef4a538c3e) (w 0xfc0b34a7990d2 0x1bf439a4a7f89e2 0x35c1428a310dfb 0x66c0c785689463)))) (q (q (q (w 0x14b42628ad0950b 0x198c0964a9d891a 0x10ac2fb412d8ce2 0x167c2d0889c8cc7) (w 0x21fc00287129543 0x2aee2be84ac956f 0x14e41478bcb136d 0x43410d4aff8252)) (q (w 0x1e963d28b36963f 0x8d25d5c359064d 0x2ee62ca85870116 0xb7e0cf819505bd) (w 0x2f160b6817704dd 0x9f4113892b1175 0x2f262d28b38978f 0x179a5e5c2cf1455))) (q (q (w 0x22925eac4fb0a02 0x9c25b4bcb9796 0x2f5e27f84fd0972 0x53a5ecc08b046d) (w 0x1fa409389b70d0e 0x130c0e3802b02ba 0x2044ba82b682bb 0x8840ae809d0d8e)) (q (w 0xb34139817d02f2 0x16f44028bcb112a 0x207a0aec2cf114a 0xb3c452815d1282) (w 0x5f609389b682bb 0x100a343c5c10c75 0x25e24bac4ff09f6 0x137c2de49798a5a))))) (q (q (q (q (w 0x2f6e17f84a49797 0x12c25efc5a31451 0x13944ba4ad995b2 0x13fc27d8bda97c3) (w 0x2f6c0b9811897b7 0x143432b4bdb9116 0x2f9e27285bc8a1b 0x229430b859f0c01)) (q (w 0x2fa60ae84fd0a02 0x85c144818d0349 0x231c4ab820702fa 0x1b8424c866512ce) (w 0x131c246810d0cce 0x2fb63118bd497d7 0x22a42828aef1141 0x8d2577c24d17da))) (q (q (w 0x8145a5c2331696 0x2fac40f8aef042e 0x199c4ab86e10932 0x1234254815d02f2) (w 0x168c5f488ad098e 0xcec1a083450a82 0x2f6c3f4810d114a 0x2fb6045823095df)) (q (w 0x52c08f8127103e 0x5740e3810d15de 0x15043f48bdb098e 0x167419d8341068a) (w 0x280a0aecbdb100a 0x228455b85050856 0xd0419d862d0c5e 0x2c142dc88a9068a)))) (q (q (q (w 0x131c0e388a50b4a 0x1fa40ae8be9115a 0x2fac0a5415d97b6 0x57440f812715df) (w 0x71c402859d021a 0x22b43f48bdb098e 0x188c48a415d97d2 0x57445488a517b7)) (q (w 0x13144ba888a97df 0x24544524bf18986 0x2f344454bf382ba 0x119c2a08b1b0a0a) (w 0x2adc1cb8a150856 0x1d340e388a50c5e 0xcec1a2834103ee 0x22845f488ad0a5a))) (q (q (w 0x2fcc5f7815d03f2 0xd062cd88048677 0x7e44508bf10675 0x5760ae8bef0682) (w 0x81c0a8899b042d 0x180219dc59d021a 0x135410043418b4e 0x414250434589ba)) (q (w 0x266e08c84a08e9b 0x285627f84fb02e6 0xbc259bc5a7166d 0x57444a83130f86) (w 0x8c075809c8f87 0x5cc5eb84c1068a 0x225427f817909fa 0xd1601b87c302ba))))))) (q (q (q (q (q (q (w 0x22541a285a11149 0x118a0aec6c702ba 0x118e45283458b42 0x118c0ff84d30969) (w 0x5e427e8173114a 0x272231c15d09fe 0x279c11244d38116 0x96c3b846c791b2)) (q (w 0xf0c2bf47c3900a 0xfa64b683e8979b 0x8c25ebc08311d5 0x11543044be98106) (w 0xf7c1154bef915a 0x9fc5f7879297e3 0x13f4280827304fa 0x6240c684988a03))) (q (q (w 0x9fc2d488ac8313 0x4740b1418d8a02 0x14060b9803f12ea 0x19d24bac0910461) (w 0xafa5f7c24f04b2 0x13144bc4bf39236 0x2fd649d881e92f3 0x49c086859d15dd)) (q (w 0x2fde4028aef898e 0x22540e38a151116 0x14045fa87e908c6 0x2c0c4524a15914a) (w 0x14040ff8a15115a 0x14060ae817902e6 0x28fa50ac0dd0ee1 0x5e40b981ff0aa6)))) (q (q (q (w 0x1404278850102ba 0x1e4c4ba881e8a03 0x25d6139828504fe 0x22925fcc5b107d1) (w 0x27545f845018a02 0x22a457588ac97e3 0xb14126825d04fe 0x22940e384fb058e)) (q (w 0x22b227dc15d106e 0x1a4c463899517ca 0x14040ac88a5023e 0x2014103815d106e) (w 0x13ec0658a3497f7 0x5e4110814517f6 0x2fd4402850108c6 0x5662808159114a))) (q (q (w 0x7fc45285611275 0x5640a0815d02e6 0x13ee231850102f2 0x5e40ac8a730281) (w 0x13ec45284630a02 0x5cc0ff8553147e 0x22940bc815902ba 0x1b043748a5c82b3)) (q (w 0x231c0eb8b2882bb 0x2d7c4b481a482e7 0x1f741338255021a 0x1dc20bcc59b0a0a) (w 0x1cb446588050f7a 0x22a453a886f17ba 0x12d444a852d0c46 0x13fc27e862f10fe))))) (q (q (q (q (w 0x185c456862d1142 0x1f0c16041ff8b7a 0x1dc439a80dd0d3a 0x24ec40f827f0bee) (w 0x225429681ff106e 0x228427f84fd096a 0x29d4437842b0c3e 0x188443f860b115a)) (q (w 0x4140b044638b7a 0x49c4ec87e9042e 0x81c39c8735023e 0x9742cd8159171e) (w 0x29d4437842b17ea 0x118c45481ff106e 0x13fc27e84b5112a 0x12d64028be5115a))) (q (q (w 0x1cd427dc9d90d79 0x201427ec27f0d0e 0x16842d28895103e 0x18ac45081ff106e) (w 0x12d443f8615115a 0x16ec23188a90b7a 0x10262048a1283ff 0x19ec4b387a1147d)) (q (w 0x24543f4810d042e 0x222c2ce820703fe 0x1694456881f17c2 0x28ac44a8b050b3e) (w 0x188c5ea824d100a 0x12d626c81fe88c7 0x1c8c4b386e315f1 0x13fe246871b0e42)))) (q (q (q (w 0x13fc2ec84110ee1 0x166426184f10fd2 0x14b428285c103fe 0x185c456862d1142) (w 0x22a425a85b9112a 0x13c43f444ff88c6 0x13fc50c887e8a03 0x1af651f81fe89ff)) (q (w 0x1cbc37684bf0a01 0x10ac35e852d141e 0x207c2d0889503fe 0x17042d1886f0b4a) (w 0x22a427f859f115a 0x2d6c3c946e388c6 0x56449485f9049a 0x49c48a87e882b3))) (q (q (w 0x1b8c43f86bd02b2 0x22b444a881f10de 0x16842d985a50b46 0x7fc26184ff0b3e) (w 0x222a0acc4631152 0x5660ff815909ca 0x19cc1398ae7134d 0x118e126825505b2)) (q (w 0x204c2ac82bb0c75 0x1bbc46586ff0e62 0x14b428286eb12ce 0x10841e742bb8b82) (w 0x17e608f897489ff 0x2b3a280c50103fd 0xfa64ba83e90846 0x1af4371c7671009)))))) (q (q (q (q (q (w 0x7fc272888b0a02 0x1ba60ac8837142a 0x1e4c390c27317d1 0xd34567881f023e) (w 0x10ac4028aef02ba 0x22a43ce88ad0a5a 0x75c2618a150dd2 0x1af40ac88370a02)) (q (w 0x139444584d9112a 0x1b8c45446e983fe 0x1af4272888b0a02 0x56441b8a1503fe) (w 0x63458087a08dc7 0x47c1f4418d83ae 0x207c045880502ba 0x1e74456852d031a))) (q (q (w 0x21bc2d18a150dc6 0x139444a888b0dd2 0x75c0ff84c309b2 0x1af40ac88370a02) (w 0x14242838656831b 0x634592887e87d3 0x280c26c88948dc7 0x20dc0eb81ff0986)) (q (w 0x222c282850102b2 0x21fc59088a90d7a 0x1ba637188ad031a 0x136444a82bb0f51) (w 0x20dc0ff84c307ae 0x1b8c45686bd02b2 0x25e42fc8a328ecf 0x1d9c43784b5112a)))) (q (q (q (w 0x75c59088a90dd2 0x14040ac88370d7a 0x1b8c456818d10fe 0x2fdc40f418d9116) (w 0x75c2d085a5112a 0x14040ac88370d7a 0x63444586e3115a 0x636017809c82b3)) (q (w 0x5660ff84e502b1 0x7fe086859d042d 0x12d63438927057d 0x166c246810d16a1) (w 0x10bc29b85f08a03 0x14de0b586f4885f 0x176a2fcc279158d 0x283a35ec5c504aa))) (q (q (w 0x9e433946e38b82 0x28ec31d46e98506 0x1d9e1dc856a8deb 0x283c3b8c5750959) (w 0xec03747938a5a 0x18f603e863c8f87 0x6ae0d581b10959 0xafc4db8149042d)) (q (w 0x1fa634e89d513b2 0xb62402c0df1719 0x564452481f81c6 0x20de0eb814e82b3) (w 0x21be086825b0429 0x21fe12c81110429 0xc920a4c14914b9 0x1b6a445c4d50766))))) (q (q (q (q (w 0xa7c11a4895806e 0x16fc56082349143 0x3fc0bf45bf8b06 0x8d411b82950536) (w 0x172454f48a582b2 0x22b614e82dc9153 0x18e24b4c5350bed 0x18e60868207020e)) (q (w 0x22824bac04f0051 0x16ac11d48a18b56 0x89411e870a942b 0x17662bc85d8847b) (w 0x129251fc0e50ead 0xa7c54d41998332 0x3fc1194a738b56 0x14f41a04a9f8202))) (q (q (w 0x12c609384b09583 0x46257cc0870db5 0x56414c45238a46 0x5fe0ac817e8533) (w 0xa5a1aec15906b9 0x56438f429782b2 0x26ae0ac89aa8e3f 0x6da521c1591485)) (q (w 0x56415441b782b2 0x291e0ac8a468553 0x792429c15910a5 0x56432041e582b2) (w 0x160ac80048c83 0x2732576c15915d9 0x56452649cd82b2 0x6ee0ac81ba949b)))) (q (q (q (w 0x24ba4f8c15913e1 0x5643d6492f82b2 0x218e0ac88628f5b 0x14a2561c1591585) (w 0x5643d2452982b2 0x8f6106823c82b3 0x1c3a3d2c27b0ce5 0x143884a5194a2)) (q (w 0xf601e83269603 0x129a594c0050e2d 0x146627181170a32 0x40400180ff14a1) (w 0x245c2c7860294a3 0x245e2d580830562 0x2dba5a8c0e30ead 0x123424c4b5b8566))) (q (q (w 0x16442f80c696df 0x9742f0485f8102 0x2f862bc821697ab 0x17725f4c2630eb9) (w 0x123424d4be197c2 0x28fe51f876a97eb 0x2fde3ab80e10e6d 0x6ea4a7c087129d)) (q (w 0xcfc34f41bb94a2 0x2dc439e4bfb8a9a 0xab4153817e97fb 0xab60028006854f) (w 0x40407f89710f4d 0x25c657c88248f4f 0x5fa57cc0050d99 0x14c42ad4295852a)))))))) (q (q (q (q (q (q (q (w 0xa5614d829497ff 0x4c6098803502bd 0x57c0b284e30239 0x3006072878e8537) (w 0x300e21f84471651 0x2e422a7c54f0971 0xabc4f84c0589ce 0x301e0688796855f)) (q (w 0x2412062cb0d0189 0x2d3c40049058c16 0x204a2f8ca0f0be2 0x20442e48e391c6) (w 0xe8c1d7875a969f 0x302e1dc848a9813 0x15aa606c4470eb5 0x113c3ad4c0f8a8e))) (q (q (w 0x28ee2968a3a9823 0xf82536c1db14d9 0xd45df4c138d72 0x305631585bc977f) (w 0xd437d4c1789da 0x12841af85269833 0x76c3994c1b8946 0x307e0c18558983b)) (q (w 0x17241068b1d158d 0x14c409484ac841b 0x1436285850c963b 0x592610c6211229) (w 0x15d41a9484f909e 0x30961cb87509847 0x129e28b82fd094d 0x145e21e84450eb5)))) (q (q (q (w 0x22ca608c4571821 0x1182613c881164a 0x276410c4c298a56 0x30b62c284a29857) (w 0x1bea617c0810e1d 0x2d7452e4c318102 0x6d60da81449867 0x156a61ac16702c6)) (q (w 0x144a61bc38d038e 0x88c18d45378a6e 0x30ee1d0875a9873 0x30f64e088db0d7d) (w 0x122a062c5a70189 0x3144cf43ad875a 0x2edc3ad85d3126e 0x3a4243848906b2))) (q (q (w 0x31615284490c0a 0x282a302c43d0eb5 0x44432b49378562 0x282e1808c28933f) (w 0xb12614c3970ab5 0x1d6a61fc0df03b6 0x220a620c415083a 0x1ec4114c43947a)) (q (w 0x9d43d24c458f2e 0x311e2a489a48f4b 0x296a624c2851685 0x29cc45b4c4b83b6) (w 0x313e04086d0989b 0x314640d8b2d10f5 0x206231cc10b0c71 0x231c11e4c5389ca))))) (q (q (q (q (w 0x18041c386a0847b 0x18fc5a543878b9a 0x7042a6463f8466 0x315628e82988d43) (w 0x1ff462bca77100d 0x15b629f856c98b3 0x308a456c0e31159 0x17dc2fa85350a66)) (q (w 0x148c25145339152 0x31542b344a3893e 0x148e4e6853d0ef6 0x2b0a29ac03710b9) (w 0x173c57682fd1022 0x5922fac4a1093e 0x17d23d6c9630f5a 0x14540de8add0b16))) (q (q (w 0x152e2a58b368beb 0x1e4a454c03f12c5 0x10a4b1c96711b2 0x12f2021c0b3008a) (w 0x135429140458a9e 0x30421f88e68167 0xa642a54523818e 0x17d22a5ca4704da)) (q (w 0x111c5bb454f89c2 0x239e17e89b48beb 0x5fa2b6c39d0ad9 0xaac0bf49b58a3a) (w 0x14e0f480528557 0x2dba0f4c53f0615 0x249c4f3430b898e 0x265c561c2c10a7f)))) (q (q (q (w 0x215c0de4add84fe 0x187c28a85830b0a 0x236449241bd89be 0x24964a0882090af) (w 0x27aa59bc8c711a5 0x28e45af454d8a9a 0x2dbe041809c9473 0x2d0a227c44f15f1)) (q (w 0x211a5bbc17d0d16 0xe1c2a64c2386b6 0x3156120826e8a9b 0x300a611cc230bc9) (w 0x18842458489083a 0x1814243441d81ca 0x316e08382168c0b 0x86229fc53f138d))) (q (q (w 0x3176103827f17e6 0x129a617c083185d 0x131c4cc44a789c2 0x2dc60768b709333) (w 0x7a209dc5af0275 0x166c56b41e989aa 0xaee26282ba95af 0x14024fec59b13f9)) (q (w 0x8840dd4501898a 0x2c3e2cd8b0e8377 0x27e25eac59b17a9 0x166c33049f98b32) (w 0x1436279850c8cc3 0x3121f4c4f307d1 0x4a40d440c58c3a 0x576263815c8353)))))) (q (q (q (q (q (w 0x8322dfc58f0b7d 0x131451c420d8512 0x4608680109473 0x14921a9c4f906a5) (w 0x12742f4819f125a 0x161c1e7835f0b7a 0x16e42c1841b0bca 0x16745f5435f8c42)) (q (w 0x217e19f885e893b 0x2c625f5c9e511e9 0x15f44eb4c5f81ca 0x14b45a18ad10e6a) (w 0x17b42e889b48afb 0x139444945d18bd2 0x275e21c8c48936b 0x42488c91102f9))) (q (q (w 0x20fa008c9670cd6 0x12c2568cb91145a 0x1a24375822907b6 0x2e0c1714c49824e) (w 0x314c5164b838bce 0xf6c2574c53901e 0x1a24375822b095f 0x303621f8c0c98c3)) (q (w 0x1a7a1b1c3631245 0x13240a542b38566 0x1a7e2d38c468297 0x2c5a302c99d0c09) (w 0x18146208923888a 0x1816441860f1886 0x1ea229fc53f0581 0x27543768b9907b6)))) (q (q (q (w 0x2e6258bc7350e5e 0xf5c1ec84ab15ca 0x14b42628b171686 0x1b1a58bc27f091a) (w 0x1dc431d46c7918e 0x105421f84869883 0x16142c98234882b 0x311e18982f09887)) (q (w 0x2e62631c0810e2d 0x44c1044c6580ee 0x8262ce887f042a 0xe1a43fc5cf108d) (w 0x152c4774c67853e 0x28f4606848698d3 0x220c31488f10f2e 0x210c46a48f19076))) (q (q (w 0x3fc11b48438b9a 0x47c4b948d58202 0x111c02a80c692e7 0x123c26889a098d7) (w 0x2b4e20b8ad298db 0x16342e78a910eb5 0x2c7e2ce8b1e98df 0x2ca2638c38715a5)) (q (w 0x3d223ec99d08fa 0x2b4103810d020e 0xce422d40f58442 0x107c5944c73866a) (w 0x4844db4c75882e 0x103c32b4121851e 0x148e0278522881f 0x31de0eb81db0e79))))) (q (q (q (q (w 0xc5c260838b0051 0x31e612d8bc6862f 0x24c203ec07d0249 0x852092c6250836) (w 0x19d429d4625821a 0x1c7e14a871e8a77 0x27401587b902a1 0x1ee65f981fe82a3)) (q (w 0x2c7a5f9c20703fd 0x59a63dc68912ae 0x31f63f6803f09ba 0x2cd652382cb1669) (w 0x692633c5ab18cd 0xf141e74c7f92ce 0x31ea641c4171903 0xfc4bd4c85840e))) (q (q (w 0x321e0718a4c92f7 0x32260b68171056d 0x566136829902b1 0xa6628e81910ad5) (w 0x15ae407825b0ec1 0x2d7a14cc37b0531 0x32140be4c8b970a 0x323e4ec8b1e991b)) (q (w 0x1674086830b0dce 0x13ac2da4c91840e 0x324452081fe9927 0x6f42da4c95840e) (w 0x32662d781e8992f 0x303a5c2cb850429 0x303e1358a4715da 0x16ac49782991349)))) (q (q (q (w 0x10f45ba42998a86 0x2dd622b8b5a925f 0x2e022e8ca470ba1 0x161c5484c9b854a) (w 0x230607788c0993b 0x267264fc2ef079d 0x75439d4ca181de 0x173c5388c829947)) (q (w 0x32961a382f294e3 0x291a653c1fb02c9 0x244464a4ca983ce 0x2e045ba82aa9223) (w 0x2dd612d876e8557 0xb12655c0eb1499 0x13542b64cad8392 0x32b61418cac8adb))) (q (q (w 0x19da16fc2df0a49 0x49c4b1452593be 0x32c608f8962995f 0xb1c16081d30f49) (w 0x14bc18188ec9967 0x97c0e682c6996b 0x32de5c583ce84bf 0x32e61d5839f15f1)) (q (w 0x17da65dc52d13bd 0x13a41964cbd8526 0x18f265fc2ff007e 0x1644473407980f2) (w 0x330627489a08c7b 0xfc17f8c470651 0xd6c1ab849e988f 0x31b407e8c4686af))))))) (q (q (q (q (q (q (w 0x1431e8a90893f 0x320c19483790636 0x18f617f803f197e 0x311e196801b0649) (w 0x2d0a5ddc25b1775 0x2721ebc7a907ae 0x23641eb4c199832 0x13a431e43d792ce)) (q (w 0x330e0e9855898db 0x331630f86271075 0x331e44e8c911125 0x332612d80dd1389) (w 0xd4a33cc16b0cf1 0x37c39b4ccb8b92 0x246c0ff473781ba 0x246e06e825b058e))) (q (q (w 0x1f5a299c96b0a65 0x1c1a4b5c7f104fe 0x27240bf4ccd9682 0x174c2ea813b096e) (w 0x14f44e683410b16 0x1b2a09dc29f0c36 0x207443683c30126 0x75c27887e68683)) (q (w 0x12de261889f1506 0x2fe413984230bed 0x6fc54245d58462 0x1b2e0b683350752) (w 0x22c2218c43108e9 0x32da4e4c8850c56 0x75c48d4a8385fe 0x2e3c23589c0999f)))) (q (q (q (w 0x19ec4ec88d90e4e 0x91c0fa817e88d7 0x31ac02a80c31786 0x14e07683a100a6) (w 0x7d614781291865 0x8ea123c5851355 0x9b42f64c33804e 0x283458f45ed8a3a)) (q (w 0xbbc4a3888a941b 0x222e0028af11602 0x1302635c5b11739 0x33462d683e50b22) (w 0x17625e6c2ef1799 0x15c42f045738ae6 0xe2402e45d98bbe 0x1bb40a484988bbf))) (q (q (w 0x280c396872f0dc2 0x166424686e30a5a 0xec39f41498a0a 0xa5e136829699a7) (w 0xf9262dc26718b5 0x29f266ac2f105e6 0x2b543494a7d8726 0x335e12d8a3095ab)) (q (w 0x2bb266cc25d1461 0x170c2864cdb8422 0x75c25a450d8b8a 0x337e316894099bb) (w 0x27125bec4df16f9 0x167412e81ff08d6 0x11ae13f8207021a 0x1f3c5b38c1b0f75))))) (q (q (q (q (w 0x40c07e816f121a 0x33862728b030f8e 0x58461a80390405 0x3fc07e800302de) (w 0x133c60d416182ea 0x5bc2eb8b670f76 0x80e3e3810301fa 0x2a7c46a8c2f0569)) (q (w 0x5d4001870f0b4a 0x11ac3e7417b82f6 0x22a430f87b70d9a 0x13ac001892d14ee) (w 0x1c5c36887d302f6 0x11ae3e58b890006 0x168425c855f1455 0x3f426f84a101fe))) (q (q (w 0x264c3db44cf8206 0x18ac3e98207024e 0x16d4581870f0d9a 0x166c00182ed1286) (w 0x128428a87cf04ba 0x157e08180fd09be 0x176c3dbcc2b0e4d 0x1f4c0bd85c1040e)) (q (w 0x133c388855f0b3e 0x14543e7859b04ba 0x1eec26f84a10a06 0x1b4408180fd08d6) (w 0x11ae00187cb0e2e 0x12a40b0c4f102c1 0x1f2c2f7817b0442 0x1cd462044cf88d6)))) (q (q (q (w 0x132434689d50dde 0x133c366812702fa 0x17bc296817b04fe 0x1f1c00187170da2) (w 0xafa0bdc7cb08d6 0x33843dd44cf84ba 0x1a3433589bb0abf 0x1c5c0bd86fb02fa)) (q (w 0xc36881270f96 0x153246ac46b0f8e 0x157a2a6c59f0c16 0x9cc2a687cf16ce) (w 0x11ac3e3817511aa 0x1c5c0bd86fb0952 0x157e00186d10f96 0x8842af81610f3d))) (q (q (w 0x5863e584a908d6 0x1e7c2afc4f11151 0x1f3c17686cf16ce 0x1bec0b0870f0f3a) (w 0x1f2c38b86d102f6 0x58623587c70006 0x1120bdc4db1151 0x3fc51584d90c16)) (q (w 0x1f3c2d081750206 0x1efc0bd86cd0406 0x1f2c38b846b02c2 0x195a022c0030da2) (w 0xc7c1f5416186e6 0x3f427089a082f7 0x106434842038206 0x10643188930863f)))))) (q (q (q (q (q (w 0x11ae148868686e7 0x5e43dd84e51341 0x157c366810301fa 0x11458987c70006) (w 0x31244ab8c9489b7 0x2f9c3d985830d9e 0x1f3c311893f160a 0x1f1c29684c909b6)) (q (w 0x1f4c2af86cd1626 0x2cc402282070006 0x52226dc0450f96 0x1b3c3e78691898e) (w 0xbb458286cd0f8e 0xe0421c855f1626 0x5bc2d288a5185e 0x1ecc52887d30202))) (q (q (w 0xc38780450e2a 0x1e8c26d800310ba 0x5be13487dc8203 0x2b1a0eec67903b9) (w 0x2ed42de44db8512 0x13642d084bd0972 0x3fc02281010f7e 0xd3207fc1750206)) (q (w 0x154c07f41758a5a 0x12b400984aa81ff 0xbe635382f88027 0x81c33d80110d01) (w 0x12e631789148023 0x2e8a25ec29116ed 0x238c2ac455f8882 0x1414262852d0b82)))) (q (q (q (w 0x167c27885b48cf3 0x104c24346a78c2a 0xc07f885c8f77 0x1f3e2098b5881ff) (w 0x2f323e9c5a307c9 0x1f4c42e48a581fe 0x1f4e07f82f305e2 0x1c5a454c5a310b9)) (q (w 0x2e3c39a89d51732 0xfac03b808b0e1e 0x108c22186fb1152 0xbc445286db0fa6) (w 0xab2221c0ff05e6 0xd0c2218ab701ba 0xab607f8337067a 0x16a4387827f0df5))) (q (q (w 0x96c38b44438b62 0x24fa3e9c2c1000e 0xcf41a1875b0c16 0x27ca452c0ff066e) (w 0x232c1e789c7080e 0x166c12e82c10d2a 0xab417982ef0e2e 0x229607f88a50db6)) (q (w 0x9f41c0845519a9 0x229645280ff0b52 0xbc44528b9d0e1d 0x229607f85a905e6) (w 0x335246ac4e51355 0xed401e48e38846 0x76c0eb87190d9a 0xbbc5498693058a))))) (q (q (q (q (w 0x1bec15680ff05e2 0x22c22f870f114a 0xbc41f58077010a 0xd0c19e88a505e6) (w 0x1f4a01ec42301fe 0x1c445a187350d3a 0xab4211803d0b5a 0x1d6a01ec8a50df6)) (q (w 0xcdc01e8cd50b46 0xf607f8343067a 0x110c142877d07d5 0xbc445286fb007a) (w 0xf61e880ff05e6 0x22c3be82910e1d 0x22a41f542ad87a2 0xab407f82f305e2))) (q (q (w 0x110e2bf86da855b 0x1e4a2bfc4c9195d 0x1a344ea86ef0e6a 0x335455a845e8e33) (w 0x2a5c50e82f305e2 0xd0c19b833d007a 0x117e2d185ef01fe 0x1f4e11c8b050db5)) (q (w 0x1cd44ea88d10e2d 0xbc41f580770fa6 0xab401e8a9705e6 0xcf422f870f0b46) (w 0x238c07f8343066e 0xab642e80ff0b46 0xf454b86170b71 0x3fc19b8343067a)))) (q (q (q (w 0x217415686fb0b52 0xe0430386fa807b 0xb744568273053e 0x1c3c36f824d11b2) (w 0x1b3c0bc85010fba 0x18bc26c84e50e22 0xf42a080ef145a 0x3fc1a18337067a)) (q (w 0x28a42728246807b 0xf43688b670b96 0xcf417783430aa6 0x1d6c2eb80ff066e) (w 0x3fc19b833d0686 0x3fc17982ef0886 0x15cc2ba8a0c807b 0x132c086868513f2))) (q (q (w 0x166c46a86cf0a0a 0xcdc17a85530bae 0xbbc17983cf080e 0x169458242ad81fe) (w 0x81c54b870f0703 0x2502221cb1f10de 0x81c38785a50bc6 0x1c3a22fc2f5040a)) (q (w 0x169437d87110f42 0x2a5c5828b310b42 0x110c33d8967199e 0x3fc1a1833d066e) (w 0x172c27284a28887 0x1b6c003845f0886 0xbbc17a83cf055a 0xf455b814705e6)))))))))) (q (q (q (q (q (w 0x3fc1a18337067a 0x10a432b400790ba 0xca4278885c807b 0x1b3417882ef007e) (w 0x1e38b80ff000e 0xab622380e510bd 0x256a221c0ef1215 0x2e9417a445f81a6)) (q (w 0x1c32251c5910b0a 0xd43864541810e 0x12340d58b068ae7 0x178e0038af08b97) (w 0x10f41d3c3a710c6 0x1854243899d0916 0x1a5446585d88c0f 0x17644798a808fa7))) (q (q (w 0x232c4f981fe90bf 0x37c4ff48a592ae 0x255c4658be09153 0x238e2ba85dc91a3) (w 0x5b40c7819b01ed 0x22745508ae081ef 0x256e24989b49217 0x46a4c9c12713d9)) (q (w 0x1614201495b92b6 0x4640cd895b0b76 0x75c0a544038236 0x256e2268b7e8297) (w 0x26762cd825d1389 0x22da267c1d7099d 0x33c3bc44038806 0x209c1038861133a)))) (q (q (q (w 0xb8c0cb811c90c3 0x18bc07784e702b6 0x30624d5c83f15a2 0x21824e2c0e51862) (w 0x21861af88b91276 0x253c4ec8933104d 0x286c5af86fb0dce 0x139c449811d0a0a)) (q (w 0x9744e2879b10c2 0x22e42cd89ab0572 0x41460b835f1166 0x1de2430c345113a) (w 0x81c10f807b18f2 0x24f43cd88271286 0x87413487789267 0x9419f8af6929f))) (q (q (w 0xb3c12586fb0152 0x5943d681f705a6 0x2a401186fa8153 0x16f42dd85830b12) (w 0x247c34140a989e2 0x1ac42cd894f0822 0x22dc2de8a7511f2 0x253c2828c8a9357)) (q (w 0x65c15b82db11f2 0x4742ce816d02e2 0x26ac273815b1126 0x32c0758755072e) (w 0x81c054809d0ef2 0x2274082893d104e 0x20fc4308887068a 0x22cc45b84031266))))) (q (q (q (q (w 0x56e2768b108153 0x22dc499883f0152 0x2a6201803f0806 0x10444d180a50161) (w 0x7443d289e50caa 0x1a0c326820703b6 0x255c34a82c1058e 0x83a052c25b042a)) (q (w 0xb1c05281c71616 0x1a545a087550e6e 0x85433d8957118e 0x1de4150883f04b6) (w 0x209c10f86fb1862 0x414455893b0b76 0x2184443803f016a 0x22dc054891509e2))) (q (q (w 0x1c9c5ea40a58806 0x296052880c8153 0xade2d683151441 0xeb218ac48d06e9) (w 0x36416343ad8832 0x18ac5e5440384c6 0xc5608683148cab 0x58c61a80270655)) (q (w 0x16f453f803f0ac6 0x12a405282e509da 0x9d463042e59216 0x14443798957034a) (w 0x97464884fb03fe 0x1234263880d040e 0x26844138893024e 0x16142d2821f107e)))) (q (q (q (w 0x2fac27585bb0c5a 0x242c052855311ea 0xb9645b82e50fe2 0x12a626f861f192d) (w 0x9fc27dc207138d 0x23d6131859b10c3 0x242e3ce8b251109 0x242c443835f1171)) (q (w 0x22444c287ee9267 0x253e2d282ed1286 0x26861af8b9b0db5 0x1d1c4d080cb129d) (w 0x11944a089c911d2 0x2b3a4a7c35f1016 0x226c458852d03b6 0x1d4c13f890914ee))) (w 0x394076883d1492 0xd7c59280cb01de 0x26861e884651266 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(2,119860593524871),(3,1097841),(8,93393320049403090404974596),(9,886463599641382996314285588558),(15,113260906135695),(30,17614238573117501033245926504272347180),(33,386578382959305066761281567925472439017489),(34,1573027),(41,4888617854600751663623987992338568),(60,14647106643980540108804),(62,11437373169107428777991),(71,1117010918779699359),(73,118211594346631),(82,17047003262),(84,15938549889018276356149),(86,1491011),(89,77380661434357071432130722),(93,129660762420795607546511374),(98,9408956502255955615903),(122,421967749017621098016838501415330152333316),(123,77380624486820780614983845),(124,1153054010859307153),(125,9445782428162425848018),(127,1335409),(128,1335399),(135,20771479608898340437291402634765606944),(138,8265145769249180598430),(140,11544101029),(141,15302197413),(142,15302230181),(144,11437553313092724973609),(146,139104395993248),(150,262460819745340580137078677510),(152,792729753027379335),(157,631423777865825845540898136226),(159,105014636109975),(160,1035927981531660455),(161,1035923583082487942),(162,1035927981531652230),(164,314474553079782138637319913513),(165,89464680079549715785760804),(168,396186151126750249011279896612),(172,77078356160951919358484642),(173,136905372475561),(174,33249260523574189116170278),(176,2150170653798176453410861072367660),(181,1751958533056086060),(183,4612194980714175078429),(185,11474383756343523115049),(186,38387564200849226951163935),(188,37783101291044110716018729),(189,9076847541189870796937),(190,11437445230550093045801),(191,102266259734690),(194,940931148534666665823371108384),(196,107598678058756990325727277),(198,87970997739655),(204,8707894651363544858765),(210,886396201694690895436865437737),(212,108210298305266000844955695),(213,13208337187768711503919),(214,1396146124410445839),(215,77380587593332631719485585),(217,128452426897000134244352014),(218,1035927981732978822),(219,105015844151461),(221,1148557006153900192),(222,9335174033410109513896),(223,1144045712428351662),(238,262462633281657466569179332624),(239,277330607695589446404865884176),(242,77378373745326065200660625),(244,1108018014988288207),(248,62871448399896604811837576),(250,314473646274736963223181254703),(255,11363649245956354228265),(257,16175112355),(260,6247244631740855199448113017634822),(261,51177630859696522518938014279056826374),(262,38387674912839417496821815),(263,1396163716931960851),(266,169328817643556),(271,136905774579798),(273,9445881516150992003248),(279,15906209933),(280,104465886920854),(284,1720444885033271358),(286,124825870961233410323308582),(287,15348127970173423058976),(291,76171440408285519812329668),(292,67),(296,11806479192865621934111),(299,14020088509750529450013),(303,11806208965891655467037),(330,869299743725289634),(331,9334921801041160978591),(332,633902378470253115977607078050),(333,8892123371631763832968),(336,106113543618696),(339,860288145685758111),(340,1148522920622260386),(341,77380661380295180246335647),(342,123708950962311),(343,633902378470293655521213210786),(345,631416523462150734003743932558),(347,1040455223410835663),(349,108505778346419773397311553),(356,1950122414352818229),(367,633897844408075202315341512864),(370,17047625854),(371,1148524020133838998),(372,77380661434330680401559725),(373,16712081591),(374,16711983287),(375,13221773446),(376,13355991174),(377,14161297542),(378,1859718),(380,224305472905220),(387,11437445232199360462895),(389,107598678076772488547999780),(394,31435871794160492026937385),(395,609136323133350497794323972231),(397,1035945575865442438),(399,140752589529248),(400,1153027618216845361),(407,1513271053555212304),(408,210015244607582),(409,123314603042287727034376258),(411,13758644358),(413,257522055762161382530610438152),(414,13892862086),(416,7181353014),(417,14698168454),(418,16711999657),(419,119860593524899),(421,37783433336941040001228877),(422,4685968444011913281567),(425,3969690555134157295794631275832246199942234148),(427,1044961022799651021),(430,9445746390018014355616),(431,16980582625),(432,108202698242201285109932073),(433,9445881522749269713084),(434,8154397717272777048200),(435,1842008532686258180),(439,172884213875445638383925584918761343156265),(441,1085491219013312672),(442,31435797993673398306619428),(448,139104932602039),(451,9445881522749001294014),(467,1080987620258488526),(470,1153054010859167904),(480,886458763938104537795170590758),(483,140202431144134),(491,124826276857168574034927678),(497,69521167678161807717236870),(499,122060220711062),(500,279807395833728110513388732462),(502,140202162249863),(508,127008023134358),(509,130568489947322884614144026),(513,11806479192864883712017),(516,21104030009139818081447655068085469228),(519,17614238568165740544017971682778382365),(522,9445872500154771439775),(526,9335174021313266442292),(531,119688342092277903713206338),(535,14093884496543895789647),(536,106389051208812818512216095),(538,2576128491667288936085707345477676),(539,1139547611097530583),(545,1148541614937571521),(551,77077249176143169047486504),(558,1144037465621446814),(559,38388006850631808615440401),(560,1071984270166769830),(561,79404434030883806236469449231226834069769747437486137863678820390),(565,115457101809203891151495199),(574,633901772974231070991765995572),(584,15436906723),(587,2353039321721917269672125079879748),(590,89767428043307229095829545),(591,127558852845737),(593,15235530967),(595,132506520756388),(596,1139547611097505960),(599,108202698242201286250643479),(600,108202919607636518030991401),(601,1387177408733831221),(602,314474553079777614144354091056),(603,13577925166514477817921),(604,136904298733737),(605,140204444623077),(606,314470925933343350887830331423),(607,13208364209366676987945),(615,96718677764131257546350633),(617,118209782218888),(621,1720444884026351671),(636,13134604256868827963428),(637,35061247124809994245414944),(638,38388006967746290789048373),(639,9298167939327006965956),(640,107599010140683813456879657),(646,37783470270965980770877486),(649,13429734148748914294828),(651,1148554259522642124),(652,1085493417432424617),(653,1153061709319905485),(657,4564012633351515192303627590049927),(658,8215321714056394086118746592215106),(659,1135039063399170220),(660,5172638443557316751253578446143660),(665,34897321296803364116982549395270428462564669423647),(666,2031753),(667,277331515939669825596911108140),(669,277332120402588641210264829996),(671,314471832295536067992506245152),(672,117660026331222),(677,9408979015304142626978),(678,77078356174462170967818414),(679,77380587593330981445533858),(680,13245334269153927553118),(682,11342708886),(687,1108009217821368518),(690,77380144857964065217847501),(693,864791188107345973),(694,1153054011261837488),(697,117659086692438),(702,314470925970277392872976605222),(703,124826276857168573564903465),(704,16980304077),(715,9224480046622017282231),(731,1153058410315260133),(735,14094442976435948740702),(741,886461786031288140784654999584),(744,77380587593326033643094178),(746,115460348697398782632910958),(748,1711436585126035516),(751,1004398385019617423),(753,1080983771162443910),(758,9445872508950931841197),(760,945861454095482350678500425780),(762,77379554422519023688474774),(764,1720444884026400827),(770,1148557009844699232),(771,9408961005855583207584),(786,1387164214594281513),(796,421971238626495623837783361260723659489286),(797,14093884496544566927422),(798,9335097462869789950121),(799,5192905994554511962466671706652840),(800,77380587498732848208527522),(801,1823994134176776196),(802,1013430327111630998),(803,15101255885),(804,15385147571205036277813),(805,118209782030471),(806,3514653),(807,11843318661460032880688),(808,114852565098911131373248581),(810,136905372770529),(811,262470492037476332793191841836),(812,3547421),(813,232751467765222564116929134614),(814,3547423),(815,115463853326531619990200342),(816,15385147558008279416877),(817,14093884489946423287870),(820,3449129),(821,3481897),(822,3547433),(823,14499618272979467206722),(824,1783483730447679532),(825,1819512527466643500),(826,1842030525603495980),(827,14942340130748496445506),(828,38388006967746293205008432),(830,9371909852130196578344),(831,3121461),(834,14056905430107817418788),(835,14093884498193834369086),(837,3137847),(840,38388006967746293205286953),(846,3547457),(847,9445881522747994783951),(848,1080995317645164711),(849,3252551),(850,3318085),(851,140204444491945),(853,3318105),(854,124826092304153396034289690),(855,129661795582611912733114394),(856,1144031963700273247),(857,15385134060406556999730),(858,86871083065377),(860,3383639),(862,14020088509751603191861),(863,115457101809195093984813111),(864,89464348029142593159110694),(865,16711868585),(867,15237582613717973393446),(869,76775681921134051743604901),(870,11275386920),(871,15301918820),(872,12885999680),(876,3514721),(877,16912531580),(880,3416421),(881,14093884498193834369118),(882,3481957),(884,14905541226988472623148),(886,3449191),(887,3481959),(890,7748766872050630666602952947974206),(892,2271904730338006202848682145497134),(893,17046749310),(894,1724914395572043808),(897,279807698323500495343442067494),(898,3481969),(899,16107225200),(901,15237560107816880586802),(902,14362394710),(903,12214911030),(904,15436136550),(905,15033483360),(906,14429905059),(907,1097780),(908,93998668456996079970009126),(910,1927609366165815349),(911,8523265057398753345686),(912,100616455315519),(916,314473646385435442613838397520),(917,279804976653788186214161260582),(921,2576145825245690521095919175467039),(923,79171347292193),(924,38388006895667805359087654),(925,26296534901074886576562205),(930,16980582641),(931,138542827675701),(934,1062977070778040357),(940,1391642524783001622),(941,136354073264332),(946,11437553318590417354774),(947,77380144857966263972266129),(952,13208422760010325221414),(957,1148557009375518910),(958,10134143006),(963,9408965508355497320607),(964,85838345315539250143535116),(969,945894393560867997995703713830),(974,17114833145),(976,108203546837467422882455593),(978,14905446628856175190060),(979,140198672515126),(980,13208440776058035019846),(981,1040453574143000726),(982,8560158547195238596744),(983,16644497559),(984,1148557009912176828),(986,13245284695469139050532),(987,1715935233729536050),(988,250083535267882063511752671273),(989,1153045214564933792),(990,14020097521897922011165),(992,943345372769193743531072987172),(993,936845490254913678),(994,9408979020254294057170),(996,37783433390982034291671069),(998,940942028867007175288410374204),(999,125909182669010),(1000,37783212016539602115731488),(1001,1445724207111176252),(1006,4612194980714644938793),(1012,8782570580117619737042018246213673),(1020,11437373174605322559519),(1026,11806353092076256960529),(1032,9445818463007429746864),(1033,14020088513050473963580),(1039,869299194305052831),(1044,8818588628804915822788),(1045,4686035992508094652447),(1051,89464680084053315413131272),(1057,1153061709319733421),(1059,77380587633869427754893516),(1060,2576128490155799620174094440783916),(1061,2576175538829464527169595507990557),(1062,12684951717),(1063,1044960469218279560),(1064,111225344864159681416273961),(1065,9408663734191759048854),(1066,3969690553638714945877731433676775144420655140),(1067,15237582629113283747895),(1068,1080990362929848372),(1070,2031750),(1071,309519165960660268824102510624),(1072,38387674710156541732233248),(1073,123709689569415),(1074,8389140541),(1079,11363649248705133223965),(1087,77380587588826833874542796),(1093,557138912068617926374031491174),(1098,16912556156),(1104,1148524020133937302),(1106,1032479775975969645672121409577),(1107,1711506404651393084),(1108,11806353092076122742801),(1110,1153027620096893087),(1117,11806208974138932191261),(1118,14093884498192558907423),(1119,1720444882952806462),(1120,1148541614803255489),(1121,1044962120297414791),(1122,1148536116574019782),(1123,3383607),(1124,14093884498192760234015),(1125,3416445),(1126,14056855885013754445856),(1127,1013432525395492894),(1128,126035128903311657187844132),(1129,11437373172956055117855),(1130,76171514195260165181767876),(1131,140202162667679),(1132,3383679),(1133,3137917),(1134,314474553190408551085338230815),(1135,633902378359595187678180262094),(1136,123709488226454),(1137,14020088509750999482428),(1138,2535603292889062664220725840937040),(1139,1139538264443338957),(1140,1157562001754161216),(1141,123705729663112),(1142,13208364209916567396422),(1143,1148557007965921468),(1144,9335169514957343031326),(1145,3121473),(1146,38388006751547119590703133),(1147,1157565308677881920),(1148,141295700901952),(1149,11806208970290171740189),(1150,106113677393950),(1151,675614717339238430),(1152,1153054010859307228),(1153,9408708759741464232078),(1154,1148557009912299708),(1155,16712007911),(1156,2040039),(1157,140204443664480),(1158,140204713124072),(1159,7932847631706153353351),(1160,5192923331756370241040753789149225),(1161,1148518521434792086),(1162,17181909161),(1163,1153061707239055519),(1164,1062975421309026473),(1165,250093206785087918140614320157),(1166,19647332235247981995261984),(1167,15827743316089871400992),(1168,15101214925),(1169,1153061707440578720),(1170,1153058409911550006),(1171,3137857),(1172,38388006967746293205008422),(1173,2629943),(1174,17181909233),(1175,77380661420846272550281435),(1176,1153054010859290784),(1177,136897654390880),(1178,140754199494742),(1179,1148554806459515039),(1180,3023207),(1181,16712007863),(1182,16711606441),(1183,17181909207),(1184,17181909175),(1185,16712122537),(1186,9445818439365111021737),(1187,14430036130),(1188,1107986125593690175),(1189,1153061705292841119),(1190,1148522370866495638),(1191,136904298651772),(1192,869298093987987519),(1193,127557107761288),(1194,1153027618216861757),(1195,3416373),(1196,16711868551),(1197,1108005919286091926),(1198,287221736372624968617094840352),(1199,88517129011252),(1200,963858837386477632),(1201,124826276857169123925016614),(1202,1153060607592603709),(1203,3383655),(1204,14093884491595489198127),(1205,9371765736939972976680),(1206,116010759012502),(1207,9335052421375286984858),(1208,138548599554102),(1209,1107986123713830951),(1210,59847953106111429574983815),(1211,1153061707440586911),(1212,38388006967746293205024816),(1213,132504104542374),(1214,19647332235249081842450464),(1215,3121509),(1216,309521886338902304169849667620),(1217,37783433390979285176983588),(1218,34155880939183128199897120),(1219,38388006895683748747452445),(1220,1445719256087306290),(1221,106389051217826614903808017),(1222,10738647185),(1223,14899929271),(1224,2576175539735826751410799137669158),(1225,11437445226701668032534),(1226,11437553318590417354790),(1227,38385793119740276106379296),(1228,13134545706772720951337),(1229,8707908163813707710632),(1230,37781330218939061262123040),(1231,17614319690372888063741565640496234533),(1232,9187491947142523314231),(1233,37783433305389451108974621),(1234,9445881522749001547998),(1235,38387896201690914952200230),(1236,35062058781549237465686047),(1238,122060220457095),(1239,122060220211335),(1240,11363716799950899028004),(1241,107598936367221066481573924),(1242,1144051210187161700),(1243,1396149973036736550),(1244,314470926191642825358326612016),(1245,89464680070542517336350758),(1246,35062058795060036347797535),(1247,11437553318590417379366),(1248,14020097521899197399100),(1249,38388006895662307465281567),(1251,35061247124809994111172640),(1253,9445818464106941382829),(1254,9408924972108614082722),(1255,309521886338974364513270726688),(1256,37783433354935644281241632),(1257,100616589467688),(1258,3547447),(1259,115457101755155196991250463),(1260,3547445),(1261,127008694296791),(1262,11437553330685045162015),(1263,1720444884026613847),(1264,13614134027244725207072),(1265,1157565308677881968),(1267,1720444882952634419),(1268,11806479192865823260701),(1269,9445881522749001547966),(1271,314474552304843223513463832608),(1272,77380587633858430155210914),(1274,12282159156),(1275,11437274089915827929119),(1276,14020088513050473963612),(1277,38388006895662307666608159),(1278,14020088513050473570349),(1280,864759852227338293),(1281,314474553079800153585719427120),(1282,11806208971390018904093),(1283,140754200355045),(1284,14093884498192089227295),(1285,1044962118283944007),(1287,14093884496544566927454),(1288,2150128559605231334346751075393563),(1289,314470321470415540720478142508),(1290,9408695262138332397718),(1291,3137895),(1292,136905708282049),(1293,1144019871287582878),(1294,136904298913985),(1295,13171538285660035973180),(1297,136904567087273),(1298,135254360244374),(1299,139104932995287),(1300,16712122597),(1302,136904768757953),(1303,136904767750198),(1304,4685909879624235917343),(1305,38388006967746293204910118),(1306,11208491143),(1307,14093884498192089145375),(1308,287236245327382478658266857508),(1309,108203546882508916916019270),(1310,1153060607928934560),(1311,88517128732700),(1312,1153060609605869629),(1313,77380144655277888233537695),(1314,9445818456959444705440),(1315,1139516821281816738),(1317,16711999717),(1318,9335137974922383736992),(1319,1040432131183132807),(1321,139104932995241),(1322,1116971880008785961),(1323,1153045214564450385),(1324,1445725306757038142),(1325,2576145825245948775514051426254880),(1326,13208364209916567396390),(1327,100616455241791),(1328,100615380787239),(1329,1080943079768596521),(1330,14130498728526183006240),(1331,136904298733751),(1332,9298239956233342033961),(1333,16912982191),(1334,2535581005434108737882547497992209),(1335,8855301925678172479529),(1336,9445872504553489531099),(1337,1148557008100139191),(1338,16712007895),(1340,8412679160296561352741),(1341,1139540462862303411),(1342,111225344864159682825822285),(1343,136901010202788),(1344,11806425149670160670752),(1345,127558718554280),(1346,8892402627796626940069),(1347,1117018059497611305),(1348,1080994217999442092),(1349,9408956492909435797708),(1350,936862535100989575),(1351,140202162667727),(1352,16980263117),(1354,1139547059596484767),(1356,1396183508611162150),(1357,9408979023552426025150),(1358,38387564200851427920691238),(1361,17114521759),(1362,13023973324872827199510),(1363,11806353092076257116189),(1364,14020097521898996146236),(1365,1711436585663029340),(1366,1108003719927292039),(1367,968387732626989206),(1368,14020088509750529499195),(1369,1148557009039663292),(1372,9408979023553701462238),(1373,13208364209916566986790),(1374,178126320082948),(1375,107598678076773038438522948),(1376,9445881521099398504638),(1377,38386863053418398359117856),(1378,118207567093831),(1380,9445881522748665594029),(1381,1148557009375428796),(1382,2271899778577775274351287710793772),(1383,38387453479834795660148768),(1385,139104865722574),(1386,1445725307562344510),(1387,14020088513049064284205),(1388,886432171444096440866301599782),(1389,136355616866513),(1390,38386863053417298511839264),(1391,9372080983420290474079),(1393,140204444664049),(1394,2941239),(1395,122408425186410819356295234),(1396,1148554810352271575),(1397,1148557009912430780),(1398,1085473625552068770),(1399,38387195256937462955900969),(1401,19647332235249081641074710),(1402,2292179711696774801765023678332960),(1403,72544109475047531231707272),(1404,981897982156013608),(1405,1720444885033402462),(1406,77380661420849022000152751),(1407,4686022490505305563183),(1408,1035947774888738918),(1410,139104933036225),(1412,13208337187768711651407),(1414,131957436235919),(1415,14020088513050138124341),(1417,16712081601),(1418,62871669684270893737582728),(1419,314470925933374893678213390389),(1420,1153045213557817503),(1421,2576175539736601708340871393149008),(1422,108203030288100962167349295),(1423,1387164214124494889),(1424,139104933036257),(1425,14130768977492731273276),(1426,17114800353),(1427,121509995135112),(1428,119860593524788),(1429,756696557357809704),(1430,139104932864183),(1431,9445872513900143747292),(1432,17114800321),(1433,1108007568553951415),(1434,626455997522892332621903347847),(1435,15237402452140222750751),(1436,139104933036273),(1437,1121493075581255816),(1438,14161297545),(1439,87971601645703),(1440,10671497351),(1441,14093884491596093440062),(1442,1148550409084076191),(1443,1121496924476006559),(1444,1148554810687889637),(1445,74357424264358147099312296),(1446,104465886789671),(1447,16644300951),(1448,106113676853276),(1449,14765670469),(1450,14765711556),(1451,1148557009912316094),(1452,15369732306),(1453,9445881516150320652447),(1454,1616862093402554430),(1455,107598678099293235598630948),(1456,1153054010859307168),(1457,77380587633869427217940684),(1458,968387732627292295),(1459,4612194980714980483113),(1460,1878064820314873906),(1461,1121520017173348545),(1462,314474552489265612859512143894),(1463,100616052662408),(1464,123709958094993),(1465,1148545463832297679),(1466,1035883993750806581),(1467,314470925933343354736255344681),(1468,1040449725517054102),(1469,8560320698773868445861),(1470,9187564042126802583720),(1471,1108007568822427798),(1472,9445881516149314142367),(1473,5192923331761425220952177470046368),(1474,196266852524068),(1475,1108003719927685270),(1476,17114800369),(1477,1044961021792911528),(1478,11806208975237504303121),(1479,14093884498192558989367),(1480,140204444549345),(1481,1085495068646211720),(1482,140754200477925),(1483,10738647175),(1484,11437553318590417379350),(1485,12282232967),(1487,7464553207369674258477302384558128),(1488,1148557009375502556),(1489,135254830145734),(1490,1108007568553951367),(1491,136904097587335),(1492,15503909014),(1493,995408230879887496),(1494,8560050448708949573767),(1495,1121528813937500375),(1496,136903627686038),(1497,9335137996365948010660),(1499,1153061706366836926),(1500,118211661512887),(1501,11806208975238309601309),(1502,127557309087913),(1503,123706400825479),(1504,15503909047),(1505,8892344050210917433480),(1506,12886450351),(1507,19647258425752038611853334),(1508,139104932995255),(1511,140204444410049),(1512,14094316844858177626215),(1513,1153045212618539184),(1514,14020088505352482988085),(1515,123707340349576),(1516,1108003718115508390),(1517,139104932602025),(1518,14093884498193632993367),(1519,16711983319),(1521,17181909203),(1522,17114800360),(1523,17181909221),(1524,756673461237555240),(1526,118210252169382),(1527,15089914069593136472110),(1528,130869725246509817381969958),(1529,11363649245956488470569),(1530,107598678058758090038738980),(1531,88512699531280),(1532,999917327058518166),(1533,39881687938962269401209586782764712078),(1534,68010268698575905854128144),(1535,111225344837137533896097839),(1536,1026944420903944222),(1537,1013432525396369460),(1538,1148554809546907817),(1539,1116979575516307485),(1540,1117016417277452433),(1541,9445818456959310102673),(1542,1117016417612955807),(1543,5192923329041194462796328870584482),(1544,1148554259388268703),(1545,15237433991083321770006),(1546,136905372795105),(1547,136905372737705),(1550,2576145825245690521095918101717009),(1551,111225344864161882049978405),(1552,139104932864169),(1553,77380587633869427754893521),(1554,1116971880009179217),(1555,1121528257067221088),(1556,111225344864159682556985361),(1557,1950122414352801842),(1558,1112516666678870180),(1559,10671546422),(1561,74356280566225577106915463),(1562,70126183859670450447646854),(1563,13577744987886713684072),(1564,5192928280801204129447879286063238),(1565,9150670551779823460556),(1566,2576175539736011340463570250334263),(1567,11806425167262682431505),(1569,124807321936022),(1570,1116992773749923863),(1571,127557309071495),(1573,2576145825245948775514051426123793),(1574,9335169516063365193854),(1575,105563787812928),(1576,9335174024054931456054),(1577,9187491958685784604726),(1578,105565935607980),(1579,136904298070068),(1580,136896714637364),(1581,93091900318791571029205033),(1582,38387674710156541732233264),(1583,140752589545631),(1584,1029997548557217048855180664870),(1585,10671546420),(1586,11437661439067005837365),(1587,9445881522746383933623),(1588,9408979015305954599074),(1589,118211594469559),(1590,1139537164931612841),(1591,139105067270350),(1592,77380661434360920729690302),(1593,1008928926440464542),(1594,139103053660212),(1595,756683909819277361),(1597,1400675013006606377),(1598,1117019712993394728),(1599,1022569606016082725675769102377),(1600,14765744324),(1601,16980336836),(1602,1400675013140848681),(1603,9335137974922383736991),(1604,1144019320927789214),(1606,3800484176835083935785),(1607,1950114167545806889),(1608,3984960646211910934569),(1609,140754200477937),(1610,6247616059698610531864942471454761),(1611,77380587629366378151846056),(1612,1085494518957596855),(1613,9445881516149314166943),(1614,16980566221),(1615,120960373244038),(1616,1153045214430617793),(1617,215421213909605466986906886161),(1618,981900731069595782),(1619,8892375571561427640456),(1620,9335137974922786513058),(1621,9335137974922383736977),(1622,11806488200064071442464),(1623,1022576860013929463193736241193),(1624,124827752659750363341840478),(1625,1000352269977598010409483690016),(1626,108203030288100962368938063),(1627,1044961022396891304),(1628,981899629007347752),(1629,14093884491596093415511),(1630,14093884489946221633567),(1631,15369633961),(1632,125909249368228),(1633,111225344864161882050142253),(1634,141304224686144),(1635,628943061603883831368224251945),(1636,287231407963689860433635999773),(1637,32519827695370897247811887619988051895008146866212),(1638,131952066830448),(1639,279804977834402324929709416477),(1640,8781690632659889864870),(1641,9194340368),(1643,4685909879623765975069),(1644,4686035998006323879967),(1645,8892199938873414262946),(1646,314474553079777614144354091049),(1647,136905372475575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231c525817d1135 0xaf408686931122 0x1d1c0ea80d9123a 0x27215ec77704fe) (w 0x22561af89a1112a 0x89c6428be71121 0x12e414882070fde 0x225403b80810f32)) (q (w 0x20f4474893f10ea 0x1b6c40584651266 0x2d043cc49a186be 0x271c0ed80cf0ea6) (w 0x26ae13f820718ba 0x2e6443a80771129 0x1cd427389d514ea 0x15c42ce85f31122))) (q (q (w 0x226c458852d1356 0x1ddc36d8345182e 0x1d1c232893304fe 0x22561af880b1342) (w 0x1e6404e8077178d 0x1d4c5a080ed005e 0x1d1c44a87ef057a 0x1b6c10387771342)) (q (w 0x1194499835f1016 0xbc4a78824805f 0x34c5c6402f86be 0x217e432885e857b) (w 0x225619a833f0841 0x168c499c94707c9 0x253e3d183c31012 0x13143ea8c6d0ffd)))) (q (q (q (w 0x20224d0c8010992 0x253e4a789a11212 0x1fd24d0c4110ebd 0x167c5ca49ab9432) (w 0xe842098b28938b 0xeb46018489090e 0x107420a847c9393 0x105607286210836)) (q (w 0x107633c895512f1 0x9cc2ed88db0d0d 0x71c17182e1049a 0x17042cc8505083a) (w 0x18ac07289c8883b 0x255627385bc88fb 0x1fec504868b13b9 0x1e045c88baf101a))) (q (q (w 0x1f54093847d09be 0x20044a087f312aa 0x2fc439a49c9940e 0x75c343857d06de) (w 0x1fdc4e488070992 0x25543ea81271006 0x168c3fd8a071002 0x2e44406827f0b6a)) (q (w 0x28b43fa89410fe6 0x10e42be436f89ca 0x201c20a84c90f02 0x9fc1b7880b0952) (w 0x168c40687f50ff6 0x13942da8b91145a 0x20043f987d5024e 0xdbe503894112aa))))) (q (q (q (q (w 0x49c2648abb1329 0xbfc46a44158a5a 0x12a62c385851242 0x10543ea84e70b76) (w 0x1cd44ea872f0dda 0x1884405827f0d0e 0x1854406862f0fea 0xdbe1b7862b100e)) (q (w 0xdbe1b782ed0fe5 0xdbe1b78a4b1001 0x12fa02fc1c500bd 0x1f4c201441596ba) (w 0x22f446d89f891ab 0x168c5d149c98b82 0x27b6592880c93cb 0x27ce232814918b1))) (q (q (w 0x212c20e80cf0fe9 0x27cc3ea8c17100e 0x1fcc2dc85a11002 0x2504405875f119e) (w 0x1ffc261841b0832 0x11dc4f6842306de 0x11de23b85bd08f2 0xff422084191651)) (q (w 0x8e223bc4770ff6 0x1c5c46c8a3514be 0x11ec43288130e36 0x16944fa85b91356) (w 0x1ffc2e084230fe6 0x2c8a23cc9ed06de 0x11ee2e08b8f10ca 0x18bc20e85a11001)))) (q (q (q (w 0x11ec3fa895f1356 0x108c1b787ff08ca 0x302a23cc47913da 0x75422f447b81da) (w 0x201c315893088bf 0xaf2409c47708f2 0x204c4af8b8f124e 0x27b421184650522)) (q (w 0x11f43c08c170faa 0x201c315847b0e7e 0x1fca15ec47708f2 0x201c31582bd1282) (w 0x235215ec02f08f2 0x1cfc3af886503b6 0x1414232895f01da 0x2c6a23bc36f0ffe))) (q (q (w 0x166415e847714ae 0xdbc3ff802f0a0a 0x20342de84c3100e 0x16e42d08801164a) (w 0x11dc20380fa88ef 0xaf42de85b90b0e 0x3ec2a98c5681f7 0x11de044871681f7)) (q (w 0x200423cc2bb0f51 0x11dc1f387ab0602 0x219460e447b8f46 0x32c07687810e7e) (w 0x19e223ec09d11d6 0xec01f8c7710ca 0x1fd4310880b1002 0x201c30a880d0c5e)))))) (q (q (q (q (q (w 0xdbc3ff80fb0c56 0x1f540e38b3a8b43 0x1fcc13f812712f2 0x47c2d0847d13ea) (w 0x216426282bb14ba 0x202c23d87fb1002 0x201c31787f50c42 0xdbc3ff82bd0c56)) (q (w 0x242407d8615101a 0xaee552847481f7 0x202a15ec27f1539 0x188c49f436f8f3a) (w 0x283a23ec80b08f7 0x1a8c33784270b8e 0x2a6420a44278d52 0x12fc37989d5024e))) (q (q (w 0x4260848352882b 0xf0c1a9c94707d5 0x2122048c091097f 0x283c4ef85710212) (w 0xa241b58a7d0e62 0x1b7c37f86ef051e 0x12343d08a9d18ea 0x10ac3ff8847195e)) (q (w 0x201c42c8a91024e 0x1fcc3fd84c309ca 0x16f449685830b0e 0x188c582894108fa) (w 0xdbc40688030fee 0x202c1af87fd0faa 0x15f2084c9091002 0x11f6264827f024e)))) (q (q (q (w 0x1cc4374838f0a49 0x1bbc28385090ab6 0x2a7452e87030dfe 0x1234296842b12c6) (w 0x8c404187808a4b 0xad22bec273050a 0x914070802900a2 0x8c411b809d0e2e)) (q (w 0x1ea41808cd313ea 0x1cfc5a1872f0dda 0x47c2be89b9072e 0x1ffc3fb88030a4a) (w 0x1fcc2d285bb09ca 0x14b4264842b08fa 0xd7c3fe89091002 0x4243fa81d71016))) (q (q (w 0x1461b7880d0faa 0x1e8c048834d0f01 0x1052122c7d503ae 0x1ffc12287f304fe) (w 0x1443fd85a317be 0x1fd43a2880710b2 0x24243fe88010212 0x203440587d506be)) (q (w 0x426361805186de 0x2c7432b83e91985 0x29f465a80a30142 0x18f43ff875f091a) (w 0x253c3fa80d70172 0x24543fe845d0c46 0x1974376870506be 0x2d0c39a872f0e62))))) (q (q (q (q (w 0x13c440187f70a5a 0xa4440583451002 0x14449e87f300f6 0x4243fd87810872) (w 0x201a050c36f101a 0x202c02880a114a6 0x233c48088468143 0x160c2c38a9116b2)) (q (w 0x202c310841b0b6a 0x28405a805109e2 0x144529880a8143 0xaf408f884e8147) (w 0x1fd401f863d0ffe 0x28c40389150c46 0x200405087fd0856 0x1fcc08487fb068a))) (q (q (w 0x202c028893d09e2 0xf02028c36f101a 0x472050c9d50dda 0x17c43ff40a383d6) (w 0x1b4c46588d913f2 0xdc00341098daa 0x200215ac2a1048b 0x1e0421989090292)) (q (w 0x201c2658051056a 0x5265ef87ff1626 0x11dc0a489430fa9 0x42423a41498b46) (w 0x1d7c39f8411072e 0x1442e080cb01d6 0x916122809c856b 0x42602885c10211)))) (q (q (q (w 0xe5c23a80db0ebd 0x3446318780857b 0x740f843458ebe 0x11d4003838d004a) (w 0xaf439f8cd3068a 0x10ac15a82450212 0x2c4c40381490ff6 0x2afa084c0511342)) (q (w 0x2cc44044149898a 0x91666d82da83e3 0x17cc39a80a10e5d 0x203408488088143) (w 0x109c009410983e2 0x7c64b388d90027 0x202408480fb0ff9 0xad653282388213))) (q (q (w 0x2cca02fc38b00bd 0xd6421042bd8b62 0x30e02780c2868b 0xd362d1808516fd) (w 0x169440686bf0fe5 0x1bd21b7c0510b3e 0xe2e296896711b2 0x20221e0c3971315)) (q (w 0xf9a1f5c3eb0b46 0xc042554421928e 0x109e1de857b07ca 0x2ae223bc037064d) (w 0x11f62a184510b52 0x146a255c0511011 0x674025451b8c1a 0x59405181628a4b))))))) (q (q (q (q (q (q (w 0x15ee21c89c88147 0x174218cc31916f1 0x18c43b3457d8c4e 0x2241f545a183fa) (w 0xfae38b83c30622 0xbc22e8c9390aad 0x1e4a2f8c9e5174e 0x237a337cb4314c2)) (q (w 0x70c4d246798ba6 0x18342e6860313e2 0x180e13f88048387 0x1a8e37088cb0f99) (w 0xda2354c0850541 0xe465341998332 0xa0413b816a86d3 0x3fc10187c682d7))) (q (q (w 0x9de00387068407 0x17aa361c0ff0f8d 0x20dc43846f5883e 0x10e456747038fbe) (w 0x1cfe0438a4e8e2f 0x2be23b3ca6314dd 0x6da3c0c4130832 0x75420141b78422)) (q (w 0xbec1d4832c8f27 0x69c1a786568f47 0x2ac416382c10bc2 0xce422c4185830a) (w 0x13842504459866a 0x1f1c08180fd0a2a 0x61c2ed40ff81fe 0x2bea081c261057e)))) (q (q (q (w 0x1d6a0d8c2390362 0x319a2edc4130832 0x186c64d45e18c22 0x150604585408f57) (w 0x127a1a6c44d0699 0x1834564449f89d2 0x1af62cd86bc8f8f 0x2dba1b4c4ed06d1)) (q (w 0x184405947cd81c6 0x153e313854e8167 0x29c214cc60d0531 0x16ac09d47f7882e) (w 0x200e2cd8c5a8277 0x303a29dc4f50a75 0xc59a480b8c4e 0x127e24f863c9027))) (q (q (w 0x23421a3c3471115 0x131c18a463d8b36 0x2360468522862b 0x2292029c44700a5) (w 0x98c46a45238b32 0x10e0668042906f 0x14ca427c9570c49 0x2aac0c244f989f2)) (q (w 0x14ce0778b60830b 0x216630c85d3125d 0x25da445c41111b9 0x31ac38748a58c32) (w 0x1772467c2f105e6 0x1a468c5c307ee 0x38c04e88970102 0x235641987911626))))) (q (q (q (q (w 0x241c51786bf1192 0x9fc46a46bf807e 0x1ef43b748c98522 0x20cc31188011136) (w 0x1dc5cc880091ab 0x41448e48dd8aaa 0x47c0b28163038e 0x10ac4008b7515ba)) (q (w 0xfc49d881b1192 0x23264a185a310d6 0x1e4444b884b1111 0xbc60b8b590ede) (w 0x232443d847f01ca 0x161c49d881b0196 0x11fe4a185a310d6 0x20043498a050f21))) (q (q (w 0x1c4446380810ede 0x206c23f855511ba 0x236c46a447f9276 0x12e444d887b0d7e) (w 0x21ac23f88330c46 0x13c448a89430b46 0x1afe2e089f888ff 0x534008800b06e9)) (q (w 0x81c093849d1362 0x1c5a1bac10d091a 0x10fc3dd4711850a 0x1c5e2758bae887f) (w 0x1eee24383590911 0x2e4a400c52d0829 0xf143e7435d86ba 0x212e093815c8f9f)))) (q (q (q (w 0x2e5a464c273154d 0xa4432f48d58112 0xba613682e88cbf 0x98428887d3058d) (w 0xecc4524261839a 0x237621581b08fa7 0x263246fc1db0805 0x37442f490781d6)) (q (w 0x1ff43af84110ebe 0x4243fa880901f6 0x2af2255c4ab0a0a 0x12b2352c6730d4a) (w 0x1ffa091c5310246 0x13ac40384e50956 0x12ae2dd89430faa 0x1a743ffc27f154d))) (q (q (w 0x167c39a87f3101a 0x1fec255836f0b4a 0x4243fa826307d6 0x3ec3fe80510ebe) (w 0xf2c19340519012 0x4260d0822e81f7 0x19e20d0c8290ac9 0x61c0ee422f867e)) (q (w 0x29120eec5570ab6 0x202c2f3436f888a 0xfae21e84428797 0x1d221a8c3510ca1) (w 0x30fc358855501c2 0x1884113886700ee 0x18ec5a188750af2 0x1a6434687310d0e)))))) (q (q (q (q (q (w 0xcaa255c27f0bde 0xc040b28555986e 0x1c1425687a9023e 0x245427884ab0dde) (w 0x9fc20a87df007e 0x105624684c50a5a 0x2a2a255c0270651 0x28ec50744ad88a2)) (q (w 0xc6604483188c77 0x1e52328cb131165 0x32144db46799626 0x9340e382db04e6) (w 0x1674093837515de 0x136444687eb112e 0x16f45f389150986 0x143c23144d99626))) (q (q (w 0xdd457f81c7030e 0x2bbc26381271922 0x118e2cd85c1040e 0x1c9a3afc037167d) (w 0x1dcc13487bd0592 0x188c44088b10b36 0x2c4c41084d90c5e 0x9da164cb310ca2)) (q (w 0xb2402844d98ebe 0x92414980428593 0x11d41c88987113e 0x1c9c39286590db2) (w 0x10cc02882690f7a 0x1d3c33c87730822 0x3bc07580e31102 0x22c459886510196)))) (q (q (q (w 0x194658982c90702 0x19445cd8b1304ed 0x19fc56b42c98592 0x12cc40a46519006) (w 0x4a40d481b28cf3 0x6a614781ad0a72 0x6b62d4844b16fd 0xa820d9c4130885)) (q (w 0x22ba221c0370102 0xc34192467f8592 0xf0c04982768fe7 0x1fee46a82768feb) (w 0xc9a048c5b10121 0x18fa3fec0270032 0xc242af4245848a 0x6400b82308abf))) (q (q (w 0x200e077831e8c7f 0xd4a403c1e705b5 0x103420443538116 0x1a542bc8b688813) (w 0x166c0eb8a8113a2 0x202e2bc8b0e9013 0x862406c02f1109 0x2d9c3b1480b9016)) (q (w 0x33343ca48298eda 0x140c575485f8e9e 0xa7c17448d5849a 0x20b45b3887485d3) (w 0xec0708b6e925b 0xd761d9835c925f 0x219a49cc207199d 0x81c3f4494f945a))))) (q (q (q (q (w 0x7243dc85128fd3 0x19dc37c86f702d2 0x17cc1fb835506ee 0x27044538b0f171e) (w 0x17043f487270e6a 0x9741038221015a 0x81c64741698b36 0xfde0428aae8393)) (q (w 0x5a2087c263021d 0x1c9c2ec416984fe 0x276420880a88a27 0x2a612e82190eba) (w 0x1bde2cc89b3161d 0x14fa0b4c5d702d1 0xbca453c0dd04b6 0x2fa43f7495f90c6))) (q (q (w 0x98c3b449778fb2 0x64c0254979905a 0x178a025c06f00d2 0x146524193800a) (w 0x17a41fe81928bc7 0x1ec62e6860b0f62 0x262e20b841f0325 0x276437287270ded)) (q (w 0x9742cd82170d02 0x2674281874c8def 0x1d3612e859b139e 0x1b8c4c6c8db1551) (w 0x98e13184b29357 0x52435e81130d49 0x14145af81f50e52 0x27f42cd86e10a5a)))) (q (q (q (w 0x1b8c39688cb0b82 0x1af654888468d4b 0x26c631780ef0839 0xca41c682f7092d) (w 0xc0424bc03f177a 0x166428284c508f2 0x11e629684f1091a 0x20644d9c4fd00a1)) (q (w 0x242423f8479127a 0x11e42548a2888f3 0x16f223cc5530bae 0x119423c880d0c42) (w 0x60c21a447989e2 0x156437184db06a2 0x1bfc398814916be 0x259c37786e11196))) (q (q (w 0x125c18087a90dd6 0x166428284c503ea 0x12a44168831091a 0x24ec2dd8a75101e) (w 0x14b461088e90b82 0x11e441988350b7a 0x13c423289090aa6 0x20e20c1c2490972)) (q (w 0x2efc38341f5982e 0x1fe40284351982e 0x1e5451b873513aa 0x29d4410887106a2) (w 0xbc60b84f11276 0x60e25c818303ea 0x28d401384811779 0x24ec0528163186a)))))))) (q (q (q (q (q (q (q (w 0x245401f84f11212 0x32020c1c6a70306 0xe4c0f841f58826 0x13144fc88e50e36) (w 0x1704246852d0a0a 0x11a42e8801283e3 0x1b8c21781f1081a 0x14142e084c5091a)) (q (w 0xbdc0a440138a5a 0x1cb41c686e1065a 0x170426286e30e52 0x71c53f41f18a0a) (w 0x1c145af8559020a 0x131439687310dc2 0x71c08f8a3286a3 0xfc2788a7f02c6))) (q (q (w 0x14240888a38881b 0x49c0a5442f83a6 0x1f845c887f08297 0x181c4918780886b) (w 0x232406444698c2a 0x1a541fe83ff0fc2 0x1dfc4ab80050f02 0xd641bc80250042)) (q (w 0xcb419489bd0432 0x166c1038cb70eba 0x1b343ea803704ba 0x139417682ff0fae) (w 0x11d42e1803c88f3 0x95c2ee850f0a22 0x1f6c05480dd0822 0x1a0c36c875d0fce)))) (q (q (q (w 0x166410c89d90e4e 0x7d4431403d84ba 0xcb41c6803d0fc2 0x231c18386cd006e) (w 0x9742cc82190cf6 0x1f5c10389090fca 0x3dc250403d9276 0x16dc26f85851336)) (q (w 0xc7c57c40a99212 0x18bc0748b19087e 0x18bc4018af881d3 0x15ec5f387e284af) (w 0x1dfc3178b130fd6 0x11fe53387d701d2 0x1fba240c5a30abd 0x1fc4203841b08fe))) (q (q (w 0x1f7c07784690916 0x18bc589839b0902 0xce619c887e88ff 0x24242cf843d045d) (w 0x125c23587f0892f 0x16640a486df11b2 0x1f8c19c87ef0a0a 0x95c0fa87cf05ee)) (q (w 0x24243f2847f0f02 0x1dfc3178b130fd6 0x3a653387d701d2 0x166400988db0d7d) (w 0x119c35289a08027 0x1fc43fa80130fae 0x1f843f387db179e 0x1f943f184c501d2))))) (q (q (q (q (w 0xf4458987eb1212 0x11bc46586be8293 0x17045ee87290e5a 0x2cc43f8867d0a5a) (w 0x131428281490fbe 0x1f8448487e50fc6 0x52658987eb01d2 0x232c3ea87bd0eb9)) (q (w 0x2f7c3ef8bdd0e5a 0x1f9459887f10a5a 0x1fac07487e11212 0xce20a4c1491626) (w 0x11ec3f741f5882e 0xbfc19c42578292 0x2f8c54843399906 0x2c4c4c5833915f2))) (q (q (w 0xce60a487ef0c46 0x16e42c1858716c5 0xcd41e684678fde 0x1fbc3118b130672) (w 0x29f4424446b8292 0x8640c4866313be 0x276437088d90e0a 0x1b7436a86d30dae)) (q (w 0xc9c65c873d0782 0x1f6c3668037061a 0xdac19f82070fce 0x1f8c246859d0856) (w 0x16f42358be70986 0x14b423384070eba 0x3a43f08b130fd6 0xe043eb862300a2)))) (q (q (q (w 0x95c3ef89090fca 0xce419a81490fde 0x3a459887f081d3 0x23141c189a481d3) (w 0x11da0a4c5a908a2 0xf3c36683590622 0x113a0c4c2fb0786 0x11143c0425788ae)) (q (w 0x121a19ac4890916 0xe843c08af9087a 0xfda19ac3ad066a 0x32a416e43398612) (w 0xc245b2438385c2 0x142460f849887ef 0xf3c00b8baa889f 0x2be451282fb0d9a))) (q (q (w 0xf1c1e18a8f0b52 0x115e2eb8976802f 0x324a233c9570965 0x9c1f1446b8b3e) (w 0x22c15e8bf907ce 0x11be2cd864887c7 0x144a23bc6131281 0x8243f589d90a0a)) (q (w 0x1b3401e800d09d6 0x1a5416082c7034e 0x9743f387db08de 0x1f6423c87e305f6) (w 0x1f7c3ae841101d2 0xf406e875c807b 0x3a43ec87ef0faa 0x2e243f5403d8312)))))) (q (q (q (q (q (w 0x2f544e085050fe2 0x69c10489d90e4e 0x11bc34a82c1058e 0x1d743f1841101ba) (w 0x1b342cd8479001a 0x1f9c3ed87d508ae 0x62607487d90fde 0x11343f88cd90efd)) (q (w 0x2245c38af90896 0x1f541e186cd174a 0x1fbc0c487df0b46 0xf601e80e90fb2) (w 0x1ef20c4c45315f1 0x8c20d3c6e311b6 0x114e07280831656 0x1f2406e8579138d))) (q (q (w 0x17b223cc59b04b6 0x2245d4447f8c4e 0x12863178488892f 0xecc3188b271261) (w 0xa3433944a981de 0x190c329807f050e 0xa2431c40018002 0xa3651a870c80ff)) (q (w 0x21ca289c5410462 0x100a2afc86714ce 0x11bc34a457b8d2a 0xe6c1d345b79502) (w 0xa140ed82b48737 0xe9e2158962856b 0x1374668813f0c11 0x16341f38b730a92)))) (q (q (q (w 0xc3c2d683e50b22 0x43e06e810e827f 0x15261fe83590eb5 0x16b620888cd0f79) (w 0x12922dcc12713dd 0x17461e78591109a 0x202a12fc25f0dd1 0x17b62cd89571196)) (q (w 0x81c4e784951339 0x9742e0859904fe 0xd1c2a98192892b 0xc4404483e6868f) (w 0x276c21d87bf193e 0xadc44c443b8786 0xd1a15bc3c30902 0xf0c49082b70876))) (q (q (w 0x23843228004868f 0xf3c17780890622 0x191c1a383c30202 0xc9c4d7833c868f) (w 0x19fc41c443b879a 0x251c220843a8903 0x104c36181930736 0x10ea303c3470832)) (q (w 0x110415b81010612 0x176c30383b3068e 0xade1a386070e2e 0xa4454e4309905e) (w 0x184417443478866 0x81c12d8af285d3 0x11062ce88608877 0x3743b4460790d2))))) (q (q (q (q (w 0x2e2443b86070c73 0x16145bd8c2c8c0f 0x191612d87688c87 0x21c2323c27f1001) (w 0x1926310862b125a 0x2052329c1270e71 0x19fe3ef86531276 0xae449684eb10e1)) (q (w 0x139443446a58bae 0x21cc3ef867f0d4a 0x21ac48488728cff 0x186c403467f8cfe) (w 0xe0c14b8a428d4b 0x2c4cc42978c4e 0x4433586e5029a 0x1914008cbf30d02))) (q (q (w 0x2052353c4c7024e 0x192435387079282 0x242443587df14f2 0x21cc0c182b910d2) (w 0x2634343464980a2 0xdd41908aee8d4f 0xba190c59d0fbe 0xc8460b88711362)) (q (w 0x21a4484886b00a2 0x157c40a862f12c2 0x1924416894f0986 0x18bc49a887308ca) (w 0xc864398649105a 0x108c2ad838d0941 0x1994336857f0e12 0x71c475802b029e)))) (q (q (q (w 0xa44170878b0efa 0x3bc2e080a104e6 0x49c4a784c30c5e 0x1f7c232855f102a) (w 0xbc484886b0a5a 0x2cc432a887710e2 0x1dc20a7c8730642 0x128634680a10dde)) (q (w 0x157e13f89bf0a5a 0x1926093827f0141 0x8c43c580e50519 0x25e425a8273050a) (w 0x14b432488150a82 0x21c42e084c903ae 0x1854315887510ee 0x53c4168be70c42))) (q (q (w 0xc84484886b0fbe 0x26cc43a414f90e6 0x16f440a882d0c42 0x288c4388877129e) (w 0x53c60b8c0509ce 0x242443584650642 0xda43a4414f90e6 0x1ce43a6811f01be)) (q (w 0x9fc0a78867040e 0x14443984ed0b82 0x37c2c285ba81bf 0x181a06fc87309da) (w 0x18d406f805104ba 0x20b4439814f10ce 0x21cc48a85ef0bae 0xa364a1887281bf))))))) (q (q (q (q (q (q (w 0x37e43980df043e 0x13c424f841510d1 0x294c3ce887110ee 0x242443580df10ea) (w 0x205206fc82d10e6 0x37e43980df127a 0x37a190c0d10b59 0x37a1b4c87317b6)) (q (w 0x21a20adc87302b6 0x21d406f841d12aa 0x21ac0ad887106d2 0x21cc146821f1212) (w 0x37c2b982a082b7 0x27220ac0b50efa 0x3545b6441d8ae6 0x7dc1258749013e))) (q (q (w 0x5943d682cf05a6 0x1dc01f870d146a 0x16cc20a878b083a 0x219c1b4887502b6) (w 0x16242c180df029e 0xa342d28815043e 0x261c028409f90e6 0xda443a415b8522)) (q (w 0x1da43c586b102b6 0x167c40a809f01c6 0x37c14685a5043e 0x27e0a7886710e6) (w 0x321443485150151 0x2424435805102fa 0x21cc311809f0fbe 0xe5c0ec89b88153)))) (q (q (q (w 0x1a4a06fc4c90a5a 0x2a441686030d8e 0x53c43380df10e2 0x27c3ef81270bde) (w 0x56e439890910d6 0x1da4125ccd700a1 0x56c3a480eb105a 0x53c43384330522)) (q (w 0x56c5e4881482b7 0x75c567428d90e6 0x1f7c219882d050a 0x2424435852d013e) (w 0xb3e0a7886710e6 0x205414688710702 0x56e065887302b6 0xa3643b860b1269))) (q (q (w 0x56e439887502b6 0x21ca169cb8910e5 0x28a443443699662 0xda42cf892d082b) (w 0x27c3ef815b0bae 0x25f220ec05110e6 0x9f402884b584ba 0x1f7c484886b024e)) (q (w 0x184c3838873013e 0xda4416841d10e2 0xda60ad80cb10e6 0x1d242d683970591) (w 0x19fc41680eb0ed2 0x56c065809f10e6 0x2d41b486b110ee 0x56e028814f10ce))))) (q (q (q (q (w 0xf041b4cae310e1 0x21dc10f869b0db2 0x21ac0938add0806 0x75406588731212) (w 0x27c3ef80e10e92 0x1044071882d12f2 0x219c0ad878b0ed2 0xf04438441d829e)) (q (w 0x1a6c43486d90976 0x24dc10284031236 0x3843a481d500a2 0x38c416809f0fbe) (w 0x56c3c587690822 0x107440a814f10ce 0x19fc028440390e6 0x219c2018877083b))) (q (q (w 0x38c416809f029e 0x1072201c15b0f16 0x219c071882d013e 0x10760ad878b029e) (w 0x184c58681c117f5 0x245c2c782110c12 0x21dc49b82b11226 0x24242d28083083a)) (q (w 0x108c0ad878b10e6 0x43c20a44038806 0x21dc1b4884110da 0x242443585b9043e) (w 0x21cc20889790196 0x1f7c3b48403102a 0x1e2c071882d013e 0x43e0a7886702b6)))) (q (q (q (w 0x87c434860b1729 0x7544cb891b10ee 0x21ac093825b040e 0x14b442843699212) (w 0x1c1443884c3072e 0x205434c8bc91276 0x14412d8369058e 0x43c43a879d10ee)) (q (w 0x20b43b4874903aa 0x56c3c580e301c2 0x21cc484886b0196 0x27c3ef814f10ce) (w 0x20c3228150821f 0x29e443882cf0f16 0x43c3ef82ed1672 0x21cc2d2809f0572))) (q (q (w 0x75c59c887082b7 0x169404f87df02b6 0x53c433863910e6 0x21ca0adc873051a) (w 0x212c146c869172a 0x56c40a890910d6 0x21cc43b860b043e 0x27c3ef887103ae)) (q (w 0x9cc488828c859f 0x21ac167852b13d6 0x205404f87df1212 0x182c2e6821f02b6) (w 0x21dc169887310ee 0xb3e1038b1e851b 0xb3c43484df192d 0x1a2443889570c3e)))))) (q (q (q (q (q (w 0x49c14689bf0abe 0x2424435815b102a 0x56e04f87df10e6 0x692146c47710e5) (w 0x231c4b389b704ea 0x32445f985110cf6 0xa3440a8369824e 0x21ac434892d10e2)) (q (w 0xae43ef88731212 0x21d433f887704ba 0x27c0a7886702b6 0x87c5a48876851b) (w 0x219c0ad88750cfe 0x21cc04f828d029e 0x2144297850c843f 0x11c42398bd50bba))) (q (q (w 0x1a4c2678a8104f6 0x1a3446388cb0e0a 0x100e12e859b0d12 0x56c43a825d08cd) (w 0x19dc28683fa882b 0x14bc285807500e6 0x157400087a513b2 0x3c08384b310a2)) (q (w 0x11c423684730012 0x1c0454087030296 0x8a420a86950cce 0x75c20189b7060e) (w 0x49c103821f10e2 0x2424435884110da 0x219c04f87df10e6 0x56c43a825d029e)))) (q (q (q (w 0x417688148003 0x21d2000c28d10e6 0x16ec43b81bd0cfe 0x131c438886905a6) (w 0x21ac00084c30992 0x53c43388731212 0x6028809f0fbe 0x1a1c13985130cf1)) (q (w 0x21dc087890910d6 0x21cc000882d1662 0x137c23188688013 0x18b466f85bd102a) (w 0x276446c800910e2 0x9a43de87270e36 0x2424435884110da 0x27c3ef814f10ce))) (q (q (w 0x2cc443b8051021e 0x264398001105a 0x1ecc05482730705 0x20543118b31021e) (w 0x20b400488750702 0x5f2007c8730002 0x2aa039c1270942 0x6e453c80c10fee)) (q (w 0x934523826b02a2 0xb743c5877d038e 0x1cc139829105c2 0x130c00788710a5a) (w 0x188c1c085bd102a 0x2cc443b800910ea 0x1f7c484886b0f66 0x4416810f013e))))) (q (q (q (q (w 0x63b4805110e6 0xe9a004c9450489 0xc3419e400f823e 0xbfc1018b3d064e) (w 0x22bc40488b480eb 0x1d1c04e80cb0fda 0x27204fc31b004a 0x12cc41140a981de)) (q (w 0x176439389d9046e 0x9a405488830822 0x27c41d8775116a 0xf240cc85030a42) (w 0xc6c3fe802500a2 0x138426880750bc6 0x32fc196832709ca 0x16442ca858705fe))) (q (q (w 0x80c59e83c3078a 0x14c40e7820a80eb 0x276438285570aba 0x9242ec87270e46) (w 0xd8204fc59b1146 0x11bc4d186eb0aea 0x10441348823040e 0x1e5c139888a8153)) (q (w 0x22843e68b4b014a 0x41e06e85b68157 0x5b405480ab1076 0x140c25281050232) (w 0x166c1348411013e 0x220c3ba8899115e 0x138400687ed116a 0xbfc5c582f309ca)))) (q (q (q (w 0x2cf42c885950b0e 0x80c03a895f071a 0x2a61e18001078a 0x10b4087c91f0e39) (w 0x9a45a7879701a2 0x2c74286414f8822 0x11bc4d186eb0aea 0x10441348823040e)) (q (w 0x1044134810682a3 0x5440b680aa820f 0xc0c25281050232 0x27c054883b0a06) (w 0x53c08384d11132 0x22bc2cd82690822 0x1fb445a88830eea 0xbfc54184e509c2))) (q (q (w 0x16442ca85870492 0xf0c000838d167a 0x257c1a282f3001a 0x27e10183c500ea) (w 0x45c56d835b0a4d 0xbfc66089431232 0x1d41e285910b0e 0x2e2a04fc09f0153)) (q (w 0xbfc054809f0986 0x2a60e58bfe813f 0x2ae134841108dd 0x178a08bc40b081d) (w 0x2464194835b06f2 0xf142c882ff09d2 0x54603a8203167a 0x262c1ad85d10de9))))))))) (q (q (q (q (q (q (q (q (w 0x56e1e2858d0bc6 0x156a0ccc5d10bd5 0x6e6296842b13c2 0x6662c683c90331) (w 0x36c0dcc1d90371 0x22bc44c87510eea 0x72e00087ed1106 0x49c13982331045)) (q (w 0x14b41d38663023e 0x73e46c85950b0e 0x182447c82731009 0x1a740e788b7134a) (w 0x7642ae87090dfe 0x220c45788990ea2 0x66428180010fda 0x56c1be839f06f6))) (q (q (w 0x130c27284e109a2 0xbfc04f85d71716 0xe341e1858d0b0e 0xf14101807512be) (w 0x64a03ac05102a2 0x1f3c20c8863151a 0x9dc01b8b5905fe 0xe7c546409f80ea)) (q (w 0xc9c010836482a3 0x66626888c282b7 0xc9c4c583fd0689 0x22418883f707ce) (w 0x1940b241cf806e 0x9401383bb013a 0x32fc194889506b2 0x73c01b84e9093e)))) (q (q (q (w 0x1d45ac8277013e 0x1ac4190406585fe 0x1dd445a8797116e 0x82e5ca822f1106) (w 0x2ac068842d047d 0x220c3ba88b50f2e 0x2d0431b820a843f 0x91c1fe8a29120e)) (q (w 0x944c583bb0326 0x664028831d06f2 0x9dc04f81cf006e 0x2d641ac838d05fe) (w 0x30c10f420b80ea 0x41c0a7883b01d6 0x64c2a488b507fe 0xe34203898b0776))) (q (q (w 0x1dd4457888306b2 0x5dc15940c38fda 0x20ea0a0c7870282 0x10c126825b1566) (w 0x140c32c87050152 0x11d457a86dd0dae 0x36c0ec88a3085a 0x2d3c0a080288153)) (q (w 0x22dc2e680a90f2e 0xdf41bf87510396 0xdac1cf837b112a 0x1dd43f680c3067e) (w 0x139444188af1132 0xe3410583290986 0x66420380510492 0x27c0e78001006e))))) (q (q (q (q (w 0xbfc03a8b5904ee 0xf6423a40a980ca 0x1b541cb80db0452 0x81c09387510d12) (w 0x38c411815b0156 0x2ae01b84070f9a 0xe5c3a880eb02b5 0x41c41d80ab043e)) (q (w 0x1dd43f6898b116a 0xc3444188af1132 0x2a4196832709ca 0x6640e7800100ca) (w 0x14413b8037013e 0x1d45ac840705fe 0xc9401b82f080cb 0xfc5be40a9865a))) (q (q (w 0xbc442e82f50652 0x19427082ff0406 0x24542b1829a8157 0x190c2dd40c38a32) (w 0x9c10180a90186 0x19427080370652 0x1d6425940c385fe 0x208c103812700f6)) (q (w 0x10b42d688b705ce 0x1d4406d879701e6 0x41e3ba82691106 0x32441d827308f1) (w 0x1fb404e81070542 0x43ba88991106 0x9cc0644107916a 0x25ec41d8479043e)))) (q (q (q (w 0x220c3ba88b5020e 0x9c01080010186 0xffc20b8311004a 0x140cc832907fa) (w 0x101c02880ab006e 0xecc5ac8359071a 0x1384054839d076e 0x19410182ff00ea)) (q (w 0x141ce87f28043 0x1941d48c4680cb 0x1d61e285e280cb 0x2bf2054c0251865) (w 0xcc0a840ab8c36 0x30e12e85b68067 0x32628b861d0911 0x41e2e685fb055d))) (q (q (w 0xb040a0c25b00a1 0x3745ab8273029f 0x5463f680e90fb2 0x3740a8896b029d) (w 0x53e3f680e90fb2 0x24bc0288c7711f5 0x1fb407487d901ba 0x2eec0284151829e)) (q (w 0x1fc20adcb5704e6 0x3a43ec815b0496 0x12120adc77f0fda 0x843f1419981ce) (w 0x62622681888397 0x5e3cf8947002d 0x2ab40c482f107c9 0x168c1e1879f1522)))))) (q (q (q (q (q (w 0x335c3ae41898fda 0x1fb407487d900a2 0xadc3f080170fe2 0x1f8200bc1890efe) (w 0x1fb400b803d056e 0x24ec4d987d6802f 0x3a43ec89090fca 0x13943f141898fda)) (q (w 0x1f644b586a7039f 0x24243f285ef01d2 0x9cc22942038fda 0x1f9429685c10be6) (w 0x62410187ed1212 0x232c55481ce8407 0x1fb40c482030e5a 0x1fb431589008313))) (q (q (w 0xe8407284888407 0x1fac31582030f02 0x3a422b87ed0312 0x8bc1cd41898fda) (w 0x167c48482030906 0x1fb40c487f10c2a 0x20dc28281ce8407 0x1fb407487d918ee)) (q (w 0x11ac3f541cf8e7a 0x10d430a80e7039e 0x1fb43f8875d08ca 0x73c19a8468839f) (w 0x1fc430a8203080e 0x1fb401787ed0312 0x9f403d843a8313 0x1fac21c82b4839f)))) (q (q (q (w 0x1fbc30a862b0fe2 0x73c3eb8b2d1282 0x14439e875d04b6 0x3a43ec80cb01da) (w 0x1dfc3f680170fbe 0x115c16042038312 0x282439a869d050a 0x1f643f780170fbe)) (q (w 0x2ff2105c7ed01d2 0x18543f8820b01a6 0x1f6410184870c42 0x6243bf87ed01d2) (w 0x282414286fc81a7 0x1fc459287ec8407 0x33c00b87df0406 0x1fbc3f680e90fb2))) (q (q (w 0x34c20d875d12ee 0x1fb407481890efe 0x1f843ce803c81a7 0x56a0c4c7ed01a6) (w 0x2ce43f5869302a2 0x1f843f6803d0b4a 0x20c3bf415181a6 0x259c46c89d70cde)) (q (w 0x2ce426187eb02a2 0x24243f285a51276 0xf43ef80e90fb2 0x1fc400b867d0fda) (w 0x54606987e10312 0x2d0c39a869d029d 0x1fc401e89090fca 0x34c3f080170cfa))))) (q (q (q (q (w 0x1f640c4815112d6 0x1f8a0a7c7ed01d2 0x1440de825b0882 0x1f5c0a787eb1672) (w 0x3740c487f102a2 0x1f8401e80e90fb2 0x34e3ae87ed01a6 0x2a9a0a7c35f0fd9)) (q (w 0x1cd434e875d0282 0x24243f2827f1686 0x34c21180e90fb2 0x53c3f087d70fda) (w 0x3740e7877e8283 0x1f6420f875d04ae 0x1fb400b87df01d2 0x31542a6415181a6))) (q (q (w 0x5444828843178a 0x5043f8860b00a2 0x24243eb814f0fc2 0x5063f6855301d2) (w 0x47c16383a70d25 0x2fc070823118ee 0x274c5cd87f108ba 0x96c4a086cd0c16)) (q (w 0x3a43ec875d01ba 0x131406980170fbe 0x24243f280210fc6 0x14423281410fda) (w 0x53c59687e0829f 0x1faa0a0c7ed0282 0x5063f681410e8a 0x275435983d51731)))) (q (q (q (w 0x170411c87350e5a 0x5c3ef87f112d6 0x12342cc80d30846 0x3a43ec89090fca) (w 0x81c0a087ef0fda 0x25040288b250fae 0x1fb40a0803d0fc2 0x30ac39a40178fc6)) (q (w 0x166c12e8207171e 0x1fc44a080510fae 0x108c3f680e90fb2 0x27140a087ef01a6) (w 0x26aa00bc7ed002e 0x18ac07487eb08ae 0x1f8400b86150fe2 0x1fbc0698423007a))) (q (q (w 0x1fb448487e50282 0x62c2ac40178396 0xf612c81d3042e 0x17e2069c28312d1) (w 0x3a6566853706ee 0x109a02cc0590051 0x506296857717a2 0x53e53e844f0cad)) (q (w 0x328409281f50325 0x3bc51e841b0042 0x242458041518c52 0x394092415b8eb6) (w 0x4242e785ea8313 0x19c1d78c090a4a 0x33c0e7406780de 0x1a4c2b888568213))))))) (q (q (q (q (q (q (w 0x141c1b382f88317 0x2e24d84990016 0x1f0a0dec5510f51 0x2a242f441cb81d6) (w 0x9bc3d841cf8bce 0xe1c5ab816d02ee 0x182c2cf89090a9a 0x59e0b3801682ef)) (q (w 0xc5c26081c500b9 0x4043df405d8052 0x716044885c8203 0x6320e9c04f10b9) (w 0xe943ad418d81d6 0x4c60f081308417 0x223a10bc02110f1 0xd400b421f8042))) (q (q (w 0x1b8c50b84b0806b 0x16b2117c52d0992 0x185c44342338866 0x5ec354423f8c5e) (w 0x20920bdc5a3010a 0x250c00b87f5097a 0x22c40bd879915be 0x24fc53a88b90c5a)) (q (w 0x226c40683c3179e 0x242402885a308f6 0x71c126881e848b 0x2bbc1ba879904e6) (w 0x167400b84bd16ee 0x1362123c4c500a2 0xd1c3cc824b81c6 0x13c401f80a3023e)))) (q (q (q (w 0x84448842b048e 0x226c000862d1162 0x2cc445c880d1212 0x32c41184257848a) (w 0x37c2ad82730dfe 0x241c3a98a69072e 0x5c4b888b10a5a 0x131412b8825127a)) (q (w 0x18b445880211122 0x22e421589091136 0x203412280011662 0xb24123889084af) (w 0x242444d8021122a 0x459888b90856 0x95c4a08825101a 0xe340dc4247848a))) (q (q (w 0xc3401983270e82 0x167c413870f006e 0x1e0a0dcc9091036 0x6e438780d10886) (w 0x440b8761079a 0x16f42618941005e 0x64c48a80170592 0x1af420381f51522)) (q (w 0x160c2c38b130042 0x91c1228623160a 0x258c64a89b48373 0x11d436e86d313b2) (w 0x1ac419386b5071a 0xdc221830d0066 0x130c2cf805104ee 0x2a440c982c90b7a))))) (q (q (q (q (w 0x8435e840703ea 0x2c142c185871626 0x5c0dc8127048a 0xf341238623122a) (w 0x161c58980210d7a 0x91c3118b050b06 0x1e840e486f284af 0x95c443887904b3)) (q (w 0x2c142cf802f00a2 0x245400b82c90042 0x95e0dc82470c46 0xe7c0258385164d) (w 0xf043a580eb0076 0x1dbc21581c90dba 0x95c44e887b1112 0x5c0c984070372))) (q (q (w 0x2a4416481f50d7a 0x167c5898021122a 0xbc58285830b0e 0x914000890900a2) (w 0x86a0dcc2470c46 0x19ec182820f00fe 0x10ac1d3822f0e32 0x284103859b0492)) (q (w 0x132429681270b82 0x23f44a8407f802e 0x10ac21c8687049a 0x7c41a8892902a6) (w 0x14b40dc859b081a 0x28c08f8a750002 0x144010803f09e2 0x232c3de876c8143)))) (q (q (q (w 0x28e43c8bdd0e5a 0x14b40dc80510142 0x29d400084b90042 0x141405140a189e2) (w 0x12e453a80010142 0x6e4028802109e2 0xf8c40b40a18a5a 0x1c4a051c909143a)) (q (w 0x205c3c68b6f0c7e 0x64c61785f482a7 0x2dac3dd87830826 0x23f40a9862f14ce) (w 0x108c05180010872 0x6e434386e304e6 0x314a051c0a10aa6 0x140415c821714ce))) (q (q (w 0x1cb405080170dc2 0x28e02881b90146 0xf0c53a817b0f19 0xf7c3714153943a) (w 0x1bac39682290962 0x49c264852d0d12 0xb74126846703e3 0x54c00082170c5e)) (q (w 0x1cc139829111fa 0x144051820702f2 0x5c264852d0372 0x13cc50140a38142) (w 0x5c264842b00fe 0x29d40bd875682a7 0xb640e381530002 0x1cc1398467049a)))))) (q (q (q (q (q (w 0x1ef45a884c90a5a 0x5c09389fb1196 0x14405181b90142 0x427b807e80e7) (w 0x1cc1de83c30d66 0x2840dc85c10b36 0x1ce02882070146 0x403b83011761)) (q (w 0x1bac0f882290962 0x81c09380730d12 0x132429681b900a2 0x1e0a039c0a1002e) (w 0x1fe211843307c6 0x1fd40a9c0211031 0x29d40bd807f0d22 0x154c0dc89090786))) (q (q (w 0x1cc05180a1002e 0x1fe010876c80e7 0x1cb434888cb0f7a 0x1cc0008bdd0856) (w 0x14b405080170146 0x2039c1b900a2 0x286211842b131e 0x1dbc13487c10f79)) (q (w 0x222400b8505021a 0x130c43d802109e2 0x166c484893b14ce 0x28e03981b900a2) (w 0x7c6484824b0f21 0x60e0c187dd002d 0x1c6c46c88bd03e1 0x154c02882691552)))) (q (q (q (w 0x2224051881b0372 0x1dbc48480730042 0x2051c90900e6 0x10cc21c887b143a) (w 0x5ec53a41f19212 0x21ec21580010786 0x9a40f887910306 0x8444480a30ede)) (q (w 0x1cc0dc890900a2 0x9a425940738592 0x1cc0dc80510ef2 0x1762051c6811662) (w 0x30d20bdc2690822 0x245401f82d7175a 0x24241108a7f09e2 0x7c65988073014a))) (q (q (w 0x1de2117c93d104d 0x209c4a0823f02f6 0x8444985050146 0x2cc40dc80510e46) (w 0x224a051c2c900e6 0x5c280823f8042 0x1cc44e80510372 0x1b941648b311212)) (q (w 0x6e60f880a38146 0x28c5988073045d 0x22425f40738372 0x192051c101119e) (w 0x15f42778417079a 0x5b408e813080cb 0x28c2d888228263 0x1c5446740a380e6))))) (q (q (q (q (w 0xc64051416d8e1e 0xb542f540a382da 0x58c00b416d8bca 0x107c20b800482c7) (w 0x243c08f83468373 0x4c403285df115e 0x22d4010888f031a 0x1aa43cb8291130e)) (q (w 0x1dd404e80ef1106 0x22dc1f3842300a2 0xc4a38a250b52 0x5a032c0730112) (w 0x22dc1488065191a 0x16a444c8797111e 0xc640108947144a 0x1cc02880030112))) (q (q (w 0x1a22032c0a30d52 0x73433a408988ce 0x2fbc16082c704f2 0x2ec34740a3995a) (w 0x2ee21688d300f6 0x17a2098c1f30345 0x1d5a0c6cad318de 0x5a0d1c0dd01ae)) (q (w 0xf0c49941f1927a 0x8be15b888683e7 0x64a122c5cd06c5 0x3222123c44b08a2) (w 0x104c07783eb087e 0x1c164885c8497 0xbbc022c045000f 0x32144df86fa84af)))) (q (q (q (w 0x1c3c367859f024e 0x250400b8b7d1672 0x1d6c0ad861f14a6 0xcf412b82f504ee) (w 0x1b6c02283370686 0x1e02880070da2 0xe6a022c4ef002d 0x2424628415b8766)) (q (w 0x3fe07f854e84d7 0x4fa137c4c51969 0xa8c352413f88a2 0x2ae15180aa851b) (w 0x31f2091c4c90245 0x39c046429b9212 0x39e27a86f8811b 0x17b2157c59d085d))) (q (q (w 0x131c1ba42b384ba 0xb4e31383ca856b 0x214a07ac10b01e9 0x5a085c2210f4e) (w 0x7ac00b42d589da 0x7b60f6801683d7 0x5a0f7c1ef002d 0x7dc00b41e183c2)) (q (w 0x7e60fc801683ef 0x5a177c4e7002d 0x138c00b42f589e2 0xbfe26b801685f3) (w 0x5a182c4dd002d 0x78c00b41fb83f6 0xe601c801683c7 0x5a01fc03f002d)))))))) (q (q (q (q (q (q (w 0x4bc00b40318062 0x4de09b8016825f 0x5a09ac135002d 0x55c00b415582aa) (w 0x4ce099801682af 0x5a0afc15f002d 0x51c0a1401782ca 0x4660a381188287)) (q (w 0x80208dc1470235 0x7e400b4147828e 0x806010883082cb 0xc4601f80450651) (w 0xbc40aa81570651 0x13fa07ec25701fa 0xa7c0044155982a 0x55e16a8c148013))) (q (q (w 0x175c12b815504ed 0xd0c19b82f3000e 0x13ac42e89090202 0x58a003c85d04ee) (w 0x16c45ec4101807e 0x95e099800682ab 0xb2441e8a271059 0x1cc41942f18902)) (q (w 0x78c0bf42f39212 0x1f2c21041e383de 0xc761c78430862f 0xcaa190c9891965) (w 0x1b2192c03f008a 0x1a00ac071002a 0x21e04e8071810e 0xca6043863f000d)))) (q (q (q (w 0x192196c03f010d 0x2040034335806a 0xcde13e84fa8103 0x133a19fc9ad0285) (w 0xd0e13e89f71256 0x2202177c2ef14e9 0x22021a2c4eb16ce 0x16ea1a3cb671712)) (q (w 0xf6c1b0435185ea 0x49c46389670452 0xd6e13a80f486b3 0x81c5f983590cf5) (w 0x22821acc4c7091a 0x85a1afc58f012e 0x242c309888116ce 0x1cc41788171282))) (q (q (w 0xd1c43c43639106 0x220c039882f0042 0x9cc0b9817c868f 0x21ec12d888102ee) (w 0x20345c4882f1212 0x220c0398363068e 0xd820b9c0510ed6 0x27644b3872711c6)) (q (w 0xbd45f241778cf6 0x5ce0b98883068f 0xd86189813708c1 0x220a035c3b100d5) (w 0x1c2a1b1c82f00e6 0x5064b388d90282 0x2b621b2c03f11fd 0x19bc2ea8423023e))))) (q (q (q (q (w 0xd9e296896711b2 0x1961e1864b00c9 0x46219ac3c30669 0x47208cc4a70d96) (w 0x4d400b816303d6 0x8440f141eb860a 0xe2a0aac155002e 0x78e46c8b43158a)) (q (w 0x1cd451b80810f19 0x219a040c173110e 0x28fa1bac88314ea 0x20404e80cb13d2) (w 0x1a4c39a8375146e 0x221c13f88c713aa 0x142040c36302e6 0x221c04e80cb092a))) (q (q (w 0x187c442836302e6 0x131444084c30b7a 0xdd6441890910f6 0x158c1928025000d) (w 0x1dc115811f002e 0x221c13f808106ea 0x187c442836302e6 0x220426184c70b7a)) (q (w 0x220c484887b098a 0x20449d88168103 0x20610b84c31106 0x1aac3b5825f0589) (w 0x1fec1f886930196 0x21f41e8808b06ce 0x5cc443890910f6 0x220c1b1888103ae)))) (q (q (q (w 0x1ba41578050842f 0x221c296836310fa 0x32c043422b82e6 0x8ac1eb8693058a) (w 0x85c43383f30d56 0x8443c8647102e 0x5cc443888103ae 0x220c484887b06c6)) (q (w 0x220c44287450102 0x187c16a85bc842f 0x21e458b80508457 0x205c2d188670042) (w 0x220417a893b0b76 0x221c44282170456 0x242443d836302e6 0xbd42de42179106))) (q (q (w 0x175c2a9863504bf 0xb161b182b902e6 0x5a1bac46700a1 0x318415f811f038e) (w 0x219c43283750d2a 0x16ec40b85a304fe 0x5cc44383631276 0x204162888105aa)) (q (w 0x220c484887b091a 0xf6411c4375842e 0x81c344872d0eca 0x9fc432805108ce) (w 0xbbc49d8867102e 0x221c1b1837510f2 0xb1444082d502e6 0x220a162c883042e)))))) (q (q (q (w 0x18d44a042ef9276 0xd1443c437589be 0xae40b982ef06ea 0x85c2eb888306c6) (w 0x3a2177c051058a 0x1a4c587810306aa 0x231c393873511a2 0xad43f489a71322)) (q (w 0x9742cd820702fa 0x192429c852d00a2 0xbbc40b827f024e 0x20410b85c1058a) (w 0x21ec1b1887d108a 0x5cc44388831212 0x58a040c713006e 0x5a074c167036a))) (q (q (w 0x40e1188237036e 0x844118812f02fd 0x244a0b9c8530552 0xbfc00b41b584ae) (w 0x4140b141b7826a 0xb160818162842f 0x157a177c133006a 0x5821a2c4c9024e)) (w 0x17cc4768afb0356 0x5862e0848d1426 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(2,119860593524871),(3,134),(4,5192928282312693445347946916143266),(5,484581366593525060521805467553631968501766),(7,1022588949788674976496357220439),(8,2109625644955457314712494476148772),(9,21104030014092485154350856367713730626),(10,7674638256168252833927),(11,1044931881714384936),(15,113260906135695),(16,229),(23,16711950460),(24,79723788034088),(25,113812608000135),(26,9195020328),(28,9731907624),(30,61150735075500300195430143892107182125),(31,1122344),(33,47189744013587044282383003897085272081),(34,16175145000),(37,7674764356957819224200),(40,52),(41,596755108650588332469085413512),(44,62569216823395208158838919),(46,40878446666613352337753491002952319111),(47,131402243891334),(50,118210453495943),(51,5132063715993552879311832900288648),(53,72845344589564887233036424),(56,1499287),(57,2040001),(58,14161658060),(60,14647106643980540108804),(62,11437373169107428777991),(63,819228),(64,1835104),(67,12282232968),(68,1400688207615942709),(70,68009087940328049477820551),(71,1117010918779699359),(72,118209782235295),(73,118211594346631),(79,16108003553),(80,100613837561951),(81,1012731670886960647221872500768),(82,17047003262),(84,9076694405056833142919),(85,9408965512754818982063),(86,1491011),(89,9408979020804250935458),(93,240186664045584383773675610126),(97,37783101241484723471327264),(98,9408956502255955615903),(100,77078171598917448884560032),(105,14093884491595489222703),(111,314470925933356883127793164305),(115,277332120254960645426268094510),(116,70126183859667699789512744),(122,51509734987502575441508606129801043986),(123,77380624486820780614983845),(124,1153054010859307153),(125,116012436996232),(126,91820294979624),(127,1139543212245393596),(128,127554490236968),(129,609136623778200762978118205480),(131,77078356057357582922604706),(132,3210026233041367851037),(133,1148518522240204950),(135,309514329740872984489873547296),(138,8265145769249180598430),(139,2150175606465101724096830399414301),(140,76775681921134053354479657),(141,15302172713),(142,15302230181),(144,11437553313092724973609),(145,13208377720165357707305),(146,139104395993248),(150,262460819745340580137078677510),(151,100617059360808),(152,72846488364282292471103628),(153,100616522227752),(154,127005875298344),(155,127004801294376),(157,77077913376038257987870882),(159,140203236450511),(160,562187348275293266236191923118097965006898),(161,1035923583015108649),(162,1035927981531652230),(163,8855234388183684874281),(164,9445881522746920943823),(165,89464680079549716725309476),(167,2256099837578174990334812608969062135072627134058098802734),(168,16980385985),(169,12214632502),(170,596757224566015142690764685352),(171,136905372737576),(172,77078356160951919358484642),(173,15101280465),(174,33249260523574189116170278),(175,792724804889280552),(176,34897343597550057887119129673395410492580658888748),(177,1044926384022028328),(178,8892375584755567099944),(179,1044931881580167208),(180,314474553042879622396837797929),(181,14352044306644888551455),(182,9335178530961013350561),(183,4612194980714175078429),(185,9408663730892552978472),(186,38387564200849226951163935),(187,51343966925626357035674394081697914921),(188,37783101291044110716018729),(189,14020088505352818434077),(190,11437445230550093045801),(191,102266259734690),(193,75263933868855918030454837),(194,4237577169922017619586524747367021285474795552),(196,139104395993247),(197,11843381716801947181111),(198,1153060609472446652),(201,131956026753228),(204,8302034753246813479057),(208,42540184500305487898160499284107698372),(209,86867928686625),(210,886396201694690895436865437737),(211,314474553079777631738687561757),(212,8620910540316525224013882622099503),(214,140202431144086),(215,77380587593332631719485585),(216,1720444885033271343),(217,1148541614937563329),(218,1148518520964956200),(219,8892371075659052679208),(220,139103053660295),(221,1148557006153900192),(222,38387896287281850947977286),(223,1144045712428351662),(225,77078356160951921304895650),(226,16644759703),(228,1950114167680049193),(229,936854837177491598),(231,77380587633869427754631340),(233,136350113341583),(238,500914421684389411279827512961182669799440),(239,277330607695589446404865884176),(240,106114751782952),(241,1022603457747123634779745738814),(242,77378373745326065200660625),(244,1108018014988288207),(245,8523422688884007436328),(246,97318390079528),(247,132503030833192),(248,16711606312),(249,135254830145698),(250,1153060608935755995),(251,106114751537192),(252,132504104607784),(253,132503030603816),(255,11363649245956354228265),(256,12885721152),(257,38388006850631809420754975),(260,6247244631740855199448113017634822),(261,9150670547930928742545),(262,38387674912839417496821815),(263,1396163716931960851),(266,169328817643556),(267,1044926382142193701),(271,2031716),(273,9445881516150992003248),(277,139104932995112),(279,139652406165600),(280,104465886920854),(281,314474552489378214395135647773),(284,1720444885033271358),(286,124825870961233410323308582),(287,17046683748),(290,1153061709319610556),(291,1148549861341847756),(292,67),(293,77379554476563870564925613),(296,11806479192865621934111),(299,12282290216),(300,38387564200851425303371817),(303,17181909032),(304,37782658519626953905217568),(305,11363757335096324431901),(309,1139547601768284214),(311,13208377720165559361615),(315,1966214),(326,1148550409084174511),(330,869299743725289634),(331,9335137974920974434463),(332,77078356138415229255475362),(333,127005405511720),(336,106113543618696),(339,860288145685758111),(340,1148522920622260386),(341,77380661380295180246335647),(342,123708950962311),(343,34156213151735781605679149),(345,1878069771338522677),(346,314471832627739589806016340009),(347,1843415),(349,2576106208444534829790038247866390),(350,122060220809399),(354,74357498019799896817729576),(356,16711688304),(359,1387164214258737193),(361,626473226634521940825541714082),(362,136905372803112),(367,633897844408075202315341512864),(370,17047625854),(371,1148524020133838998),(372,1148557006153900205),(373,16712081591),(374,16711983287),(375,9076843019994030727208),(376,1121464484453072960),(377,16710942784),(378,16712015912),(380,132506789388328),(383,132506789404712),(386,15638257704),(387,11437445232199360462895),(388,118210385674304),(389,107598678076772488547999780),(392,132504440307752),(394,3800484180133484576809),(395,136354341773462),(396,127008023134343),(397,1035945575865442438),(398,106389641527147772424486943),(399,140752589529248),(400,67128366826458762986474140025649250336),(402,132505111412776),(404,12752183456),(406,12282232872),(407,1513271053555212304),(408,210015244607582),(409,123314603042287727034376258),(410,118210453102632),(411,35061247115800046077214751),(412,14430101663),(413,257522055762161382530610438152),(414,13892862086),(415,8486502191232848289833),(416,7181353014),(417,309519164374073638700523503647),(418,38387564200831634094071849),(419,17114800168),(421,37783433336941040001228877),(422,136903896260767),(424,16712122408),(425,1108003719927488674),(427,1044961022799651021),(428,31133566489225747199598633),(429,421967749017638431595313954472678366945298),(430,77380144830938617149128840),(431,1148555906642272417),(432,1071984270166253608),(434,675592724959002654),(435,1022603458964712334133191049319),(436,309516143387735215280178503721),(439,9445881516150522241184),(441,1085491219013312672),(448,139104932602039),(451,9445881522749001294014),(467,1022576860013929463193937829926),(470,1153054010859167904),(480,106389641527148872808505361),(483,140202431144134),(491,124826276857168574034927678),(499,122060220711062),(500,279807395833728110513388732462),(502,140202162249863),(508,127008023134358),(516,2576175538225075449395465035399212),(536,106389051208812818512216095),(539,1139547611097530583),(541,19647332212729982784610326),(543,1153045214363123871),(545,12953313415),(551,7464808182514804135206361469042733),(556,1144037465621446861),(559,38388006850631808145678353),(572,4612122903329531928605),(574,1148557009375387855),(575,1139543211641413805),(576,16107044928),(584,15436906723),(587,15503908999),(590,89767428043307229095829545),(593,15235530967),(596,1085491218543550600),(597,1044942876897771655),(598,1148554259388358860),(599,108202698242201286250643479),(600,108202919607636518030991401),(602,37781330218940160975093792),(603,13577925166514477817921),(617,118209782218888),(621,1720444884026351671),(636,4259926916113691908810741788105534876766470175),(638,38388006967746290789048373),(640,107599010140683813456879657),(651,1148554259522642124),(653,140204713058509),(657,126035128835757662777286697),(660,5172638443557316751253578446143660),(665,1153054010859307201),(666,2031753),(669,33854018585804027250196524),(671,314471832295536067992506245152),(677,9408979015304142626978),(680,13245334269153927553118),(682,911193993917285395915290296424),(690,77380144857964065217847501),(693,864791188107345973),(694,1153054011261837488),(701,15348254055017117622289),(702,9335137989766461898914),(703,124826276857168573564903465),(704,16980304077),(715,9224480046622017282231),(720,8892402629996791210129),(726,314474552489441279634735104029),(731,309519165370242858526209024032),(732,2576175535806817837663254319800352),(735,14094442976435948740702),(741,886461786031288140784654999584),(748,1711436585126035516),(749,136354543149262),(752,1148557007093506231),(760,136904097587362),(770,1148557009844699232),(786,1387164214594281513),(797,945894393560867997995703713862),(798,15385147558008749203492),(799,104465886683271),(800,77380587498732848208527522),(806,3514653),(807,11843318661460032880688),(808,37783433282871452972195881),(809,314474552710815711071929016361),(811,262470492037476332793191841836),(812,3547421),(813,232751467765222564116929134614),(814,3547423),(815,115463853326531619520241686),(816,15385147558008279416877),(820,3449129),(821,3481897),(823,7748766888976957276835357435682910),(824,1783483730447679532),(825,1819512527466643500),(826,1842030525603495980),(827,14942340130748496445506),(834,14056905430107817418788),(837,3137847),(846,3547457),(847,9445881522747994783951),(848,1080995317645164711),(849,126035128867289459990233148),(854,124826092304153396034289690),(855,129661795582611912733114394),(858,86871083065377),(860,3383639),(862,77380587633869427754893522),(863,14020097521898996146268),(864,89464348029142593159110694),(865,1966243),(876,3514721),(880,3416421),(882,3481957),(886,3449191),(887,3481959),(891,309517654655852330344134361124),(898,3481969),(901,15237560107816880586802),(904,38387453448309597328900127),(908,93998668456996079970009126),(910,1927609366165815349),(911,8523265057398753345686),(912,100616455315519),(917,279804976653788186214161260582),(921,2576145825245690521095919175467039),(923,79171347292193),(925,26296534901074886576562205),(927,127005875388551),(930,16980582641),(931,138542827675701),(941,136354073264332),(943,10738720903),(946,11437553318590417354774),(947,1080969473349263401),(957,1148557009375518910),(964,85838345315539250143535116),(969,11806479192864413949969),(974,17114833145),(977,132506722082952),(978,14905446628856175190060),(980,13208440776058035019846),(981,1148550410023739551),(983,16644497559),(986,13245284695469139050532),(987,1715935233729536050),(988,250083535267882063511752671273),(990,14020097521897922011165),(994,9408979020254294057170),(995,1148557009375166637),(996,37783433390982034291671069),(998,106115154305160),(1000,37783212016539602115731488),(1001,140203907621023),(1006,4612194980714644938793),(1012,1072091135268264128056886992937),(1021,16107888800),(1023,96718751479049958212427805),(1030,138555176222816),(1032,9445818463007429746864),(1033,76471679385118692879810695),(1044,68915855830770246811459612),(1045,4686035992508094652447),(1057,1153061709319733421),(1059,77380587633869427754893516),(1063,1878056573977665577),(1066,3969690553638714945877731433676775144420655140),(1068,1148550411634614491),(1070,2031750),(1071,131948911771664),(1072,38387674710156541732233248),(1079,11363649248705133223965),(1104,1148524020133937302),(1106,1148550411231821983),(1107,314471832406347138473358958621),(1108,11806353092076122742801),(1110,1153027620096893087),(1117,11806208974138932191261),(1119,1720444882952806462),(1120,1148541614803255489),(1123,3383607),(1126,14056855885013754445856),(1130,1148557009911390269),(1131,140202162667679),(1132,3383679),(1134,14093884498192760496175),(1135,11806479219254303629329),(1139,1139538264443338957),(1143,1148557007965921468),(1144,9335169514957343031326),(1145,3121473),(1146,38388006751547119590703133),(1147,1157565308677881920),(1148,141295700901952),(1153,9408708759741464232078),(1155,12953239697),(1156,2040039),(1158,140204713124072),(1160,5192923331756370241040753789149225),(1165,250093206785087918140614320157),(1166,19647332235247981995261984),(1167,15827743316089871400992),(1168,15101214925),(1170,1153058409911550006),(1171,3137857),(1175,12282224785),(1180,279804977834402326029422370845),(1181,16712007863),(1184,17181909175),(1187,14430036130),(1188,1107986125593690175),(1189,1153061705292841119),(1190,1148522370866495638),(1193,127557107761288),(1195,3416373),(1196,16711868551),(1197,1108005919286091926),(1198,287221736372624968617094840352),(1202,1153060607592603709),(1203,3383655),(1206,116010759012502),(1207,9335052421375286984858),(1209,1107986123713830951),(1210,59847953106111429574983815),(1215,3121509),(1216,309521886338902304169849667620),(1217,37783433390979285176983588),(1218,34155880939183128199897120),(1219,38388006895683748747452445),(1220,1445719256087306290),(1221,139104328851662),(1222,14130777986341253455932),(1225,11437445226701668032534),(1226,11437553318590417354790),(1227,38385793119740276106379296),(1228,13134545706772720951337),(1231,17614319690372888063741565640496234533),(1233,37783433305389451108974621),(1236,35062058781549237465686047),(1245,89464680070542517336350758),(1247,11437553318590417379366),(1248,14020097521899197399100),(1249,38388006895662307465281567),(1251,35061247124809994111172640),(1253,9445818464106941382829),(1254,9408924972108614082722),(1258,3547447),(1260,3547445),(1262,11437553330685045162015),(1265,1157565308677881968),(1267,1720444882952634419),(1269,9445881522749001547966),(1272,77380587633858430155210914),(1280,864759852227338293),(1284,14093884498192089227295),(1285,1044962118283944007),(1287,14093884496544566927454),(1288,2150128559605231334346751075393563),(1289,314470321470415540720478142508),(1290,9408695262138332397718),(1293,1144019871287582878),(1295,13171538285660035973180),(1299,139104932995287),(1300,16712122597),(1304,4685909879624235917343),(1307,14093884498192089145375),(1312,1153060609605869629),(1313,77380144655277888233537695),(1314,9445818456959444705440),(1315,1139516821281816738),(1318,9335137974922383736992),(1322,1116971880008785961),(1324,1445725306757038142),(1325,2576145825245948775514051426254880),(1326,13208364209916567396390),(1329,1080943079768596521),(1331,136904298733751),(1333,16912982191),(1334,2535581005434108737882547497992209),(1337,1148557008100139191),(1338,16712007895),(1341,1139540462862303411),(1342,111225344864159682825822285),(1344,11806425149670160670752),(1346,8892402627796626940069),(1347,1117018059497611305),(1350,936862535100989575),(1352,16980263117),(1354,1139547059596484767),(1357,9408979023552426025150),(1358,38387564200851427920691238),(1361,17114521759),(1363,11806353092076257116189),(1369,1148557009039663292),(1376,9445881521099398504638),(1377,38386863053418398359117856),(1381,1148557009375428796),(1383,38387453479834795660148768),(1385,139104865722574),(1386,1445725307562344510),(1389,136355616866513),(1394,2941239),(1395,122408425186410819356295234),(1396,1148554810352271575),(1398,1085473625552068770),(1399,38387195256937462955900969),(1402,2292179711696774801765023678332960),(1403,72544109475047531231707272),(1405,1720444885033402462),(1407,4686022490505305563183),(1412,13208337187768711651407),(1418,62871669684270893737582728),(1419,314470925933374893678213390389),(1422,108203030288100962167349295),(1423,1387164214124494889),(1424,139104933036257),(1426,17114800353),(1427,121509995135112),(1430,139104932864183),(1431,9445872513900143747292),(1435,15237402452140222750751),(1436,139104933036273),(1440,10671497351),(1441,14093884491596093440062),(1442,1148550409084076191),(1443,1121496924476006559),(1446,104465886789671),(1447,16644300951),(1449,14765670469),(1450,14765711556),(1453,9445881516150320652447),(1459,4612194980714980483113),(1464,123709958094993),(1467,314470925933343354736255344681),(1472,9445881516149314142367),(1473,5192923331761425220952177470046368),(1474,196266852524068),(1476,17114800369),(1480,140204444549345),(1481,1085495068646211720),(1482,140754200477925),(1487,7464553207369674258477302384558128),(1488,1148557009375502556),(1497,9335137996365948010660),(1499,1153061706366836926),(1500,118211661512887),(1501,11806208975238309601309),(1504,15503909047),(1505,8892344050210917433480),(1513,1153045212618539184),(1514,14020088505352482988085),(1515,123707340349576),(1518,14093884498193632993367),(1519,16711983319),(1526,118210252169382),(1529,11363649245956488470569),(1530,107598678058758090038738980),(1531,88512699531280),(1536,1026944420903944222),(1539,1116979575516307485),(1542,1117016417612955807),(1544,1148554259388268703),(1545,15237433991083321770006),(1553,77380587633869427754893521),(1554,1116971880009179217),(1555,1121528257067221088),(1556,111225344864159682556985361),(1559,10671546422),(1564,5192928280801204129447879286063238),(1565,9150670551779823460556),(1566,2576175539736011340463570250334263),(1569,124807321936022),(1570,1116992773749923863),(1573,2576145825245948775514051426123793),(1574,9335169516063365193854),(1575,105563787812928),(1582,38387674710156541732233264),(1583,140752589545631),(1586,11437661439067005837365),(1588,9408979015305954599074),(1591,139105067270350),(1592,77380661434360920729690302),(1593,1008928926440464542),(1597,1400675013006606377),(1599,1022569606016082725675769102377),(1601,16980336836),(1602,1400675013140848681),(1603,9335137974922383736991),(1604,1144019320927789214),(1608,3984960646211910934569),(1610,6247616059698610531864942471454761),(1612,1085494518957596855),(1614,16980566221),(1617,215421213909605466986906886161),(1621,9335137974922383736977),(1629,14093884491596093415511),(1630,14093884489946221633567),(1634,141304224686144),(1635,628943061603883831368224251945),(1636,287231407963689860433635999773),(1637,32519827695370897247811887619988051895008146866212),(1638,131952066830448),(1643,4685909879623765975069),(1644,4686035998006323879967),(1646,314474553079777614144354091049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c28881110931 0x166c1338511143e 0x11409981648223 0x14f40a14035806a) (w 0x22842c780ab0c02 0x16a414f8bed0116 0x6ae535828c8157 0xb8c16d80e31911)) (q (w 0x13342b2426d84da 0xb8e07782e2851b 0xdbc002c005000d 0xeb412082710496) (w 0x7e407782e317a6 0xe00180068497 0x121aac0ef0659 0x56a1b1c43f088e))) (q (q (w 0xdbe24484870826 0xdbc222843d0009 0x66c0b3436f863e 0x95c0814375832a) (w 0x4cc018815e8207 0x95e0ed8c288063 0x3a60b1802701d1 0xfc077835d0951)) (q (w 0x254c0c94163808a 0xc1401f83c7027e 0x7040a1413f861e 0x16540548609142a) (w 0x123c26888e68153 0xaf405483e68287 0x2602054c08b0b52 0x9743f4419384ba)))) (q (q (q (w 0x216414680048383 0x24a146c53d0c32 0x186c14f80ab1772 0x160412381f28127) (w 0xd4a055c6c30b52 0x4740af41f38786 0x11401f87a2857b 0xcd619a800686a7)) (q (w 0xc661e18319000d 0x1e121aec25d1401 0x68e0d1876301a2 0xa5e00180e3052d) (w 0xdde5098cbd0cad 0x162c2a383570009 0x12b21abc56f0ace 0xc2d481c30a36))) (q (q (w 0xdfe05588b686f3 0x1e5c2c08947011d 0xde445b838399ae 0xe0c1bf80030eea) (w 0x87a1bfc0030eea 0xdfa1c1c899098a 0x62c430437f880e 0xd420c5c25b0ffe)) (q (w 0xdfe1bf83858b46 0x22d41c5c4110ee9 0x91c31a438f86fe 0x168c17a85b505f6) (w 0x119420385f116aa 0xe3c1bf80030572 0x91c16a8a74848f 0x84411a4247871e))))) (q (q (q (q (w 0x84600182a702fe 0xa9e0868b851331 0x87a17dc127132d 0x1dd412d82f7054e) (w 0xf0c1e783191132 0x1a123c247080e 0x91e12382a792b2 0x2021bfc0211121)) (q (w 0x78a123c247056e 0x78e13f88c718ca 0x12160cad50581 0xd0a1c7c3a3075e) (w 0x14541ab4343824e 0x259415a4357965e 0x18021cdc59d1922 0x2534118858f0d42))) (q (q (w 0xbe42e783568743 0x33142be81f9165e 0x6c0b243578006 0x1f74447401b8266) (w 0xcd619a883a82cb 0xc5410f43a3848e 0x22640328823040e 0xf3c18c82f7000e)) (q (w 0x91c41d84070786 0x2b4a123c2a70746 0xd5c17c85151022 0xa9e15c8cc503f2) (w 0x19c218ac133046d 0xde2133c25504ce 0x5fa18cc47d15a6 0xc521417f8006)))) (q (q (q (w 0xaa600182a886af 0x7921bcc003148d 0xc32041e58006 0xe960018aec8747) (w 0x27c21d4c0031399 0xc14a43b18006 0xeee0018a4c852b 0x152a059c0030165)) (q (w 0xc63443bd8006 0x5660018158878b 0x321a1e3c0030af9 0xc14c43c98006) (w 0xf2e0018caa8533 0x4ea1e7c0030e3d 0xc029413b8006 0x70e00181c280a7))) (q (q (w 0x24219ec0030679 0xc16940918006 0x41e001810685a7 0x22155c0030555) (w 0xc0aa40098006 0x5ce001817282ab 0x1682001c00303e5 0x67c00a806d00be)) (q (w 0xb8414e8295033a 0x18c41dc80f103ca 0x1af40a4898a802b 0x1b6068823280bf) (w 0x156c41183670dfd 0x241c3a881d915de 0x22644838c250a5a 0x2a1c45b81c507f2)))))) (q (q (q (q (q (w 0xf0c01080ab111e 0x220c41d8335115e 0xcd40b7821e81e3 0x3c445a88af0eea) (w 0x78c34987fe81e3 0x23cc5ea414984b6 0x22d43cb85051176 0x52445b80ab1546)) (q (w 0x91c0108383111e 0x52644c825b115e 0x14b41b386ff04ad 0x7162288316833b) (w 0x52441185b10005 0xe3ba888301e2 0xac446b858d0151 0x23c3cb40a988aa))) (q (q (w 0x4fc4a988b719ae 0x23e187803f060a 0x208a09fc939043d 0xc047813f1782) (w 0x22bc3ba888301e2 0x2b4c23f4003856e 0x8144a489e6811f 0x4142518bb281e3)) (q (w 0x3740c582150846 0x96c3ff869512ae 0x255c104888f05f2 0x265c34a812b0252) (w 0x228c18c88b70ffe 0x81c12d800310b6 0x1e5a095c77501ba 0x23d445b8aa3066e)))) (q (q (q (w 0x52606e825b0b36 0xc6409582fb116d 0x96c0018149116a 0x4ae3ba80dd040e) (w 0x3cc0f7804700d5 0x11e04584d302e6 0x2b4c14883390f2d 0x223c642839b02fa)) (q (w 0xc31388230042 0xcd444c88b71076 0x166c15a821e80d7 0x208c03588b504d2) (w 0x22dc19a88990eea 0x1ac032885c80d7 0x1bac0d240659076 0x14440be884f050e))) (q (q (w 0x22d46488c8504d2 0x2a8c18c888f0f2e 0x208c00187750042 0x20ec19a80650126) (w 0x15a2032c8990006 0x8440df851f03de 0x11401f8155025e 0x1ae2d88339010a)) (q (w 0x148c36486950145 0x2a5444783ef116a 0x228c12383d10042 0x96c518879701ba) (w 0x138408c40938eea 0x1d6c049806a8147 0x208c2d8895b15b6 0x1e5c04283390256))))) (q (q (q (q (w 0x226400188b71462 0x2172035c77504b6 0x11c3ad408587da 0x5540e281ad003e) (w 0x21409588230116 0x22640018045007e 0x220c032806b0572 0x2eec0b586c4803f)) (q (w 0x18f4130869507de 0xc6444788b5021a 0x228c12383d10042 0x1dd406e825b0006) (w 0x4ac41180a90f2e 0x2264032806b003e 0x125c42e40039106 0x12d2001c2b70006))) (q (q (w 0xaea00fc12704fa 0x1cd427c40478866 0x89c34489d50dc2 0x17341e1805e80cb) (w 0x11e148804680bf 0x9740e087271381 0x96c3ff406b84fe 0x24e2cd806a810b)) (q (w 0x1c6a00fc0d7003d 0x131424686bf0282 0x4c40c40d78b82 0x20c208cc341015a) (w 0x4ae44888190702 0x2202097c2b7102d 0x84c3424141856e 0x35c35f81830a0a)))) (q (q (q (w 0x20fc1798831098a 0x120206bc5a30902 0x1d9c614414984b2 0x1cc41bb41558e86) (w 0x6f437785c70b92 0xe3419383010f52 0x1e14219831d08ea 0xbdc0aa803b125e)) (q (w 0x1bfc4cc844f14fa 0x20bc1b386d30dbe 0x132441a8249165a 0x12342ce84810a5a) (w 0x203c3fd80cb0116 0x20fc5ef88310292 0x526039838505e6 0x20f406b8013105d))) (q (q (w 0x2f7c418859d0292 0x120412483d1107e 0x4e039883505e6 0x1cc47b805f1079) (w 0x14141ae85d880bf 0x17c28086e50e46 0xbcc00980211062 0x4e1c280730902)) (q (w 0x9fc43d8cc90edd 0x43444e8207056e 0x242400983850b3a 0x1e4466b876e80bf) (w 0x17c40d826b0122 0x22744448b671136 0xe140098909112e 0x19941278c7e80bf))))))) (q (q (q (q (q (q (w 0x224c28489bb0e56 0x81c1a28cc7024e 0x4642c0882481af 0x242406b83d1104e) (w 0xce41a680050122 0x246009838500be 0x46641381750f05 0x224c0ff89731375)) (q (w 0x1a5c1b389570cd2 0x75c16386930d2a 0x6745fb41498992 0x96c3bc808b02ea) (w 0x22c3fd80cb0292 0x75c2d180910232 0xe1402f80d70992 0x4ba048c0131212))) (q (q (w 0xe14009805f01ae 0xc01080911212 0x2c843b54119848e 0x52412e825b101a) (w 0x46404587fb0196 0x4c1c285a30122 0x91c001802100be 0x9fc664877280bf)) (q (w 0x2462ce810d040e 0x8dc5a380bf067d 0x1dcc48d8205046a 0x168c484892f14c6) (w 0x1dca045c7fb0116 0x2084045879519ae 0x5041c280130122 0xc02f88b3111a)))) (q (q (q (w 0x226a02fc021048e 0x225c4448b670156 0x1d1c4c2408b9212 0x1e7406580c31122) (w 0x2461c280130ff6 0x30e37585c50349 0x97429181930a22 0x81c64880ab1162)) (q (w 0x16741c2810d0026 0x215458484308157 0x171416385cb0dca 0x1b5437586810b86) (w 0x148c10a89830d2a 0x1e5406588b104ba 0x208405487fb0f3a 0x4c12489090156))) (q (q (w 0xe14263859d021a 0x2444468141091a 0x4c010805f0116 0x4e0018247070a) (w 0x255c26f82cf1061 0x89441e8689086e 0x81c09382911386 0x226a02fc9091066)) (q (w 0x2b9c48f408b82d2 0x19cc03080630de2 0x9540ef814d034a 0x131c15a8aef093a) (w 0xd240518831021a 0x1e1419c834d000a 0x17c0938aff0ca2 0x20cc1c28249040e))))) (q (q (q (q (w 0x17042cd88351212 0x154c1788073107e 0xbac039880f07a2 0x1a4c042877680bf) (w 0x22e409389bf118e 0x30c0c940619136 0x224c288810d0a46 0xd3400280a3198e)) (q (w 0x227400f879b0672 0x1842cd825d00d6 0x17c5138909040e 0x189440c401f870a) (w 0xd344ec80050146 0x17743c187270672 0x170466c859b04ba 0x17c00f8827104a))) (q (q (w 0x289c484838505d6 0x17e0398308803f 0x289c4068093045d 0x4bc1c2801f00be) (w 0x13ac574801f05d6 0xe12380030026 0xb1a009cc0d0331 0xc3402c401f8c9e)) (q (w 0x7841bc82dc80b3 0x18444a580e3054a 0x108c0508c4c80bf 0x22dc02f879680c3) (w 0x1dd2031c42b085a 0xa82035c05f180e 0x28443ba4091969e 0x29f422780b904de)))) (q (q (q (w 0x1b7c37f865d0dda 0xf5c39a872f0252 0x12345a1852d153a 0x228c42d88990706) (w 0x282c1f040938522 0x8b445f85f7023e 0x28646386b911b2 0xb5c0f082d10745)) (q (w 0x5c09b80fc8147 0xf0420380a30536 0xfc07587750ea2 0x21cc41d88b500c6) (w 0x872051c3050006 0x19ec42e8137042e 0x223c2ce83050142 0x81c43980630042))) (q (q (w 0xfc04887970522 0x2a641d8003116a 0x11cc06a820d03b9 0x1c143d4809307a6) (w 0x1cbc39881290dda 0x12345a1852d153a 0xa4405488990706 0x223c2ce88af1146)) (q (w 0x1e5c43980630042 0xc45a803f0122 0xdd40e740a99076 0x173418283bd1566) (w 0x161c6398a9a8157 0x23bc35e88470596 0x196402140b98b9a 0x2e420384750dba)))))) (q (q (q (q (q (w 0x216c0758751072e 0x1dd43cb84651146 0xc439826f116a 0x223c2468967163a) (w 0x308c07d4043915e 0xa8c1bc40c38d7a 0x107c5938b83176e 0x217401280c315a6)) (q (w 0x22d42e68021013a 0x101c36983c08187 0x3ac05c80430ea2 0x2ac44c83830186) (w 0x22dc47c806b0eea 0x8445784650152 0xfc048887300c6 0x10e41d8003116a))) (q (q (w 0x259c46c87af0cdd 0x31bc18a833c80d7 0x5b43d785830b1e 0xf042ab84070a06) (w 0x3ac3ba8751072e 0x1ac054c6ff0da6 0x208c04380630a5a 0x45405c406b807e)) (q (w 0x22dc47c8a730bc2 0x22641c1808700d6 0x244021882303d6 0x21cc41d8465007e) (w 0xc45a8021115e 0x7641bc8b9e8087 0x1d4402b8c6f072e 0xc4c4ba802900b2)))) (q (q (q (w 0x223c2658b4f10ba 0x15402540298042 0xf041c6875100ab 0x101c569841f08ea) (w 0x15e3ba80e30052 0xac01d8a550675 0x152015c88f0996 0x107c06d8751073e)) (q (w 0x1dd4014805715a6 0x10ac148879701c6 0xf142d38c708053 0xac01488b711f2) (w 0x8a444c8273023e 0x1c1436c8993044e 0x19ec3408683118e 0x21cc41d820717e6))) (q (q (w 0x22d4010888f115e 0x8c2014c0430006 0x156c13986ff001e 0x1d441cb81d901be) (w 0x21cc04380eb0f5e 0x184010888f0996 0x9da007c8990a5a 0x22bc0078037806e)) (q (w 0x172007c8b50006 0x1cfc189813d0b26 0x1562d787af10ba 0xdc3e6808701d6) (w 0x38c22d4037801e 0x6ec53985e103ea 0x208c01b88b711f2 0x119401080430052))))) (q (q (q (q (w 0xa600188b51076 0x472021c26d0239 0x59c02181b701ee 0x33142f7803f008a) (w 0x10e41d82a703f2 0x88c0b3808f0239 0x10c45b803f008a 0x331441d81f9054e)) (q (w 0x197c14b87968087 0x2fcc33d88c711b2 0x2a3202bc021111e 0x17a40c683cd073a) (w 0x1ebc2df80071026 0x63202ec3bb11b2 0x1ebc0038813061a 0xbdc6418adb064e))) (q (q (w 0x223c02e86df1332 0x26c44c83bb0042 0x26c02a405d8776 0xf241dd83cb00ba) (w 0x21cc21580571046 0x56400440578006 0x321410f40098b56 0x226400488231326)) (q (w 0x10c02b88b70166 0x20ec45a8029198a 0x5ec1cb88cc8053 0x3ac3ba87510822) (w 0x1a43a840578196 0x11d41e08041071a 0x1c9432c86d90f12 0x1044068817b0e4e)))) (q (q (q (w 0x27404a8775003a 0x14142168057010e 0x84048888f0f2e 0x7601f800310e6) (w 0x106014883b115e 0x7ac00d833d0635 0xa4401083251046 0x1dd40368987071a)) (q (w 0x22dc2168045007e 0x1e5c00dc00310e6 0x159a02bc03f0122 0x7e429e852906ea) (w 0xf3420240618c36 0x51401380a70622 0x159c16d829f0bfa 0x4740b88375032e))) (q (q (w 0x1d6c03a85d300c2 0x59c00b802106a6 0x1140fc8223007e 0x24402b81ab0c36) (w 0x175c41d8041007e 0x840b240278052 0x9c01488af0083 0x47c3da8a5c80af)) (q (w 0x1ebc45082e7040a 0x43426386010a56 0x84194888f06be 0x18614f85ab1132) (w 0x1aba034c44310b9 0x2c240b08a11077e 0xa4c145896711b2 0x261c1a5871b0e4a)))))))) (q (q (q (q (q (q (q (w 0x10b4208806d0f7a 0x1dd42e0848d0222 0x223c451885b098e 0x22dc03487970042) (w 0x19ea047c00310e6 0x81c5f982910142 0x6043d783ce8137 0x236457d83710a76)) (q (w 0x261c38d82930516 0x1e5c216806d0f7a 0x2264001887300d2 0x135404d88230eea) (w 0x154c45b808f1132 0x1e5c2168021111e 0x1b6001887300d2 0x22641ac80611045))) (q (q (w 0x84447800310e6 0x9cc59b409b8c36 0x67c5f982db0cf6 0x4ec29485671046) (w 0x26c26a853d0752 0x1a43cb806d0c36 0x9c02b8021111e 0x21cc01485d70b36)) (q (w 0x5ca013c83b0006 0x1e5c03d882305d2 0xa645a807700be 0x14b45a188d90151) (w 0x22bc44c838304e6 0x4cc01a81eb0462 0x1e5c03d885d1046 0x24445b8021013a)))) (q (q (q (w 0x21cc45a802900c6 0xa601f80770006 0x16ac081401d803a 0x1e5c03d88230036) (w 0x7e402281670122 0xfc014801d115e 0x1dc41d800310e6 0x131c0bb401b804e)) (q (w 0x69200ec59b17e6 0x1bac28883dd047a 0x3244246801d0cf6 0x49c2cd8bf30a46) (w 0x3c29a8054803b 0x1a43cb807b1046 0x21cc45b8077120e 0x10400d400f8006))) (q (q (w 0x9c41d88af001e 0x4e442e400f8036 0x11fc1e382950462 0x16fc28182d2806b) (w 0x1bbc37087310616 0x147409840578dd6 0x12ba02fc2950596 0x1dc24684c700ae)) (q (w 0x326444c40578856 0x310c118811f00ae 0x107c1ce804900be 0x208c1dd803515a6) (w 0x1e5c2ce810d00f6 0x241c034888f0236 0x22dc03b88b50042 0x39a01ac00310e6))))) (q (q (q (q (w 0x23c1c883950d5e 0x1e5c23a80b707aa 0x241c03487510d6a 0x8e439286d910b6) (w 0x1c6c46c81b115f6 0x170403b838b0bba 0x21cc45b842b0b36 0x3c2a980350006)) (q (w 0x3e00d80271076 0xba42f083cf0741 0x1ec41185ab053e 0x22d447c80690f2e) (w 0x17bc03b883b10e6 0x9c00188af0082 0x311201ac00f0036 0x22d4059800900d2))) (q (q (w 0x16a004c61b10e6 0x79c12189030ebe 0x1eac1ab81fd074a 0x10630d80e3168a) (w 0xa7c2c78ac100c1 0x1e5c03d88231142 0x186c004859b0082 0x1dc00d800f006a)) (q (w 0x20ec0018873004e 0x237434581208013 0x91401082de801f 0x20ec45a88f91566) (w 0x9a43ba401b916e 0x38c152801b004f 0x10ac21688b70f2e 0x93441d800310e6)))) (q (q (q (w 0x74c063401b8012 0x106034883a806b 0xc1405180a10da5 0x22bc10382910126) (w 0x167402087970036 0x21cc45b8021111e 0x12641d80290006 0x7ac44c838300d5)) (q (w 0x22d401088731046 0x15e41d803f0006 0xd8457b837d0655 0x2741828095004a) (w 0x1d4406a80490126 0x1043cb801b08ca 0x84447859d10e6 0x20ec014803f0006))) (q (q (w 0x22bc45b80570442 0x322401182bc804b 0x7dc48382d9012a 0x15c110802501d6) (w 0x24126883b007e 0xc0108041115e 0x2bc32d4023916e 0x81c03d8291008e)) (q (w 0x22dc01b883a804b 0xa4403240298046 0xa4411820700f6 0x22dc0118a87021a) (w 0x6c43988af10b6 0x223c2ce80410f2e 0xf02011c0030042 0x8b43a8868f0db2)))))) (q (q (q (q (q (w 0xb6c08f80eb04e6 0x22bc01f815f0186 0x66c47784070eea 0x842e681cf032a) (w 0x6342f088231566 0xa641d88b50c22 0xdec1c481cb0ea1 0x226436e869f0782)) (q (w 0x1ec0148c910392 0x17840ca8823040e 0x6340e784070a06 0x18444778ab30eea) (w 0x8444780230b9a 0x24126883b116a 0x6c0018873115e 0x2401380410f2e))) (q (q (w 0x8e45a80430037 0x2ec1ca804d1421 0xa4413280250cb6 0x1e5c3ba875100f6) (w 0x216c06580e301d6 0x6341b5883b1146 0x24126801b198a 0x21cc45b842b116a)) (q (w 0x89a012c2070006 0x1e5c03d829118f6 0x3fc4478cc506ae 0x20ec004824d116a) (w 0xc43988b70036 0x960128023040e 0x7a416680991885 0x1742d7856d00aa)))) (q (q (q (w 0x208c1dd83cb115a 0x63445b842b004a 0x21cc0118009049a 0x22d4001801b198a) (w 0x324441140259076 0x2cc2f085031132 0x223c01180251566 0x22d466280ff031a)) (q (w 0x6c004824d1076 0x69457289928037 0x9629a80868047 0x2600480270035) (w 0x1dd42ce827f114d 0x10ac0048021111e 0x6e0018873116e 0xb12013c0dd0315))) (q (q (w 0x16bc17f8135007e 0xde02780068053 0x1164200820b0095 0x217402780c70182) (w 0x25bc3ad404181c2 0x261c45a81b91522 0x25b413980bf017a 0x217409980590462)) (q (w 0x21cc215803f013a 0x335c3cb80830006 0x6c41188b70012 0x1a544ab886e8087) (w 0x10c004825b1152 0x102023c021111e 0x261429f88af04e6 0x10c02387510076))))) (q (q (q (q (w 0x96c66b87970106 0x10ac004846501ba 0x167400d8823116e 0xc4398021111e) (w 0x90c4b7401b8eea 0x161c5c0817f0eb6 0x2b2c0e183b11086 0x18345ad851b0b9a)) (q (w 0x17fc2a18ad28083 0x10e30685cd0386 0x210c248859702fd 0x2b4c03a85451742) (w 0x16ac3bd838713d6 0x11e28d860d0b9a 0x167410386770641 0x126214842504b6))) (q (q (w 0x1d440708b4f0069 0x12e4c482c6806b 0x96c2ce820703b6 0x31c1d58c10809b) (w 0x271c027827300de 0x81c00d8b4f000e 0x84447859d0012 0x71c025405781c2)) (q (w 0x1674004820700ae 0x1d4401f8021111e 0x24411825b009a 0x1dd44578021111e) (w 0x12c09f87748097 0x12e45788230012 0x15e3cb81090ee9 0x208c00188730096)))) (q (q (q (w 0x272c155404b8012 0x1045698543073a 0x17143e440418c1a 0x16633b86570f4a) (w 0x16428787b702f5 0x9ec12d859d040e 0x19840e8857a80b3 0x1044103805900b7)) (q (w 0x10ec139803500b3 0x216c212842907b2 0x208c00188731146 0x22d4010888f0012) (w 0x1141a98c110082 0x1dd202ec01b0096 0x10445a800908f2 0x12c02283531822))) (q (q (w 0x1e4609405f8036 0xc94089871b0602 0xefc56d89a30bba 0x21cc42d83f50b86) (w 0x167441182070006 0x2412d8021111e 0xe4408740618822 0x216c338806100b2)) (q (w 0x96c010888f1146 0x9ec45a84110096 0x16c004882304ea 0x10440048823040e) (w 0x17c1398035116a 0x114608804100ba 0x1dd4025801b06a6 0x1065a08006806b))))))) (q (q (q (q (q (q (w 0xd448d81d50ea2 0x208c10380090eea 0x21cc02b8021111e 0xd600488230006) (w 0x2401a80dd0ee9 0x12e04181b4806b 0x1dd406e825b130a 0x2400d8021111e)) (q (w 0x21cc2168797006a 0x29ea02bc8af0006 0xc411b819b032e 0x5cc00381ed0266) (w 0xca018c5ab0f5e 0xc45698007079a 0xfc043804b01e6 0x170c1df86ac8063))) (q (q (w 0x19d41c983331422 0x94418e84750502 0x1c9434e86d91776 0x5ec3e887270e36) (w 0x228c42d87750822 0x167402b800310e6 0x21c065804b0f2e 0xc445a8505007e)) (q (w 0x2415c801b006a 0x8444788af08ca 0x37412d89848063 0x223c01887750067) (w 0xc645780090042 0x1143d782ef000d 0xc400d80350b56 0x1f1c14c8ad28097)))) (q (q (q (w 0x10c02382a9020e 0xdc03740438b56 0xdb41f0404781c2 0x1c9c0588185016e) (w 0x260c4ec864d0aee 0x1a542ce886f0e3a 0x96c086863d0d76 0x5ac23a86b7065e)) (q (w 0xedc0238797085a 0xb1c3a881c70076 0x1a5436a8793154e 0x96c20882610c7a) (w 0x228c42d877501ba 0x242a9800310e6 0x84447804b021a 0xd40188043116a))) (q (q (w 0x2d3c1b240098036 0x263451b401b816a 0xd630e836e8063 0x27c4478031116e) (w 0xc439801b0f2e 0x9a445780ef1046 0x220c41d8151116a 0x3222018c7750012)) (q (w 0x2f4c12082710036 0x18c40fc82e302a2 0x20ec00488830062 0xc431881510496) (w 0x6e41d80091106 0x10fc62f831f0eb5 0x13c033403181ca 0x31740e381db0ea2))))) (q (q (q (q (w 0xc4319841b000e 0x22bc04f888f0b3a 0x4243cb80e504b6 0xc15c88730eea) (w 0xc645b80091106 0x10e411801b007e 0x1d4446f82b30d29 0x27c447850516e2)) (q (w 0x12e45780091106 0x12c2ed82ad000d 0x39430288b50892 0x208c3ba81090f2e) (w 0x220c001801b10e6 0x2f0a021c0090086 0xde0fd8039006e 0x22941d6843f1875))) (q (q (w 0x1d4201cc0e50c32 0x22dc47a80d9006e 0x208c0c488b50072 0x2444180430036) (w 0xdc0848796806f 0x208c00d800310e6 0x394196401b8eea 0x1ccc02a8898806f)) (q (w 0x1d440ed80cb0f2e 0x42a01cc08701da 0x183c2ca88430f5e 0x10e04f841b0f8a) (w 0x1a542038b530d45 0x130c13982c314da 0x4cc177896d0462 0xfc04380cb000e)))) (q (q (q (w 0x22d43d7850503b6 0xe445b85ab0086 0x20ec076825b0ea2 0xd5401b8087111e) (w 0x22bc0018873013e 0x244418775007e 0x18c40b140378036 0x8c450d811c8073)) (q (w 0x8400381330202 0xfc00d803917ae 0xdc02280091106 0xbbc0f78c388073) (w 0xe430c85ab02e6 0x11400d80030052 0x220c01b83b3064a 0x6e00d87af0012))) (q (q (w 0xa620c83af1181 0x32428b81b3071d 0x26a2014c0ef0052 0x9a460687970522) (w 0xdcc45a85330b36 0x21cc07781510c62 0x1dd400488830006 0x1e5c6518750806f)) (q (w 0xc43980e501da 0xe600d80091106 0x1a2445a895704c5 0x20ec01c8765024a) (w 0x244418775006e 0x7f400a4039840e 0x1160678202802b 0x18641d6851701f1)))))) (q (q (q (q (q (w 0x223a025c75101da 0x6c577804f813e 0x13a02ac0091106 0x220c00d805782de) (w 0xc202cc8af0012 0x22d44788c830646 0x394242815b00b2 0x1dd40048883016a)) (q (w 0x22d40a8883a80b7 0x1763cb882b0e76 0x22dc004888300b6 0x16e3ba800310e6) (w 0x96c06c8985009d 0x6c29a87cd1076 0x22bc3a880091106 0x220c077802480bf))) (q (q (w 0x1ee444740618012 0xa141608579013e 0x334030883b04b6 0x17c3cb843900c3) (w 0x24441805b1046 0x7640018873116e 0x1dd400d8751115e 0x96c015803080b7)) (q (w 0x16445a88f10286 0x2d460680551132 0x22dc00488830036 0x220c02e8775115e) (w 0xc43988b70012 0xa74194402b8eea 0x176437888e80ab 0x208c02f80610f2d)))) (q (q (q (w 0x220c02d84230056 0x22bc0ec88b70012 0xae3ba801b0ea2 0xac20d80591169) (w 0xae00488830eea 0x20ea02cc0d911e9 0x1dd43a88059006e 0xac0728125116a)) (q (w 0x16e45b80091106 0x1a544ab802100b9 0x20ec0ea80d9058e 0x9a402d882300aa) (w 0x6c0728125116a 0xac3a880091106 0x2b0c3dc40558eea 0x223c12d81d5050a))) (q (q (w 0x6c0a880211076 0x22dc21c80091106 0x1e5c066800310e6 0x16e3a8877500aa) (w 0x3bc01280371045 0x16c45a845f1076 0x220c00d80550f2e 0xc43988b70012)) (q (w 0x4a012c02b0ea2 0x1e5c046823b193a 0x33c139811f000e 0x1ebc54082bf1376) (w 0x213c41186950cce 0x223c0eb825b0062 0x54420d809f1076 0x9401d83b50036))))) (q (q (q (q (w 0x1dd445780091106 0xac02b88b48057 0x24441801b0eea 0x104012402b915e) (w 0x1e5c03d80388063 0x21cc45b88230062 0x176a018c02b0006 0x1143cb808300a6)) (q (w 0x22d413480151076 0x1dd445b802b024a 0xec018800310e6 0x24441802501da) (w 0x1e8c2b08046806f 0x1e5c01b848b0026 0xc400a883b008a 0xed4439877504d2))) (q (q (w 0xac09288b50076 0x24441802501da 0x13a009c8b70006 0x20ec45a801596ce) (w 0x220c07280c50c0a 0x6c45780130012 0x20ec0778034804b 0xc43988230e76)) (q (w 0xae00980091106 0x220a018c0431105 0xac01888b5002a 0x22bc0ec80250f2e) (w 0xd600480130036 0xb745358191028d 0x3bc14f861d05c2 0xac01880351076)))) (q (q (q (w 0x1d440ec80250f2e 0x4c00d80091106 0x20ea012c775115e 0x181445a8029002a) (w 0x220c00d802501da 0x5645780130012 0x9cc3358b4d0d81 0x2e4c48e86810986)) (q (w 0x223c1e6810d10de 0x96c00d80970042 0x120c3ba80ef1076 0x541d980130c32) (w 0xac06680091106 0x6c077883b03aa 0x4c3ba87d30f2e 0x14d40048883002a))) (q (q (w 0x25342ca8920804b 0x334086891d04e6 0x9428b87af04b6 0x3bc41d81d50056) (w 0x543e987970036 0x1dd400488830026 0xbf414681a08037 0x111400d888f09c2)) (q (w 0xecc00180250a2e 0x220c00980150c32 0x5430c836f0012 0x12c00488830026) (w 0x244418013002a 0x4e00180008013 0x141c0b381c7003d 0x12417a803f0726))))))))) (q (q (q (q (q (q (q (w 0x224c06b825b098a 0x2940398021107e 0x227445588b3104e 0x5648480ad0856) (w 0x242444e802705e5 0x1043aa401b8012 0x1cc41a401f8f36 0xa6039883e804b)) (q (w 0x53a015c02101ad 0x6a41378cbb09b6 0x259c46c86e50e0a 0x86433d8681118e) (w 0x13142ce852d040e 0x15540b34031891a 0x2b4018403581d2 0xccc0e38af48063))) (q (q (w 0x45c33a83e9002e 0x2c741378cbb023e 0x13144b388d9074e 0x12ac00b4037891a) (w 0x4745fa818f05ee 0x1b7c37f8035020a 0xc41298265006e 0x8042ce84c5000e)) (q (w 0x14b43118021007e 0x2b401280290b7a 0x2417a89090026 0x9fc52c87fe802f) (w 0x13444940318a5a 0x424018801f0042 0x5e009801704b6 0x86c25885710aa1)))) (q (q (q (w 0x8a410780f507b6 0x1c6433d828f0512 0x14b400fc57f16ee 0x132410380250052) (w 0xae484802b024e 0x5c03986350b79 0x5400d802b05ea 0xe9a00bc0130012)) (q (w 0x9e414186ff025a 0x343a08c4b04ae 0x30bc04e800701c2 0x335c0198783007e) (w 0x203c2b584c5055e 0x206c296807302a6 0x242400b881d104e 0x360048013002a))) (q (q (w 0x1204459818b1041 0x240098015001a 0x68c0208742801b 0x1cc41e40158c46) (w 0xbd400a85bc802f 0x81c093801e802b 0x203a00fc4c90a5a 0x5400f802b80e6)) (q (w 0x94014842b002e 0x37406d82f30902 0x360048013001a 0x53200ac0731061) (w 0x1f4373866b0016 0x32140e48681041e 0x16742468c95021a 0x130c17a8127002a))))) (q (q (q (q (w 0x5c5ca85cd121a 0x167c179848111ee 0x83c1ad400b840e 0x49c183817d0296) (w 0x24345ca84b71112 0x81c2cf89090c16 0x231c334870506fe 0x2a0434986970d32)) (q (w 0x96c00483471272 0x9d40e681a4803f 0x724488891b0de6 0x278c2e68b95111a) (w 0x2c00f88971162 0xd1c2cf8909040e 0xcc407401f8012 0x7c410807302a6))) (q (q (w 0x7e0568009068e 0x7c06e800b0055 0x4c00480ad001a 0x32ec6658a0e8017) (w 0x2364372826f0246 0x132433d868112ce 0x1c411b400d891a 0x1cbc3768a5d023e)) (q (w 0x2c7c1028579141e 0x14b426480090b4a 0x9242ce810d001a 0xa4514812b0856) (w 0x169411082f30902 0x224a006c00903e2 0x84444401f85da 0xe4c01e86568057)))) (q (q (q (w 0x9e42bc85710606 0x32ec507863b0ab6 0xac2648a5b0a5a 0x7c215833101a6) (w 0x259c46c89570e0a 0x2a0434986950d32 0x924484803303ae 0x3c2018c1f104b6)) (q (w 0x1d9c4ae88a9124e 0x20c2ce810d0e9e 0x843ca888d199a 0xc4459842b19ae) (w 0x7c400682b904b6 0x5a006c0090b4a 0x1e741bf40318f3a 0xcc4f18924806b))) (q (q (w 0x340f88031006a 0x1d0a006c2210012 0xe04018c1a3125e 0x3406e80db002e) (w 0x2e00980090016 0xbcc014842b034d 0x843ee8014801b 0x1204006859f06a2)) (q (w 0xce134800d8012 0x104401ac2690b6d 0x22cc2dc8820806f 0x18d412f8037112e) (w 0x104413485d71212 0xd1c00440378572 0x7413080228073 0x7609384b504ea)))))) (q (q (q (q (q (w 0x208400e80211119 0xdc01c8035112e 0x2c20882690066 0x7600489090026) (w 0x4c00e80dd0019 0x5ea006c00b04d2 0x54282850112fe 0x120417983511452)) (q (w 0x7c200ac0090b4a 0x7620882690b6e 0xd2c1a785790ded 0x11d435b8b090732) (w 0x24bc3ca842d02d6 0x2a9c16388a914c6 0x148c34a86d50dd6 0x7c408684c704c2))) (q (q (w 0x227c176888d091a 0x242400a801d112e 0x104413480130012 0xc2005c00d0016) (w 0x2c06e80db00e6 0x1de2005c009001a 0x1cc3b18347162e 0xc3b480210eda)) (q (w 0x3600489090ede 0x35c64888d50e55 0x843b6800d024e 0x1d8c484876f0eee) (w 0x36103800900e6 0x1d8c27e83470ef1 0x56484876f00e6 0x5400ec0211051)))) (q (q (q (w 0x24039800d801a 0x1d5c08f8720802b 0x14b4388815d159e 0x7c43bc81d70856) (w 0x24243b787770f3a 0xbb43b680730ec6 0x8441481f08043 0x1cc00a876105da)) (q (w 0x1dcc00187690012 0x343b040158016 0x1d8c0d18737125e 0x2c3b9801500e6) (w 0x271a005c0810012 0x394194400d840a 0x9cc0068236802b 0x1c06c863f0032))) (q (q (w 0x2f5c0418ccd0e9e 0x119461380450f2a 0x1e2d2859b04b6 0x36005802f0011) (w 0x80200cc62f04bd 0x2400c82690306 0x5bc10040218902 0x1204004802100e6)) (q (w 0x224a010c00d0016 0x27c017c81909fa 0x24245c881830056 0x2417a82690016) (w 0x217a018c021001a 0x2e44459810900b2 0xc01888711042 0xbd4010800d0016))))) (q (q (q (q (w 0xc600481f10012 0xd0c30a8c0106dd 0x2d9c0158819005e 0x2232017c0091212) (w 0xbc44b882106d2 0x2c0048909013e 0xc4010800d04d2 0x2d9c484802a805f)) (q (w 0xbb400a878e8057 0x7c66e804504e6 0x2c940158b6704d2 0xbc00580090026) (w 0x4e018800d0042 0xbc009800710e1 0x24001800d0042 0x5e403f40078016))) (q (q (w 0x1dbc53387610032 0x240a887771212 0x1d8427e87788027 0x1dbc17a81f11722) (w 0x4c3b180091212 0x1c3b9800b001a 0x2c009801c802b 0x1c3b98015001a)) (q (w 0x2e0398784800f 0x3630f862d1079 0x10fc1b18a450009 0x1d144064005875a) (w 0x1e0c66b87608027 0x24003861f1282 0x160c52082b4802b 0x13ac2da859d1922)))) (q (q (q (w 0xa400680170402 0x1c2a982c905e6 0x6c3b7400d8012 0x1e200bc0091212) (w 0x99c0ef8023005a 0x32440c3814d04aa 0x3c15a810d098e 0x8040938aef093a)) (q (w 0x92401282f30052 0xb24001859b0002 0x3e00480070aa6 0x24484808b1139) (w 0x4200cc0070aa6 0x194c11f810d098e 0x3c12e8019024e 0xbac40740118bae))) (q (q (w 0x206a00dc5530592 0x54a00ec90905d6 0x394002401f85d6 0x864a0880e800b) (w 0x202002c62b0009 0x8e004800702ae 0x81c11f80891329 0x175c00c812704ba)) (q (w 0x213c39640238046 0x267a015c25d1412 0xe541c8821d077e 0x16b43a189d90e16) (w 0x1c9c38d8289051e 0x1ef44c380cb01c2 0x313c3b1835d013a 0x166c21580250492))))))) (q (q (q (q (w 0x1234115883d0b82 0xfc17980730402 0x55c040801b040e 0x2400380030002) (w 0xa444c38762804b 0x20f400d80250016 0x55c040822b0856 0x1cc0018001000e)) (q (w 0x32012c0090052 0x1c004801b001e 0xb3c100400d804a 0x2c4ee868912ae) (w 0x40108005024e 0x18ac014807305e6 0x3404080070012 0x1c5c480250006))) (q (q (w 0x11c4160400b8012 0x362e0825d187a 0x10ac11580270eed 0x1c00481570102) (w 0x3e00580030002 0x9fc007859b0019 0x55c040842b0016 0xc00080070012)) (q (w 0x14ac542811c801b 0x23641928bdd01d2 0x1ef42d6871b071a 0x124c01f876101ba) (w 0x3449d801f104a 0x20411582e50856 0x2448482d502ae 0x2c0018001000e)))) (q (q (q (w 0x9e42048982801b 0x4443968bdd0472 0x21403f400f909e 0x231c4ab8693059e) (w 0x3400b817d0d12 0x9fc00180010856 0x5e00382e50016 0xedc0d780e11629)) (q (w 0xb1c3a081c70076 0x37442786951152 0x161c548856b0ec2 0x209430f8b39002a) (w 0x5c00f84eb1276 0x1c172800d0572 0x3a00ac0090016 0x7c086848d098e))) (q (q (w 0x1704008825d003a 0xb9421580150b36 0x412480070012 0x3e005800d0006) (w 0x4600480070026 0x400c83590045 0x175c001800f001a 0x4e005801104ba)) (q (w 0x7c002802b0f05 0x25040088013104e 0x2400780810c56 0x340018001000e) (w 0x1c0048b890016 0xa2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h28 h44 h59 h60 h64 h74 h76 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4043 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1231,(R u101 Z2317 101),Z3259⟩,⟨⟨(R u76 Z543 76),Z4137,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1561,Z2481,Z3568⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R u101 (R u85 Z2746 85) 101),Z3827⟩,⟨Z1076,(R u101 Z1995 101),(R (R u57 Z2929 57) u59 59),(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1341,(R Z2379 u78 78),Z3302⟩,⟨⟨Z621,Z4155,Z621,Z621⟩,Z1587,(R Z2589 u122 122),Z3632⟩,⟨Z941,(R u100 Z1856 100),Z2796,Z3876⟩,⟨(R u85 Z1112 85),Z2045,(R u121 Z3027 121),(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z247,Z4083,Z247,Z247⟩,(R u85 Z1475 85),Z2413,Z3323⟩,⟨Z771,(R (R Z1629 u28 28) u64 64),Z2646,Z3722⟩,⟨Z984,(R u101 Z1896 101),Z2839,Z3902⟩,⟨(R u85 Z1168 85),(R u57 Z2083 57),(R u57 Z3106 57),Z4007⟩⟩,⟨⟨⟨Z370,Z4100,Z370,Z370⟩,Z1515,Z2433,Z3491⟩,⟨(R u76 Z808 76),(R Z1657 u92 92),(R u100 Z2685 100),Z3776⟩,⟨(R Z1037 u92 92),(R u101 Z1938 101),Z2903,(R Z3945 u78 78)⟩,⟨Z1213,(R Z2196 u59 59),(R Z3184 u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4047 u60 60) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1242 57),Z2332,Z3263⟩,⟨⟨(R u76 Z547 76),Z4141,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1566,(R Z2486 u108 108),Z3574⟩,⟨Z896,(R u100 Z1796 100),Z2766,Z3832⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),(R u121 Z2938 121),Z3968⟩⟩,⟨⟨⟨Z139,Z4065,Z139,Z139⟩,(R (R Z1365 u28 28) u59 59),Z2387,Z3306⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z4159,(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,Z1592,Z2594,Z3644⟩,⟨Z954,(R (R u100 Z1868 100) u108 108),Z2804,Z3880⟩,⟨(R u21 Z1133 21),(R u100 Z2049 100),(R u121 Z3037 121),Z3987⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4087,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,(R u85 Z1493 85),Z2418,Z3331⟩,⟨Z776,Z1634,Z2654,Z3732⟩,⟨Z990,Z1905,Z2849,Z3908⟩,⟨Z1187,(R u106 (R u74 Z2150 74) 106),(R u57 Z3118 57),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z401,Z4125,Z401,Z401⟩,Z1519,Z2437,Z3510⟩,⟨Z813,(R u37 (R u1 Z1672 1) 37),(R u100 Z2689 100),Z3784⟩,⟨(R u21 Z1044 21),Z1957,Z2908,(R Z3951 u78 78)⟩,⟨Z1218,(R Z2219 u108 108),(R Z3207 u122 122),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4051,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1274 121),Z2345,Z3294⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,Z1572,Z2537,Z3579⟩,⟨Z901,(R u100 Z1800 100),Z2771,Z3841⟩,⟨(R u85 Z1104 85),Z2020,(R u121 Z2942 121),Z3974⟩⟩,⟨⟨⟨Z173,Z4071,Z173,Z173⟩,(R Z1388 u92 92),Z2391,Z3310⟩,⟨⟨(R Z694 u10 10),Z4163,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1598,(R Z2619 u59 59),Z3665⟩,⟨Z968,(R u37 Z1879 37),Z2813,Z3884⟩,⟨(R u21 Z1144 21),Z2053,(R u121 Z3041 121),Z3997⟩⟩,⟨⟨⟨Z332,Z4092,Z332,Z332⟩,Z1504,Z2425,Z3341⟩,⟨Z781,Z1646,(R u100 Z2676 100),Z3756⟩,⟨(R Z1015 u28 28),(R u37 Z1910 37),Z2858,(R Z3915 u60 60)⟩,⟨Z1196,Z2170,(R u121 Z3138 121),Z4015⟩⟩,⟨⟨⟨Z405,Z4129,Z405,Z405⟩,(R (R Z1551 u78 78) u90 90),(R u44 Z2448 44),Z3521⟩,⟨Z823,(R u101 (R u65 Z1698 65) 101),(R u100 Z2693 100),Z3791⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R u57 Z2915 57),(R Z3956 u78 78)⟩,⟨Z1222,(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u60 60),(R (R Z3232 u59 59) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1311 u10 10) u28 28),(R u106 Z2366 106),Z3298⟩,⟨⟨(R u76 Z596 76),(R Z4151 u60 60),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1583,Z2563,Z3617⟩,⟨(R (R Z930 u66 66) u90 90),Z1811,Z2792,Z3868⟩,⟨(R u85 Z1108 85),(R Z2034 u36 36),(R u57 Z2951 57),Z3979⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4075,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1392 u92 92),Z2401,Z3317⟩,⟨⟨Z747,Z4167,Z747,Z747⟩,Z1606,Z2642,Z3716⟩,⟨Z979,(R u101 Z1891 101),Z2824,Z3897⟩,⟨(R u85 Z1158 85),Z2057,(R (R (R Z3101 u92 92) u108 108) u122 122),Z4001⟩⟩,⟨⟨⟨Z344,Z4096,Z344,Z344⟩,Z1511,Z2429,Z3458⟩,⟨Z791,(R Z1653 u92 92),(R u100 Z2681 100),Z3762⟩,⟨Z1022,(R u101 Z1933 101),(R Z2881 u64 64),(R Z3941 u78 78)⟩,⟨Z1201,(R u44 Z2177 44),(R Z3179 u64 64),Z4019⟩⟩,⟨⟨⟨Z528,Z4133,Z528,Z528⟩,Z1557,Z2465,Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1734 u36 36) u42 42),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),(R u57 Z2925 57),(R Z3960 u78 78)⟩,⟨Z1226,(R u37 Z2296 37),(R Z3237 u59 59),(R Z4037 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1232,(R u101 Z2322 101),Z3260⟩,⟨⟨(R u76 Z544 76),(R Z4138 u60 60),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1562,(R Z2482 u108 108),Z3569⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,Z2753,Z3828⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z2935 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1358,Z2382,Z3303⟩,⟨⟨Z622,(R Z4156 u60 60),Z622,Z622⟩,Z1588,(R Z2591 u122 122),Z3635⟩,⟨Z943,(R u100 Z1857 100),Z2797,Z3877⟩,⟨Z1128,Z2046,(R u121 Z3028 121),(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z261,Z4084,Z261,Z261⟩,(R u85 Z1481 85),Z2414,Z3325⟩,⟨Z772,(R Z1630 u64 64),Z2647,Z3724⟩,⟨Z985,(R u101 Z1898 101),Z2840,Z3903⟩,⟨(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),(R u57 Z3111 57),Z4008⟩⟩,⟨⟨⟨Z372,Z4101,Z372,Z372⟩,Z1516,Z2434,Z3501⟩,⟨(R u76 Z809 76),(R Z1658 u92 92),Z2686,Z3778⟩,⟨(R Z1039 u92 92),(R u101 Z1939 101),Z2905,(R Z3946 u78 78)⟩,⟨Z1215,Z2211,Z3187,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4048 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1245 57),Z2333,Z3291⟩,⟨⟨(R u76 Z548 76),Z4143,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1569,(R Z2487 u108 108),Z3575⟩,⟨Z897,(R u100 Z1797 100),Z2767,Z3833⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),(R u121 Z2939 121),Z3971⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,(R (R Z1366 u28 28) u59 59),Z2388,Z3307⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z4160,(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,Z1595,(R Z2615 u59 59),Z3645⟩,⟨Z956,(R (R u100 Z1869 100) u108 108),Z2806,Z3881⟩,⟨(R u21 Z1140 21),(R u100 Z2050 100),(R u121 Z3038 121),Z3988⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4088,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1496,Z2420,Z3333⟩,⟨Z777,Z1635,Z2660,Z3733⟩,⟨(R Z1011 u28 28),(R u37 Z1906 37),Z2850,Z3911⟩,⟨Z1189,(R u106 (R u74 Z2152 74) 106),(R u57 Z3124 57),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z402,Z4126,Z402,Z402⟩,Z1530,Z2439,Z3512⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1677 1) 37),(R u100 Z2690 100),Z3786⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,Z2909,(R Z3952 u78 78)⟩,⟨Z1219,(R Z2220 u108 108),(R Z3209 u122 122),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1293,(R u106 Z2356 106),Z3295⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,Z1573,Z2541,Z3614⟩,⟨Z903,(R u100 Z1801 100),Z2776,Z3854⟩,⟨(R u85 Z1105 85),Z2025,(R u121 Z2943 121),Z3976⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4072,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1389 u92 92),Z2392,Z3312⟩,⟨⟨(R Z697 u10 10),Z4164,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1599,(R Z2620 u59 59),Z3668⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),Z2814,Z3885⟩,⟨Z1154,(R u100 Z2054 100),Z3083,Z3998⟩⟩,⟨⟨⟨Z334,Z4093,Z334,Z334⟩,Z1506,Z2426,Z3427⟩,⟨Z785,Z1647,Z2678,Z3758⟩,⟨Z1016,(R u37 Z1911 37),Z2859,Z3916⟩,⟨Z1197,(R u44 Z2172 44),(R u121 Z3143 121),Z4016⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4130 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1553,(R u44 Z2453 44),Z3524⟩,⟨(R Z827 u78 78),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),(R u57 Z2918 57),(R Z3957 u78 78)⟩,⟨Z1223,(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u60 60),(R (R Z3233 u59 59) u64 64),(R Z4034 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1312 u10 10) u28 28),(R u106 Z2367 106),Z3299⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4152,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,Z1584,Z2565,Z3618⟩,⟨(R (R Z933 u66 66) u90 90),Z1817,Z2793,Z3873⟩,⟨(R u85 Z1109 85),(R u100 Z2042 100),(R u57 Z2953 57),Z3980⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4076 u60 60),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1393,Z2409,Z3318⟩,⟨Z749,Z1608,Z2643,Z3718⟩,⟨Z980,(R u101 Z1892 101),Z2829,Z3899⟩,⟨(R u85 Z1159 85),Z2061,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4002⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z4097 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1512,Z2430,Z3465⟩,⟨Z792,(R Z1654 u92 92),Z2682,Z3763⟩,⟨Z1028,(R u101 Z1934 101),(R Z2884 u64 64),(R Z3942 u78 78)⟩,⟨Z1202,(R u44 Z2179 44),(R Z3180 u64 64),Z4020⟩⟩,⟨⟨⟨Z531,Z4134,Z531,Z531⟩,Z1558,Z2471,Z3563⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 (R u100 Z1749 100) 106),(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨(R u85 Z1069 85),(R u101 Z1986 101),(R u57 Z2926 57),Z3961⟩,⟨Z1227,Z2299,Z3247,(R Z4040 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4045 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,Z2325,Z3261⟩,⟨⟨(R u76 Z545 76),Z4139,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1563,(R Z2483 u108 108),Z3570⟩,⟨Z883,Z1785,Z2764,Z3829⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),(R u121 Z2936 121),Z3966⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1363 u28 28) u59 59),Z2383,Z3304⟩,⟨⟨(R Z644 u5 5),(R Z4157 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1589,(R Z2592 u122 122),Z3639⟩,⟨Z944,(R (R u100 Z1865 100) u108 108),Z2802,Z3878⟩,⟨(R u21 Z1130 21),Z2047,(R u121 Z3029 121),Z3985⟩⟩,⟨⟨⟨Z262,Z4085,Z262,Z262⟩,(R u85 Z1484 85),Z2416,Z3327⟩,⟨Z774,(R (R Z1631 u28 28) u64 64),Z2648,Z3725⟩,⟨Z988,(R u101 Z1901 101),Z2841,Z3904⟩,⟨(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),(R u57 Z3112 57),Z4009⟩⟩,⟨⟨⟨Z399,Z4102,Z399,Z399⟩,Z1517,Z2435,Z3508⟩,⟨(R u76 Z810 76),Z1659,(R u100 Z2687 100),Z3780⟩,⟨(R Z1040 u92 92),(R u101 Z1940 101),Z2906,(R Z3947 u78 78)⟩,⟨Z1216,(R Z2217 u108 108),(R Z3205 u122 122),Z4027⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4049 u90 90),Z88,Z88⟩,(R u57 Z1248 57),Z2343,Z3292⟩,⟨⟨Z555,Z4144,Z555,Z555⟩,Z1570,(R u57 Z2490 57),Z3577⟩,⟨Z898,(R u100 Z1798 100),Z2768,Z3835⟩,⟨(R u21 Z1085 21),Z2011,(R u121 Z2940 121),Z3972⟩⟩,⟨⟨⟨Z153,Z4069,Z153,Z153⟩,(R Z1367 u59 59),Z2389,Z3308⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4161,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1596,(R Z2616 u59 59),Z3661⟩,⟨Z957,(R (R u100 Z1870 100) u108 108),Z2811,Z3882⟩,⟨(R u21 Z1141 21),Z2051,(R u121 Z3039 121),Z3991⟩⟩,⟨⟨⟨Z308,Z4089,Z308,Z308⟩,Z1500,Z2421,Z3337⟩,⟨Z779,Z1640,Z2674,Z3739⟩,⟨(R Z1013 u28 28),(R u37 Z1907 37),Z2855,Z3913⟩,⟨Z1193,(R u106 (R u74 Z2161 74) 106),(R u121 Z3132 121),Z4013⟩⟩,⟨⟨⟨Z403,Z4127,Z403,Z403⟩,Z1541,(R u44 Z2442 44),Z3515⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1678 1) 37),Z2691,Z3787⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),Z2910,(R Z3953 u78 78)⟩,⟨Z1220,(R Z2221 u108 108),(R Z3210 u122 122),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1309 u10 10) u28 28),Z2358,Z3296⟩,⟨⟨(R Z564 u73 73),Z4149,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1580,Z2554,Z3615⟩,⟨Z906,Z1808,Z2790,Z3861⟩,⟨(R u85 Z1106 85),Z2026,(R u121 Z2944 121),Z3977⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4073,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1390 u92 92),Z2394,Z3314⟩,⟨⟨Z724,(R Z4165 u60 60),Z724,Z724⟩,Z1603,Z2630,Z3670⟩,⟨Z971,(R u101 Z1889 101),Z2815,Z3886⟩,⟨(R u85 Z1156 85),(R u100 Z2055 100),(R (R Z3099 u108 108) u122 122),Z3999⟩⟩,⟨⟨⟨Z335,Z4094,Z335,Z335⟩,Z1507,Z2427,Z3447⟩,⟨Z786,Z1648,(R u100 Z2679 100),Z3759⟩,⟨Z1018,(R u37 Z1913 37),Z2863,Z3917⟩,⟨Z1199,(R u44 Z2174 44),(R u121 Z3144 121),(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1554,(R Z2459 u64 64),Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),(R u57 Z2923 57),(R (R Z3958 u60 60) u78 78)⟩,⟨Z1224,Z2276,(R (R Z3234 u59 59) u64 64),(R Z4035 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1313 u10 10),Z2369,Z3300⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4153,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1585,Z2579,Z3619⟩,⟨(R (R Z934 u66 66) u90 90),(R u100 Z1850 100),Z2794,Z3874⟩,⟨(R u85 Z1110 85),(R u100 Z2043 100),(R u57 Z2955 57),Z3981⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4077,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1462 21),Z2411,Z3321⟩,⟨Z753,(R Z1627 u28 28),Z2644,Z3719⟩,⟨Z982,(R u101 Z1894 101),Z2837,Z3900⟩,⟨(R u85 Z1166 85),Z2064,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4003⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4098 u60 60),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1513,Z2431,Z3467⟩,⟨Z793,(R Z1655 u92 92),(R u100 Z2683 100),Z3764⟩,⟨Z1034,(R u101 Z1936 101),(R Z2885 u64 64),(R Z3943 u78 78)⟩,⟨Z1203,Z2185,(R Z3181 u64 64),Z4021⟩⟩,⟨⟨⟨Z532,Z4135,Z532,Z532⟩,Z1559,Z2475,Z3564⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1750 100),(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨(R u85 Z1073 85),(R u101 Z1987 101),(R u57 Z2927 57),Z3962⟩,⟨Z1228,(R u101 Z2304 101),Z3257,(R Z4041 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z4046 u90 90),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u57 Z1239 57),Z2329,Z3262⟩,⟨⟨(R u76 Z546 76),Z4140,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1565,(R Z2484 u108 108),Z3572⟩,⟨Z894,(R Z1787 u36 36),Z2765,Z3830⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R u121 Z2937 121),Z3967⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1364 u28 28) u59 59),Z2385,Z3305⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z4158,(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,Z1591,(R Z2593 u122 122),Z3641⟩,⟨Z945,(R (R u100 Z1866 100) u108 108),Z2803,Z3879⟩,⟨(R u21 Z1131 21),(R u100 Z2048 100),(R u121 Z3036 121),Z3986⟩⟩,⟨⟨⟨Z289,Z4086,Z289,Z289⟩,(R u85 Z1487 85),Z2417,Z3328⟩,⟨Z775,(R (R Z1632 u28 28) u64 64),Z2651,Z3730⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),Z2842,Z3905⟩,⟨Z1182,(R u121 Z2102 121),(R u57 Z3117 57),Z4010⟩⟩,⟨⟨⟨Z400,Z4124,Z400,Z400⟩,Z1518,(R u44 Z2436 44),Z3509⟩,⟨Z812,(R u37 (R u1 Z1666 1) 37),Z2688,Z3783⟩,⟨(R Z1041 u92 92),(R u101 Z1941 101),Z2907,(R Z3948 u78 78)⟩,⟨Z1217,(R Z2218 u108 108),(R Z3206 u122 122),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4050,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1251 57),Z2344,Z3293⟩,⟨⟨Z556,(R Z4145 u60 60),Z556,Z556⟩,Z1571,(R u121 Z2516 121),Z3578⟩,⟨Z899,(R u100 Z1799 100),Z2770,Z3839⟩,⟨(R u85 Z1103 85),Z2019,(R u121 Z2941 121),Z3973⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4070,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1384,Z2390,Z3309⟩,⟨⟨Z681,(R Z4162 u60 60),Z681,Z681⟩,Z1597,(R Z2618 u59 59),Z3663⟩,⟨Z967,(R u37 Z1875 37),Z2812,Z3883⟩,⟨(R u21 Z1143 21),Z2052,(R u121 Z3040 121),Z3992⟩⟩,⟨⟨⟨Z331,Z4090,Z331,Z331⟩,Z1501,Z2424,Z3339⟩,⟨Z780,Z1641,Z2675,Z3741⟩,⟨(R Z1014 u28 28),(R u37 Z1908 37),Z2856,Z3914⟩,⟨Z1195,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3137 121),Z4014⟩⟩,⟨⟨⟨Z404,Z4128,Z404,Z404⟩,(R (R Z1547 u78 78) u90 90),(R u44 Z2446 44),Z3517⟩,⟨(R u76 Z822 76),(R u101 (R u65 Z1692 65) 101),(R u100 Z2692 100),Z3789⟩,⟨(R u85 Z1061 85),(R u37 Z1960 37),Z2911,(R Z3954 u78 78)⟩,⟨Z1221,(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u60 60),Z3211,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1310 u28 28),(R u106 Z2361 106),Z3297⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z4150,(R u76 (R u74 Z592 74) 76),(R u76 (R u74 Z592 74) 76)⟩,Z1582,Z2562,Z3616⟩,⟨Z922,Z1810,Z2791,Z3866⟩,⟨(R u85 Z1107 85),Z2031,(R (R u121 Z2945 121) u122 122),(R Z3978 u60 60)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4074,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R Z1391 u92 92),Z2399,Z3316⟩,⟨⟨Z736,(R Z4166 u60 60),Z736,Z736⟩,Z1605,Z2641,Z3689⟩,⟨Z972,(R u101 Z1890 101),Z2823,(R Z3896 u78 78)⟩,⟨(R u85 Z1157 85),(R u100 Z2056 100),(R (R Z3100 u92 92) u122 122),Z4000⟩⟩,⟨⟨⟨Z343,Z4095,Z343,Z343⟩,Z1510,Z2428,Z3456⟩,⟨Z787,Z1652,Z2680,Z3761⟩,⟨Z1019,(R u101 Z1932 101),(R Z2880 u64 64),(R Z3940 u78 78)⟩,⟨Z1200,(R u44 Z2175 44),Z3158,Z4018⟩⟩,⟨⟨⟨Z512,Z4132,Z512,Z512⟩,Z1556,Z2464,Z3540⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R u37 (R u21 Z2719 21) 37),Z3816⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R u57 Z2924 57),(R Z3959 u78 78)⟩,⟨Z1225,(R u37 Z2278 37),(R (R Z3236 u59 59) u64 64),(R Z4036 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1314 u10 10) u28 28),(R u106 Z2372 106),Z3301⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,Z1586,(R Z2588 u122 122),Z3620⟩,⟨Z936,(R u100 Z1854 100),Z2795,Z3875⟩,⟨(R u85 Z1111 85),(R u100 Z2044 100),(R u121 Z3026 121),Z3982⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4078,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u21 Z1467 21),Z2412,Z3322⟩,⟨Z760,(R (R Z1628 u28 28) u64 64),Z2645,Z3721⟩,⟨Z983,(R u101 Z1895 101),Z2838,(R Z3901 u90 90)⟩,⟨(R u85 Z1167 85),(R u57 Z2076 57),Z3105,Z4004⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4099,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1514,Z2432,Z3488⟩,⟨Z797,Z1656,Z2684,Z3775⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),Z2887,(R (R Z3944 u78 78) u90 90)⟩,⟨Z1206,Z2188,(R Z3182 u64 64),Z4024⟩⟩,⟨⟨⟨(R Z534 u12 12),Z4136,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1560,Z2477,Z3566⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 (R u100 Z1752 100) 106),(R u101 (R u85 Z2745 85) 101),Z3826⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R u57 Z2928 57),Z3963⟩,⟨Z1230,(R u101 Z2311 101),Z3258,(R Z4042 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
