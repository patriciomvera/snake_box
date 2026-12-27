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
private def s2506352 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 125355600674856) (lf 286727) (lf 286727)) (lf 62126769446957) (lf 1810629) (lf 16980599003)) (node (node (lf 10109185075051814371347) (lf 14362173526) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 68723570860061) (lf 123710025162911) (lf 3211559)) (node (lf 123705863954577) (lf 106115557105825) (lf 7584161893) (lf 3408231)) (node (lf 128104984289445) (lf 6241787981) (lf 140203773452463) (lf 12885426204))) (node (node (node (lf 10134560903) (lf 1925172) (lf 10134560903) (lf 10134560903)) (lf 132504104607913) (lf 1108007568553853078) (lf 1153060609606779068)) (node (node (lf 118208171532423) (lf 138553766936676) (lf 118208171532423) (lf 118208171532423)) (lf 138551150198956) (lf 6510338081) (lf 3391797)) (node (lf 1351717) (lf 1630403) (lf 893035) (lf 3359091)) (node (lf 1925307) (lf 5436465223) (lf 141303419363537) (lf 105563719991326))) (node (node (node (lf 9731907719) (lf 12885450816) (lf 9731907719) (lf 9731907719)) (lf 11363716799950764785700) (lf 68725718605853) (lf 9408965512754617893054)) (node (lf 51131384602653) (lf 96111964126363120197550110) (lf 1876069) (lf 3195205)) (node (lf 30239724216359) (lf 15503909063) (lf 110016382146554406048989228) (lf 3473789)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 13651140117477859147826) (lf 12214255651))) (node (node (node (lf 113811198713999) (lf 15302418532) (lf 113811198713999) (lf 113811198713999)) (lf 9076653868811560468630) (lf 69825498701911) (lf 3252619)) (node (lf 8191210140627843072142) (lf 7084410014100092207262) (lf 13208364209916567142438) (lf 3440987)) (node (lf 100617059360903) (lf 127557309087880) (lf 69826572574823) (lf 9664225296)) (node (lf 12819226791) (lf 16174948557) (lf 8389566517) (lf 1925155)))) (node (node (node (node (lf 1597575) (lf 131952670539816) (lf 1597575) (lf 1597575)) (lf 62126769446929) (lf 6376054855) (lf 2072701)) (node (node (lf 47832446984211) (lf 139652339056726) (lf 47832446984211) (lf 47832446984211)) (lf 35738221912093) (lf 140202699612375) (lf 3408169)) (node (lf 15101075617) (lf 869299194305052832) (lf 132506789404901) (lf 3539303)) (node (lf 1044928033423917192) (lf 7315497029) (lf 9372026984762365821102) (lf 15033171996))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 8855234388183685070992) (lf 1794139) (lf 1720444884832075870)) (node (node (lf 1237129) (lf 131956831289446) (lf 1237129) (lf 1237129)) (lf 35738356211743) (lf 123710025113761) (lf 3359031)) (node (lf 55528894308389) (lf 1459208065340948484) (lf 1941739) (lf 3408249)) (node (lf 7315267629) (lf 7449731143) (lf 9445818464107210014896) (lf 123155906297886))) (node (node (node (lf 11342585993) (lf 125357211287616) (lf 11342585993) (lf 11342585993)) (lf 1387172460931489828) (lf 12839366271999406604316) (lf 141304358904033)) (node (lf 1302559) (lf 106115691372719) (lf 107598678058756990325784612) (lf 3293511)) (node (lf 56627600613383) (lf 118211393151111) (lf 132507057823949) (lf 3408255)) (node (lf 4228259887) (lf 53331750395921) (lf 2023603) (lf 548899))) (node (node (node (lf 927828394321764486) (lf 1925187) (lf 927828394321764486) (lf 927828394321764486)) (lf 94905178124558541550665754) (lf 69825498701855) (lf 3391749)) (node (lf 35736342749213) (lf 35738356260897) (lf 9076870068535266394278) (lf 3318163)) (node (lf 8486322024707362447522) (lf 1695949) (lf 69826572574767) (lf 125353990062096)) (node (lf 16040452239) (lf 15101206673) (lf 17114783927) (lf 16107462768)))) (node (node (node (node (lf 4630814725) (lf 12885426228) (lf 4630814725) (lf 4630814725)) (lf 106114751783057) (lf 52232641372183) (lf 14020088513050675216444)) (node (node (lf 10256777031044682629126) (lf 15772418144) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570810925) (lf 122609976598687) (lf 3195179)) (node (lf 303139) (lf 1153027620231053472) (lf 132506789404841) (lf 3211631)) (node (lf 1433773) (lf 15906513101) (lf 62129856913457) (lf 16107044892))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 17044376608787) (lf 16108052592) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956063) (lf 1013431976714698912) (lf 3277117)) (node (lf 88255274378863047984037892) (lf 15369609413) (lf 1941613) (lf 3506553)) (node (lf 11879686309) (lf 16040730831) (lf 9445818463007429755056) (lf 15771877406))) (node (node (node (lf 1155085) (lf 131954281152576) (lf 1155085) (lf 1155085)) (lf 1396146124410372118) (lf 15101305037) (lf 141304224686273)) (node (lf 105014166282383) (lf 140200686117039) (lf 1062977070778040484) (lf 3293515)) (node (lf 88859811084653856798556166) (lf 13356277897) (lf 132507057627309) (lf 9663905808)) (node (lf 3154436111) (lf 12396716465226540220432) (lf 1859795) (lf 14362001443))) (node (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 12819325083) (lf 69825364418591) (lf 3383707)) (node (lf 35736342732817) (lf 1441187619047702560) (lf 9076870067985174806694) (lf 3490145)) (node (lf 26940786663461) (lf 1695939) (lf 110621361578709332567638062) (lf 138548129792016)) (node (lf 26941189333009) (lf 6107619411) (lf 25233883240) (lf 17046986878)))) (node (node (node (node (lf 2617434119) (lf 15033172020) (lf 2617434119) (lf 2617434119)) (lf 132503030833321) (lf 1108007568553951430) (lf 139105067180221)) (node (node (lf 12282159239) (lf 126459138850916) (lf 12282159239) (lf 12282159239)) (lf 95509714816837451367415836) (lf 9371954918371161129118) (lf 3326251)) (node (lf 1351843) (lf 581699) (lf 15638241449) (lf 3408241)) (node (lf 1433763) (lf 15906611405) (lf 13577312604388730732592) (lf 10940039198))) (node (node (node (lf 22541129293829) (lf 15772074038) (lf 22541129293829) (lf 22541129293829)) (lf 12550856883) (lf 14967070875) (lf 9445881521099734106302)) (node (node (lf 12483543195) (lf 17047576702) (lf 12483543195) (lf 12483543195)) (lf 34638307647519) (lf 1859683) (lf 3408193)) (node (lf 1026915284316102818) (lf 12027664488512300269574) (lf 68727060930637) (lf 3375485)) (node (lf 12684992677) (lf 13893165199) (lf 1007715) (lf 11274616867))) (node (node (node (lf 13691617421) (lf 14362894422) (lf 13691617421) (lf 13691617421)) (lf 1107989974220161190) (lf 1135030266232520908) (lf 1157564758318907584)) (node (lf 7010483411371519295630) (lf 105015642808479) (lf 1892455) (lf 3227987)) (node (lf 127005338443943) (lf 127557309087940) (lf 8855504637150434525356) (lf 92368640737296)) (node (lf 91277957943850287122137102) (lf 132506252353743) (lf 1024117) (lf 15301640227))) (node (node (node (lf 7674638247921714299016) (lf 17047249022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35738222026805) (lf 140202833862875) (lf 3244315)) (node (lf 10805829777) (lf 106115691421857) (lf 57731273498665) (lf 3424613)) (node (lf 10920940892388331929608) (lf 1925339) (lf 140203907735759) (lf 1335324)) (node (lf 35737416605737) (lf 1794259) (lf 8389615675) (lf 11274838056))))) (node (node (node (node (node (lf 286739) (lf 126455112319016) (lf 286739) (lf 286739)) (lf 35737416572945) (lf 14765670596) (lf 16980598971)) (node (node (lf 1237015) (lf 15772336214) (lf 1237015) (lf 1237015)) (lf 35738221977645) (lf 140202833862863) (lf 3227943)) (node (lf 123708011454623) (lf 141300197728433) (lf 62129454227497) (lf 3424615)) (node (lf 128104984289417) (lf 7315529805) (lf 140203773255855) (lf 548892))) (node (node (node (lf 11208302727) (lf 16107044916) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (node (lf 118209782210711) (lf 139653278580836) (lf 118209782210711) (lf 118209782210711)) (lf 1564735) (lf 6510321697) (lf 3424565)) (node (lf 29140078370853) (lf 1728707) (lf 909419) (lf 3391859)) (node (lf 1053944579064430754) (lf 6376005711) (lf 132507057660081) (lf 10603749406))) (node (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (lf 1387172460931489842) (lf 68725987057741) (lf 141304359002353)) (node (lf 10478020867438799962124) (lf 106115691405495) (lf 59930430971941) (lf 3227973)) (node (lf 56628003282983) (lf 14430036103) (lf 110016824881924623630434348) (lf 3539325)) (node (lf 8707709976289488437388) (lf 1712209) (lf 2056439) (lf 12215148598))) (node (node (node (lf 96217938911367) (lf 15435874371) (lf 96217938911367) (lf 96217938911367)) (lf 4228358203) (lf 53332690001951) (lf 3260675)) (node (lf 8191210140077751713934) (lf 9371810785588751483038) (lf 13208364209366475784230) (lf 3178845)) (node (lf 127005875364007) (lf 127557309071496) (lf 62129856897103) (lf 13087408144)) (node (lf 11745419407) (lf 132506252353741) (lf 7852564533) (lf 1335403)))) (node (node (node (node (lf 13020446854) (lf 138549740404776) (lf 13020446854) (lf 13020446854)) (lf 91882494582086001678942224) (lf 6376054807) (lf 68727732019261)) (node (node (lf 30238650327047) (lf 125359358771296) (lf 30238650327047) (lf 30238650327047)) (lf 68723839311917) (lf 122610245099679) (lf 3457321)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 15638257893) (lf 3178861)) (node (lf 1044931881915957384) (lf 7315628109) (lf 9372022478413690945710) (lf 15301640220))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 8855301943827497320592) (lf 6376104027) (lf 1720444884832075838)) (node (node (lf 10805764233) (lf 138553901154406) (lf 10805764233) (lf 10805764233)) (lf 69823350956087) (lf 141302345490593) (lf 3408183)) (node (lf 55528088969221) (lf 1679557) (lf 1958123) (lf 3424633)) (node (lf 4094009381) (lf 7449862223) (lf 8892402629997261095088) (lf 125354929586206))) (node (node (node (lf 1187977) (lf 126456722931776) (lf 1187977) (lf 1187977)) (lf 1499191) (lf 15101305051) (lf 141304358904001)) (node (lf 86441664369572614550798358) (lf 106115691372703) (lf 107598678076771388835266596) (lf 3162443)) (node (lf 56628540203047) (lf 127008023044231) (lf 132507057823917) (lf 3441023)) (node (lf 3288719375) (lf 62127843418129) (lf 2056419) (lf 1597475))) (node (node (node (lf 927837190414786694) (lf 1597547) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819341499) (lf 69825364451415) (lf 3416479)) (node (lf 53328528793629) (lf 35738356162593) (lf 8781695141208057757862) (lf 3375457)) (node (lf 8486285992611741450374) (lf 1679555) (lf 69826438291535) (lf 126453501706256)) (node (lf 8781505959783715618958) (lf 16174948497) (lf 16577781975) (lf 16912449571)))) (node (node (node (node (lf 9592613182895642705925) (lf 548916) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 132504104607919) (lf 12617996332616565440534) (lf 14020088513050138345532)) (node (node (lf 10671546503) (lf 131956428636256) (lf 10671546503) (lf 10671546503)) (lf 68723570810909) (lf 140202699579551) (lf 3244331)) (node (lf 319523) (lf 1153027620096835744) (lf 15638257833) (lf 3285391)) (node (lf 1417379) (lf 14832738501) (lf 13577312605488510992464) (lf 16912449564))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 14832853147) (lf 141304358756543)) (node (node (lf 32437673631771) (lf 16912449643) (lf 32437673631771) (lf 32437673631771)) (lf 34638576148511) (lf 1153045214564941984) (lf 3211583)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 68727060930661) (lf 3539321)) (node (lf 12685025453) (lf 14027448463) (lf 1007733) (lf 131951999451166))) (node (node (node (lf 24740957921293) (lf 138551351017536) (lf 24740957921293) (lf 24740957921293)) (lf 1396149973036613654) (lf 16980386013) (lf 141304224555201)) (node (lf 105014032031887) (lf 140200686117023) (lf 1044961022799544484) (lf 3342667)) (node (lf 88859811120685952352403462) (lf 15637995657) (lf 139104127590605) (lf 86871082516496)) (node (lf 7449468967) (lf 15101206735) (lf 1859763) (lf 14362632278))) (node (node (node (lf 114910844690577) (lf 16912449603) (lf 114910844690577) (lf 114910844690577)) (lf 12550824091) (lf 69825364353055) (lf 3178761)) (node (lf 53328528777233) (lf 1441187619047604256) (lf 1908841) (lf 3514795)) (node (lf 26940786663433) (lf 1794255) (lf 140203907735783) (lf 139647641436176)) (node (lf 62125695688745) (lf 5839151123) (lf 2056315) (lf 11274715176)))) (node (node (node (node (lf 4764917767) (lf 15301640244) (lf 4764917767) (lf 4764917767)) (lf 132504104607917) (lf 999917328870719638) (lf 139104127525053)) (node (node (lf 14429642887) (lf 15301697636) (lf 14429642887) (lf 14429642887)) (lf 139101174472891) (lf 9371950412022486253726) (lf 3457327)) (node (lf 1368227) (lf 680003) (lf 16175145129) (lf 3441009)) (node (lf 1532079) (lf 14832738445) (lf 141303419363565) (lf 92369580261406))) (node (node (node (lf 1188959098322862084) (lf 131953610063926) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 102266796662946) (lf 16846119067) (lf 9445881521099733975230)) (node (node (lf 14631026843) (lf 138554572243056) (lf 14631026843) (lf 14631026843)) (lf 69823216672815) (lf 6913040483) (lf 3440961)) (node (lf 125355601207458) (lf 14430101703) (lf 68727060930605) (lf 3391869)) (node (lf 11611185293) (lf 16040845519) (lf 1007667) (lf 11275624488))) (node (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (lf 1107989974220161174) (lf 1826911) (lf 3162371)) (node (lf 8191075032088930599054) (lf 140200551833775) (lf 13208364209916567371846) (lf 3490135)) (node (lf 100616656707719) (lf 114362498449544) (lf 9298240007368015970476) (lf 9664102416)) (node (lf 11879702695) (lf 123709085573265) (lf 958565) (lf 15302156388))) (node (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723839311931) (lf 123710025195679) (lf 3522845)) (node (lf 12953329823) (lf 106115691323553) (lf 7584161895) (lf 3457381)) (node (lf 10920940892388331913224) (lf 1053962173398220994) (lf 140203907735727) (lf 11274616860)) (node (lf 26941055115281) (lf 14698602707) (lf 8523833435) (lf 13087604776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446953) (lf 1761367) (lf 17114816731)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 35738221977629) (lf 123710025097375) (lf 3309863)) (node (lf 12953329809) (lf 141300197728417) (lf 7047258153) (lf 3457383)) (node (lf 792726454291169416) (lf 5436448781) (lf 9372026984762366017742) (lf 1597468))) (node (node (node (lf 13355786375) (lf 16912449588) (lf 13355786375) (lf 13355786375)) (lf 7084346957107568115856) (lf 794711) (lf 1153060608667254972)) (node (node (lf 118209782145159) (lf 15435915366) (lf 118209782145159) (lf 118209782145159)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3473717)) (node (lf 55528357437477) (lf 1859779) (lf 876643) (lf 3252619)) (node (lf 3288703013) (lf 7449747535) (lf 141303419314353) (lf 13087522846))) (node (node (node (lf 1122439) (lf 117660629778496) (lf 1122439) (lf 1122439)) (lf 1387172460461703204) (lf 68725987057693) (lf 141304359002337)) (node (lf 10478164998020239958042) (lf 106115691405471) (lf 107598678076773038304280644) (lf 3293509)) (node (lf 30239321546759) (lf 15503777927) (lf 110016824868412175078228012) (lf 3359103)) (node (lf 1433647) (lf 62128917192783) (lf 2023651) (lf 12885426211))) (node (node (node (lf 113810124955783) (lf 15436636262) (lf 113810124955783) (lf 113810124955783)) (lf 4228341811) (lf 69825498701903) (lf 3293443)) (node (lf 1318945) (lf 9371806279240076607646) (lf 131407277777063) (lf 3244381)) (node (lf 127005875298439) (lf 647235) (lf 62129856897071) (lf 117657408552976)) (node (lf 16040452263) (lf 123709085556881) (lf 17114783975) (lf 1925283)))) (node (node (node (node (lf 2483101701) (lf 139649252048936) (lf 2483101701) (lf 2483101701)) (lf 106114751783081) (lf 5839052823) (lf 14020088513050675347548)) (node (node (lf 47832447049751) (lf 126458870415456) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311901) (lf 140202699612319) (lf 3522857)) (node (lf 1008911880453079184) (lf 1153027620231151776) (lf 128108608659625) (lf 3309933)) (node (lf 1044931881915941000) (lf 14027432133) (lf 1974385) (lf 15435874332))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 6241869907) (lf 1720444884831944766)) (node (node (lf 1319049) (lf 139653412798566) (lf 1319049) (lf 1319049)) (lf 35738356146207) (lf 123709890896033) (lf 3522871)) (node (lf 55528894341157) (lf 15369609413) (lf 1925347) (lf 3449251)) (node (lf 7315234853) (lf 14027448519) (lf 9445818464107209818288) (lf 126454441230366))) (node (node (node (lf 11342585993) (lf 12885778496) (lf 11342585993) (lf 11342585993)) (lf 1396149973036711974) (lf 139103322218715) (lf 141304358772929)) (node (lf 86441664369572614550798350) (lf 140200686117047) (lf 107598678076773038304034852) (lf 3195211)) (node (lf 56628540137479) (lf 8486466157489704943750) (lf 139104396091597) (lf 3506559)) (node (lf 7449485359) (lf 62128917192721) (lf 2056403) (lf 1335363))) (node (node (node (lf 927837191354318991) (lf 1925315) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685107379) (lf 69825364451359) (lf 3482023)) (node (lf 35736342749201) (lf 11806208975238779502624) (lf 9076843046387410583718) (lf 3408225)) (node (lf 8486322024707295297670) (lf 1794253) (lf 69826438291503) (lf 15771762704)) (node (lf 1450033) (lf 132506252353681) (lf 16577781943) (lf 16912769148)))) (node (node (node (node (lf 1105927) (lf 1597492) (lf 1105927) (lf 1105927)) (lf 132503030849681) (lf 135804653068487) (lf 114852565098911132447113276)) (node (node (lf 12282224791) (lf 138553498501216) (lf 12282224791) (lf 12282224791)) (lf 68723570745373) (lf 140202699514015) (lf 3260715)) (node (lf 417827) (lf 1597507) (lf 16175145189) (lf 3342703)) (node (lf 1532077) (lf 15906480325) (lf 13577312605488510992432) (lf 17046683676))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 14967070931) (lf 140203773386943)) (node (node (lf 50029859676187) (lf 16913358972) (lf 50029859676187) (lf 50029859676187)) (lf 69823216705591) (lf 1153045214564843680) (lf 3277119)) (node (lf 125905692598437) (lf 56630687948871) (lf 62129722662989) (lf 3187075)) (node (lf 11879686285) (lf 14966972615) (lf 958563) (lf 138549069316126))) (node (node (node (lf 42333143965709) (lf 139650862661696) (lf 42333143965709) (lf 42333143965709)) (lf 105015642841239) (lf 139103322218701) (lf 141303419248833)) (node (lf 122606218043535) (lf 105015911309471) (lf 1062975421309026468) (lf 3178833)) (node (lf 100617059377319) (lf 15638077637) (lf 139104127590573) (lf 9663963152)) (node (lf 4228243471) (lf 16174948559) (lf 1728691) (lf 15033172003))) (node (node (node (lf 6493974569610265067656) (lf 16913031292) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 3490067)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 62129454243941) (lf 3375461)) (node (lf 10920940892388331929636) (lf 1925327) (lf 132507192058063) (lf 10603446300)) (node (lf 35737416622097) (lf 12470404365078690807826) (lf 8523849851) (lf 100066832859176)))) (node (node (node (node (lf 4765048839) (lf 15435874356) (lf 4765048839) (lf 4765048839)) (lf 132503030833297) (lf 1108007568553951382) (lf 1153060609606910172)) (node (node (lf 14429905047) (lf 15772450916) (lf 14429905047) (lf 14429905047)) (lf 139101174472877) (lf 1843297) (lf 3211569)) (node (lf 1466531) (lf 811075) (lf 1080992019110461608) (lf 3457393)) (node (lf 1925295) (lf 8707854109071898083468) (lf 132507192107217) (lf 10603626526))) (node (node (node (lf 9731907719) (lf 138550679928886) (lf 9731907719) (lf 9731907719)) (lf 33538661834789) (lf 9224371956933029675162) (lf 9445881521099197104318)) (node (node (lf 14631256219) (lf 139654083887216) (lf 14631256219) (lf 14631256219)) (lf 69823216672799) (lf 15504023779) (lf 3522881)) (node (lf 125355869642914) (lf 15503843527) (lf 68726792429645) (lf 3416479)) (node (lf 15906218149) (lf 14966972559) (lf 811091) (lf 426019))) (node (node (node (lf 113809185431687) (lf 15033983072) (lf 113809185431687) (lf 113809185431687)) (lf 1107986125593821334) (lf 69825498701915) (lf 3187075)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 13208364209916567371814) (lf 3539287)) (node (lf 127005875314855) (lf 1044949476048404616) (lf 9298226494919463764140) (lf 100065222246416)) (node (lf 12819243183) (lf 132505178595473) (lf 958517) (lf 15435874339))) (node (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33539064504349) (lf 123710025162959) (lf 3522847)) (node (lf 15100813471) (lf 141300197744817) (lf 62129454243881) (lf 3539301)) (node (lf 97318121824393) (lf 1679437) (lf 132507191861423) (lf 426012)) (node (lf 62125695672361) (lf 1810643) (lf 8523833403) (lf 117659019165736))))) (node (node (node (node (node (lf 1335431) (lf 15771959336) (lf 1335431) (lf 1335431)) (lf 62125695639569) (lf 5839151127) (lf 17114816699)) (node (node (lf 47830836371475) (lf 138552827412566) (lf 47830836371475) (lf 47830836371475)) (lf 68723839311925) (lf 140202833862815) (lf 3375401)) (node (lf 15100813457) (lf 141300197630113) (lf 7584161833) (lf 3506535)) (node (lf 1044931881915957412) (lf 6241755205) (lf 8855513644349823500462) (lf 14362001436))) (node (node (node (lf 10134610055) (lf 17046683700) (lf 10134610055) (lf 10134610055)) (lf 8855301943827497320616) (lf 23086235734) (lf 2089087)) (node (node (lf 1319063) (lf 15772467302) (lf 1319063) (lf 1319063)) (lf 69823350956091) (lf 141302345490653) (lf 3522869)) (node (lf 29139809902597) (lf 1613893) (lf 1007723) (lf 3375481)) (node (lf 4094042157) (lf 6375989319) (lf 9445818464107210014928) (lf 117658348077086))) (node (node (node (lf 11342520455) (lf 123158187999296) (lf 11342520455) (lf 11342520455)) (lf 11363716799950764785700) (lf 68725718491165) (lf 141304359002305)) (node (lf 10478164998020239958028) (lf 140200686117051) (lf 107598678076773038304280612) (lf 3162439)) (node (lf 56628540153895) (lf 127008023109831) (lf 139104396091621) (lf 3383707)) (node (lf 3288719399) (lf 62128917192781) (lf 2023635) (lf 12886237248))) (node (node (node (lf 113811198828687) (lf 876611) (lf 113811198828687) (lf 113811198828687)) (lf 8254906427) (lf 53332689936415) (lf 3350935)) (node (lf 18144022470673) (lf 1581121) (lf 9076870068535266394310) (lf 3211615)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 69826572574799) (lf 123154966773776)) (node (lf 16040583343) (lf 16175079633) (lf 17114783959) (lf 16107044899)))) (node (node (node (node (lf 4630585349) (lf 12214255668) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 52232641470535) (lf 14020088513050675347516)) (node (node (lf 47832446984199) (lf 15033262176) (lf 47832446984199) (lf 47832446984199)) (lf 33538661785629) (lf 140202699579599) (lf 3162411)) (node (lf 1335331) (lf 9445602264933595480224) (lf 16175145191) (lf 3342701)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 62129856946225) (lf 1925148))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 104576584825608357357961242) (lf 1720444884026638398)) (node (node (lf 10738647176) (lf 16107044971) (lf 10738647176) (lf 10738647176)) (lf 69823350956079) (lf 1153045214564942032) (lf 3391803)) (node (lf 55528894275589) (lf 1876165) (lf 2056427) (lf 3473785)) (node (lf 7315365933) (lf 14966989007) (lf 9445818464106941382832) (lf 10604077086))) (node (node (node (lf 1384585) (lf 15772155968) (lf 1384585) (lf 1384585)) (lf 1396149973036711958) (lf 16980353243) (lf 141304224686305)) (node (lf 88521357582479) (lf 106115691307167) (lf 1062977070778040516) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 14027382981) (lf 139104396091565) (lf 3539327)) (node (lf 4228243495) (lf 12396644407632502292496) (lf 2056371) (lf 1597603))) (node (node (node (lf 927837191354310790) (lf 16107044931) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685107355) (lf 69825364418639) (lf 3547567)) (node (lf 53330676293663) (lf 1441187619047702576) (lf 9076870068535266164902) (lf 3473761)) (node (lf 1384489) (lf 1925325) (lf 110620845065368920025317422) (lf 131951059927056)) (node (lf 35737416622121) (lf 8855446076609906966672) (lf 16577650871) (lf 17046683683)))) (node (node (node (node (lf 2617319431) (lf 14362001460) (lf 2617319431) (lf 2617319431)) (lf 106114751766697) (lf 122609976533143) (lf 14020088509751603462204)) (node (node (lf 14429708439) (lf 139653010145376) (lf 14429708439) (lf 14429708439)) (lf 95509714830349899919622172) (lf 8265145767599913156766) (lf 3309867)) (node (lf 811043) (lf 565315) (lf 132506789388457) (lf 3375473)) (node (lf 1925293) (lf 13758931085) (lf 13577312605488242360368) (lf 10603487262))) (node (node (node (lf 22541129293831) (lf 12214689846) (lf 22541129293831) (lf 22541129293831)) (lf 3691405331) (lf 16846151899) (lf 9445881521099734106334)) (node (node (lf 10404369013426366930962) (lf 17046683755) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823216705567) (lf 1153045214430625952) (lf 3375425)) (node (lf 94569275629730) (lf 56630687883271) (lf 62129722662957) (lf 3219847)) (node (lf 15906250925) (lf 16040714439) (lf 958515) (lf 139648580960286))) (node (node (node (lf 13691388045) (lf 14362001475) (lf 13691388045) (lf 13691388045)) (lf 855784546461073558) (lf 16980353229) (lf 1157564759124345024)) (node (lf 122608365592719) (lf 140200551866551) (lf 1062977070777794724) (lf 3211601)) (node (lf 96218610196615) (lf 14027366537) (lf 130307497500845) (lf 10939924496)) (node (lf 7449600047) (lf 14027448465) (lf 1126035161941164210) (lf 15033720928))) (node (node (node (lf 7674566190327676371080) (lf 17046683715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548349) (lf 123710025195735) (lf 3277079)) (node (lf 53330676293649) (lf 106115691421873) (lf 7047274597) (lf 3391845)) (node (lf 10920940888539839889416) (lf 1794243) (lf 132507192058031) (lf 286748)) (node (lf 62126769446959) (lf 1761491) (lf 8389615707) (lf 105564391079976)))) (node (node (node (node (lf 9597689991) (lf 876596) (lf 9597689991) (lf 9597689991)) (lf 106114751733905) (lf 1108003719927611542) (lf 1153060609606910140)) (node (node (lf 100615985488007) (lf 131956697071716) (lf 100615985488007) (lf 100615985488007)) (lf 105565801365676) (lf 6510338141) (lf 3375413)) (node (lf 1859747) (lf 1614019) (lf 1925227) (lf 3482023)) (node (lf 1532067) (lf 1695823) (lf 132507192107185) (lf 100066161770526))) (node (node (node (lf 92918464454791) (lf 139650191573046) (lf 92918464454791) (lf 92918464454791)) (lf 1387141674136125476) (lf 1810525) (lf 9445881518900173848766)) (node (node (lf 51131384569883) (lf 139654889193596) (lf 51131384569883) (lf 51131384569883)) (lf 69823216607263) (lf 8634112179769926238370) (lf 3547567)) (node (lf 1368103) (lf 13893165191) (lf 68726792429613) (lf 3441021)) (node (lf 12684992653) (lf 16040714383) (lf 811059) (lf 1335348))) (node (node (node (lf 113810124972175) (lf 15301640259) (lf 113810124972175) (lf 113810124972175)) (lf 1107989974220062870) (lf 53332690034719) (lf 3227907)) (node (lf 8191210140627843104910) (lf 140200551768223) (lf 13208337187768711561254) (lf 3211609)) (node (lf 127004935774343) (lf 127556637982856) (lf 1957999) (lf 105562780467216)) (node (lf 16040468655) (lf 15101206733) (lf 8389566565) (lf 15436374118))) (node (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860085) (lf 140202833862871) (lf 3178789)) (node (lf 106113677910161) (lf 141300197744801) (lf 7047274537) (lf 3359079)) (node (lf 128104984289447) (lf 5436448837) (lf 140203773452495) (lf 12214255644)) (node (lf 35737416605713) (lf 1728709) (lf 17114833147) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230607482a905e1 0x230e4228425108d 0x231641784251061 0x95e12b85c904bd) (w 0xaf412fc5f50c59 0xb1c16881a2918f 0x232632684b6858f 0x1c6437bc73d0ded)) (q (w 0x179c24784189197 0x233e3a386a8919b 0x1cea468c469118d 0x1bb637688d38e7a) (w 0x63c15d81410499 0x198433f86930262 0x1432d865f0cba 0x23562b0862a8263))) (q (q (w 0xdec02c805d00f1 0x171c2e6863680f3 0x23662dd824e91af 0x11ec1bd48db8c5a) (w 0x8bc12748dd890a 0x1872470c08d11bf 0x179c20e48e38bfe 0x1d12473c09711cb)) (q (w 0x23ae39c88e98e8e 0x17d423886110c5a 0x23be049800a91db 0x106e20d85c70841) (w 0x1c62210c47d0676 0x23c62c9860d11a6 0x225442981030f69 0x23d607e80ae91e7)))) (q (q (q (w 0xb1616282cf0345 0x136a167c0fb015d 0x1d1c39348f78976 0x191c31048f98e8a) (w 0x1cf435c48fb8bfe 0x23fe39b86cc91fb 0x240608480fb0f51 0xf9c2574903815e)) (q (w 0x241e2ff8620920b 0x1c8633887210b81 0x1a8a484c64d0965 0x13ec2cb46a38e5a) (w 0x240e48188469217 0x240c08480fd0f41 0xd0c0194903815e 0x243e467869e921b))) (q (q (w 0xb7412b4911849a 0x17a416e825a9227 0x245e197835e922b 0x133a48cc547099d) (w 0xd04276491b8a32 0x1bc637986f0923b 0xbb448fc8fd0d41 0xd0420f4921847e)) (q (w 0x2496240841c9247 0x100a493c48b0879 0x17fc30f49298656 0x24b61a1841a9257) (w 0x1ada497c2ab0c59 0x191448349318e8e 0x24d627b888a9267 0x24de3ba82cf0f01))))) (q (q (q (q (w 0x92249cc8cf0d6d 0xbb42db86bb0d46 0x85c0d149219242 0x7540e8824c9277) (w 0x756354824c83a3 0x912354c3e7096d 0x16dc11f493d845e 0x1d1c38b423f8492)) (q (w 0x24fe249841a8493 0x16624a0c5470c49 0x1ba436848cb9196 0x250e0c783670d2e) (w 0x2a4a2c2210615 0x9dc31049478686 0x63c33386989293 0x1a66488893c8ccf))) (q (q (w 0x2446350873d0e51 0x96a34cc22f0d31 0xc40c4494b8bd2 0x253e0ad8256929b) (w 0x239a4a8c5bf0991 0xe341b048e78926 0x6c40d1495386be 0x255e39e86a092ab)) (q (w 0x95a4acc343083d 0xb5c0d1495b82aa 0x24c6498874485af 0x247c17a495d85e6) (w 0x2064084881092bf 0x251e190894692c3 0x258e43d81091089 0x6224b2c2210319)))) (q (q (q (w 0x18924b3c1190236 0x1cb439549698a62 0x17c44b6c6bb12d7 0x24b24b8c2f312df) (w 0x114c259497388ee 0x1d1c37f497581fa 0x1d1e2fd862c8dff 0x25de2e385d504b9)) (q (w 0x24824bcc6010879 0x17a412e4921850a 0x1a5e34b818e92f7 0x24ca4bec43f096d) (w 0x121c25a497f88a6 0x9243a2498181fa 0x1584317890b0493 0x144c0af818a8e8b))) (q (q (w 0x17c4336872e9307 0xedc2c5466d8e3a 0x261e1ca85a6930b 0xed4218839306f5) (w 0xc421c9c4b5096e 0x8642d849898442 0x1e94005498b8a9e 0x25c04d87a58f32)) (q (w 0x216447787a6931b 0x972477c98d0fa6 0x46c08e87c30bde 0x264604c800a931f) (w 0x264e28d82210315 0x264643c8991107d 0x1cfa4cac93905e1 0x1cb439f46a38d46)))))) (q (q (q (q (q (w 0x1a8e3518610932f 0x4a4102895f047d 0x266e22286109333 0xbd24cec91f0485) (w 0x3cc252499f81ca 0x268e1fb841c9343 0x9324d2c8eb0c1d 0x1adc17849a78556)) (q (w 0xaac4ca824c9353 0x23f647e873a932b 0x19bc36e49ab85e2 0x134a36ec6ad0826) (w 0x1a8c12049ad865e 0x1a8e2f08293088a 0x26be1b388ff0e21 0x17fc31b49b18ade))) (q (q (w 0x1a4c392865e9367 0x6f42ad49b5800a 0x18424dbc4cf09a6 0x9024dcc66b0e76) (w 0x154c26749bb845e 0x26fe117824c937b 0x5d236dc6f30db5 0x270e28189c18252)) (q (w 0x26fa4e2c2390345 0x18042eb49c78556 0x272e2fa86109393 0x20ea4e6c1210489) (w 0xbc24e7c8330a66 0x274e12189d1923e 0x16a41d6855106f5 0x169a4eac3210b5e)))) (q (q (q (w 0x15744ebc5af036e 0x181c0d149d98b4e 0x23f647e860e93b7 0x124eec58f0c1d) (w 0x75232fc6610cbe 0x76c18541d58ce2 0x199c38a41e183c2 0x19c61c4860c8cc3)) (q (w 0x46c0b189c504b5 0x1a36337868c93bf 0x68a356c66f0d59 0x19bc35349e182b2) (w 0x1a9e4da818e8cdf 0x63a4dac5310c19 0x16e426246938d26 0x1b3e367836693c7))) (q (q (w 0x1bbc38ec71f0e39 0x279e2aa84d093cb 0x124f4c5bb0c59 0xbd232dc65d0cb6) (w 0x1c7c345465d8d72 0x7b413b83088d17 0x27b6166863893d7 0x9d24edc52f13b5)) (q (w 0xaa412942758472 0x27c62ff863893df 0x19024f9c22f04a1 0x16ec30849f585ba) (w 0x19ac350873b0486 0x1a8615189d28cd7 0x16ec121473b845a 0x27e6024807c93ef))))) (q (q (q (q (w 0x9024fdc2a9137d 0x14cc30649fd93a2 0x14ec148860e93ff 0xd9c47f86e69403) (w 0x23fe14987808dcf 0x16524fcc22313f1 0x90a501c6290492 0xe542684a05921e)) (q (w 0x1a340ba4a0789a6 0x282e158862c9413 0x16fc2634a0d88e2 0x16a2508c245141f) (w 0x18a2509c5af0722 0x2d44a14a158ac2 0x9242cb4a178166 0x1cb43a542498c52))) (q (q (w 0x77c0d982289433 0x1be250dc311061a 0x287e3078a1d932e 0x1062510c47d0831) (w 0x107a511c3fb08ee 0x289e2f78a2587ee 0x972360c7370d81 0x1622514c02f0062)) (q (w 0x15b44a14a2b876e 0x1cb438d4a2d8ad6 0x28c601180ae945f 0x136a519c471118d) (w 0xf7c25b4a358b72 0x1be251cc455146f 0x287426346f98e5a 0x177c29f81250c2a)))) (q (q (q (w 0x2876298861e8c2b 0x12d250cca190e05 0x17d41244a3b88b6 0x208446e879c8493) (w 0x86c16248dd902a 0x1c1251ec30d0626 0x120425a47058e3e 0x185614a8614947f)) (q (w 0x12d24c7c09d131d 0x5aa520c3d908fa 0x96c08d81db0132 0x14cc3074a4384b2) (w 0x18e42728258948b 0x1c7c37d44e5859a 0x291e0ed83108df7 0xb0c164821b0345))) (q (q (w 0x962524c30d0626 0x265c3954a4b82c6 0x1892526c611132f 0xb3412c4a4f88a6) (w 0xb45184a518bd2 0x294e2a3861e9463 0x255252ac61f1169 0x94276495583ba)) (q (w 0x2966172830894af 0x13c252dc5e509d9 0xe4425b4a5d8bd6 0x31c0298a1694bf) (w 0x13a2029c0e7018a 0x11dc20d4a618bca 0xb24523825894c7 0x141c282889e948f))))))) (q (q (q (q (q (q (w 0x299e0b2825c94cb 0x29a641d808d0f65 0xb5a476c2b111d9 0x157c31c42d785b6) (w 0x29b6279836294d7 0x1372537c1e504b1 0x17b45254a718976 0x29ce1a283609497)) (q (w 0x2392395ca2f0e55 0x1b6c2094a2f88fe 0xa8c12b44138e9a 0x16523a6c13f0db7) (w 0x80c3b74a758ac2 0x1afc35e4a77840a 0x29e60ed82568d7b 0x18e253dc4bb09bd))) (q (q (w 0x143c1b04a7d93b6 0x1cb43814a7f87ce 0x1cb6125898e8e07 0x263e14e829b0345) (w 0x2a060c8819b0541 0x77e4c781df13e1 0x139a541c5cf0c71 0x29e41884a85897a)) (q (w 0x157c2784a798592 0x19f635f867c950f 0x29fa4d2c9a504bd 0x17d45064a89868a) (w 0x18ec2bd89da9517 0xa8c31d4a8d8c7e 0x2a2c158895c951f 0x1ed4046883c92bb)))) (q (q (q (w 0x18742e584d49523 0x18f42e1863e9527 0x18fe238825e8c7b 0x4e608c81bb0271) (w 0x8ea0b4c11b02d1 0x14ac2c54a95823a 0x161629585848b17 0x161a1a6c3210699)) (q (w 0xc9425f45878a56 0x59e08d8166897f 0x5aa0b6c11b02d9 0x14ac2c4416b8236) (w 0x156629485588b13 0x15722adc5290ab5 0x46409b455d8a52 0x4ee08c813a826f))) (q (q (w 0x261209ec1190279 0x9cc11d49858a56 0x9ce08c89548477 0x15124aac52b1455) (w 0x14842a145458a42 0x150629085408a87 0x54a0a7c113029d 0x44c0a841538226)) (q (w 0xfd618d83f482a3 0x15c219cc3190671 0xc5c19445718a46 0x15be291856e8653) (w 0x24f2099c1110265 0x11c4c1493d8bba 0x26463f889909307 0x27ba34cc5dd0d31))))) (q (q (q (q (w 0xc7c1c949ef811a 0x277e2f689de8727 0x77a4eac19713a9 0x17a427241df8606) (w 0x13962918a2c8607 0x4c203cc00900f1 0x199400241318222 0x1633180048ccb)) (q (w 0x202009c6690025 0x1a3c0c740818cea 0x19a6348818e8cc7 0x7620c7c695031d) (w 0x1abc13441d98d36 0x19d6365836684d3 0xd9a347c6cd06cd 0x1b4c1b346918da2))) (q (q (w 0xfd636c83f486cf 0x1702217c6e1085d 0x1cf400945c18e46 0x9a639e82688027) (w 0x7622e0c73d0b81 0x1bcc04041d98e3e 0x19ee35f867a8103 0x198a34ac7350d8d)) (q (w 0x1cd433a46638e6a 0x19a639b86688ceb 0x1a0a347c7370d1d 0x1c9436146838e4a) (w 0xfd639283f48d37 0x63a002c7130009 0x1ba4362418f8e26 0x1afe37486c88d5f)))) (q (q (q (w 0x1a42332c6e90cc9 0x21b400546918dd2 0xdc61b8800a8d87 0x2a191c3230015) (w 0x1f2c005431f863e 0x1b1e435800a8d8b 0x2a18ac3150015 0xc9400543218642)) (q (w 0xdae1b5800a864b 0x2a1bbc3770015 0x218400546c98ff6 0x1b36421800a8d97) (w 0x2a368c8750015 0x21c400546d390f2 0x1b8642c800a8db3 0x2a374c82d0015))) (q (q (w 0x217400546f390ca 0x1c7e40a800a8e27 0x2a391c7630015 0x1f3c1bd400b8f0a) (w 0x26004837a8e4b 0x1b0a1bdc7e50e49 0x47c25f46c38fca 0x8ee08e823a897f)) (q (w 0x1b1a362c10f0d89 0x1f3418a46c78fc6 0xc9608f8324862b 0x1b2a364c7bb0d91) (w 0x1f1c36646cb8fb6 0x1b463f686d08d9b 0x1b62369c7f10da5 0x1f4c37046d98fd2)))))) (q (q (q (q (q (w 0x1ba63e186e88dc3 0x1c4a379c7df0de5 0x1efc38f47138fae 0x1c8e3ab87228e3f) (w 0x95a005c7790015 0xbdc0ef472593be 0x1cd60948a1083bf 0x90a39bc0990d99)) (q (w 0x1d5e337873d845e 0xbb23b1c96f05e9 0x1e1615488e11272 0x902266c1290999) (w 0x25c23e5c12912a2 0x11454447cf8562 0xa1414387928ff7 0x8cc11886a6902b))) (q (q (w 0x8fc1218127105b 0x145419783629087 0x1bdc3e5485987ce 0xc7a3e5c5e312ae) (w 0x283c120485d8132 0x1d0c39f866f0df2 0x4a428185330c1e 0x23412746f98bc2)) (q (w 0x177c52248618552 0x21ae027885890cb 0x21b60ae85ed09d9 0x28cc3a786ad049d) (w 0x21c6046822f057a 0x21d62a483e30b4d 0x21e623c84830011 0x15644a8c1c10c41)))) (q (q (q (w 0x219405f860c92e3 0x1d2433e88d30196 0x11c415e8a330e9e 0x4f205fc5330bea) (w 0x260c0c480cb8362 0x23824c1c15f0a26 0x244412149df857a 0x252a508c22f0be2)) (q (w 0x25b41784a2b85ae 0x29161428762945b 0xac4516ca2d0be1 0xf9c28d8360952f) (w 0x14442b985a89533 0x208c2b0881c9537 0xac4154883e953b 0x20ec1178860953f))) (q (q (w 0x25be4b788c09543 0x26442e832106bd 0x208c280881a9547 0x228c28088bc954b) (w 0x20cc280883a954f 0x228428088ba9553 0x13dc28088a89557 0xa1c146877c955b)) (q (w 0x25dc0ad8322955f 0x25c64b8861c9563 0x2ace2ec85db1141 0x2ad624183d9095d) (w 0x2ade2ed85dd1035 0x2ae6201839512e1 0x2aee22988e30bfe 0x1e1205fc5df017d))))) (q (q (q (q (w 0x28144704785850a 0x1b2255ec2a9045e 0x26438f4abf8132 0x1cae39585989583) (w 0x276a561c2851181 0x18e4274854b02b2 0x12f42f285731536 0x57427441598a2e)) (q (w 0x1bec2634ac58ae6 0x1be412085b90d4a 0x14cc09485e30a06 0x77c1688310958f) (w 0x257c12041df931e 0x2b26164831092bf 0x2b1a0efc1df0619 0x18aa37cc6f90b76))) (q (q (w 0x17cc2788ac78abe 0x16e43064acb8b96 0x177c37b88d3098e 0x50c0a486a6959b) (w 0x2b3e2ff863a8d4f 0x164a22ec45d0e8d 0x173420f4ad18a6a 0x2b560a38a7095a7)) (q (w 0x165256bc20505e9 0x151256cc5210a46 0x93a2a2c6910e1a 0x179c5674237846e) (w 0x2b6e21f89688e1b 0x156256ec5311255 0x63c3584adf8732 0xe5c02c42998532)))) (q (q (q (w 0x2b860a384de872f 0x2b8e15e84690c5d 0x2332572c33f06b5 0x115c4944ae78676) (w 0x2bae00486cc95d3 0x1072576c5bb0499 0x243694aef8106 0x191c5674af19172)) (q (w 0x2bd6169830e95e7 0x12ec57bc56109b5 0x2bee15b862c95f3 0x44408b84c70fb1) (w 0x454577825095fb 0x24b2577c3f70226 0x183c459492d8142 0x219257fc5210a4e))) (q (q (w 0x2844ac4b018bea 0x2c0e248841a8143 0x2c1614085f90c21 0x2c1e0e481cd0c55) (w 0x107a584c6471255 0x2bb45834b0b8146 0x2bd2576c1c9038e 0x19d436a4af58c96)) (q (w 0xd0420c43d187a2 0x6a42a14b0d8bd6 0x2c3e32189b28a87 0x268a588c2dd159d) (w 0x131a589c5ef0146 0x190c3864b158a4a 0x2c662df84de962f 0x2c6e089811102ed)))))))) (q (q (q (q (q (q (q (w 0x14f41bf89e30c19 0x6e00d84de963b 0x2c7e0e681c714e1 0x6a590c6fb0e5d) (w 0xdfc194401b8032 0x2c962b985ae9647 0x332593c4bb0989 0x194441d40b7816e)) (q (w 0x2102066c83d1052 0x2ca6439886f0ca2 0x14842a186670e1d 0x149c29186288e1f) (w 0xa9c2fe862c9657 0x2cbe2b9863c965b 0x143c598c34109cd 0x12e42634b338ae6))) (q (q (w 0x2cde298861c966b 0x183a58ac5211629 0xa941784b3993c6 0x72c05b4b3b84f6) (w 0x72e00486ca816f 0xc7a59ec16504c1 0x116c20d4b3f8232 0x2bae4278aea9683)) (q (w 0x2d0604183331681 0x18aa5a1c4650c59 0x15e44d94b458bfa 0x1c16382872e968f) (w 0x13a2483c643120d 0x1b825a4c57702c6 0x107a5a5c8830012 0x2d362f78343014a)))) (q (q (q (w 0xbc25a7c32b06b5 0x28643174b518d7a 0x24ba5aacad516a7 0x233c474824f0b76) (w 0x192c1638a8c96af 0x84c1638a7c96b3 0x100a53ec64b0436 0x3fc1874b5b8b9a)) (q (w 0x2b541d484de96bb 0x2d7e0a384bb09f2 0x29f428785731425 0x2c325b0c64b0ae6) (w 0x1c0426f4b0d87ee 0x2d961a0836096c7 0x157c3184b678a1e 0xaac4d589ca8c63))) (q (q (w 0x2da6301861e9357 0x1c225b5c009167d 0x23f41784b6d8d5a 0x15d419e84ee91fb) (w 0x7560ea868696df 0x2baa5b8c8e904bd 0x68a5b9c48b0922 0x107a5bac21b0426)) (q (w 0x2436c4b778696 0x233c1274b799162 0x27942524b7b8d6e 0xd0420d49e58b32) (w 0x4744e4837a96fb 0x2d5a4e4c3250642 0x7940b34b578556 0xd825bfc4ed09ce))))) (q (q (q (q (w 0xd825c0c04107d6 0x14b425f4b83875e 0x26cc0f38586897f 0x9dc50e470d8e1a) (w 0x2e162fa8628943b 0x276203ac1b100e9 0x115c4714b878af2 0x19842b84b898a9a)) (q (w 0x53412846618296 0xe941d084da829b 0x2e2e24484188743 0x2b12599c5e71665) (w 0xa1c3074ac58a22 0x2e3e27b85f0971b 0x1ea5c8c08f02a1 0xf4c25a4b9380b2))) (q (q (w 0x23c25cbc485172b 0x1d22478c5610bea 0x17d45014b998b82 0x161c31c4a038ac2) (w 0x2e7646988649737 0x1ba05fc08d017d 0x162037c3bd004e 0x1dc03e81b50736)) (q (w 0x2e7e1da834c8737 0x27c25d0c40106b5 0x24c3644ba38bd2 0x2e9e22d862c974b) (w 0x18725d4c64f0c39 0x263c1864bab8a8e 0x2eb604a82cb14f2 0x77e16685e903bd)))) (q (q (q (w 0xa6c4c78b751591 0x17b45334a499492 0x17942b98a7c94cf 0x249604b89249593) (w 0x16c252bc02314ad 0x2a1c3174baf8a92 0x1bb637684a4950f 0x2ec63bd84451015)) (q (w 0x20225d9c09d0839 0x2c225dac8010a02 0x15ec4c7830b0b3e 0x58412b459f93e2) (w 0x17d44dc874882c3 0x26e6222829304be 0x29225dbc64713e1 0x25dc20f4bb98ca2))) (q (q (w 0x943644bbb813a 0x2efe1e68598977b 0x2ba5e0c0450645 0xf407c8bc38126) (w 0x2f1e2b0862e978b 0x13425e4c09b015d 0x79c5374bcb897a 0x16045418a5094df)) (q (w 0xb40b54bcd82c6 0x2f4609f8256979f 0x100a5e9c3f70805 0xf9c2d84bd5865e) (w 0x2f660528a2497af 0x2f6e25d84f5098d 0x1c9a5eec3e70969 0x12f42eb4bdf919e)))))) (q (q (q (q (q (w 0x2f8e14386f897c3 0x104a4eec9dd0c55 0xc640468a8b08e2 0x2c8426244138636) (w 0x176c2808be58be2 0x12c25f3c31d062e 0x3c43c14be987d2 0x2fb62998be697d7)) (q (w 0x17d415587211351 0x12bc072864910ee 0x8bc18e831b0962 0x109442b4bef850e) (w 0x2fce19e84e697e3 0x13225fac5e50afe 0x15cc31b4bf78a0a 0xfdc4734bf98bca))) (q (q (w 0x2fee1e184b091cf 0x2cc25fec0fd0175 0x120c31e4bff8bd6 0x3ec05d4c018af2) (w 0x30162f5841e9807 0xc7418b812917ed 0x1ca42f84bf78bba 0x30262fa85c1180f)) (q (w 0x2fdc605c6f7180d 0x133c0de8136981b 0xcbc608c9ad181f 0x1414431885f097a) (w 0x304e3fc84f309fe 0x204a491c5eb1245 0x2fb44374c158bba 0x125431e4c178caa)))) (q (q (q (w 0x187a60dc5791833 0x30762aa85ff053a 0x1c82504ca090df9 0x307e18e831b0be6) (w 0x107a610c66f0df9 0x1a7c1214c238676 0x2dee5bd82f0984b 0x24ba613c20305e5)) (q (w 0x1b74470492f8bea 0x1e8c42b82a9011a 0xc6c18c848708fe 0x2e644974c2988b6) (w 0x116c61488770bea 0x1784117831d0636 0x2a3e2f98a8e9857 0x106250cca1909b5))) (q (q (w 0xbc20e4c2d87ee 0xd2420d4c2f8832 0xaa407782f28693 0x30ce04d89589863) (w 0x1622305c60b0989 0x151c2684c358776 0x30e6016841e986f 0x12ba61dc345122d)) (q (w 0x38261ec3c308b6 0x133a5fecbfd0126 0x17841214c3f865e 0x310e5578c41845e) (w 0x90a622c0430315 0x12440044c47850a 0x312e1fb8ae89893 0x10ee301843b0179))))) (q (q (q (q (w 0x106c21c8c490175 0x312604d83431896 0x2ba626c2930485 0x11420d84391806) (w 0x204a627c09b0686 0x24bc3a485c1045e 0x179c2ec88770bea 0x106c20f887308b6)) (q (w 0xc6c43483431892 0x21041fb809b063a 0x2fc44158315189e 0x9bc0e0829e9893) (w 0x114c21d86210c3a 0xd141af4c4f85ce 0x217c61d886298a3 0x2844279850109f6))) (q (q (w 0x30540228813050a 0xc54627864f10de 0x312442d87831056 0x10e408184b2982b) (w 0x188413780bd0172 0x114c60a88410ca6 0x10ee21d8c4910b6 0xd1425e815f14b5)) (q (w 0x17c438284da94b7 0x23542d985f08e0b 0x4242594c158556 0x26c4b94c3b8ca6) (w 0x12c41f38656989f 0x104c3d180fd0966 0x10e443982e70c4e 0xa343c144138866)))) (q (q (q (w 0x1d845f5820905ea 0x12c432483e910de 0x10e621984390966 0x1e0c460893910c1) (w 0x10e25f5c0fd0f46 0x8bc1438beb133a 0x176420988771026 0x104e627885710e6)) (q (w 0x204a21cc4811259 0x254c004499d9856 0x13cc5fe802b00ca 0x2f45578a1104e2) (w 0x176443488130176 0x104c439899d008a 0xc54624885b0876 0x9bc18640bb9056))) (q (q (w 0x24c12780b90546 0x21dc32680af0106 0x1a7c46787210bea 0x1e0c11782930486) (w 0x176418e831b1026 0xd6a05cc0450212 0x2102209c3df065a 0x10ec43980bb0172)) (q (w 0x20ac18a8c4910b6 0x2ee1fb8bd48173 0x1bfc21dc7270be1 0x10844b98008933b) (w 0x2ff61fb892292e7 0x2da2615c0090629 0x21a46154b698a8e 0x31260278a989857))))))) (q (q (q (q (q (q (w 0x25ca1a4c09b0691 0x11404d83430826 0x25ce24284b08827 0x10f2627c2ab05dd) (w 0x1fe2629c4790c0a 0xec431e4c558a36 0x17745084c57875e 0x1e0c62dc29318b3)) (q (w 0xd6262ec45310e6 0x13ec431832f067a 0x2fb442f8c5d09e6 0x112c615845310e6) (w 0x21ac3fc4c5d88a2 0x218c27b84ff10be 0x13c3fc486b867a 0xd84197885f0a0a))) (q (q (w 0x112c615886b06b2 0x3022435c4f308a2 0x2102604c31d0636 0x260408487a312de) (w 0x21dc3248483096a 0x3174437886b1812 0x21cc61587830526 0x8bc229844b08a2)) (q (w 0xf4c615486b8bba 0x21ae435838f0896 0xcec62ec04f06c1 0x25bc42b84f31826) (w 0x21043d1828517d6 0x8bc08480fd0f06 0xf4c25888130bba 0x277a609c81310d6)))) (q (q (q (w 0x215c36ec08d0dba 0x120c23e87a310ee 0xc64609845b090a 0x1b72609c8130636) (w 0x23d236ec31b0632 0x317e18a80450126 0x30ac3268109146d 0x21dc61484791082)) (q (w 0x21ac62f87a30dba 0x116c4158c131026 0x17d45cc88c68dbb 0x21ca614c31d0636) (w 0x21dc6158c291896 0x120423f84770f46 0x8bc22d86dd10ae 0x20ac60988130bba))) (q (q (w 0x100c2e6861c8dbb 0x25e2614c38d0722 0x1e0a4bccc2b07f2 0x1c8434f82430526) (w 0xc6c1fc843d0be6 0x210262fc5dd063a 0xf8c5f784af182e 0x2fbe2ee8bed10de)) (q (w 0xf7c0228a6d1421 0x24a419187830526 0x30ac5f7885f0662 0x304c36e87cd18be) (w 0x204c11785dd10d6 0x2faa5f7c0b91056 0x12c43c18841050a 0x21ac11783df1876))))) (q (q (q (q (w 0x2fac625885697d7 0x1b745f7887312f2 0x204c43580b91826 0x1141a646dd9056) (w 0x25e607e849a90d7 0x2fae22883f71251 0x8bc5f7c2ab049d 0x305e1c78c289827)) (q (w 0x16ba62fc2870481 0xec42d44c6187aa 0xcbc1ac4c638b62 0xcec1ea851518cb) (w 0x31a62be85a898cf 0xd6a635c0f505e1 0x26c20d8045075e 0xcec200837118db))) (q (q (w 0x31c604d831498df 0x30ac2128c6f10ad 0x216c3e6844f08ae 0x13cc1af4c6f8dba) (w 0xa4c02283431422 0x100440983150f06 0x31bc43985d91056 0x1b7442d842510ae)) (q (w 0x136c096866098df 0x1bfc26485f914f6 0x1ca439386f70b82 0xc6427b85f11812) (w 0x219c3e4831b06ca 0x2fb42ec831d062e 0x2b9a1b2c82b045e 0x256418a466187ee)))) (q (q (q (w 0x217a3e4c3f718e2 0x100c431832f06ca 0x31bc1fb87c90bd6 0x216c5f888731026) (w 0x109442d43658dba 0x13dc26247c98dba 0x632433c31d062e 0x21bc0278b670b46)) (q (w 0x218c09084f30a02 0x219c26584c50ff2 0xc7418b86f717ee 0x14c42ed87c910ae) (w 0x248c04182508b47 0x13bc1fd8867827e 0x2d9c1ea859d1856 0x21bc2a6804f0682))) (q (q (w 0x13143fc84f30a02 0xd9418e831717ee 0x14c4415822f0bb6 0x215c2f585a30d56) (w 0x17444334bf78f92 0x13cc1a084e709de 0x215c2f5882b045e 0x1aac2ed85f10f92)) (q (w 0x249c3d148678e52 0x21dc6158ae307f6 0x219c2af85730aea 0x1b7442d80b90a9a) (w 0x1d243e4885718de 0x2fdc37a8c1f0b46 0x20ac2ed8365045e 0x2e45c788628173)))))) (q (q (q (q (q (w 0x168c3948be710de 0x238a05cc5db0a62 0x168e1b28c6f0c86 0x307c14280f51351) (w 0x1b7442d86230f06 0x20ac117836518de 0x2e42d188770556 0x274a433c82b0bb6)) (q (w 0x219c13b878301ea 0x8bc36e885b0556 0x2e42d188771056 0x307c61245a38bb6) (w 0x2ca431282770c3a 0x1824637858d0b46 0x20ac11785db06ca 0x9dc50845a38172))) (q (q (w 0x307c63786231056 0xd9411785f10e4e 0x168c43785011056 0x217c40985db0172) (w 0x215c63780ba8173 0xc5205cc0b90f92 0xd0c18a4365969a 0x11418a45a386be)) (q (w 0xfec20e45a38b46 0x17bc04e89a28dbb 0x20ae2e88c108f93 0x2fc2433c3e706c5) (w 0xc522d1c85b0b46 0x26a605789278132 0x2f540538ab11055 0xd8a508c0b90f9a)))) (q (q (q (w 0x12b650884ad015a 0x284604c8045015d 0x2e42d184ad062a 0xd961fb8364895b) (w 0xa1417745a38172 0xb344208783040a 0x158412b88770546 0x1bfc26f84db027e)) (q (w 0x17c439987270d7a 0x2e418e83190bba 0x249c43187f91026 0x142c28c84f30172) (w 0x12b6256851510de 0x1872594c2a305dd 0x2e3e2ff85470c86 0x168e21285a310ad))) (q (q (w 0x1fe25f3c2cd04ad 0x13dc282886302ba 0x13c1b14bf18172 0x21bc3fc83e717ef) (w 0x12b442f85010a0a 0x1fe2604c5a310b6 0x217c2ed804f181a 0x26a405c4c0d895a)) (q (w 0x216c60688669353 0x2fb44378c090b46 0x28ba608c4ad10be 0x175412d4a2f87ee) (w 0x80c62a886e983f 0x1d843c18a4517da 0x39408481071082 0x168c42d8c0d1352))))) (q (q (q (q (w 0x13cc256885f0bb6 0x13cc60447619822 0x2fb61428a969353 0x39408488410f06) (w 0x217c2ed85a310b6 0x26a46064c09895a 0x30462298402981b 0x114c612c64511c5)) (q (w 0x1e8c60488771857 0x131429880af11ea 0x30342f887290dee 0x168c42d831d062e) (w 0x21cc256885f0bb6 0x2e449389a90ec2 0x168e0ae825c895b 0x2eea256c4ad1025))) (q (q (w 0x1d862f78023004a 0x1cee12e873b04ad 0x1fe443187cb16c5 0x4fc0ad816517e2) (w 0x2e418e83170632 0x218c27b8a96862f 0x2e42f485ed10ee 0x1e0c14283170e76)) (q (w 0x39408487a31082 0x17740228a1111ea 0x2e442e832f10be 0x204c18a84ad0f9a) (w 0x10941b28856862f 0x2e605c831710b6 0x2ba18bc5ef1345 0x11fc31b4365809e)))) (q (q (q (w 0x1cee2418b46895b 0x1e0e18e831915ed 0x4da3d1c68302a5 0x17a44fa41bb8376) (w 0xda41ec8b869083 0xd2c191485f8c92 0x218e2f5841b083a 0x962439c20d1275)) (q (w 0xedc43549278bda 0x139a435c35906c6 0x6e409b493b8bca 0x137c0e9814e9353) (w 0x3bc3a949f589b6 0x16dc12740f781ee 0x2f613880bc95ef 0x9c61e983df0011))) (q (q (w 0x68a5a3c2d71745 0x188430e81c104d6 0x20b6416824296c7 0x2e1e2f383fb1715) (w 0x266a05ec0bd01b5 0x2e2e2fa899b8526 0x24a25d1c09d0835 0xefc2c3492988a2)) (q (w 0x173c52341e983d2 0x44408a8c5e877f 0x178414389d1148f 0x178452349d18f7a) (w 0x2eee0518796948f 0x1b125f8c09d083d 0x158426e4c09808a 0xa340748a2c981b))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c39785f098ab 0x31be07482f098bf 0x1fba638c3e70b55 0x10fc4da4c738bea) (w 0x31d6083807c936b 0xccc1a08a7b0fb9 0x21e43624c778226 0x31ee3b080ae98f3)) (q (w 0x25d263ecbdf0be1 0x243624975890e 0x320607d830c98ff 0x320e2b985e513e1) (w 0x321608a8113134d 0x321e29882770c45 0x1372598c4bd1661 0x124463f4b5396a6))) (q (q (w 0x3032644c7e10916 0x22606c1170226 0x2c8457e4c8b8776 0xa4c3bb4b218be2) (w 0x44408a8c8d848e 0x255c647c7bd0bc2 0x324e16689889923 0x3182523ca470f79)) (q (w 0x56c3624c618af2 0x17c264ac2cd04ae 0x10943ea4c978a0e 0x133c2a581369933) (w 0x1f6425e832f135a 0x1ee427f85050fba 0x260c3624c9b89e6 0x21643ec84f70fba)))) (q (q (q (w 0x10943ea8c9b009e 0x1ca43de85e10be2 0xe441b14c9b9922 0x12f402789b7099e) (w 0x1ee43ec87dd065e 0x325c279850109f6 0x178430487e10be2 0x1f9c64887290f7a)) (q (w 0x25a264dcc9b193b 0xa143bb496984ee 0x1bc43834c9f8482 0x328633782448e0f) (w 0x1fbc21289750fa9 0x1ef464d87eb138e 0x44c128808d0f2e 0x11ec63f4975822a))) (q (q (w 0x12dc2598c29090a 0x263a651c7e108a6 0x328c64c4ca58af6 0x1fac4ba87c501f6) (w 0x94404687971936 0x32624bac1150226 0x329e64d87eb0ca6 0x271c3f786451931)) (q (w 0x44c4ba8ca70f8a 0x25d63de8c9b0fd6 0x25d435589571279 0x12da4bac7bd0222) (w 0x42461d8ca7875e 0xa141ca87c50012 0x180436287771822 0x9dc52786210b9a))))) (q (q (q (q (w 0x32a622987bd0fc2 0xfe43008bd512e1 0x292461483af0936 0x30ec5d684b703be) (w 0x114c3f0810f0212 0x292615882f083bf 0x1f9a5d6c7e118f1 0x15343ec8afd0a02)) (q (w 0xb5c5678bad0aa6 0x24cc47185310382 0x17743f0810f0bd2 0x328a5d6c4530f7a) (w 0xfa43aa4c2981fa 0x292407280ed096e 0x2eb43f78c290f2e 0x1bec35c81df0f8a))) (q (q (w 0x32a412086a512ae 0x45421287d508a6 0x326c3f584050222 0x25d43e087bd0bba) (w 0x2eb650886c483bf 0x1d54142820912bd 0x2eb407281070eee 0x194c32787c50fce)) (q (w 0x326c3f58111022a 0x25d43e087bd0bba 0x2eda0efcc9903be 0x1b124afc5e9059a) (w 0x884288815d188a 0x2eb6351877692eb 0x2bbe57784930f2d 0x31fa614c1050625)))) (q (q (q (w 0xfec6454c798fc2 0x295c491841b12a6 0xd0427386c50136 0x1f443f085eb097a) (w 0x1bfc6064c7f83be 0x17c45c387270fde 0xd844a983af0012 0x26c1a180450836)) (q (w 0x17740ef87d10fc2 0x31fc3ee84fb0f7a 0x17744ce8c0c9917 0x1b12606c4fb0f7a) (w 0x1a3458d4c8b9916 0xd402787330f72 0x123c63c89530be2 0x31dc2af8b871366))) (q (q (w 0x1ef42ee811314e2 0x179c64587d90a02 0x77c3e88c0d0fde 0x2bf413b8adc9637) (w 0x1c0433786f70482 0x30343f78b1b0e12 0x1ef42ee8111022a 0x2b7664587d90a02)) (q (w 0xd402781770f71 0x1f0257ec1110226 0x44c041809d04a2 0x2c6e0ef87d1022a) (w 0x106c1fd83af18f1 0xd844a98b1b1246 0xd04356868d15fa 0xd7a57ec1df0fa2)))))) (q (q (q (q (q (w 0x1bf426483271812 0x2b743ee834115fa 0x44464587d90a02 0x17740ef87d1022e) (w 0x162a56ec7e70f7a 0x2bf62d485b10762 0xb2416181a30a9e 0x263a604c7e1021e)) (q (w 0x3024185825702aa 0x1f840878221192a 0x17c465087329813 0x30243dc84ff18ef) (w 0x177408881150fba 0x1f62604cadd0f7a 0x17c463fc50518fe 0x322e12289570e52))) (q (q (w 0x45460489750f72 0x2b743de85dd0222 0x3ec15e879692eb 0x4546454c098fde) (w 0x322e3de85dd0222 0xa8c6418c090621 0x322c3dc82210d32 0x2b743de81110226)) (q (w 0x167a604c9750f82 0x1e5c15e87ef0bce 0x1a64151831101f6 0x1f8408781130442) (w 0x77c3e887bd0222 0x167e4ba87c115ba 0x1774088811518ed 0x1ee427f89758f7a)))) (q (q (q (w 0x167e60487dd0b3e 0x17740888115193d 0xa146354c098f7a 0x28fa63bc7bd0eee) (w 0x3a43aa879707da 0xa1417880e501e2 0x1d560ef87d10f7a 0x1ae463b87d50eee)) (q (w 0x167c3e28c0912ae 0x115c30e4c7795ba 0x123c2448c790a9a 0x322e0ef87d10bfe) (w 0x255c0f680f50cb9 0xe3c12085b10eee 0x45430f861d04ee 0x15343de85dd0222))) (q (q (w 0x19742e7825a8cbb 0x120464485ef0faa 0xac415587970f82 0x77c3e88c8b0fde) (w 0x1f1463b82a315ba 0xc5c3e0465d8b3e 0x197458b87ef0556 0x167c3e28c770546)) (q (w 0xc5e56e81df0fa2 0xc5c2cfc09b0d89 0x2c8218bc1df0fa2 0x1f4232ec7bd0bba) (w 0x2c6c3bbc1df17fa 0x1f442cf877695bb 0x123c63c459f83be 0x24ac31b83990912))))) (q (q (q (q (w 0x137413b855f0c42 0x1c9c33786ff0482 0x44408a81130e66 0x13cc3de85dd022e) (w 0x77c3e885e7062e 0x1ef42ee85f10bfe 0x30343f7831709e6 0x167e3f3859f0fba)) (q (w 0x1dde08383ed0969 0x1c2c1d486950671 0xe242a184df09ba 0x19743ee81750992) (w 0x145428787b90fb2 0x1a3437b86ff0a36 0x17c439987290e4e 0x45c08880010226))) (q (q (w 0x13cc3de85dd03be 0x1fac2cf858d062e 0x157c0f685a88003 0x13cc298862905ea) (w 0x17c4307849f0946 0xa1c2ee85f51396 0x1ae434f88e90f7a 0x19bc3a189570e52)) (q (w 0x284a18bc001148e 0xbd4279855f03da 0xccc07784df09c6 0x1e5c3ee848918f2) (w 0x2b744d18ae7083e 0x179c58d88e707ee 0x45c08983170fde 0x1ef414381df0fa2)))) (q (q (q (w 0x1ae434f86ff119e 0xc5e0008a4712ae 0x10fc4e88a8f0c21 0x11fc5ee84af01ca) (w 0x17740ef87d10bce 0x19bc3a187bd050e 0x1f541f38001148e 0x10fc05d43a9862e)) (q (w 0x1f641d487ef1396 0x77c3e885f109ee 0x1ca43de82870bba 0x291c337874312ae) (w 0x2eec5fe449f8002 0x1b9422487550562 0x1f041c5842d07ea 0x32144e5860f0e42))) (q (q (w 0x45c00181150bea 0xa1c2ee81df0fa2 0x1ae434f88cf0f7a 0x291c337874312ae) (w 0x1f7418b87d50002 0xea43f74003893e 0x4545d640038006 0x323218bc7bd0222)) (q (w 0xccc27187090cde 0x4540898b1b083e 0x77c3e881170222 0x284a1d4c7bd0bba) (w 0x137c2af84f314fa 0x122419983a918f2 0x179c57388e5083e 0x45c3f0810f0226))))))) (q (q (q (q (q (q (w 0x1f441fb80030f8a 0x1f7458d870103be 0x464886ab15ba 0x45e000831718e6) (w 0xc5e228844b18f1 0x12dc23b83e318f1 0x77c3e88a410966 0x77c3e88a41062e)) (q (w 0x1f5408481170faa 0xe00187c5022e 0x327208bc3990ab5 0x1062000c0010006) (w 0x274611400388fe 0xbfe17f8256862f 0x940ad83a9815e 0xfdc04e841f0d8a))) (q (q (w 0x40ef87d10bde 0x13c58d82ce87eb 0x1a7c15e88cf0f2e 0x444089893d0d32) (w 0xfd63de83f50f82 0x2c6c3558957193d 0x1ef42ee8111022a 0x77c5a687d0885b)) (q (w 0x233c4d387c10d8a 0x4442ee82450d3e 0xfd43e28113022a 0x1f042168ab10f7a) (w 0x91434f88cf134e 0x45408983f50f8a 0x1ef42ee8111021e 0x77c1fb87d08223)))) (q (q (q (w 0x31e40ad836a87eb 0x18cc244848f04ae 0x43c1fa809d11ca 0x1fbc00081df0fa2) (w 0x30243e2410f8222 0x4443f780010c8e 0x233c4fd8aee87eb 0x191c3e283f50d3e)) (q (w 0x1fbc2f380010226 0x1ef40ef87d10222 0x1b12000c10f0f82 0x944041841f0686) (w 0x454089869f119e 0x1f0408887ef0bce 0x77c3e883f7021e 0x600087eb191e))) (q (q (w 0x13cc27f8c7f0fb9 0x64ba80010f72 0x3072037c0d500dd 0x190c64140d58c8e) (w 0x4463248ab4821f 0x29c2089c4f714f5 0x1794562411589ee 0xfd62f78bd883bf)) (q (w 0x1332216c4f515f1 0x3a43c2449f8bc6 0x13361ba885e8947 0x2aea271c5e11715) (w 0x14842a245438c8a 0x167e2f28b608a8b 0x2f3232ec5e70e19 0x13ec60a46958bda))))) (q (q (q (q (w 0x1b962ee8a448d8b 0x2b2a386c5e30e69 0x177c59c47358b86 0x1e1627c8b548eab) (w 0x13ba3cbc5df1639 0x2b52275c4eb0b8a 0x11c4c144ef89f2 0x167e1b7859e8f73)) (q (w 0x1e5a16dc2db0d29 0x17844dc46958702 0x13fc28288988f2f 0x4a42f184c88f7b) (w 0x8bc65047c18976 0x75c0ea81748f8b 0x13bc0a384f9163e 0x1a244ab824483ab))) (q (q (w 0x1f46094822f0bc6 0x131c00783890651 0x5dc3e286fd0992 0x178c34b86af0fa2) (w 0x75425d814709f2 0x13bc2918129045e 0x1a6c194400f8002 0x4bc12241d58d9e)) (q (w 0x1a6e32289b28653 0x1abe2a7821d0b61 0x178c1228c210991 0x1f562f48b108fa3) (w 0x20c444684ef0ffd 0x72e44e81ca89df 0x1f662ff85e90bad 0x1f76021815b0311)))) (q (q (q (w 0x20323f0c09b0da5 0x118c44447e78a0a 0x11843db446388d2 0x62a230c4630f4e) (w 0x243914463809e 0x329c25947eb8eda 0x217e16582568fdf 0x25d60e381d30b2d)) (q (w 0x106a4c1c6f70e19 0x106a4dcc02d0062 0x17c24e8c021004a 0x291e4638a4591f2) (w 0x131c1c485371285 0x288a53dc0010992 0x18a2511c5eb0682 0x250a53ec5fb08d6))) (q (q (w 0x2a3e000846b08de 0x1d0c55ac6bd05dd 0x2b1632287d49577 0x14a50bc001142d) (w 0x427240538002 0x210e000884289cb 0x196a353c0010d4d 0x4002465b8002)) (q (w 0x197e000865e800b 0x1a5a332c0010cc9 0x433346978002 0x1a4e00086928ccf) (w 0x19a2331c0010cc5 0x40c746698002 0x250e0008942831f 0x1c3a14cc0010531)))))) (q (q (q (q (q (w 0x4416470f8002 0x20b621884968003 0x2b2e021815b0315 0x16cc4f480ef13a5) (w 0x2b5615884690c5a 0x1a16332868502a1 0x2b7641984f71069 0x2cc2577c4310931)) (q (w 0x14342744af98a16 0x1ff2286c4bd02ba 0x632588c87d0252 0x2d443a74b1b809e) (w 0x3bc1588ad5163b 0x6f40d885aa95ab 0x158427a8b529643 0x196c3394b318976))) (q (q (w 0x1a5c33c80b68cb7 0x53a05bc6650cbe 0x1c4a339c6930d06 0x91233cc8910012) (w 0x32945db4b398252 0x2d4e1c7835a96a3 0x13a25aac5cf0c39 0x17262e985c90a26)) (q (w 0x24324f0c11b13c1 0x2d8604d89b913a2 0x171c5c5c09d04b5 0x1b8c2244bad8baa) (w 0xe8c2c94bbb8cea 0x1c9c47485670c52 0xa7a5e6c72f0e3a 0x13b25ecc1910336)))) (q (q (q (w 0x30262f5815f0696 0x2712606c1cd0add 0x271612b8a2b02aa 0xaa412789391181) (w 0x168e2f685a29273 0x28ae4588221100d 0x169a60ac5010a0a 0x3076294852b07ce)) (q (w 0x31ce294852f0c3d 0x30fa286c5ed0a19 0x14b42948c778a16 0x31fe0418bfc98f3) (w 0x17c439986ad049e 0x2c32641c5dd045e 0xdd416682cb0932 0x320c41c4c8586f2))) (q (q (w 0xa8c2128b4b190a 0xde41b783750cf2 0x3216149878e9907 0x1d2421f88d30c22) (w 0x126c2fa863f0966 0xb3416588b90f62 0x220c151837906ea 0x20e46428c589913)) (q (w 0x32262ee84051912 0x2ff2645c1a11529 0xfdc2eb8c8b04aa 0x14bc6448b4b0bd6) (w 0x14b41bc837506de 0x31cc45a82fb1906 0x227212ac2fd05ee 0x95612a8c1518f2))))) (q (q (q (q (w 0x139a60ac63f0f61 0x14b429584e90062 0x95612a88209907 0x90c6398c851169) (w 0x51c12686ab12ae 0x20e2644c5dd045e 0x32261518c891422 0x8bc645cc7d049d)) (q (w 0x13ec04180991072 0x88402188b1015e 0xbec1518c89100e 0x95445382f705fa) (w 0x95636188210bba 0x26fa17ec0990d85 0x13fc5154c89828e 0x17d446a4a2b89f6))) (q (q (w 0x323e4b585f0991b 0x30fe2968529187d 0x17c2648c5dd1041 0x32562fa8a4d949a) (w 0x20e264ccc5f02f5 0x26c3614c9b948e 0x135264fc0af193b 0xbf412b4ca1865e)) (q (w 0x329664885f09947 0x329e29685291941 0x4da654c45311c5 0x32ae44e8ca7032e) (w 0x1da656c53b1285 0xd8c1a6802b072e 0x4141f4804b06c2 0x6740cb82290a3a)))) (q (q (q (w 0xa4c3ab439786ea 0xccc08987091042 0x1b0a384c1470bb6 0x10041ad8caf808a) (w 0x1e3c22988b50e12 0xe5c1f381090d52 0x220c41c84251122 0x136431c85e70bd2)) (q (w 0x14ac12a88070982 0x327a1cbccab0a5e 0x19e42128b4b0096 0x192c183864d0452) (w 0xdbc0ce8197072e 0x326a1cbc37906ea 0x126445a84690f92 0xc0407d8c730f62))) (q (q (w 0x12741bc8375060e 0x32bc64f43079172 0x32ac27c85db060e 0xde45a58807072e) (w 0x2082183c36f06ea 0x1c2627c817b0252 0x31ce01a8109193d 0x22446398c5f0e11)) (q (w 0x201c27c81ed060e 0xdbc1ba83791696 0x3a183ccab0bb6 0x322412082b5035e) (w 0x1bfc4678957045e 0x1a2437b84c70d0e 0x1a1e27c84bb0252 0x1a2612c8bcf04b5)))))))) (q (q (q (q (q (q (q (w 0x328a384ca09098d 0x22440848a1102d6 0x136412a819d084a 0x1a1c0ba4307860e) (w 0x4a41838839028e 0x13e40f688210bc6 0xe5c45c88071956 0xe5e2298890860f)) (q (w 0x20e4343c27718b1 0x191c5db85e90c3e 0x14ac12a8a2b0a52 0xa841864a098a5e) (w 0xf34448864d0212 0x17c4397871d0b32 0x7b450488b50a66 0x87c3f581a1032e))) (q (q (w 0x22c41b7837906ea 0x176c51583070442 0x30fa12ac82104aa 0xc1c504c89d0a32) (w 0xf341cb425584aa 0x17c4397871d1216 0x14bc0f68c910c3a 0xdd410f87eb0a52)) (q (w 0x22d42b0836f06f2 0xc1c11088b11456 0x32921cbc2551172 0xf34485871b12d6) (w 0x28ac1cb86530cf2 0xdd410f87eb03da 0x22e42b0836f06f2 0xc1c11088b104aa)))) (q (q (q (w 0x30fc44e4397916a 0x29d42998a088e37 0x28ac2f8872f0e3a 0x22c412a88b90bb2) (w 0xe5c0f683070442 0xc1e2f2863884ab 0x18721cbc5f50c19 0x13423f5c5290a5e)) (q (w 0x17945db490b826e 0x2ede3f283209457 0x9544538bcf868a 0x8a41f4807698bf) (w 0x2bc01387b900b2 0x109444881091512 0xdbc0ce8197008a 0x1b0c12a88a718f2))) (q (q (w 0x31ce016816686df 0x139c20f817f013a 0x220c2f583f709e2 0x14b40ce852b06de) (w 0x95662f8255114e 0x65c2878513044d 0x1f3a1b7c255033a 0x320c5db4c5f81d2)) (q (w 0x14b4295836f09ce 0x1fec5db836098f3 0x89411383e90096 0x224412a819d032e) (w 0x17ac441836f084a 0xfa41154bb798f2 0x13c5e78a7f06c2 0x1094448836f176e))))) (q (q (q (q (w 0x65c63c85eb1106 0x9321b7c255033a 0x1c9c35688e913d2 0xa143c7424d8e66) (w 0x30425e7c821176f 0x25447a4c7987ee 0x95a64dc04f1907 0x1341b14c9f812a)) (q (w 0x14bc23f86409947 0x10441294ca58a56 0x6ac0d784c68823 0x30fc09e8188835f) (w 0x1c6a655c197009e 0x179c2564caf89ee 0x1faa256c52b0a5e 0x28c12b47eb88a6))) (q (q (w 0x247e48f82ee9963 0x1a9a659c04b06c1 0x269a65ac2310466 0x1ccc35681471632) (w 0x1ec258cc7270dfe 0x1f24492845b1416 0xc7a505c3f70bde 0x1b0a65bc3591702)) (q (w 0xfb43f28cb70686 0x6740cb8227044a 0x1f9612a8cab1122 0xdbc1ba834d1965) (w 0x22743e088209967 0x1044338327187e 0x1ca437b87e51966 0x193c45a85d90be2)))) (q (q (q (w 0x14ac44883ed0b4e 0x65c11382250a52 0x32ac40384ff033a 0x1f9612a836f114e) (w 0x2082659c4251105 0x213c0f680f50dca 0x13fc65bc78f04aa 0x1f941b788a7100e)) (q (w 0x176c38d47e59956 0xee32d803a8e37 0x32da32dc5db0be1 0x2c8a655c7e509e6) (w 0xe841e786d70d82 0x13142cc801106fe 0x1bdc37f871d098e 0x7b439487270e5e))) (q (q (w 0x14cc1b788a70976 0x13cc28c889d0be2 0x1c645a85d900e2 0x89a360c4870c81) (w 0x1914458822b00e2 0x9540ce81970b4a 0x2c8e65588910fca 0x1ec265bc5190fc9)) (q (w 0x17a424388390552 0x14bc15186390c7a 0x14541134cb98a56 0x9540ce8197196e) (w 0xa3455a4cb78fca 0x22d42f8878f0e66 0x13cc0f685291952 0x176c12a884f1972)))))) (q (q (q (q (q (w 0x2c8c3f28ca9913a 0x2c8e65b8cab1122 0xaac3d88cb11071 0x106a655c2a30562) (w 0x176c44e4cb1812e 0x295265bc5f10a2a 0x14a42978277050e 0x2f3e5e7884e94ab)) (q (w 0x1af465582ef04aa 0x95442781ed0e66 0x13cc2f88b231172 0xbba648cc910fca) (w 0x2543d88bb70562 0x17c439986bd03da 0x213c3f284f30bba 0x32ae59188b904aa))) (q (q (w 0x32ac52a86db05dd 0x1ccc35e81ed0b4a 0x13cc41085dd0be2 0x1b6e12a884f0fca) (w 0x95c17180f9015d 0x9540d0819d1956 0x89c3f281831646 0x65c41086db0456)) (q (w 0x188a07cc255033a 0x22440388453053e 0x22c41158227084a 0x6840ce852f032e) (w 0x324444187e50a52 0x146c3f2407184aa 0x1ab4208418380e2 0xaac3998b19049a)))) (q (q (q (w 0x201c65b82e3828e 0x3e441c80710306 0xdbc45387e509e6 0x2c8c45c8255109e) (w 0x2932038cc911106 0x22d455985f5051a 0x145421f84530f1e 0x10944488107096e)) (q (w 0x28c41a640f989e6 0x224408383e906c2 0xdbc1ba8405084a 0x89c0be817f0456) (w 0x1c40ce8255032e 0x28c404e816c8307 0x29c444e4411815e 0x17c43938c3f0dfe))) (q (q (w 0x229c038813f0e36 0x13ec2b0817f06de 0x6740cb88b1044e 0x954038836f114e) (w 0x1f965db87628db7 0x169407c83f51105 0x89436d83eb1702 0x5a412a884f032e)) (q (w 0xdbc0ce816b0062 0x1f9441040f980e2 0x7b40ce841101ca 0xdbc0388255109e) (w 0x2a64018834c84ab 0xdd444184251122 0x3e40be86db06de 0x32bc12a441180e2))))) (q (q (q (q (w 0x104438d836f114e 0x1c407c817f02fa 0x32943e482e081f3 0x179c0d0819d08fe) (w 0x5f40b5417f91ce 0xc41fa417d8046 0x30e212ac16b02d2 0xfdc36184118062)) (q (w 0x3e445c80710bce 0x21646548c1c8b4b 0x10940c188910c92 0x1c40be85a51106) (w 0x3e445c819d06de 0x3e62b2894280e3 0x8fa0c1c5f50c1d 0x5c426e436f8242))) (q (q (w 0x14dc29a89428b4b 0x1c6e01e80ae8db7 0x1f9609485e30481 0xbba526cabb10c9) (w 0x27b252acc8d1262 0x27b6295852f0bd2 0x90254cc12109a9 0x15ac3144abb8462)) (q (w 0x198c385446588ca 0x2c8e1538b449633 0x1b025c0c5291855 0x10ac30646c185ba) (w 0x9fc3074c1d8bee 0x194c3f54c398bf2 0x32460d38942987f 0x17a4295852f0d81)))) (q (q (q (w 0x32962fa8a148d83 0x97a4f6c64d13d9 0x1a02654c5d9148a 0xe042c94cab8cd2) (w 0x1ca446985390c1a 0x5421c0c72f0e3a 0xa9c34b4cb79956 0x28d446a4cbb855e)) (q (w 0x1fae32787ea91ab 0x28d615182cb1829 0x1b0a3f5c7eb1169 0x8243e74c159422) (w 0x3f408387b10eda 0x1db641085dd01ca 0x20e44108bb718b1 0x1fac458876d182a))) (q (q (w 0x1b0a3b6c891109e 0x210a3f5c0af0ec2 0x21a428f823f0246 0xbbc157851f8bba) (w 0x2c1c28f4869802a 0x201c361801510d2 0x23a414385f50cde 0x17c439986bd0e4e)) (q (w 0x213c3b688210bba 0x2bc02186c28a3f 0x1ec404a80fd0a3e 0x17c439388e91516) (w 0x1db4410884f0bba 0x282c441451f9122 0x17d439388e90a3e 0x224441085dd0be2))))))) (q (q (q (q (q (q (w 0x20e228fc76d109e 0xa1c28f886998b2 0x147e410884f0eda 0x1db612b8a310d85) (w 0x65c51a82a10611 0x23a408480710342 0x30fc45a85f10e4e 0x1faa0d0c8210bba)) (q (w 0x4240d08883013a 0x20e462c88208343 0x30fc45a8c850342 0x93c15e87b08343) (w 0x147a3f5c083012e 0x68644888210342 0xa8c16988e10f61 0x12ac17e876c8a3f))) (q (q (w 0xbc41518cb90c82 0x1ccc35e878f01d2 0x2e0445a82870be2 0x14bc2f486c10f62) (w 0x208442785dd0a56 0x22d41438c5885fb 0x213c17e88391702 0x20840d088b91122)) (q (w 0x9dc502851e85fb 0x20e411783130622 0xbf408489ed0c9a 0x224403888210bba) (w 0x5fa17ec1a11172 0xbf444184ad0c9a 0x5fe44881a11172 0x1c4294852b18e1)))) (q (q (q (w 0x6860bf84f31122 0x14ac2838c711161 0x13cc44880710a52 0x1404504407182fe) (w 0x1c60bf8071100e 0x1c603881a11161 0x28540bfc5b909b9 0x3d437241a18ac2)) (q (w 0x12b6047865e85fb 0x147e0e781d709b9 0x90a294c42500e1 0x2d3436146c1845a) (w 0x105c278476d87ee 0x51c2f38641114e 0x31cc3f582511172 0x674295852f0106))) (q (q (w 0x105e41c88070a5a 0x21a2297c9e90485 0x208429488830eda 0xb2c24c476d979e) (w 0xdd43e48257059a 0x1e3e038849d06f2 0x22723d8c1290f89 0x24f409b8129194e)) (q (w 0x19bc4038821032e 0x1e3c2f888390e66 0x1db40ce892304aa 0x220c1fb88210bba) (w 0xa8c20b41978a52 0x27441c8083049e 0x27441c822f18fa 0x17742948883032e))))) (q (q (q (q (w 0x179c24c41979042 0x1b41a18b61083e 0xd9416786c3020a 0xde41ba819d009e) (w 0x220c1fb8071093a 0x32743b681970a52 0x36a0cbc5291106 0x4fc4df40db8056)) (q (w 0x2ffc6598070833b 0x65c2798caf114e 0x1a5a038c52b0a5a 0x165a092c691024a) (w 0x2b120cbc3ab0746 0x19145674255890e 0xde62fc860e86eb 0x27ba1d1c593115d))) (q (q (w 0xa1411f4417828e 0x1ac2295c1290a53 0x8fa14bc297031e 0x1aa2296c283025a) (w 0x5c453846b18c9e 0x143c1f383588d87 0x1e3e28a85b08edb 0xf3a13dc27b06f1)) (q (w 0x81456c47c5840e 0xcd40a189428fd7 0x1e8e3d18692900f 0x2f1a410c2cd04b5) (w 0x59427648398e9a 0xb2408d81a2909f 0x1c412d825d0586 0x3f4083875290d3)))) (q (q (q (w 0x7c60f886929107 0x22460918283047d 0x18ba44ec5fd15f5 0x48c09848a78ad2) (w 0xca098c129045e 0x12f449d48b180b6 0x208245ac5090ae6 0x17a413048218bd2)) (q (w 0x2d1c16687c69173 0x27b603885e913e2 0x1c416687c705ad 0x7f40f98692940b) (w 0x7c60fd81f09413 0x7ee2a3851509ad 0x7c40e3803b02ed 0x5de05c865f0d26))) (q (q (w 0x164a0f8c27f1575 0x5dc0ba47c58f8a 0x18320bbc0b90d4e 0x190c449460d8b76) (w 0xdbc5494a0b8c8a 0xdbe2a3894104ee 0x211a51ac0fd0ee9 0x1352549c64f0ca2)) (q (w 0x194c44b4abb8376 0x47408d8258958b 0x191c322884695b3 0x2bec562885495f7) (w 0x48c147823e958b 0x1c8611887209703 0x2ede2f482cd0c75 0x1c4a270c14709c1)))))) (q (q (q (q (q (w 0x21c0404bcf8132 0x193c41140818162 0x172c26740879032 0x2ffe28484ce8163) (w 0x4da11bc089046d 0x12f45ff4c158aaa 0xb1e03882c697ff 0x1e20d1c0710345)) (q (w 0x1c41c9407980e2 0xb1603882c48727 0x26da392c0710e49 0x1c44ec49b780e2) (w 0x28f60388a3c93b3 0xb5a139c07104e5 0x1c44c742d780e2 0x260388008931f))) (q (q (w 0x2d6243cc07110f1 0x1c45ba4b5980e2 0x2b260388ac896eb 0x104a5dcc0711771) (w 0x1c45b1441380e2 0x2d1e0388b4696c7 0x9c2439c07110e5 0x1c45b5427180e2)) (q (w 0x278603889e096d7 0x27125a8c07116a1 0x6b4099407180e2 0x271608487888267) (w 0x1ba261fc2050b31 0xf4c5784a5194a2 0x243794c7187be 0x3276026835a990b)))) (q (q (q (w 0x224a653c51306b1 0x219a657c64d0c96 0x1c7a659c04f0a36 0x85c1634cb98012) (w 0x134265ec30d0626 0x32fe28b81350a96 0x474003811b14a1 0x24542e7863a94a3)) (q (w 0x33062f4809505ba 0x28162f48a051519 0xb1c546c8730621 0x191c65e829d0536) (w 0x331607d87749987 0x382663c4bb098d 0x1960498065017a 0x90205ec04f0309))) (q (q (w 0x243684cc98b76 0x3336146877a9997 0x382664ccc90c21 0x157c31e41e983d2) (w 0x28d651a8788999f 0x253a5ebc51b17ad 0x8640d1494f8132 0x4243c04cd1841e)) (q (w 0xb6416a81a299a7 0x27c41dd849685ab 0xb5c03842d9959e 0x335628d835e80e3) (w 0x335e0ab80630065 0x2e6a66cc0090015 0x33042e7815d092a 0x17a416e89151226))))) (q (q (q (q (w 0x33060dc86249737 0x47408d897b0f85 0x123424a86788f87 0xf9c28d85ae92f7) (w 0xd6c28d83ee99b7 0x4b41204cdd86be 0x282c5d54cdf8506 0x1d42505c5ff1126)) (q (w 0x8642d44751820e 0x1b22670c5110ae6 0x243744ce38012 0x339e16181a299cb) (w 0x144c2d185d310d9 0x33ae10486e499d3 0x88428d886b19b5 0xc4c10b82c499b7))) (q (q (w 0xb246734c819902 0x55c021818499cf 0x33be54b879a99db 0x327a678c5690c55) (w 0x2c1c1774c9f85aa 0x33d62b4859499e7 0x2eac28b85470161 0x46c42f87a48163)) (q (w 0x1a0c367485f800e 0x79c4aa414f829e 0x33a42d185c904ae 0xcd450b45c982ba) (w 0x33a609a89e68d9f 0x55e10781570315 0x2eaa107c57d0b59 0x145c2684cf78c9e)))) (q (q (q (w 0x146c4a64cf98a8e 0x27fa4a6c04f1892 0x10c36949e393c6 0x33f6049890299f7) (w 0xe4425b8979095d 0x25c430e836906da 0x33d65838cf492f3 0x33fe12785bb0c55)) (q (w 0x34062b2814b09b9 0x2a3a656c5391959 0x16e453d4d038a7e 0x36e01780da9a0b) (w 0x1a6a57bc6ad15ed 0x135a34dc57f0bca 0x32e2683c549065a 0x33ca684c44d08aa))) (q (q (w 0xeb41a64cf3855e 0x2852685c35f06c6 0x17142694d0d8812 0x344604986e89a1f) (w 0xc82689c0930da5 0x2c642a04d159452 0x31241c98cb29633 0x6445cd4d1787ce)) (q (w 0xf8c25b4b9b80e2 0x346e1f085b09a33 0x347605780990d95 0x21b268fc5d309e1) (w 0x146452d495592aa 0x348638e859894b7 0xa7414d82c51519 0x2f1a546c0fb1902)))))))))) (q (q (q (q (q (w 0x6ac14b4c818562 0x24c36641ab84c6 0x2e6e04a8b9a852f 0x33e608c8cf90fd1) (w 0xb1a098c1270261 0x18ee31d8d2381aa 0x17fc31c83bb159d 0x5440968caa9a4b)) (q (w 0x349e13b823e9957 0x78612c81e10d11 0x32e2694cb811085 0x25a43864d2b8862) (w 0x15d42754969847e 0x34be2a782c69a5b 0x16ba698c1030f35 0x159c6824d338aea))) (q (q (w 0x2274317862d0ad2 0x133c60a84d29a0b 0x43c69785a8982b 0x13b269acac90ae6) (w 0x318c5b54d37805a 0x133c3008b75065a 0x14144454b6b89a2 0x30dc3ed4c638ffe)) (q (w 0x46408f87bb0a0a 0x29945da4c3789e6 0x118e0ae8462976b 0x62a69cc239124d) (w 0x2daa69dc96710e6 0x151c5298b690b96 0x1f9e3f388a296d7 0x34f640685071179)))) (q (q (q (w 0x222a2c0c5811455 0x259a515c8930a02 0x14143f94967809e 0x141c3f94d3f9036) (w 0x141c4544d419046 0x278469d4d439006 0x23a40d049e1809e 0x48434c4d458dfe)) (q (w 0x25453c4d47827e 0x1540294a7981f6 0x143c69a4053818e 0xa74163858080ab) (w 0x14545b54581931e 0x3526449888b16d7 0x141c0b78c370fd1 0x227c27d8898986f))) (q (q (w 0x34b619e8d2c9a97 0x3344136826b124d 0x33862a78ce0924f 0x34ca4dec32d1379) (w 0x153c0d14d3387aa 0x180c5a486251a9b 0x16a26a7c6210b96 0x2fca6a8c54f0366)) (q (w 0x13e46634bf38aea 0x24c649889e8998f 0x2656155899505e2 0x13926a9c09504c1) (w 0x35563168629054e 0x27c25e5c5091795 0x297c4b845878b0e 0x2540574a5f8c3a))))) (q (q (q (w 0x1f564bd87d49aaf 0x242a4bdc6911975 0x210a65dc61d0b96 0xe444b84d59855e) (w 0x161e69285869ab7 0x20c26aec26b053d 0x356c30e4d5f811a 0x35862f989489ab7)) (q (w 0x279e2aa8cc113cd 0x210207cc56301f1 0x7a616e809503d2 0x8fa420c1230481) (w 0x24c44e9491f923e 0x2ad61518ab49263 0x1ae447489570a5d 0x2a62297c2ef0d6e))) (q (w 0xa8c16a891f0aaa 0x5f60ed817c85ab 0x34420edc5eb15f1 0x1454683491f812a) (w 0x33062878d2c95f3 0x1f0239dc6450e75 0x7c189f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177630859696522518938014279056539652),(1,9408947486809692717254),(2,1805979735667294212),(4,119860593524871),(5,1097756),(7,886396201694690895436865437737),(9,15384890822040441913349),(13,13208337187768711176199),(29,2435051291319650533380),(41,386578382959305066761281567925472439017489),(42,77380661434357071432130722),(50,8191336267255999881351),(55,122607224676495),(56,9408663730893022838934),(58,52292129844532700460974216),(60,539804728798110070748749037703),(64,129660504256460463764906003),(67,1157564199972110388),(80,1108003719927292039),(88,77380587593330983257538729),(91,1753254225954763819422961832527388271059811970501207703556),(92,67),(93,15369732311),(94,96768366002340),(95,2576175538829464527169595507990557),(101,15302271141),(102,9482446177196128600118),(106,1148557008569901229),(109,8191250673024489439367),(123,711647912471830561),(124,2292187139941694766759676633104428),(135,1148557009375518910),(136,1148550411231920335),(137,1612345298226036774),(138,1612349146651205670),(139,1135039063399309484),(146,17614319690372888063741565640026431525),(152,421971238626495623837783361260723659489286),(153,10773389486384832880644),(155,11544101029),(156,125355601207437),(157,15302197413),(158,15302230181),(166,11437445226701466550279),(167,17614096554156082120619037040904036358),(168,10847144907794660253702),(169,10847144912193109417990),(171,8892375574860163776647),(172,5192928280801167231442936556495010),(176,855784546259615879),(179,819750800968704134),(180,1035927981531660455),(181,1035923583082487942),(182,1035927981531652230),(187,402911936814960922834865905627892243546116),(190,126455716831369),(191,13208422760010325221414),(193,14020097521899197530172),(199,1806001728584532012),(203,13577312602189103489072),(206,1396207697866973237),(208,945894393560867997995703713830),(209,102266259734690),(213,307041168638461097597651427356),(215,107598678058756990325727277),(221,11275640973),(229,1026940575633997924),(232,1396146124410445839),(234,32039854985043497856811012),(236,128452426897000134244352014),(237,130857387729111),(239,9408924972110828724393),(240,5192905994554511962466671706652840),(244,631424986754742959874925396127),(248,11363757363134139375652),(253,1139543212245418148),(263,77380144848943670346776751),(283,1396163717401862163),(285,12215279771),(287,169328817643556),(292,314474553079809160784370073648),(294,13909417040410885677094),(298,1148557008301383839),(299,104465886920854),(303,1720444885033271358),(308,126035017979635242799349786),(312,123709689569415),(313,105015844151461),(314,9224227824150620070042),(317,14020088509751603241019),(331,105563787812928),(332,307041168527758110209454997532),(354,869299742987010207),(355,1148524020670759074),(359,106113543618696),(362,2821356003816890113191399290289890601369772080),(363,1148522920622260386),(364,5192928284428498070106432943407262),(365,9445881510650816422063),(369,933445176853336177676560818217),(382,3837359652233126739997),(383,9482495749231247368342),(385,633902378359536635932738773170),(387,9445881521099197178046),(394,1097795),(395,1108003719927685303),(399,13221773446),(400,13355991174),(401,14161297542),(402,1859718),(404,11363716822490753155077),(412,1468220762757849094),(420,122060220784775),(422,1035945575865442438),(434,11342708886),(435,15053020595190753755202),(437,13758644358),(439,762648444787387580321118060597),(440,13892862086),(442,9408979023552627589310),(443,14698168454),(444,14020088509751603200059),(445,119860593524899),(448,933444573054567718107344601165),(457,9445746390018014355616),(459,14020097521899197530204),(461,8154397717272777048200),(464,13208337187768711651407),(465,111230030337156604477898832),(468,9482495749231247278216),(479,77380513828852892863684768),(488,277330608654923736974124138512),(506,118210789040263),(520,1108003719927357575),(521,125909182636167),(523,93695551441261850607820831),(525,122060220711062),(528,123709488226454),(534,13208440776058035019846),(535,126941712488478997090025498),(540,123709487833223),(541,27649802344),(558,1720444883154198590),(560,1144031963700273247),(561,1044962119425327273),(562,14093884496543895789647),(591,107598382910851808959569961),(593,26296534901074886576562205),(598,119989097627488584571437060),(607,15436906723),(614,77078319244940828349309135),(624,108202919607636518030991401),(625,14020097521897922011165),(626,314470321470415540720478142508),(629,1071984270166769830),(631,886434589627921210525738639456),(646,1071983720276615337),(655,13208337187768711503919),(660,1387144422915080221),(661,11363649248705133223965),(662,1387164214929825837),(663,314471832295536067992506245168),(672,13429734148748914294828),(673,9408979020254294057170),(674,307042076661112988414421516332),(684,1080994217999302828),(685,1135039063399170220),(686,1135037413527748780),(695,13503521126143398363182),(696,13503584177088541343790),(704,9408979015304142626978),(706,1144046262788341966),(707,633902378470275652120437309614),(708,1144046262788145326),(709,1144045712428351662),(719,9408924972109419520162),(721,1040432131183288470),(722,886398317425758371102641692709),(736,15385134060406556999730),(740,9372026980360896454806),(773,7220847341088565082198787138027581),(774,14020088509751603462195),(778,2535603289261842429467073706270749),(792,14094388902452215398462),(797,5192928284428645743144262272819362),(798,1153061708313116862),(799,14093884498192089202719),(813,25233784933),(814,633902378470248625024578281678),(815,1787965337157812228),(816,17114521807),(817,1751958533056086060),(818,1823994134176776196),(819,1842030525603495980),(820,1769972931565568044),(821,15385147571205036277813),(822,24764121192),(823,3547445),(824,114852565098911131373248581),(825,262460819745340580137078677510),(826,14352044320389790793794),(828,1008926177124515936),(829,3547421),(830,3547423),(833,3252519),(834,252559716987521837668862312452),(835,103910828597301),(836,74357424264358147099312296),(837,3481897),(838,3547433),(839,14499618272979467206722),(840,14942340130748496445506),(841,1783483730447679532),(842,114861087508177387602452557),(843,1819512527466643500),(844,279253417023815716),(845,9408979015306290381007),(848,57730487823990608393289760),(849,37783433305389451108974621),(851,2150190453584585897409895756611588),(852,1153054010859290784),(854,3547447),(855,77380587593332631719485585),(856,1139543211977179296),(862,3547457),(863,3318087),(864,1387207099305918517),(865,886398317425758372751909134373),(866,115466288296759797763022903),(867,1097835),(868,11275386920),(869,15301918820),(870,12885999680),(871,144296839149681463164869650319338067173403),(872,16912531580),(873,17046749310),(876,16107225200),(877,2292182188181463838263381710028846),(878,1108007568822427798),(880,14362394710),(882,3837215530447645442077),(883,12950091770787864870978),(884,12214911030),(886,14056855885013754445856),(888,3514721),(889,15436136550),(891,3416421),(892,4612194980714644938793),(893,3481957),(895,3383655),(897,3449191),(898,4280140078241144389702),(899,2941281),(900,2353026940507877404979661744947236),(902,107605761626497342771732521),(903,307042983687456031321362907180),(905,15033483360),(909,87970997739655),(910,3481969),(911,1097780),(912,124826092403235885767155765),(913,9664774160),(914,1040435979809554582),(917,13909353997715502661680),(918,14429905059),(922,115461677079162465094197310),(923,105565398425664),(925,9408979023553701355727),(926,1387172460931506229),(930,38387564200847578690469936),(931,1720444882952871998),(934,100615380787239),(936,123705862881296),(938,940942028867007175288410374204),(939,1950122414352818229),(944,118209782030471),(945,4280113035200017334304),(950,1085494518890414276),(955,1153054010859307153),(961,13208440776058102145091),(962,314470019239010186554421731369),(967,9445818463007228428464),(971,38388006895683748747452445),(977,262474118076966323544475885574),(978,10604298270),(984,15975402840918275301417),(988,127008895213703),(990,126459138875433),(992,13134545706772720951337),(993,140198672515126),(994,500951473975629049350865408353381369913385),(996,14899929271),(997,126034354072493372836585513),(999,38387674885799675508817951),(1000,31435797993673398306619428),(1002,633902378470176553134271488096),(1004,9408979012556504359090),(1006,1044935730206638215),(1008,139652406370430),(1010,11363649245956354228265),(1011,1144039660952993897),(1013,13577312603838974795817),(1015,1153045214430617760),(1021,132506655137927),(1027,144296839210555928168030771995941166981159),(1034,138542827675701),(1040,1148524020133937302),(1045,1044961021792911528),(1046,8265145769249180598430),(1052,945841503904873140702535204903),(1056,93091568025196665124528169),(1057,51177630859696522518938014279056826374),(1063,74357498236005667501957255),(1068,132506520920200),(1070,108314177585303),(1071,869295344336420894),(1072,11437373174605322534943),(1073,1040453574143000726),(1074,14020088513050473963580),(1075,1085495068646211720),(1076,9076667379610442629270),(1077,8818588628804915822788),(1078,8560329705973257527465),(1080,4686035992508094652447),(1081,869296994543542434),(1082,77380144857964065217847501),(1084,1148541615004549255),(1089,123705862897680),(1096,1387144422915153961),(1102,1720444882952609823),(1107,14093884491595489198127),(1112,59847953106111429574983815),(1114,1148550411634647238),(1116,9408695262138332397718),(1120,11806208974138932191261),(1121,123159665180736),(1122,123159665098806),(1123,14093884498192558907423),(1124,9408852908468268966048),(1125,13171484234767120597040),(1126,1148536116574019782),(1127,3383607),(1128,14093884498192760234015),(1129,3416445),(1130,7748766872050630666602952947974206),(1131,1153061708313116883),(1132,1396183508611162134),(1133,115463853326531619990200342),(1134,1013432525395492894),(1135,1396149973036736534),(1136,11437373172956055117855),(1137,1153061709319864540),(1138,1148539965200285846),(1139,17114521759),(1140,3383679),(1141,3137917),(1142,314474553190408551085539557407),(1143,10134143006),(1144,2576175539736601708340871393149008),(1145,9297884160865784561694),(1146,123705729663112),(1147,13208364209916567396422),(1148,3137913),(1149,1148557007965921468),(1150,309521886338974364513270726688),(1151,864759852227338293),(1152,106113677393950),(1153,675614717339238430),(1154,1153054010859307228),(1155,1148557009375428796),(1156,9408852909568585900192),(1157,8707908163813707710632),(1158,7932847631706153353351),(1159,2548021),(1160,3088693),(1161,1148518521434792086),(1162,1148518522240098454),(1163,127558718374024),(1164,9335137996365948010692),(1165,1062975421309026473),(1166,9076843046387410722982),(1167,10671546422),(1168,19647332203720035019259933),(1169,127008023134358),(1170,1108009217821393055),(1171,596756921375329553248358285474),(1172,15101214925),(1173,1153061709319864508),(1174,122060220391559),(1175,14093884498192558989367),(1176,6510967954604481742155060169056288),(1177,1148557008301686972),(1178,1026943867390058592),(1179,675614715191476252),(1180,19647258425752038611853334),(1181,9408911461862038323398),(1182,169328482099236),(1183,1148536115768320150),(1184,9445872508951536042172),(1185,262470492037476332793191841836),(1186,9445818439365111021737),(1187,14430036130),(1188,1153060609606778941),(1189,1148522370866495638),(1190,1085491216597155975),(1191,104465886945415),(1192,9445872513899875238061),(1193,127557107761288),(1194,5152326322788259321894618845790377),(1195,3416373),(1196,1108003719927218311),(1197,855784546259771542),(1198,38388006850631808615448607),(1199,1148557009173881015),(1200,88517129011252),(1201,963858837386477632),(1202,8892375584755768656008),(1203,15570641059),(1204,59156893428488453847951138301866745892),(1205,3449209),(1206,3088705),(1207,35062685984358542472372253),(1208,77380587633869427754893516),(1209,8302025739450421870751),(1210,13577312602188096593959),(1211,116010759012502),(1212,5192925808548567145361565156081878),(1213,2576128490155799620174094575067180),(1214,1153045213624926301),(1215,140204712927420),(1216,1153061707440586911),(1217,126041880375620437686001705),(1218,1144045712428294318),(1219,77380144857964063808397509),(1220,9445818439365110866080),(1221,77380587593332631719485609),(1222,14429642782),(1223,1139516821281816738),(1224,139648111198262),(1225,1085473624411127944),(1226,38386863053417298511839264),(1227,3121529),(1228,34155880939183128199897120),(1229,114852565098911131708596253),(1230,24093032552),(1231,1441240395807162416),(1232,106389051217826614903808017),(1233,135254830145686),(1234,314474553411877577907929333820),(1235,11437553318590417354790),(1236,12684951717),(1237,314474553190408538990576066592),(1238,127558718603428),(1239,13540387581146570522690),(1240,2271904730338006202848682145497134),(1241,9445881522749001547998),(1242,14020592970635370512500),(1243,76171182117838041390874820),(1244,122060220457095),(1245,11363716799950899028004),(1246,1139538264443338957),(1247,1396149973036736550),(1248,89464348029142593159110694),(1249,89464680070535919931039782),(1250,106113677393948),(1251,11437553318590417379366),(1252,76473634834578745536864390),(1253,14020097521899197399100),(1254,1387199402724466738),(1255,8855464076159572877366),(1256,122060220211335),(1257,35061247124809994111172640),(1258,633898146676441616215547707565),(1259,9445818464106941382829),(1260,633901471333153050184327495884),(1261,1148555905367113890),(1262,63478344428853673977795467738436042801),(1263,11437553330685045284895),(1264,8560329687830510272681),(1265,63145550647122476797166260155119796292),(1266,2292179711696774801765023678332960),(1267,77380587552798587014054061),(1268,1720444882952634419),(1269,869299192425062449),(1270,77380661434355418943291456),(1271,11437373174605322436639),(1272,9445881522749001547966),(1273,1396146124611698710),(1274,7261830578286269596025549368918022),(1275,1387176312980340789),(1276,8892267485169968095374),(1277,11437274089915827929119),(1278,287221736446443471758726299680),(1279,114852565098911132782731356),(1280,114852565098911132782338093),(1281,314474553079800153585719427120),(1282,633902378027445676620377243712),(1283,1044961022799618212),(1284,14610330271413866733609),(1285,77078356084381381655658592),(1286,14093884496542821785631),(1287,107598678076773038303895588),(1288,12282232967),(1289,9445818464106941358256),(1290,14093884496544566927454),(1291,2150128559605231334346751075393563),(1292,14130701413602044952646),(1293,633897844481704544924962390160),(1294,1153060609605869629),(1295,13171538285660035973180),(1296,9076811512392852299974),(1297,127008694296791),(1298,135254360244374),(1299,118210789040278),(1300,1107994922022486151),(1301,1080989269927731296),(1302,4280113035200151650336),(1303,140202833797270),(1304,11208491143),(1305,14093884498192089145375),(1306,88517128732700),(1307,1153045214430601376),(1308,1153060607928934560),(1309,1153045213624926303),(1310,77380144655277888233537695),(1311,9445746393866908729503),(1312,9445818456958974943392),(1313,74357424264358147099336872),(1314,25703645288),(1315,38388006981257641373130783),(1316,11806488200064943783967),(1317,1040435979809603759),(1318,309521886228262374873621823536),(1319,1153060608667295932),(1320,140200685887542),(1321,9445872513900143747260),(1322,314474553079777614144354091056),(1323,9076843046387410083975),(1324,5152209941009064974903604935917726),(1325,1148544913941799047),(1326,8781690634858913120422),(1327,633901773896658352168423358624),(1328,9408911461862038323366),(1329,1013430327111630998),(1330,131956697014313),(1331,1040432131183132807),(1332,8855256897381701705751),(1333,9445881521099733713007),(1334,114362363740265),(1335,1108016912255041711),(1336,13208364209916567396390),(1337,1044962121102721159),(1338,111225861386506744800010288),(1339,1080943079768596521),(1340,1153027619761283231),(1341,32519705027659348935003224510071125509804759826468),(1342,1720444884026613847),(1343,1085494518890414216),(1344,16912982191),(1345,9445881518900173586611),(1346,9076870068535266418886),(1347,7748489604918071411913246125047870),(1348,1085494518889906311),(1349,14093884498192089227295),(1350,9445872482559229968543),(1351,2576128491667288936085707345477676),(1352,9297978755151536250903),(1353,1157564208629153856),(1354,12483739827),(1355,38387674885799676314124319),(1356,1062975421309026341),(1357,77380661380311127124476073),(1358,1080990362929848372),(1359,1144014365272825887),(1360,767595366621231942009599991839),(1361,1044935729736769672),(1362,131956697014324),(1363,1144046262049292393),(1364,1080989267109158966),(1365,1135039062794535017),(1366,131956831232101),(1367,8389140541),(1368,950360138031841430),(1369,16913301621),(1370,1950163646374445104),(1371,1867893),(1372,633901773896658357116427010258),(1373,8707894651363544858765),(1374,35062058795060036347797535),(1375,100616589467688),(1376,12282159156),(1377,11806208971390018904093),(1378,1157564200911634496),(1379,1720506457818873918),(1380,9408924972108614082722),(1381,1044935730676441223),(1382,126035128867289459990429732),(1383,9445881522749001416894),(1384,111225344864159682825683021),(1385,1130538760830238870),(1386,4685909879624235917343),(1387,11806425149670160670752),(1388,135252682399907),(1389,1153060605445120093),(1390,1035953270835454006),(1391,1080994217999442092),(1392,108202698242201285109932073),(1393,14093884489946423025695),(1394,936862535100989575),(1395,140202162667727),(1396,16980263117),(1397,981897982156210240),(1398,14094708658021262041135),(1399,9371954918371362455710),(1400,1144034165945630846),(1401,9408979023552426025150),(1402,77077913200374231879385247),(1403,1950122964242849814),(1404,132506520756388),(1405,1157565308946088000),(1406,633902075796053850299794063534),(1407,1711506404651393084),(1408,14020097521898996146236),(1409,968387732626989206),(1410,14020088509750529450013),(1411,1720444884831576111),(1412,1148557009039663292),(1413,9076766473646994022559),(1414,15503966423),(1415,9408979023553701462238),(1416,8412679160296561352741),(1417,122060220588191),(1418,13134604256868827963428),(1419,9408979020803647135934),(1420,277331515939669825596911108140),(1421,127555161366692),(1422,1724914395572043808),(1423,13208337187768912715823),(1424,8892402627796626940069),(1425,1720444884026400827),(1426,77380661380308928101482672),(1427,107598678076773038438522948),(1428,1441256888481579056),(1429,210015244607582),(1430,1720444882952659003),(1431,9445881516150925017278),(1432,38387564200851427920691238),(1433,1148550411634622679),(1434,107602773289988398068310052),(1435,1153060609606778989),(1436,11363716822490753155113),(1437,11806479192865621934111),(1438,74357461157846294518218887),(1439,13221798022),(1440,118203875909655),(1441,14093884496543492988990),(1442,1720444884026376251),(1443,77380661434355418943291554),(1444,74357830281905344559374511),(1445,981902380337037398),(1446,118211594346631),(1447,114362968227976),(1448,631425893670518123384773517474),(1449,995408230879887496),(1450,1153060608667254963),(1451,15237582613718174720022),(1452,77078097884006443927306402),(1453,16846127300),(1454,77378373754336014173986961),(1455,13208332683068297371689),(1456,122060220252295),(1457,77380587633858430155210914),(1458,1044962121573073032),(1459,1085494518219407496),(1460,9445872508951535780027),(1461,77380587593330981445533858),(1462,2941239),(1463,9076883579334148350118),(1464,1860056473481756734),(1465,8228216242957416915008),(1466,1085473625552068770),(1467,9076838533990616055943),(1468,1080983771162443888),(1469,19647332235249081641074710),(1470,127008492937366),(1471,609136625549358428175966994566),(1472,1387137825308483613),(1473,1044957722989609096),(1474,1720444885033402462),(1475,140202431144134),(1476,1153061709319905485),(1477,1108003718585311410),(1478,114852565098911132446892085),(1479,1148557009375502556),(1480,727939573918184966781059522583),(1481,62871669684270893737582734),(1482,1153045214564835488),(1483,1153045213557817503),(1484,14130755463394307489842),(1485,77380661375778386278105247),(1486,15385147574504980783164),(1487,1035950524204638342),(1488,121509995135112),(1489,122060220711095),(1490,92369648279592),(1491,1720497661725851710),(1492,9335178533710866424028),(1493,9445872513900143747292),(1494,118211661512887),(1495,77380144830940816776732848),(1496,1134999471584419880),(1497,1108007568553951415),(1498,131956697530473),(1499,9445881521098123124919),(1500,9335137974922383736992),(1501,262472305979671133941301526556),(1502,109412682375208),(1503,111225344855152483302244369),(1504,14161297545),(1505,87971601645703),(1506,10671497351),(1507,14093884491596093440062),(1508,118208238518407),(1509,1085497268072390820),(1510,113945944521174806136946767),(1511,123157584470112),(1512,104465886789671),(1513,14765711556),(1514,15369732306),(1515,9445818463006959730857),(1516,12886450351),(1517,107598678099293235598630948),(1518,1153054010859307168),(1519,3088695),(1520,9224480049372071608498),(1521,4612194980714980483113),(1522,4280131071041755430980),(1523,1148524020133838998),(1524,1013431976714305681),(1525,15101255885),(1526,314471832664470944517015724061),(1527,11437553318590417354774),(1528,1108003719927611575),(1529,9076883579334148505807),(1530,1148545463832297679),(1531,127557309071529),(1532,9445881521099398504670),(1533,1013431976714305617),(1534,15503909014),(1535,1085497268072390852),(1536,9445881516150522241214),(1537,119859720757403),(1538,1040449725517054102),(1539,27918237800),(1540,8560329705974398263431),(1541,23958814824),(1542,13503521126143398363185),(1543,8560320698773868445861),(1544,139103322128580),(1545,11437553318590417379350),(1546,9335097462319832662184),(1547,140754468610253),(1548,9445881514500046700703),(1549,9445881516149314142367),(1550,14020088509751603486811),(1551,1108001519562055830),(1552,2924853),(1553,1108003719927685270),(1554,1148557009039925468),(1555,11806208975237504303121),(1556,1153027620096835729),(1557,140204713017569),(1558,135254830145734),(1559,1108007568553951367),(1560,11806353092075787255839),(1561,135254360342663),(1562,1144046262788284590),(1563,139099160518697),(1564,14020088509751603191861),(1565,1139534415682830529),(1566,1153045214429700177),(1567,111225344855152482161532969),(1568,1387177408733831221),(1569,1387177409069375541),(1570,1044931881915957383),(1571,11363716802699543855133),(1572,132506252263593),(1573,16980304077),(1574,11363757363133736697885),(1575,11806488200064943972400),(1576,1044962120297414791),(1577,9408852908469007302810),(1578,37783211975992361860980765),(1579,1153061706366836926),(1580,57178631626805),(1581,563007131717378077),(1582,127557309087913),(1583,38387674885799675508809757),(1584,9445881516150992003248),(1585,1026943871617933408),(1586,127558718456006),(1587,132506520838351),(1588,77380144848956864486310063),(1589,11806353092076257116189),(1590,968387732627292295),(1591,11806208975238779363357),(1592,1144038015041675390),(1593,819750800968704151),(1594,8301971678658546483336),(1595,129757876101346),(1596,139103322169540),(1597,968374535937245319),(1598,20871807080),(1599,15503908887),(1600,115457101755155197461012511),(1601,123707340349576),(1602,1035947774888738918),(1603,1139548159443050557),(1604,11437445230550093045801),(1605,4280113033550414364694),(1606,14093884498193834369086),(1607,28253782120),(1608,2150158270771006118243477641109550),(1609,77380661380287484403196064),(1610,4686036008454301909052),(1611,206715971575849),(1612,4280113025852893331464),(1613,123707340431519),(1614,936857587298934929),(1615,824253300950188191),(1616,129757741858980),(1617,1044949475913965713),(1618,14093884498193834369118),(1619,1040445876421034153),(1620,572025879132880958),(1621,17614340000011127101951973209923690502),(1622,2535581007852476998544656895000622),(1623,1157565304919687264),(1624,122060220711071),(1625,132506252247209),(1626,2150190453584401461496005454520324),(1627,262474118076930293647676858374),(1628,119860593524788),(1629,633901773380113489856956825768),(1630,77380661164111952570761376),(1631,1085493419445690537),(1632,132506654990502),(1633,9408978994411810865312),(1634,106113676853276),(1635,107598678076772488547999780),(1636,940927521757207821935511511076),(1637,1135026966690889852),(1638,756673461237555240),(1639,1153061707239112815),(1640,1085469776657326242),(1641,123705863176220),(1642,1085476375002161288),(1643,59848285192545700758487175),(1644,119860593524764),(1645,5192893615155299808382027172421801),(1646,554659404806723919120503537800),(1647,93091568209850847117852717),(1648,77380661434357071431966889),(1649,981897982156013608),(1650,981897982156128310),(1651,869299743725289634),(1652,9335097462319832473769),(1653,34155991619643720757125137),(1654,792729753027379335),(1655,3407836040853569697189682653495328),(1656,14093884496544566591535),(1657,115464222261428487545389103),(1658,945897415875457571913424764975),(1659,9335178533710396661980),(1660,9335083949867857633392),(1661,139649319247998),(1662,5866677179212437651486),(1663,115463853326540416083222550),(1664,108203030288100962167349295),(1665,172884213794315999365151217887529065201710),(1666,285878856063413158846321044646055350073418363743535135),(1668,1139534415615606836),(1669,8560325195776425787526),(1670,115457101795693092269645895),(1671,1112516666678870180),(1673,139648648274046),(1674,1107994922022486178),(1675,1153054010858872992),(1676,9445818456959310471328),(1677,9445818463007429730480),(1678,1026921331092947044),(1679,9076870067983295602854),(1680,15680241428791619616816),(1681,9408979014204631015586),(1682,9445881522749001294014),(1683,169337474687012),(1684,51177630859696522518938014278855401478),(1685,1004424226764587060),(1687,77078356138431722198392994),(1688,8301904120267162320926),(1689,9445818460808339382448),(1690,633902378470253129724321079458),(1691,74357498236005667501695111),(1692,1040435980078080166),(1693,8560158547195238596744),(1694,1144046258022760553),(1695,125355600715828),(1696,131952670482484),(1697,1080990365681262694),(1698,124826276857169123925016614),(1699,752191851641364533),(1700,5192923323901673219347078861062240),(1701,1080990369707794532),(1702,9335137999111840972962),(1703,42540427923886377474907663915743109282),(1704,77380587593335931865112749),(1705,9076653868811560468639),(1706,63473212966837899587181743815665393708),(1707,100616052662408),(1708,3434487643292067838262939797257496208704086022),(1709,77380587633869427754893521),(1710,105565935607980),(1711,8264961052936457412631),(1712,1153060607592718397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1faa1cbc5d9072d 0x41c5f447eb8a0e 0x33e608f8cf897d3 0x2d2239ec5dd0e79) (w 0x143c5f94b498bda 0x1c3e0d4870e97e7 0xca264bc5d9192d 0x13ec53a43298bc6)) (q (w 0xee05c803a94eb 0x202500c5e11401 0x176c4ff408187e6 0x27fe2f18cde87e7) (w 0x2e32649c64b1925 0x192c69a4b8d8bc2 0x278628989e099bf 0x32b23eac2550fa9))) (q (q (w 0x148436d4cad8a42 0x3e629180f88db7 0x201a523c5dd148d 0x2c5453d43198632) (w 0x1961b98064900f 0x353253dc0fd172d 0x2e5e31086250c06 0x341e1ea857d0b5d)) (q (w 0x169a640c4711901 0x11344bc4d1190d6 0x243c6444d2d8c02 0x170c2e782609a6b) (w 0x13ac1d985889a9b 0x57c0198cd706c2 0x145448c4cd7868a 0x358e02283609233)))) (q (q (q (w 0xbc26b2c47904e1 0x85c2ac49319262 0x161c13582e09acf 0x21e438f426b97b2) (w 0x14945cc862a9ad3 0x200a5ccc5270a46 0x35ae3de880109ee 0x35b63ff84ff1119)) (q (w 0x35be27d84ff1011 0x35c63ff85071125 0x35ce40684ff1159 0x187a61bcc370f75) (w 0x15cc16b854f1aa2 0x35462ff8643021e 0x2f2a4b9c3d312e5 0xd141904bcb9352))) (q (q (w 0x43c67082d69aeb 0x47c0ef4ce18c86 0x13dc45641df99c2 0x13dc40e4ce19146) (w 0x24d44464d779036 0x35e607e8d16926b 0x35ee3ed84f70fbd 0x47c3f8857314c1)) (q (w 0x2ab46a54a618236 0x352e2e58620955b 0x35f63c585010f21 0x35fe3f485010fb5) (w 0x360641184fb1039 0x2de26c1c0930e3d 0x1bdc4b44d8588f2 0x24b4c12912ae))))) (q (q (q (q (w 0x178c296823f025e 0x260e4ab89828a5b 0x1a0400bc01702a5 0x9e414181cf0cd2) (w 0x54e102899905e6 0x18724ccc60112e1 0xcbc60a4d878c02 0x362e25e850b1b13)) (q (w 0x3636227845719c5 0x3492020c0411161 0x160447d4d8f859a 0x17fc4a888e29b23) (w 0x208c386889e92a3 0x5941a280409b27 0x193c32188968083 0x365e28289829b2b))) (q (q (w 0x1e2a6ccc2af19e1 0x142c4d64d9b9b16 0xcc426a4d9d897a 0x6f409e4d9f8aa6) (w 0x115c66c4da1830e 0xe245474da3889e 0x27a467884c9098e 0x8f62dd85bf047a)) (q (w 0x21b24aac95509d1 0x25526d2c3250642 0x5742f6811f0332 0x914118823c92ab) (w 0xe542014da7847e 0x175455c8b549b53 0x17ec2174ab98b9e 0x2ea21f8c46b07e2)))) (q (q (q (w 0x10be2a68ae90b9a 0x98201fc03f1161 0x8c412145fb8472 0xcbc1f483629b57) (w 0x8fc0d282f49b5b 0x178c59c4daf8506 0x304c5c889c69673 0x36c62e68bd49723)) (q (w 0xcc41bd8009063d 0x36ce15188e08663 0x36d61b4836d092d 0x36de22784571971) (w 0x2e4634986831721 0x30fa17ec20505f9 0x187425b85310786 0x22446ac852e9b73))) (q (q (w 0x35662dd8d988a5f 0x36ee10282090eb1 0x1b946dd8a771011 0x1cf253bc0e5020e) (w 0x1ba40058dbd850a 0x37062898cd69b7f 0x370e3c88dbd1075 0x1ecc4418ceb1469)) (q (w 0x22441c0fd01ca 0x1e221c6c38d0762 0x371e39e8dc5850a 0x371a6e4c66f1b79) (w 0x17cc5064dcb8cde 0x9dc1428621146a 0x353c4938462946b 0x193c229851102ba)))))) (q (q (q (q (q (w 0xc7c60844638bda 0x353e1bd89278646 0x114c3544dcd8012 0x1f926e8c64f1b9f) (w 0x374e0948a0f941e 0x222c6eac129098d 0x8fa6ebc5310a8e 0x1ffc4458dd98252)) (q (w 0x377667387249bb7 0x5ec0a982e91b4d 0xa0c05c81291386 0x8bc3f24153840a) (w 0x1aac4ab8b3885d3 0x238611788e11b4f 0x5864c782f902c1 0x263c30d8301041d))) (q (q (w 0x363e2f48d8e9bbf 0x1f926f0c04515c9 0x113c4b84de3850a 0x379e1fc84029bcb) (w 0x8bc6d34de9889e 0x2c24697830a9b4f 0x37ae13b873c9a5f 0x37a44a8885d00e1)) (q (w 0x143c530485d889e 0x37be02789929bdb 0xb925e5c5471795 0x2d42172c191032a) (w 0x1f625a8c29d058e 0x6cc2d647d98472 0xa143bf4df18a9e 0xebc6f84df39052)))) (q (q (q (w 0x17fc16f8b629beb 0x37de3378b3885bf 0x178c0948cc70dfa 0x9dc30f4df9845e) (w 0x37e450e87e49bf7 0x18041984a1d845e 0x3742058cbab0162 0xc9c24f4bab8212)) (q (w 0x37fe4b487289bfb 0x277a700c45312d1 0x8bc3d48241121e 0x2ee41888831058a) (w 0xa6c5ba829d04ee 0xf546ef490f8fae 0x243e09487d7121e 0x28f441889df0f51))) (q (q (w 0x20c251ec7d71772 0x1f5c5dc8a3d1b4e 0x20c415e88e0947b 0x369e2f68bf291c3) (w 0x7842d682a30c61 0x17cc3018bf316ea 0x187c2e185cb0b9e 0x12e46d3888c8c63)) (q (w 0x4a42988dd7198e 0x1bdc47483d50c62 0x318c3eb87290e4e 0x28f448088e108e2) (w 0x20643ff888b156e 0x238670087288c63 0x14c424f8c21047d 0x18046f48ba9064e))))) (q (q (q (q (w 0x32ea51ec12908a6 0x308614e85470a2a 0x19e42be83d50b59 0x2dd4610844f08ae) (w 0x151c3eb829b131e 0x13042c687d71a92 0x30861dd85ac8afb 0x83a65dc13709a9)) (q (w 0x83e14d898f16ea 0x17a45a38df51365 0x7b4251429b8af2 0x315c60d85ad0f52) (w 0x11e44824b478af2 0x369e229880d1a93 0x369c51e8d491145 0x2fe251ec27708a6))) (q (q (w 0x1f9c6b58d4988f2 0x304230cc619147a 0x244934a3d8646 0x369e2298110924f) (w 0x264425d8bd10e11 0x143c25188ad107e 0x8943b985af0406 0x1edc5ec8d5d0f2a)) (q (w 0x12bc07e81070776 0x21541ec84531b9e 0x228c3f3880d0252 0x153c30c89271b4e) (w 0x89655b85310a9a 0xa7c57883bb1be1 0x304419583e7120a 0x18742e686030c02)))) (q (q (q (w 0xa7a251c45311c6 0x153c1128619833e 0xf743b342258946 0x128e0f682030b5a) (w 0x2e5a384c51b1a0d 0x4f46764927931e 0x249c0c882210e26 0x8843844b978fae)) (q (w 0x1c2622b844f0cf2 0x34cc1b089850b5d 0x34bc28d804f07aa 0x19e43eb8709131e) (w 0x1c261108457089e 0xd824c2c2d31835 0xcf40278bd187aa 0x19e260dc4f3126a))) (q (q (w 0x68a683c44f08ae 0x180c6748cd118d2 0x180e28b85470b96 0x314a634c8790641) (w 0x314e14f83f904de 0x2e2449989511972 0x2af2668c453104e 0x21543ca87b7050a)) (q (w 0x3124659832b18d2 0x114c4828dd101fa 0xd32674ccd1156e 0x31a441f84630fba) (w 0x32cc4c5832b027a 0xf9c28d89051892 0x118e229840519d2 0x312409e894d0641))))))) (q (q (q (q (q (q (w 0x24141da8c48929b 0x180c0584c6988a6 0x20c443589ec8163 0x10143ff851d1bf2) (w 0x254440c8d5b1116 0x211c3eb8d91111a 0x25c447183950a62 0x2a32301c8970bfe)) (q (w 0x171c574486b8fae 0xb1c301886b05b2 0x10144b8895106da 0x211c44b85ff0fae) (w 0x2c246b3830a8c07 0x27b61978de890d7 0x341c47185530cf2 0x37843894ce9912e))) (q (q (w 0x348c6748c57065e 0x33a642388970fae 0x160c31e83bd03d5 0x23222c1c98f0602) (w 0x17fc6ad8d238212 0xd141914d2f88a6 0x28f26b3c0ad06b6 0x11e443c833106f6)) (q (w 0x30ac2a984531876 0x36461fc8bd4947b 0x314e2298c531265 0x246d3c31f0805) (w 0x34b42e68c1706f6 0x114c0848979096e 0x305c6c88b7892f3 0x305e2298109096e)))) (q (q (q (w 0x114c6e7c1090fdd 0x12bc6ae8c569baf 0x28f46ad4ddf8906 0x37862ff84531a46) (w 0x9ac0af822b0309 0xc8c0838bd9027a 0x150c25b80ad0b8e 0x356c4a889331302)) (q (w 0x1efa115c4530bfe 0x8ac3cc87c7157a 0x260449982770496 0x9ae22985ff1ab6) (w 0x35744a587c30455 0x12dc55b80a704d6 0x356c4a889331572 0x12ba115c4530bfe))) (q (q (w 0x373c4bc426b87a6 0xf7c2574ab988a6 0x37d65d5884a9be3 0xc8a701c58b0b59) (w 0x2f642c34e0586f6 0x114c49989511aba 0xf6424284b49c0f 0x1a6e241869a9c13)) (q (w 0x345a50ecd351439 0x349c5844d358212 0x12ec09484c70a62 0x1ca437b87330cde) (w 0x72a693c5dd0be2 0x1e32705c495091a 0x383640187e5050a 0x1e6c3f282850ee9))))) (q (q (q (q (w 0x368c6f18ce29c1f 0x383c24a848d05be 0x38345fc810f1bda 0xb7e5c485ff0c4e) (w 0x22643d58e0b17f1 0x17fc117886105be 0x8545c942df9712 0x14c450742158322)) (q (w 0x4a431088e304ee 0x349c4464a0f8bfe 0x1f5c02a8d279032 0x156631888b0ffe) (w 0x176c66381710229 0x34ce2878d329b47 0x18c26f1cdff1031 0x20646ff8d07121e))) (q (q (w 0x176c63187ff0be2 0x109402a88971116 0x1ccc337852a80ab 0x243e2ed86318be2) (w 0x318c3ff87891032 0x109402a88471116 0x1ec0df8b9280ab 0x357413780d880f7)) (q (w 0x15f402a40d9853e 0x2f7c64441bf884a 0x22346b685f10546 0x20645e585dd168e) (w 0x341c3c4829b1062 0x151c2c68a0b1256 0x211c3ff87d700aa 0xdba14dc425037e)))) (q (q (q (w 0x17c4399866f065e 0x10942ee8bcb1ada 0xdbe212881900aa 0x7b425183b10f1d) (w 0x15f63c486e50947 0x25403d81b301b1 0x1d9c3d483dd00be 0x15f407280f101d2)) (q (w 0x35b42f882e31062 0x20645e585dd111a 0x1e2442387ff0a8e 0x13cc1ea85a681b3) (w 0x115c06c8d068afb 0x225c0df805506de 0x1d8a06cc4250536 0x15f214dc5dd0946))) (q (q (w 0x1aba1b7cd6d0aea 0x17c10a81a30a2a 0x3a43b387a907ba 0xa1414d80e501e2) (w 0x20643c487d70a8e 0x250422b8d0706de 0x6fc42380d916d2 0x1542a384250ffe)) (q (w 0x5e00b817480ab 0x1bdc53a85611b45 0x1c7439386ff0e52 0x3ec18740d98e5e) (w 0x6cc11341bf85a6 0x89e24a8cce842b 0xb0214dc04b06b5 0x99e5e38a1504ce)))))) (q (q (q (q (q (w 0x84610881050621 0x133a187c5f3166d 0x2d6c310436f8a62 0x12560a38d4487bb) (w 0x1ad2251c13f1a89 0x1604693418f831e 0x20622bec7ff0fae 0x13ba357c88b141e)) (q (w 0x17a42f287a9044e 0x341c3c48d2501d2 0x1bfc17782a30d5e 0x1c9c35e866f0dee) (w 0x1d8c2f887330e52 0x176c2be8847040a 0x224c6b887ff1116 0x89e13b8055084a))) (q (q (w 0x1d8c277c5dd1031 0x316440c457d84ee 0x1ea43ea883104ee 0x224c102857d01d2) (w 0x1546b88ce90ffe 0x225c11388e30aa6 0x1abe2128789084a 0x1ec3998ab518ad)) (q (w 0x2f642ee82150be2 0xb9c13b8d711032 0x17c3ff8893040a 0x3c407487670f52) (w 0x1abc22b8d070f12 0x33a4102857d01ca 0x35c43ff8897044e 0x89e02a84251126)))) (q (q (q (w 0x339c50a8a4b1119 0x8c429b8831151e 0xe2411685bb045e 0x216c3e587e51ba6) (w 0x1bdc0e287d7111e 0x28541878a748afb 0x1cbc38e872711d2 0x172c1978cba861f)) (q (w 0x1abe53a85310c3a 0x84235ac1371b39 0x8462388bc70546 0x1ea416280ff0621) (w 0x7b410387670422 0x1c7435a888d0d5e 0x23a42be888b0e5e 0x1ca4399866f0e4e))) (q (q (w 0x263c40c85dd0be2 0x9dc113829d0fae 0x1ffc02a8d711126 0x2e042a242c5884a) (w 0x29d453e85970706 0x23a4399866f0ac2 0x17c4397871d0e4e 0x142c48543838bba)) (q (w 0xf5c03d4545897a 0x84403087a901fe 0xe0c0f682070ece 0x186c1cf8545111a) (w 0x222c16284571a0e 0x1c9c33788e90afa 0x17742f887330e52 0xa744c787891032))))) (q (q (q (q (w 0x1ffc3eb885b0c12 0x15421288931ae2 0x17c2030c22704ee 0x1ffc44585db1bc6) (w 0xc3c237838281ff 0x8462ee85f10c12 0x12f435a850b13cd 0x216c40c8211111a)) (q (w 0x3fc26087ff040a 0x224c1138061108e 0x1e2421280551ae2 0x85403d42c5884a) (w 0x2540708bd9075e 0x313c17788310546 0x1d9c3d486bd00be 0x39407880e90e66))) (q (q (w 0x222c2ed87630be2 0x211c10282771ae2 0x1ee3c487ff1126 0x22342a281b91b39) (w 0x216c30488190706 0x224c42382051ae2 0xe7c3c4861b0ffe 0x115c683807b0982)) (q (w 0x10941138061058a 0x36cc692406180aa 0x6fc2f288310f52 0x331c423888d1b1e) (w 0x374c09481b7050a 0x1ee298888b0ab2 0x157c1518c190f51 0x1b942ca82ef01d2)))) (q (q (q (w 0x1ec6748205050a 0x1ab433786f70e3a 0x1ccc394872f0d7a 0x35c43ff85dd0be2) (w 0xe6429880551126 0x18843c48d071256 0x109403088970bfe 0x3fa03dc4251032)) (q (w 0x3fe02a84251ae2 0x17c4399866f047d 0x201a0dfc1290bb6 0x158425d814314fa) (w 0x9641518734842b 0x173c10a888d067a 0x1c34298861f0b86 0x6fc49e827d1062))) (q (q (w 0x1a3442d89c3027e 0x1ca437b87330cde 0x176c2f8872711d2 0x1d9a10ac129073e) (w 0x89e0f682071852 0x341c40c8847042a 0x35c43ff888b01fe 0x1ec03080551126)) (q (w 0x2d743d440ff884a 0x81c23882a30ece 0x1abc50a862b03da 0x17cc35a888d0ac2) (w 0x1ffc31286210aaa 0x18402a84251126 0x89c1c1421580f6 0x341c1cf8d8b111a)))))))) (q (q (q (q (q (q (q (w 0x1cbc474871d042a 0x18242ee85f10e4e 0x224c6b887ff10b6 0x1ec0308055084a) (w 0x211c07f88190982 0x3fe2128789084a 0x1ffc07f8dc5037d 0x206402a84251ae2)) (q (w 0x22320dfc4251116 0x14c42aa8a750d6a 0x224c07f820500f6 0x1cbc38e81bf0ffe) (w 0x10946b885dd0be2 0xe0c446421580aa 0x1894683839f1b16 0x35c442d8609042a))) (q (q (w 0x3fc102807b00c2 0x10943ff80551126 0x109440c81bf0982 0x23da030c4250f12) (w 0x22da03dc563066a 0x1fac45740ff9656 0xa240fc82f4837f 0x2f1c0e78266842b)) (q (w 0x100a113c8e91a8a 0x194440442679056 0x7bc42142898fee 0x177414286e51b5e) (w 0x2e436c8823002a 0x59401942c5915e 0x156608d8dee8a8b 0xd8a2b1c0c118b1)))) (q (q (q (w 0x15f6197804f0a32 0xe8a044c0890959 0x26f21d1c5210a46 0xa8c4a744ad8ba2) (w 0x1464197835c8c37 0x16f420784da86bb 0x16f628c89ac881f 0x13c1978d7506bd)) (q (w 0x13cc28088490c4b 0xd1418f46af8f8e 0x35fc027836106c6 0x46431246b589e6) (w 0x1abc42847359b3a 0x212c27b88488d5f 0x242568ae88f1f 0x37a41af83ad069a))) (q (q (w 0x12b6197804f0afa 0x4f23e5c4f3155a 0x1f5656587dd0432 0x34e23f5cc9f0219) (w 0x2122495cd3b0586 0x21224a0c8510a02 0x2eac4b087f711c2 0x2adc2f88a931ba2)) (q (w 0x222c3d88818937b 0x1524e1c7ff1062 0x1562128a93137a 0x1fcc3bd8ac30f35) (w 0x8bc43087aa93cf 0x193c39986ad11c2 0x207420b879c91c3 0x1ab435e89e711c2))))) (q (q (q (q (w 0x380440744178e66 0x282e32787f51066 0x193c35480fd082d 0x1ca44e18a0b08a6) (w 0x109455b85f10e66 0x9342f844179ad6 0x1566b580549387 0x13bc2f84417882e)) (q (w 0x20c45498d9505c6 0x223403087ff1ada 0x36c45d442e3884a 0x105c2a382e308a6) (w 0x10946e28dd885c7 0x17742f887330cde 0x4842948788882f 0x105c445832f03f6))) (q (q (w 0x17742f887330cde 0x18454987ff1032 0x7ee2128d6d084a 0x8964068225120d) (w 0x193c3ad8e010ed1 0x13be69887f6882f 0x151c19785151a21 0x193c1f380550a53)) (q (w 0x89202ac40503f6 0x8963f9864f08a6 0x39407e8a3519dd 0x8942f8872711d2) (w 0x193c35484250fe6 0x89655b82e708a6 0x170c2e780a704b5 0xbcc13b82a30c42)))) (q (q (q (w 0x41c20b82030ec6 0x1ca4072864f08a6 0x2adc2f887330d7a 0x114c32786a9044a) (w 0x10be229842e844b 0x241e5248d611419 0x14a46b5822500a9 0xb8c0fd864f07ce)) (q (w 0x375c51e4055880a 0x17f40fe818e83f7 0x285418782270286 0x63e39388e91a8a) (w 0x154c6ef8c5315d5 0x114c615893312a2 0x36e413b899e844f 0xb8e10285ff1266))) (q (q (w 0x2024400842d1019 0x267e59183188a53 0x1bfc4748d0d09b5 0x28362da85b30ac2) (w 0x226422989691039 0x338c4f68978947b 0x4246e78a391bc2 0x381a4bcc4530ca6)) (q (w 0x27b632285430b8e 0x292e2968d590485 0x1dec3f98ab5850a 0x27b44068529066e) (w 0x1c9c33786ff11d2 0x20042ed85f10e66 0x202440287f91ade 0x10943ff89790fee)))))) (q (q (q (q (q (w 0x2f1a294c40500aa 0x23a4130880d0546 0xc43fa845b0c8a 0x12c425b8727005e) (w 0x29dc2f8835b18b2 0x1dec2ee8045050a 0x171c2ea832304e2 0xcbc5ea8de90fe6)) (q (w 0x10144bc87f70a52 0x15440487bb1ade 0x14a621287ff08a6 0x20645a282631bb1) (w 0x29f429b85350632 0x158406c842d14e2 0x19bc449888f158a 0x1c9c37f88e90e66))) (q (q (w 0x35bc21280610be2 0x25e629485db00aa 0x25e43c4852b1031 0x176c2f887330cde) (w 0x14a402a8d6f1116 0x16e450a4979884a 0xe0c2cb846f0742 0x1c7439388e90dfe)) (q (w 0x15842ee85f10e5e 0x164c1e180788707 0x188c29885530aaa 0x7cc3b38d2904ee) (w 0x15841c181ed040e 0x1304447885b0c12 0x1ccc33780150f12 0x17742f8872f0e3a)))) (q (q (q (w 0x15562df851e80f3 0xa1412182ef1a52 0x1bfc03c8ac5040a 0x1ccc39386bd0cde) (w 0x5402285dd0be2 0x1c4c40c85cd0f12 0x1094447885b17aa 0x1f203cc32f1bd2)) (q (w 0x4141eb835b0772 0x7b410387670096 0x211c56288190706 0xee6212885b0c12) (w 0x17c02583d70735 0x3a407887a90ece 0x81440c86e501ca 0x1e468387890772))) (q (q (w 0x35bc4bc84c1065e 0x15444980610a52 0x34bc55c405f884a 0x21441cdc65300f3) (w 0x1e442443b9880a 0x101403c4979880a 0x17c439489691022 0x114c6b789790bb6)) (q (w 0x98c6ec881080f3 0x29c453e8319168a 0x23a429b8535085a 0x1c9c06c866f0dfe) (w 0x15842ed85f10e66 0x194c562884d1092 0x35bc21283b900f2 0x176c4b48c0680f3))))) (q (q (q (q (w 0x358a4bcc89f1046 0x10b438f833304e2 0xb8c20288271a5a 0x1af44b486ff0e3a) (w 0x1ccc39487270e5e 0x114c4bc85db0be2 0x228c108878a92d3 0x8144b489ed1036)) (q (w 0x14742298d6f12f2 0x17c03c82e70172 0x1e42108c0550a52 0x1ccc33788230a56) (w 0x35bc44f85db0be2 0x9c41a6496980f2 0x37a41b1835f07a6 0x1f040bd8327006a))) (q (q (w 0x14d44cf40358252 0x10b45388a7d0a6e 0x8144138a9d14ea 0x23a438e8035037e) (w 0x1cbc34686f70dfe 0x17c439987290e4e 0x1546b784050bb6 0x14a4102805f0c8a)) (q (w 0x8141c1878a806b 0x25a401a88a31036 0x2e403c82110c8a 0x17c2948d6f0c12) (w 0x165a01ac0550a3a 0x1cbc38e830f187a 0x941ac40798ac2 0x375c60b402586c6)))) (q (q (q (w 0x89a0bdc8510ca6 0x373c57841fb83f6 0x169403c421190aa 0x1bfc11f82430b7e) (w 0x17c439987270cde 0x1c5a113c5610bba 0x1e453a85f1141a 0xe141bf801280f3)) (q (w 0x2041d0894302ee 0x5cc2dd85b90bfa 0x28540c7814902e2 0x116c07f84950342) (w 0x29f42c983c3095e 0x1a3437f88e90e3a 0x1ca439387310e5e 0x7f42b080b90e66))) (q (q (w 0xd6a009c07903e6 0x1c0c26d8333015a 0x12dc22d8a150e96 0x1c5c2c983c3095e) (w 0x17c42d985b5141a 0x1584113877d0026 0x14c42a981fb0422 0x35bc1ee861d04ee)) (q (w 0x2f542e6832f1bd2 0x1d7a009c17b08a6 0x7b4103802b18ea 0x114138838306b6) (w 0x2b1436688110f02 0x2e40bd80130ca6 0x13046b784250c12 0x1e42009c32f1bd2))))))) (q (q (q (q (q (q (w 0x208c5bc87ef14ee 0x171c1738e068103 0x12da0b9c45317aa 0x31c4413879514ee) (w 0x204102807902e6 0x4c1978de91ade 0x154c29880550a52 0x114c5ea85cd0c3a)) (q (w 0x27a203cc03500be 0xb14121852f05d6 0x1af433788e908b6 0x29dc39987270962) (w 0x17c400a8271050a 0x22f42ee86d90f22 0x20605c88af1046 0xbbc12185551085))) (q (q (w 0x1e543698285002a 0x188a0b9c8910172 0x14c426a81779352 0x1c740df817314ea) (w 0x1cbc35e866f0dfe 0x17742f887330e4e 0x5ce102832f1ade 0x242a981771b3d)) (q (w 0x114138835b067e 0x17341978de90e3e 0x5de2298bd50ba2 0x37a46b7808102e6) (w 0x2f542e885cd065e 0x982009c01308a6 0x19140094081813e 0x14a402f803500f2)))) (q (q (q (w 0x194c51e401380aa 0x176c2f887291006 0x223402a8d431132 0x207201ac4250026) (w 0xd4425878d0a56 0x176c2f887330cde 0x1544018d431132 0x373c64240358026)) (q (w 0x37a4329861d0aa6 0xd45ea85cd065e 0x1094009888d08a6 0x20d416a826080bf) (w 0x316401780310f5a 0x1b94142835b01d2 0xc8c3c6804504e2 0xcbc6f487df02ee))) (q (q (w 0x2f542e885d50b8e 0x17c425820508a6 0x350c40188a9006a 0x109402a8013111a) (w 0x2a4c3848b968027 0x1c4a01ac425108e 0x2f1c1518055929e 0x1ea44ef84711062)) (q (w 0x20643eb8603151a 0x109401a8893108e 0x1c9c47487330d5a 0x20c430d8bc680bf) (w 0x1ea203cc9df08e2 0x2b14389807919fa 0x1c9c35688e900be 0xd444988190e66))))) (q (q (q (q (w 0x222c2ed85f1084a 0x21aa02fc04f084a 0x944151813f0b06 0x363c418822f049e) (w 0x4b440340798fae 0x227419b81cf0ce6 0x10b45388a7d178e 0x176c2b0847113be)) (q (w 0x1bdc39986ad0976 0x1c9c47486ff0e52 0x363c6af8078813f 0x1ab404f88971986) (w 0x223c0b785f10e66 0x224c44585db0fae 0x1f5c54687a9073e 0x109468384571032))) (q (q (w 0x240c049871280f3 0x17c20b9c04f0f52 0x1e45628173013e 0x224c02f8d07073e) (w 0x211c2ed8819006a 0x109444789351116 0xd605c801302de 0x146c1f3898b1299)) (q (w 0x10945498bab0f8e 0x1e601a801300bf 0x1b6c3af83cb0b25 0x4b413e803f1286) (w 0x340412282430d9a 0xa5c4148781045e 0xccc09f87a11936 0x10b45388a7d013e)))) (q (q (q (w 0x1bfc474871d00f6 0x1ccc393872f0cde 0x176c426816f0be2 0x212442885610976) (w 0x2044202839b10aa 0x4c202839b13da 0x1e455680350172 0x25d429a814e806b)) (q (w 0x1f54389403f8b26 0x19bc6e388310a36 0x176c40c85f10e66 0x206203cc4251116) (w 0x17c4399866f1b8e 0xa14637409f8bb6 0xa8c0b9c789029f 0x10946e5417785b2))) (q (q (w 0x109404f888a82f7 0x2e6c0bb87a8813f 0x1f5c20285e910ba 0x102404a883882ef) (w 0x158421687a914e2 0x23a40bb88971902 0x1ccc39386bd0dfe 0x109444985db0be2)) (q (w 0xb740b987a882ef 0x1ccc35e80550546 0x20640bb85f10cb2 0x176c03c809f1062) (w 0x4c21289351116 0x316202ac03505ce 0x27e3ca8079850a 0x5ce3278c6908c5)))))) (q (q (q (q (q (w 0xaa4634879908c5 0x5de32782e70556 0x31241a6800702e5 0x193c009840518d2) (w 0x23a451a82f0831f 0x17c439987270d7a 0x1d3a0f9c0e50bba 0x1c9c48385f115ee)) (q (w 0x11c40468b570d6e 0x5dc0c781f30f3a 0x193c6e880e501fa 0x114c1738013084a) (w 0x27e04f8826831f 0x304c2058bc71b85 0x1c9c356866f11d2 0x92c2ee85f10e66))) (q (q (w 0x2345ab41f38556 0x10245e341fb88e2 0x23a441181fd885a 0x176c2f887270dfe) (w 0x27c0f9881b0556 0xd4173818f13da 0x2e7c624418f80aa 0x1c4a641f3920a)) (q (w 0x146c1f381f31316 0x10140f9c64f08a6 0x1e52108c0550026 0x33ec0574227829e) (w 0x1edc4418095058b 0xa8c4a786d285ab 0x17c439986bd044e 0x20fc2ed882705aa)))) (q (q (q (w 0x4c21289ed1146 0x63c02a803505ce 0x69453a42278422 0xcdc36d88070ce6) (w 0x10b403d8a7114fa 0x176c41d88370ac2 0x1bfc39486f70976 0x1cbc38e872711d2)) (q (w 0x253c64d87a485ab 0xa9c15782b105aa 0xfa16ac16f0546 0x29f419b845b17f6) (w 0x2f1c03d80fd14e2 0x20dc3cf8561085a 0xb542f8403f9076 0x53c3c8407b8bb6))) (q (q (w 0x1bfc47481fd1046 0x17c439987270d7a 0x326c3d942d58bb6 0x23a438e81fd007e) (w 0x5bc393872f0dfe 0x176c03d82d50be2 0x33ac40d403f88a6 0x394083878b0ed2)) (q (w 0x227c419804f1a3a 0x63c1088227007e 0x15405c80350026 0xd40f98aac806b) (w 0xd6009840500aa 0x33da01fc78310dd 0x163467c84530162 0x1ee28c84ac80ab))))) (q (q (q (q (w 0xd60098035080a 0x1240838991015d 0x15632780548163 0xe6a0c7c4831b09) (w 0x10144258df500f6 0xd4212888d0026 0x846322822a83fb 0x223400988ad02e6)) (q (w 0xb9c01a87df084a 0x37243c6422783fa 0x53a115c1fd006a 0x326c3c687ad0562) (w 0x1ccc35e822b106a 0x22642ed81fd0be2 0x4c212888d044e 0x1ec01a881d006a))) (q (q (w 0x7ca03dc4050026 0x4c20287cb00aa 0x1ec01a8425111a 0x284404c82fe8027) (w 0x24f4418871302ca 0x4a42f887330cde 0x1ffc44585db0026 0x109440c842500c2)) (q (w 0x9d201ac425108e 0x1ee438940558586 0xd601a84250026 0xbbc0d780e90531) (w 0x16fc11a814105e6 0x18643089ef0552 0x376a03dc1291279 0x1ccc33788191b8a)))) (q (q (q (w 0xd444585db0be2 0x1ee46d24141884a 0x20c20d7c5130fae 0x4c40c81af02f6) (w 0x17c43998141006a 0xd6212888b0bb6 0x19e42d0859d1b0d 0x57c4a9836109d6)) (q (w 0x13c6838713068a 0x28ac63184f31836 0xd60098425006a 0xe6c424807b1021) (w 0x283a0a0c405006a 0xa8c11e417b95f6 0x8c40b282610a6e 0x365c11f86cd045a))) (q (q (w 0x5ec42a87371672 0x4a40a088290bda 0x1fdc42688491022 0x10144de839b0772) (w 0x4c05c8453084a 0x1ca437b87330cde 0xd42f8872711d2 0xb7c6684141956e)) (q (w 0x5ee322862705ce 0x26044f382e31b25 0x1a6c298817b1ab6 0x13642ff8c2b0c8a) (w 0x18446e417b88a6 0x3fc47082031036 0x10bc22d89e7082e 0x374448280fd020e))))))))) (q (q (q (q (q (q (q (q (w 0x23a422986090c9e 0x1c740a0817b0e4e 0x19bc39486f70e5e 0x17c439986bd0d5a) (w 0x1860098035156e 0x2034451807b104d 0x2adc2f887330cde 0x2bc0228dbe835f)) (q (w 0x92c60988830106 0x1c7c5e2875a83e7 0x814179877d01e2 0x7cc3f988230f3a) (w 0x1840d782ab03f6 0x1c9c009842502f6 0x1ccc33786ad0d7a 0x1cbc38e87290dee))) (q (q (w 0x50455b80350be2 0x1ca41128a0a80c3 0x50455b80350be2 0x1f0c6b3417b80c2) (w 0x356c1ff84b7014e 0x114c2ff86450a86 0x209c2958794835f 0x1ccc337880d1146)) (q (w 0x7ce55b81af0be2 0x1b243bd80151569 0x2e440288011012 0x8fc0a9879083fb) (w 0x1a3435e81290a56 0x1ca437b87330cde 0x1c740df872711d2 0xbba0a9c5f10e5e)))) (q (q (q (w 0x541428d29055e 0x227c3658d9b040a 0x13640fe81bf02a6 0x1c7447486bd0172) (w 0x1840bd81f30e5e 0x1ccc33781410e4e 0x4c01a8ab70be2 0x25cc2c48d1e82a7)) (q (w 0xbcc151826101fa 0x104031875b01e2 0xd140198c5f0f3a 0x1df438f8165008a) (w 0x203c10285ed1582 0x7cc0a987f31046 0x504030817b035e 0x114c2f887330d7a))) (q (q (w 0x18601a8013156e 0x1e8414b8cd70d99 0x13c289885513be 0x1722031c0131022) (w 0x50602785131546 0x20a42f88bdf00c5 0xe6c3e382110282 0x4c55b840500be)) (q (w 0x5ca02fc061006a 0x4c313821114c2 0x18044a44063806a 0xed40bb849b05e2) (w 0x24146bc8c4901ca 0x114c202864f1ba2 0x4c2898063006a 0xa0c5c8415385ce))))) (q (q (q (q (w 0x2cb431781d318b2 0x271c203840b1732 0x1ccc356822f1826 0x17c439382ab11d2) (w 0x1c7c0498dc082e7 0x27c0fd81730f3a 0x144c027806302a6 0x17c439987270d7a)) (q (w 0x5bc0098ab709b2 0x27e02f82e700c2 0x18044a686190c41 0x31241da849b1316) (w 0x193c4828d7907ce 0x50441f415388a6 0x5452541738fe2 0x20dc41986e91be6))) (q (q (w 0x5020bbc2e71076 0x5da0a0c51312aa 0x1ccc393866f11d2 0x5cc0a0880f0be2) (w 0x27c289806302a6 0x2e4030805f05ce 0xd40098405156e 0x1860b2808080bf)) (q (w 0x1fec056832114fd 0x30dc5da864f0d52 0x18c0a9408188a6 0x20427984051756) (w 0x18e009803500be 0x3c43b785010ed1 0x8bc6be828513a6 0x2a9c0a08aa90556)))) (q (q (q (w 0xe6c10883e90d5e 0x20403186b5154a 0x17c0098405156e 0x12f46c44035806a) (w 0xd4009850b0e6a 0x22b46fc88a28027 0x17e3a38d04806b 0x18e40682ab0fe9)) (q (w 0x2062fe82b50c59 0x4bc33482790481 0x178c0a886850d02 0x8dc127808f13fe) (w 0x8bc356866f137e 0x27e04e8922811f 0x2d2427389d50345 0xc1c2e586050c0e))) (q (q (w 0xb3432585731592 0x4be6ea889a815b 0x5061a0851309d9 0x22041fb8b4d0d8d) (w 0x265c2f84151906e 0x207c5c6884c82a7 0x5de27f870482e7 0x2c820bdc5751509)) (q (w 0x6441b483e10b16 0x6fe10287f4835f 0x9a20f9c4670949 0x112c25840b38166) (w 0xcbc13341fd88f6 0x89604e82608423 0x89e44a88591141 0x8ae29985030b29)))))) (q (q (q (q (q (w 0x13a4273803102cd 0x8f6322865c846f 0x18041f38bd51ab5 0x12bc134c3f9089a) (w 0x4c4224275889a 0x47408f85d6852f 0xb5623b82748533 0x1f4a16cc479176d)) (q (w 0x9a425b42df8026 0x9a60848653089a 0x9aa171c33b0831 0x11f4171426b88fa) (w 0xbae23e8b9485c7 0x321418f89470ed9 0x21f217fc00916f2 0x2fc2187c7fd0a0a))) (q (q (w 0x1fbc6a743838bde 0x194c5088a3908a6 0x13c2134c10904d2 0xe6e2f584190ba2) (w 0xa1d0c31f18f1 0x28e46e640038bce 0x194c08482eb05aa 0xf2e2e18ad28773)) (q (w 0x185a203c5b70c19 0x135a204c6130b66 0x24ea20bc32f0a32 0x1b2231c57f068e) (w 0x2054412406d877a 0xdd21dec763155e 0x131a1bac5e708fe 0x1d2c37b87030d86)))) (q (q (q (w 0x32942b08a030e92 0x119e29985df0976 0x100a294c04b0eb5 0xa44420452f88a2) (w 0x17cc5d3841c8aab 0x106220ec5c30b9a 0x32a22bfc3210646 0x17d4526458388b6)) (q (w 0x176c647459d8556 0x176c60587548b43 0x2b422d0c5a10e7e 0xa1456a43c7878e) (w 0x276c13683028b4b 0xc4418681b30346 0x2dd216dc2cd05b6 0x17dc65643038472))) (q (q (w 0x1f746d245b78bf2 0x174454c823e8b93 0x183c21f853117aa 0x1faa301c32f0c22) (w 0x284409a82fb00e6 0xc44a787dd1596 0x18942be835f1a16 0xbee0278519065e)) (q (w 0xd0408d811f09d9 0x32e2303c7d30bd6 0xc7a306c48f0912 0xd042f583590822) (w 0x185e00988168c27 0x27843f485610de5 0x67c00381930ab2 0x47c08d8a5c8c33))))) (q (q (q (q (w 0x189614382ee8c37 0x17fc14cc3f70531 0x17d4522862a8cbb 0x2abc4e546858bb2) (w 0x1ad614387be8d5f 0x30b223ac6e708e9 0x89437446c388fe 0x1c08e82a30556)) (q (w 0x19b411546c78236 0x1b2c3f486c9040a 0x1c285850f0a26 0x2fdc3dd46e78bb2) (w 0x164c19382050786 0x1c0e29985a10b2a 0xabc307838b1a05 0x17d44e58b85054e))) (q (q (w 0x1c0c36c8a610d0a 0x1cbc46988e90e3a 0x17c436587290e4e 0x1b9c30386b51b3a) (w 0x1f8c3e68119000e 0x259c3dd46e78bb2 0x367436585050e07 0x13cc08c80070e0b)) (q (w 0x17b46a946e78dce 0xaac15886e90f32 0x46c003811d0546 0x1d1e37387de8e13) (w 0x1f7c00386e70d99 0x1e64477893e8dcf 0x1b4c37482a90eab 0x47415186c7044a)))) (q (q (q (w 0x1d7e00386e10236 0x1d5600387550dc1 0x3bc17083750fad 0x17c439986bd05e6) (w 0x1b340cf81990496 0x32400380130dc2 0x27431a841a85c3 0x1d5417086e9044a)) (q (w 0x1d7c370811b023a 0xb8600386cd0026 0x1ab44748cff0dd1 0x1ccc3938083013a) (w 0x16241dd85f10836 0x176c3af82e10fe2 0x1b2436587e9040a 0x504279850b0a1e))) (q (q (w 0x1b8430385eb0682 0x157c37387ed0026 0x1b340cc811f0236 0x186a170c7df000e) (w 0x8142ce43758682 0x1b2c3f486c90d6a 0x1fb4285850f0a26 0x26ba2cec0070026)) (q (w 0x183c4328c0d0a7a 0x1af446986cb05de 0x11ac39987291b3a 0x32a42f886b508de) (w 0x17643f187cd0232 0x17d43ef87090e8e 0x186e00380130fda 0x1f4c08c859d0e0a))))))) (q (q (q (q (q (q (w 0x16763ef800706ea 0x1ba230dc4f30c35 0x186c27485ed0b3a 0x1f4c08f811b000e) (w 0x1efa2cec7df06ea 0x1b2c3f486c917c6 0x13a4285850f0a26 0x1fb42ce86d30bca)) (q (w 0xb841ba87d30026 0x1b3408f811b0fbe 0x146c36c42e1800e 0x1b2c09488650f76) (w 0x90c11f85bb0c06 0x19bc46980070e3e 0x17c435a87330e52 0x4c3f685d909e6))) (q (q (w 0x1c0a2cec0070d9a 0x1ccc337823f0252 0x1c7c3658d7b0be2 0x4642ce86b5135a) (w 0x176417084d9023e 0x1c36680130fda 0x316439686e88b3b 0x1c37086b5000e)) (q (w 0x3164374461b89ee 0x272231ac0070bde 0x1f5a35ac0070676 0x29c498807701ee) (w 0x11f424883af0152 0x1b1c20f845b00de 0x1fc435a841906f6 0x18d414c865d0c02)))) (q (q (q (w 0x312c02c800b050a 0x64c27b861b0fda 0xfdc36682e10332 0x1be2ee80070dc2) (w 0x26b2054c5e70cb9 0xa6608f811909e6 0x1ccc003866f1b7d 0x17743ed82990be2)) (q (w 0x8941428b2885c3 0xb8400582050bde 0x26b428a86c90fd2 0x17c439986bd0b7a) (w 0x177403787db0532 0x47c08d8119023a 0x1efc00386cd0dc2 0x1224247837a80df))) (q (q (w 0x17fc3218a52844b 0xe9e1d3894285c3 0x35ea037c59d00dd 0xdea14cc4d90532) (w 0x26b22cec48b0922 0x367c2ce841b06a6 0x2c12182930fda 0x47c08c8007015e)) (q (w 0x26b21a9c06f01f6 0x16f608f81190a2a 0x2a1a9c22f06a5 0xa4c005461b989a) (w 0x186e003861a8c6b 0x51c3dd861915c5 0x1bc15e8469049a 0x1eea32ec72711d2))))) (q (q (q (q (w 0xccc3d888f70c32 0x16741a9841b0d96 0x1bfc32e879911de 0x17c439987270cde) (w 0xa6462580a90fe2 0x4c37083b90fae 0x2a62ee806f000e 0x17c4399866f0c35)) (q (w 0x1fb42ee822f0532 0xf4c1bd40a98152 0x12cc25a844b08a2 0x16762288a3686a7) (w 0xd4c241847906f6 0x195435443538c9a 0x11c4654461988a2 0x2b6448f82a30f4a))) (q (q (w 0x1fc408e819310d2 0x1f4c00987ed14a2 0x1c374806f0e5a 0x1eec0f680bc823b) (w 0x46429984671406 0x18d46ec40bd8236 0x1b242f887330cde 0xa6400987ed0bba)) (q (w 0x247c42f4467800e 0x1fa405e84710f32 0x4c3f684670ab2 0x1ba439687d30532) (w 0x1bc52887f1000e 0x2f5408b84d4817b 0x2f43ed85bd065e 0x4640c9811d0b8e)))) (q (q (q (w 0x1f4c14c8013023e 0x2a400386e90e5a 0x46450340a98f7e 0x2f6268855b023e) (w 0x2f208bc5331a41 0x2f608f81190326 0x1de208ec2b51689 0x1b2c37c82998526)) (q (w 0x27846ce871f0d92 0x64c03780a90fbe 0x1fb40cf8119000e 0x2c341128c34833f) (w 0x1b843ef832b06ea 0x66400384250152 0xdd41dd8b0c8333 0x37a43ef8c4b06f6))) (q (q (w 0x4c0cc86e10152 0x666003858d033e 0x35fa081c103147d 0x12ca05ec4f3017a) (w 0x89623b819f8896 0x1f7c3dd85eb0281 0x47c08d84fb0a0e 0xaac4ee8c4e8283)) (q (w 0x2f21bac5d90bea 0x14c465040bd8b1a 0x234c432860f0fb6 0x47c08c85f10e52) (w 0x1fc42fa871f0bba 0x1c00980bd0fda 0x4c3f6871f0532 0x112c1bd40bd800e)))))) (q (q (q (q (q (w 0x4241a9429988a2 0x1bc0cc83538fae 0x322a05ec0bd08cf 0x20c374822f057a) (w 0x1e942ee89a30f92 0x1e92268c3f7124a 0x249422d8559948e 0x1562268c3f709a2)) (q (w 0x1ba22acc45b0902 0x1fb42f5872d09a2 0x1f5c05483b90fbe 0x1b840a0871f0332) (w 0x1c23387f1017a 0x5062258bd4817b 0x1ba0ccc4811625 0xe861d080bd817a))) (q (q (w 0x1a12233c5eb0de5 0x1b4c268c4fb0ac2 0x10642f585e70de6 0x1b4405e83230642) (w 0x13ec647455b8742 0x97c379874b0bb2 0x304c38f461b8bd6 0x1ba4497874f0d5a)) (q (w 0x186c20f8083013a 0x156c22d847f0da6 0xc8c19083a10da2 0xc8420f43a1817a) (w 0x33622adc0bd0646 0xddc1d0867901ea 0xe8605e836b06e2 0x179c37482ab0da5)))) (q (q (q (w 0x2c2c3d2461b8bde 0x1b4c15582b10dd2 0x186c05e83230642 0x124c21146358742) (w 0x101407787a511de 0x197436186788cbb 0xddc1d0861b0c6a 0xc8c1b583710642)) (q (w 0xa1438f43a1817a 0xe8431ac2f10016 0x2746df871e8cbb 0x1ae44ab85e70ab6) (w 0xa1c5bd465d8cba 0x124c2bf46b5845e 0x2f42f382a90f4a 0x2fc4374465d8cba))) (q (q (w 0x179c19183210cba 0xfa464e465d817a 0x82410287230d92 0xc7c5ab86b705e6) (w 0x1b4c1d080bd0642 0x27424c86e90cba 0xc8420f8083012e 0xddc1b8865d0646)) (q (w 0x18d2179c45b017a 0x1b0e3a786358d7a 0xbcc2f586f3178e 0x197436983a108b6) (w 0x1b1431a873285e7 0x197436983a10d86 0x17bc2f586e90de6 0xbce05e82f30afe))))) (q (q (q (q (w 0x186c15888ef083d 0xc8432e86d305e6 0xbce20280bd0646 0x27447782bd0dd1) (w 0x177438f43a1880a 0xd94364457f8be2 0x3ec2bf8727092a 0x1bcc15e84fb0f4a)) (q (w 0x107c2f785eb0dd2 0xbcc57583230642 0x2f41b5837706e2 0xe8420d845b0742) (w 0x1b42179c0bd0642 0x7942c443a19822 0x125230dc4ed09ce 0x10fc201449589fa))) (q (q (w 0x13ec30d86f289fb 0xc84192858d09e6 0x13ec23380bd06e2 0x20c20d44678c4e) (w 0x1ba431585bb049e 0xc8439986ad0bde 0x1c9c4748bc708b6 0x2f423385610afe)) (q (w 0x186e17985eb0de6 0x26fc37480a30ab5 0x1bcc2af84f1027e 0x23a45e3862f0e3e) (w 0x1ccc39384990d5a 0x32a4368857f18f2 0xc8418f832508b6 0x186c313837706e2)))) (q (q (q (w 0x106405e82f308ce 0x2f419183210c36 0xf3414d872285e7 0x2f4190831f0786) (w 0x12940758cd88537 0x1e9422d87310de2 0x19e427e829b0926 0xdc417986d308fe)) (q (w 0xc7c191837706d6 0x12c1f7429b817a 0x17c4279835906be 0x163438f85dd0536) (w 0x1b4c23f8321063e 0x2f41b5837105e6 0x2f419183210832 0xa6e17986d30bce))) (q (q (w 0x2c14989f70c05 0x14cc6cb42f38bc2 0x19bc46982f30d96 0xe8464b87330e52) (w 0xbce05e8323063e 0x2d2c17984250cf1 0xdac1b883770536 0x111c07c42f3817a)) (q (w 0x10242c9812d0bee 0x1c745ed8c3910ca 0x1ca439786f711a6 0x17c414985330bc6) (w 0x2f41918da68743 0x2d2c009845888cf 0xdac1b883770536 0x1b2a14dc467017a)))))))) (q (q (q (q (q (q (w 0xf0c27985190742 0x1784027835b06be 0xa6c60886d10016 0xc8c190831f062a) (w 0xa6e05e82f30d92 0x1bcc289804f06bd 0x2f4190831f0536 0xa6e38f82f30d92)) (q (w 0xa0414a8cf51285 0x192140c4470882 0x30ba179c48501fa 0x424484431588ee) (w 0x119e076895c8743 0x2e1213ac64504e9 0x183a0cbc1970ace 0x124e3338cad052a))) (q (q (w 0x17442e28c2f0649 0x2f34140886489fb 0x234c29985f5072e 0x1c7439388e90e52) (w 0x26437042818e5e 0x15fe02186e08ab7 0x12ec28f8b1f05d9 0x1c9c37f87330d7a)) (q (w 0x178e14d8b7885db 0x3322301c3df04e2 0xbd230dc95711a6 0xea31ac20301da) (w 0x1a9c26f8179066e 0x21dc45b880d1ae6 0xd1c0bd403b915a 0xcde0a389f282f7)))) (q (q (q (w 0x1b7232ec2850f29 0xa1c4fe46a78916 0x81431246c38bc2 0x3f468982c48c4b) (w 0x2a7c11786c28d8f 0xa4c3ca46e7907e 0x6540dc8a588e07 0x16ec43241958322)) (q (w 0x1c262458af08e0b 0xd7c391c4f30be1 0xcbc36980450686 0x1d3e2ee88268e8f) (w 0x11dc198852f15e1 0x1d1a297c3f708fa 0x2d3441f47478e9e 0x1d7e49e86d30eab))) (q (q (w 0x1de61fb8121104e 0x1d7a3c1cb4d0da5 0x19bc3bc475f87ee 0x10623a3c7470e66) (w 0x10662f584e70776 0x2882273cd3716fd 0x228a3bcc5eb068e 0x1ca44918ce10cb6)) (q (w 0x338425d84c90dee 0xfdc0908923115a 0x1f8419388a30bb6 0x1ec625d87d08f33) (w 0x1b4a3ccc7470f31 0x2ff41a0835f0042 0x209a3dcc4f319c2 0x17c4399866f0ebe))))) (q (q (q (q (w 0x1ee445185db0242 0x34623a3c7470f32 0x894578475f88a2 0x32ca112ca410ebe) (w 0xa8c45e894f167e 0x20fc17a82f10412 0x209a058c0b10ee6 0x255c3ccc121047e)) (q (w 0x209a058c0b10d72 0x22fc09087b70dce 0x2c4363824b0026 0x22fc1468425112e) (w 0x2c63a388890026 0x22f469e82050ec5 0x11436946e7901a 0x1fa3e1c8590f73))) (q (q (w 0x80c3b981070096 0x1f9c09c876303da 0x1b9c40683e70f86 0x4e6212889680ff) (w 0x22fc2ec828d00fe 0x1d1c44480b10026 0x16c03a407f8f2a 0x12c36981bb026e)) (q (w 0x3c407487730f6e 0x12e03f80e50f2a 0x3d43db86c7112d 0x1fc025879501d2) (w 0x1d64c882c48097 0x245a03fc7231889 0x22fc2ec807f0302 0x2c60d8819480ff)))) (q (q (q (w 0x4f44ab872900fd 0x2bc0178827127a 0x2c436980431462 0x42436380750496) (w 0x1d1c44480130242 0x222409c804b10aa 0x4e4444404b8e8e 0x1f0c45e40758e8e)) (q (w 0x1fe00988bf192e 0x1e5414987991222 0x203403a88270276 0x222400988bf0096) (w 0x284441f404b8e8e 0x424399866f0e7a 0x1fe03f880c80eb 0x112c2008ae515e1))) (q (q (w 0x1d7c02283e70d52 0x1d464b88bd0caa 0x209c36987950526 0x42400988bf101a) (w 0xa3407882f480eb 0x25ac03f87e68163 0x3c405886e50d76 0x20341018013117e)) (q (w 0x1fc3f385f08273 0x1fe00988bf0bb2 0xec15185ed1679 0x20fc4c881ef05de) (w 0x8b42df82310466 0x5409c8d29024e 0x1e5411f82430e7a 0x209c44882870da6)))))) (q (q (q (w 0x1af4346866f0dfe 0x215403f87330e4e 0x4c45f85d900ea 0xee4068877116e) (w 0x104c45187e70c61 0x203441386d30f2a 0x1d601d88890e9e 0x20fa03fc6550449)) (q (w 0x228c29787c918b2 0x209c381880d0df2 0x22fc03f88bd1a7a 0x1d442a83b90212) (w 0x1ec201dc03b1112 0x1c1412340758252 0x1bf437d866f0e82 0x1fe29985e117b6))) (q (q (w 0x1a8209cc3410ed9 0xfdc3c14181850e 0x4341ea8708832b 0xd0c4dc8d6312a6) (w 0x146c3f086d306ca 0x6341108223009e 0x6c628d804f0312 0x10c41ea83e115e1)) (q (w 0x228a0ddc40306b6 0x6ec193832f00ea 0x209c1a1822f0836 0x22b40ca883f0da6) (w 0x1ee41fb87e11246 0x20343f089231ae6 0x109444483f70362 0xcac49d0096)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51177630859696522518938014279056539652),(1,1148541614467727558),(2,1805979735667294212),(4,119860593524871),(5,1097756),(7,886396201694690895436865437737),(9,2072663),(11,49187399129987718660769329979488239625),(13,13208337187768711176199),(18,127557309071495),(26,628943061603883831368224251945),(29,139653077598334),(31,13208949690512576405571),(32,8523220008206863573127),(37,17047003262),(41,386578382959305066761281567925472439017489),(42,9224241334949502181530),(47,34897321296803364116982549395270428462564669423647),(48,74357461157846294518292615),(49,9371765736939972976680),(50,999912927468445831),(54,1004398385019617423),(55,1573027),(56,9408663730893022838934),(58,31435871794160492026937385),(60,468410099065856029),(61,1387164214258737193),(63,37783101291044111051563044),(64,1720444882952609847),(67,1157564199972110388),(68,14647106643980540108804),(71,4828255632155160073100154185134072239816556584),(79,127008023134391),(80,1108003719927292039),(84,1335399),(86,631423777865825845540898136226),(88,11806479192864883712017),(89,1032478867289171909012273487901),(91,1753254225954763819422961832527388271059811970501207703556),(92,67),(93,15369732311),(94,1335409),(95,2576175538829464527169595507990557),(101,15302271141),(102,9482446177196128600118),(106,1148557008569901229),(108,113945944480639660375973929),(109,8191250673024489439367),(123,711647912471830561),(124,279808000370424893023302664236),(127,210023767433310),(129,9445746393866908999839),(135,1148557009375518910),(136,1148550411231920335),(137,1612345298226036774),(138,1612349146651205670),(139,128452980529036716476596272),(142,1720444884026351671),(146,17614319690372888063741565640026431525),(151,7221102354620742551817084098486313),(152,421971238626495623837783361260723659489286),(153,10773389486384832880644),(155,11544101029),(156,1085494518890553540),(157,15302197413),(158,15302230181),(160,125909182669010),(166,11437445226701466550279),(167,11806208975238309601309),(168,7181353014),(169,25569427560),(171,8892375574860163776647),(172,5192928280801167231442936556495010),(176,626455997522892332621903347847),(179,819750800968704134),(180,1035927981531660455),(181,1035923583082487942),(182,1035927981531652230),(185,14020390255875379265643),(187,4280140077691052802089),(189,74357830281905344760963279),(190,126455716831369),(191,13208422760010325221414),(192,57730820095070264940183584),(193,14020097521899197530172),(199,9408920465212465315952),(202,139654150996065),(203,945897415875471082712038236208),(204,123709488029855),(206,1396207697866973237),(207,1153045214564933792),(208,945894393560867997995703713830),(209,102266259734690),(213,307041168638461097597651427356),(215,76775681921134051743604901),(223,6715371509694444519473),(229,1026940575633997924),(232,1396146124410445839),(234,32039854985043497856811012),(236,128452426897000134244352014),(237,130857387729111),(239,9408979020804250853545),(240,5192905994554511962466671706652840),(244,631424986754742959874925396127),(248,11363757363134139375652),(249,106389051208812818512216095),(253,15237582609869884022815),(254,1013430326641557663),(263,5192923329041194462796328870584482),(264,127558718554280),(266,11806208965891655467037),(275,9298244455434923311200),(277,111225787599531549271654441),(283,609138438975003871658447847592),(285,12215279771),(286,631425893449107672498691563726),(287,169328817643556),(292,314474553079809160784370073648),(294,13909417040410885677094),(298,1148557008301383839),(299,104465886920854),(303,1720444885033271358),(307,1044961022396891304),(308,139103321989303),(309,1153045214430683343),(312,123709689569415),(313,105015844151461),(314,1148557008301703387),(317,14020088509751603241019),(320,7646782895129759540974500065067037),(324,9482765956958927716392),(331,139102583783488),(332,123709890871459),(333,1097841),(355,1148524020670759074),(359,106113543618696),(362,1153060607929049303),(363,1148522920622260386),(364,77380661420837475651690679),(365,633902377732338309335967088800),(367,16980295843),(368,1148557009375502524),(369,1108009217821393103),(370,1144019320927789214),(372,11363649245956488470569),(373,1153045214095073440),(374,933438225492970886117168898080),(377,123708950962311),(381,8449617709735532109986),(382,34155991763765507312132125),(383,557138912068617926374031491174),(385,8892199938873414262946),(387,9445881521099197178046),(391,1026938374059794518),(394,9076811514592211124359),(395,1108003719927685303),(396,17614360255194815450199064448174727207),(399,13221773446),(400,13355991174),(401,14161297542),(402,1859718),(404,1387164214124494853),(408,125908712800453),(411,11437445226701668032534),(412,1468220762757849094),(420,122060220784775),(422,1035945575865442438),(425,140200685887584),(430,1031438677166071944),(434,11342708886),(435,15053020595190753755202),(437,13758644358),(439,1044961022799544429),(440,13892862086),(442,7748821399743546596133909719121975),(443,14698168454),(444,14020088509751603200059),(445,119860593524899),(448,933444573054567718107344601165),(449,118211594469559),(454,1076480171736342663),(457,9445746390018014355616),(459,1711437685778645084),(461,8781690632659889864870),(464,1148541614937571521),(465,1657456611449176144),(467,2150170653798176453410861072367660),(468,9482495749231247278216),(476,139103322169537),(478,9297681487885356105760),(479,77380513828852892863684768),(483,111225344864159682825822285),(485,138003139313814),(488,277330608654923736974124138512),(494,1153060607593316540),(504,15495837029652341907482),(505,14020088513050473963612),(506,118210789040263),(515,1711436585126035507),(516,1711436585126035516),(519,108202919607636519708975187),(520,1108003719927357575),(523,129757741392036),(524,70126220951342273326080198),(525,122060220711062),(526,14094442994028134785086),(528,123709488226454),(534,13208440776058035019846),(535,139104395993293),(540,123709487833223),(541,27649802344),(558,1720444883154198590),(560,1144031963700273247),(561,9408884439714182652111),(562,14093884496543895789647),(563,38388006850631808615440401),(570,2150173131189928875084353894891550),(585,37363872916020383205422857533858124810202204454941),(586,124826276857168573564903465),(591,107598382910851808959569961),(593,124827752659750363341840478),(598,9335097462869789950121),(607,15436906723),(614,77078319244940828349309135),(616,572025879736934462),(624,108202919607636518030991401),(625,14020097521897922011165),(626,314470321470415540720478142508),(627,609136625549358428175966994583),(629,1071984270166769830),(631,8301791526421677801502),(638,15235530967),(646,1071983720276615337),(655,13208337187768711503919),(660,9194340368),(661,11363649248705133223965),(662,6247244631740855199448113017634822),(672,13429734148748914294828),(673,9408979020254294057170),(674,69822771817639228533178503),(682,93091900318791571029205033),(684,4564094347063854228714687981609013),(685,117660026331222),(686,1135037413527748780),(689,3837341632337058996253),(695,13503521126143398363182),(696,13503584177088541343790),(702,15369633961),(703,117659086692438),(704,9408979015304142626978),(705,1004372544281444414),(706,1144046262788341966),(707,633902378470275652120437309614),(708,1144046262788145326),(709,1144045712428351662),(718,140752589529248),(719,9408924972109419520162),(720,4612172464368527114300),(721,1040432131183288470),(722,4685909879623765975069),(731,37783470270965980770877486),(734,16175112355),(736,15385134060406556999730),(740,8560329682331811217570),(753,1080983771162443910),(765,9076653871010919268502),(769,1080987620258488526),(771,127558852304982),(773,7220847341088565082198787138027581),(774,1148540514956050484),(777,70126220901799928511389858),(778,2535603289261842429467073706270749),(779,16980295732),(780,1085491219013312672),(781,126035128903311657187844132),(786,96718677764131257546350633),(794,11806208974137992667153),(797,5192928284428645743144262272819362),(798,1153061708313116862),(799,14093884498192089202719),(813,25233784933),(814,1143983578947231797),(815,1787965337157812228),(816,17114521807),(817,1751958533056086060),(818,1823994134176776196),(819,1842030525603495980),(820,1769972931565568044),(821,15385147571205036277813),(822,24764121192),(823,3547445),(824,114852565098911131373248581),(825,262460819745340580137078677510),(826,14352044320389790793794),(828,1008926177124515936),(829,3547421),(830,3547423),(833,3252519),(834,572025879535616062),(835,103910828597301),(836,74357424264358147099312296),(837,3481897),(838,3547433),(839,14499618272979467206722),(840,14942340130748496445506),(841,1783483730447679532),(842,114861087508177387602452557),(843,1819512527466643500),(844,279253417023815716),(845,1148557008704381135),(848,57730487823990608393289760),(849,37783433305389451108974621),(851,1108005919286091926),(852,1153054010859290784),(854,3547447),(855,14020097521899197399105),(856,1139543211977179296),(858,37781330218940160975044630),(862,3547457),(863,3318087),(864,1387207099305918517),(865,37781330218939061262123040),(866,115466288296759797763022903),(868,11275386920),(869,15301918820),(870,12885999680),(871,144296839149681463164869650319338067173403),(872,16912531580),(873,17046749310),(876,16107225200),(877,279807395833728110513388732462),(878,1108007568822427798),(880,14362394710),(882,3837215530447645442077),(884,12214911030),(886,14056855885013754445856),(888,3514721),(889,15436136550),(891,3416421),(892,4612194980714644938793),(893,3481957),(895,3383655),(897,1143983582973763637),(899,2941281),(902,107605761626497342771732521),(903,37480832969660160073408558),(905,15033483360),(909,87970997739655),(910,3481969),(911,1097780),(912,124826092403235885767155765),(914,1040435979809554582),(917,13909353997715502661680),(918,14429905059),(922,127558852845737),(923,105565398425664),(925,9408979023553701355727),(926,169328817659957),(930,38387564200847578690469936),(934,100615380787239),(936,123705862881296),(938,9371914378822118522934),(939,1950122414352818229),(943,1153054010859167904),(944,118209782030471),(945,4280113035200017334304),(950,1085494518890414276),(955,1153054010859307153),(956,1040455223410835663),(962,314470019239010186554421731369),(967,1035953271506542656),(971,38388006895683748747452445),(977,262474118076966323544475885574),(978,10604298270),(990,126459138875433),(992,13134545706772720951337),(994,500951473975629049350865408353381369913385),(996,14899929271),(999,38387674885799675508817951),(1000,31435797993673398306619428),(1004,9408979012556504391863),(1010,11363649245956354228265),(1015,1153045214430617760),(1021,132506655137927),(1034,138542827675701),(1040,1148524020133937302),(1045,1044961021792911528),(1046,8265145769249180598430),(1057,51177630859696522518938014279056826374),(1063,74357498236005667501957255),(1068,132506520920200),(1073,1040453574143000726),(1074,14020088513050473963580),(1075,1085495068646211720),(1078,8560329705973257527465),(1080,4686035992508094652447),(1081,869296994543542434),(1082,77380144857964065217847501),(1084,1148541615004549255),(1102,1720444882952609823),(1107,14093884491595489198127),(1112,59847953106111429574983815),(1114,1148550411634647238),(1116,9408695262138332397718),(1120,11806208974138932191261),(1121,123159665180736),(1122,123159665098806),(1123,14093884498192558907423),(1124,9408852908468268966048),(1125,13171484234767120597040),(1126,1148536116574019782),(1127,3383607),(1128,14093884498192760234015),(1129,3416445),(1130,7748766872050630666602952947974206),(1131,1153061708313116883),(1132,1396183508611162134),(1133,115463853326531619990200342),(1134,1013432525395492894),(1135,1396149973036736534),(1137,1153061709319864540),(1138,1148539965200285846),(1139,17114521759),(1140,3383679),(1141,3137917),(1142,314474553190408551085539557407),(1144,2576175539736601708340871393149008),(1145,9297884160865784561694),(1146,123705729663112),(1147,13208364209916567396422),(1148,3137913),(1149,1148557007965921468),(1150,309521886338974364513270726688),(1151,864759852227338293),(1152,106113677393950),(1153,675614717339238430),(1154,1153054010859307228),(1157,8707908163813707710632),(1158,7932847631706153353351),(1159,3837377666631636164637),(1160,3088693),(1161,1148518521434792086),(1162,1148518522240098454),(1164,1139543212245663940),(1165,1062975421309026473),(1166,9076843046387410722982),(1167,10671546422),(1168,19647332203720035019259933),(1169,127008023134358),(1170,1108009217821393055),(1171,77380587593326033643094178),(1172,15101214925),(1173,70126220802705890685010056),(1174,122060220391559),(1176,314471832295536067992506245152),(1177,1148557008301686972),(1178,1035953273654026336),(1179,675614715191476252),(1180,19647258425752038611853334),(1182,169328482099236),(1184,1080989267780247616),(1185,262470492037476332793191841836),(1186,9445818439365111021737),(1187,14430036130),(1188,1153060609606778941),(1189,1148522370866495638),(1191,104465886945415),(1192,1153061709319733421),(1193,127557107761288),(1195,3416373),(1196,1108003719927218311),(1197,855784546259771542),(1198,38388006850631808615448607),(1199,1148557009173881015),(1200,88517129011252),(1201,963858837386477632),(1202,8892375584755768656008),(1205,3449209),(1206,3088705),(1207,35062685984358542472372253),(1208,77380587633869427754893516),(1209,1013430876330262687),(1210,13577312602188096593959),(1211,116010759012502),(1213,2576128490155799620174094575067180),(1214,1153045213624926301),(1215,140204712927420),(1216,1153061707440586911),(1217,15385071003414905135145),(1218,9445881516149314166943),(1219,77380144857964063808397509),(1220,9445818439365110866080),(1222,14429642782),(1223,1139516821281816738),(1225,1085473624411127944),(1226,38386863053417298511839264),(1228,77380587588826833874542796),(1229,114852565098911131708596253),(1230,24093032552),(1232,106389051217826614903808017),(1233,135254830145686),(1234,314474553411877577907929333820),(1235,11437553318590417354790),(1236,12684951717),(1237,314474553190408538990576066592),(1240,2271904730338006202848682145497134),(1241,9445881522749001547998),(1242,14020592970635370512500),(1243,76171182117838041390874820),(1245,11363716799950899028004),(1247,1396149973036736550),(1248,89464348029142593159110694),(1249,38387674885815619367133222),(1250,106113677393948),(1251,11437553318590417379366),(1253,14020097521899197399100),(1254,1387199402724466738),(1255,8855464076159572877366),(1256,122060220211335),(1257,35061247124809994111172640),(1259,9445818464106941382829),(1260,633901471333153050184327495884),(1261,1148555905367113890),(1263,11437553330685045284895),(1265,63145550647122476797166260155119796292),(1266,2292179711696774801765023678332960),(1268,1720444882952634419),(1269,869299192425062449),(1272,9445881522749001547966),(1273,1396146124611698710),(1274,7261830578286269596025549368918022),(1275,1387176312980340789),(1276,8892267485169968095374),(1277,11437274089915827929119),(1279,11363649248705133297709),(1280,14020088513050473570349),(1282,633902378027445676620377243712),(1284,14610330271413866733609),(1288,12282232967),(1289,9445818464106941358256),(1290,14093884496544566927454),(1291,2150128559605231334346751075393563),(1292,14130701413602044952646),(1293,633897844481704544924962390160),(1294,5192923331756370241040753789149225),(1295,13171538285660035973180),(1297,127008694296791),(1298,135254360244374),(1299,118210789040278),(1300,1107994922022486151),(1301,1080989269927731296),(1302,4280113035200151650336),(1303,140202833797270),(1304,11208491143),(1305,14093884498192089145375),(1308,1153060607928934560),(1309,1153045213624926303),(1312,9445818456958974943392),(1313,74357424264358147099336872),(1314,25703645288),(1316,11806488200064943783967),(1319,1153060608667295932),(1322,314474553079777614144354091056),(1323,9076843046387410083975),(1325,1148544913941799047),(1327,633901773896658352168423358624),(1329,1013430327111630998),(1330,131956697014313),(1331,1040432131183132807),(1332,8855256897381701705751),(1333,9445881521099733713007),(1334,114362363740265),(1335,1108016912255041711),(1336,13208364209916567396390),(1337,1044962121102721159),(1338,13577375657532561612848),(1340,1153027619761283231),(1341,140752589545631),(1342,1720444884026613847),(1343,1085494518890414216),(1344,16912982191),(1345,9445881518900173586611),(1347,7748489604918071411913246125047870),(1348,1085494518889906311),(1349,14093884498192089227295),(1351,2576128491667288936085707345477676),(1352,9297978755151536250903),(1354,12483739827),(1355,38387674885799676314124319),(1357,77380661380311127124476073),(1358,1080990362929848372),(1360,767595366621231942009599991839),(1361,1044935729736769672),(1362,131956697014324),(1363,1144046262049292393),(1364,1080989267109158966),(1365,1135039062794535017),(1366,131956832239721),(1367,8389140541),(1368,950360138031841430),(1369,16913301621),(1371,1867893),(1373,8707894651363544858765),(1374,35062058795060036347797535),(1375,100616589467688),(1376,12282159156),(1379,1720506457818873918),(1380,9408924972108614082722),(1382,126035128867289459990429732),(1383,9445881522749001416894),(1387,11806425149670160670752),(1389,1153060605445120093),(1390,1035953270835454006),(1391,1080994217999442092),(1392,108202698242201285109932073),(1393,14093884489946423025695),(1394,936862535100989575),(1395,140202162667727),(1396,16980263117),(1398,14094708658021262041135),(1399,9371954918371362455710),(1400,1144034165945630846),(1401,9408979023552426025150),(1402,77077913200374231879385247),(1404,132506520756388),(1405,1157565308946088000),(1406,633902075796053850299794063534),(1407,1711506404651393084),(1408,14020097521898996146236),(1409,968387732626989206),(1410,14020088509750529450013),(1411,1720444884831576111),(1412,1148557009039663292),(1414,15503966423),(1415,9408979023553701462238),(1416,8412679160296561352741),(1418,13134604256868827963428),(1419,9408979020803647135934),(1420,277331515939669825596911108140),(1421,127555161366692),(1422,1724914395572043808),(1426,77380661380308928101482672),(1427,107598678076773038438522948),(1430,1720444882952659003),(1431,9445881516150925017278),(1432,38387564200851427920691238),(1433,1148550411634622679),(1434,107602773289988398068310052),(1436,1387164214124494889),(1437,11806479192865621934111),(1440,118203875909655),(1441,14093884496543492988990),(1444,8892375605650314944687),(1445,981902380337037398),(1446,118211594346631),(1447,114362968227976),(1448,77078356160951919358484642),(1449,995408230879887496),(1450,1153060608667254963),(1451,15237582613718174720022),(1452,77078097884006443927306402),(1455,13208332683068297371689),(1456,122060220252295),(1457,77380587633858430155210914),(1458,1044962121573073032),(1459,1085494518219407496),(1461,77380587593330981445533858),(1462,2941239),(1463,9076883579334148350118),(1464,1860056473481756734),(1465,8228216242957416915008),(1466,1085473625552068770),(1467,9076838533990616055943),(1468,1080983771162443888),(1469,19647332235249081641074710),(1470,127008492937366),(1472,1387137825308483613),(1473,1044957722989609096),(1474,1720444885033402462),(1475,140202431144134),(1476,1153061709319905485),(1477,1108003718585311410),(1478,14020088513050138124341),(1479,1148557009375502556),(1482,1153045214564835488),(1486,15385147574504980783164),(1487,1035950524204638342),(1488,121509995135112),(1489,122060220711095),(1490,92369648279592),(1494,118211661512887),(1495,77380144830940816776732848),(1496,1134999471584419880),(1497,1108007568553951415),(1498,131956697530473),(1499,9445881521098123124919),(1500,9335137974922383736992),(1501,262472305979671133941301526556),(1502,109412682375208),(1503,111225344855152483302244369),(1504,14161297545),(1505,87971601645703),(1507,14093884491596093440062),(1508,118208238518407),(1509,9335137995816191893672),(1510,113945944521174806136946767),(1511,123157584470112),(1512,1085495067438268552),(1513,14765711556),(1514,15369732306),(1515,9445818463006959730857),(1516,12886450351),(1517,107598678099293235598630948),(1518,1153054010859307168),(1520,9224480049372071608498),(1521,4612194980714980483113),(1522,4280131071041755430980),(1523,1148524020133838998),(1524,123709958094993),(1525,15101255885),(1526,314471832664470944517015724061),(1527,11437553318590417354774),(1529,1108018014988288207),(1530,1148545463832297679),(1532,9445881521099398504670),(1534,15503909014),(1535,1085497268072390852),(1536,9445881516150522241214),(1537,119859720757403),(1538,1040449725517054102),(1539,27918237800),(1540,8560329705974398263431),(1541,23958814824),(1543,8560320698773868445861),(1545,11437553318590417379350),(1546,9335097462319832662184),(1550,14020088509751603486811),(1551,1108001519562055830),(1552,77380144848951916751347888),(1553,1108003719927685270),(1554,1148557009039925468),(1555,11806208975237504303121),(1557,140204713017569),(1558,135254830145734),(1559,1108007568553951367),(1560,11806353092075787255839),(1561,135254360342663),(1565,1139534415682830529),(1567,111225344855152482161532969),(1568,1387177408733831221),(1569,1387177409069375541),(1571,11363716802699543855133),(1572,132506252263593),(1573,16980304077),(1575,11806488200064943972400),(1576,1044962120297414791),(1578,37783211975992361860980765),(1579,1153061706366836926),(1580,57178631626805),(1581,563007131717378077),(1582,127557309087913),(1584,9445881516150992003248),(1585,1026943871617933408),(1586,127558718456006),(1587,132506520838351),(1589,11806353092076257116189),(1590,968387732627292295),(1593,819750800968704151),(1595,129757876101346),(1597,968374535937245319),(1598,20871807080),(1599,15503908887),(1601,123707340349576),(1603,1139548159443050557),(1604,11437445230550093045801),(1606,14093884498193834369086),(1608,2150158270771006118243477641109550),(1609,9408924951217222000800),(1610,4686036008454301909052),(1611,206716575555625),(1612,4280113025852893331464),(1613,123707340431519),(1617,1044949475913965713),(1618,14093884498193834369118),(1619,1040445876421034153),(1620,572025879132880958),(1621,17614340000011127101951973209923690502),(1622,309519165997544756919495245870),(1623,1157565304919687264),(1624,122060220711071),(1625,132506252247209),(1626,2150190453584401461496005454520324),(1627,262474118076930293647676858374),(1628,119860593524788),(1630,77380661164111952570761376),(1631,1085493419445690537),(1632,132506654990502),(1633,9408978994411810865312),(1634,106113676853276),(1635,107598678076772488547999780),(1637,1135026966690889852),(1638,756673461237555240),(1641,123705863176220),(1642,1085476375002161288),(1644,119860593524764),(1645,5192893615155299808382027172421801),(1646,554659404806723919120503537800),(1647,77078356138428975969476770),(1648,1144040764491153513),(1649,981897982156013608),(1650,981897982156128310),(1651,869299743725289634),(1653,34155991619643720757125137),(1654,792729753027379335),(1656,14093884496544566591535),(1657,115464222261428487545389103),(1664,108203030288100962167349295),(1667,1139533865859792992),(1668,1139534415615606836),(1669,8560325195776425787526),(1671,1112516666678870180),(1674,1107994922022486178),(1675,1153054010858872992),(1676,9445818456959310471328),(1677,9445818463007429730480),(1681,1148541614803255489),(1682,9445881522749001294014),(1684,51177630859696522518938014278855401478),(1685,1004424226764587060),(1689,1153054011261837488),(1690,1153054010859069609),(1693,8560158547195238596744),(1695,125355600715828),(1696,131952670482484),(1697,1080990365681262694),(1699,752191851641364533),(1700,77380661420846272550281435),(1701,1153060608063275196),(1702,1130507972356915350),(1704,77078356138428975969394850),(1706,63473212966837899587181743815665393708),(1707,100616052662408),(1710,105565935607980),(1713,127557309087879),(1714,1148541615004590215),(1716,1148541615004549172),(1717,126459139391593),(1718,1035951070872674400),(1719,131952670482535),(1723,126459138875444),(1726,131956697014300),(1728,131956831232052),(1729,10671546420),(1734,1139532215585407016),(1735,9445881522746383933623),(1736,15369732315),(1740,14093884496544566616111),(1742,15504023716),(1744,8744801651408015532198),(1747,120960373244038),(1748,130306893562061),(1749,1387172460931538997),(1750,1044961022732017800),(1751,11807303351597028188192),(1754,1008928926440464542),(1755,139103053660212),(1757,756683909819277361),(1758,1387144423049437213),(1767,1153045214430617793),(1768,139104395993248),(1772,1387164214594281513),(1774,8523265057398753345686),(1778,77380587633869427754885324),(1779,14765744324),(1780,16980336836),(1781,169337474703413),(1783,132504104542374),(1784,1153045214564942029),(1785,864791188107345973),(1787,1950114167545806889),(1788,3984960646211910934569),(1789,1153060609606910013),(1790,107601666449312979251273769),(1793,5192925804921273132636621099106478),(1794,981900731069595782),(1796,9445818456958437687455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274a0d8c5b90c15 0x309a0ddc2ab045e 0x192459241ef81da 0x8ce2a88d1a844b) (w 0x91e22881090d51 0x85406182ed0d9d 0x2abc0bb86bd0cf6 0x1e7425d87330efa)) (q (w 0x121c40d85f100a2 0x241428a839d01ca 0x11442ec832b0d52 0x91c41287f31022) (w 0x204c202861717ae 0x13cc2af837d103e 0x16b42b9881d0b62 0xdcc22c405187c6))) (q (q (w 0xe3c65c40c386d2 0x32e20bbc431075e 0x249210ac3e507b6 0x23ac1f942478baa) (w 0x18e2162c5f5118e 0x114465c42f59436 0x1d240608b9c86fb 0x2fe2fa88c7017e)) (q (w 0x1c7a060c20308cd 0x36ec05844138136 0x182e4a3841e8a5f 0x1aee051863187ee) (w 0x32e2363cb570d6d 0xb545208d091a32 0xf641f18cb88d9f 0x36629980d88dcf)))) (q (q (q (w 0x165c10a82070eb5 0x12d425983c30896 0x208c54e8ca508b6 0x1cbc38e872711d2) (w 0x176440e84ff0be2 0x1bf62028617104a 0x185c4128a3b1709 0x23a42d3855f080a)) (q (w 0x20942ec85f10e4e 0x1fcc27f84050c2e 0x14c44be83968e0b 0x42437e83e70e0a) (w 0x13fc2f8872911a6 0x20942ec881d0fe6 0x34d437ec4050c2e 0x185c34288248e0b))) (q (q (w 0xecc0354709880a 0x1e7406f80dd004e 0x9bc124845b08e2 0x7b4106821f10e6) (w 0xf0c3df8311061a 0x234c4be861080d7 0x12d422d8b850e92 0xa8c186806b04ee)) (q (w 0x208c54e8d810e12 0x20942ec85f50e0a 0x42437e84050c2e 0x37610b813c80d7) (w 0xd7c0c58189065e 0x2bc38f802f005a 0x1274173804f12c2 0x17041328318805b))))) (q (q (q (q (w 0x133c25c84db09ba 0x29d206fc5310a76 0x17d419780df0f8a 0x1b5c06c881b0bb2) (w 0x3294237840f0d1e 0x1bfc474871d14fa 0x1ca4393872f0702 0xb43f98c970d0a)) (q (w 0x19544118a9d1b02 0x20942fa85d900d6 0x207c40984050c2e 0x32e2035c49d103a) (w 0x2f6a06cc45304d6 0x176c29b8a75034a 0xd04216881c81bf 0x315c25a42498666))) (q (q (w 0x9be181830a84cb 0x10c422884831971 0xece1f08bae8633 0x103e2f782c30bf5) (w 0x30bc61185491a55 0x4dc38f8d0f09ae 0x10b61fb82670826 0x1d8a26bc0ed0f9d)) (q (w 0x17643be8aaf01e2 0x5ee2f5817a8a6f 0xd622a4c54917fd 0x1706586834102ee) (w 0x11e1af80470e3d 0x1efc1f083771971 0xcbc023834318ce 0x360427f87f30afa)))) (q (q (q (w 0xcbc05d85c1103a 0x104c491404789e6 0xfdc0238d770b83 0x16240cd8a94808f) (w 0x183427883f50bae 0x1044617834b086e 0x1c7c1b685eb07ee 0x142c267419b897a)) (q (w 0x32e419884030732 0x66e25e83f70336 0x66c1a3850b0831 0x1c7a0cdc4bd07ee) (w 0x66c28484bd1812 0x104c5bb837687eb 0x17ac1fb87bf0662 0x2ffc2a5842c8833))) (q (q (w 0x5ec1fa84190a12 0x23920bdc19b0a12 0x32c43ce419b8c1a 0x1066209841a87eb) (w 0x10b61d6861702ee 0x36da21bc5ef1765 0xf4c65c442d885a 0x26da2ebc38f0896)) (q (w 0x13cc552832f097a 0x1b5e0188cdc8bf7 0x116237ec64b17f1 0x1c2624e8705871e) (w 0x1c8e2ec8aaf12dd 0x1c243df834306ed 0x109440b8419085a 0x175c40c417782ee)))))) (q (q (q (q (q (w 0xaac315417782ee 0x175e5ea881a885b 0x1c261fc81770a66 0x109440b84130335) (w 0x16623a3c3f906da 0x1d6c336c2090cda 0x209c3a3881907d2 0xf0c27d85d911e2)) (q (w 0x13d42eb47098e12 0x80413d80f88baf 0x1c643a085990b26 0x13d459386f70df6) (w 0xc9c40d85df0a66 0x20642218403065e 0x10a40bb83c31026 0x82446540f987f2))) (q (q (w 0x1d6c2ef8533164e 0xf0c5ea83e91036 0xfe46f3832702ee 0x5dc07c85d702ee) (w 0x14cc33640f987f2 0x2f541f4881b0eb6 0x176427d81770786 0x3e607c87088403)) (q (w 0x135a13dc425102d 0x23a446a44438412 0x286226bc5610dfe 0x1c9c2f886c50b6a) (w 0x203c19982ab09ae 0x158420984370836 0xdcc23b823d104e 0x13ec26c858d07f2)))) (q (q (q (w 0x2e1c32c423d8c2e 0x8f405d834f12e2 0xdb417381771bd2 0x209430b86010b1a) (w 0x176464a40f981f2 0xc9c593881c847b 0x14a41ad84131246 0x11a41fa434f87ee)) (q (w 0x144c1b043f588b6 0x1fcc2c9804f153a 0x279437782070e3a 0x16341e680f3094a) (w 0x3cc605834e81e7 0x3ce1fa8177008e 0x1fca1a7c3cd1341 0x1e1409f81ed0316))) (q (q (w 0x208c54e8b310e8a 0x209226bc81d0786 0x132432886f516e2 0x48409e81bd0b52) (w 0x12ec0ab818d0b16 0x55e413881b103a 0x55a264c1471385 0x1fcc057810d0442)) (q (w 0xaf426b83eb0992 0x32e423b848b0f3a 0xd540238ab70e3e 0x203c193832b06ae) (w 0x179c2f78403104e 0x107c40e845b075e 0x104c40d89230836 0x4361fb81770176))))) (q (q (q (q (w 0x208c0abca45178d 0x13c08683610a36 0xd5e40e8ab7008e 0x53220ac2bd082a) (w 0x263c5b5401b8036 0x166c310414d8ca2 0x124465c44d78c46 0x21c16a44f58916)) (q (w 0x185a2c5c6171032 0x319c6db4047808e 0x18ea2cdc6170176 0x18322dac6470bce) (w 0xccc26d45d79896 0x142c0f284ec8c1b 0x16242f58341097a 0x1141ad41e58b0a))) (q (q (w 0x5dc4a3829b09db 0x185c3df80bb065e 0x185a2c2c59b1046 0x236421645899746) (w 0x162440782ab0b37 0x106c04188cf11d2 0x2adc023843b0c2e 0x92221dc45b0b0a)) (q (w 0x185c21d8249933a 0x161455b881b008e 0x11c12486168877 0x9262c28ab71036) (w 0x1e742f787bf0d75 0x1c9c474862f0562 0x161455b80470be2 0x2ff22c4c6170876)))) (q (q (q (w 0x23e4317463b8146 0x162440782ab0be2 0x161455b80470876 0x2a7463f8b568877) (w 0x1c9c40786170876 0x2adc2c680470be2 0x2df454e45898b0a 0x116c2c686170876)) (q (w 0x4fc1cd46598b12 0x116c32c808304a6 0x17c439986ad0b12 0x2adc023880f0556) (w 0x2a741a0855f0b0a 0xe6e30b858d0876 0x185c21d8bfd1539 0x185c1cd809d0b1a))) (q (q (w 0x10ee20986168737 0x185c1fb8c4b0335 0x66e1cd88270876 0x185a1cdc3f70c2d) (w 0xee430b443b9896 0x106a2c4c19b1022 0x3ca32cc09709ea 0x1b6c2f98971087e)) (q (w 0x2b8c22e862d0ad2 0x2adc40d88130102 0x162440c858d0b0a 0x291415e86170efa) (w 0x11c1fa86590f3a 0x162440c8585156e 0x209c1cf87bf128e 0xe6c30b8cb915ce))))))) (q (q (q (q (q (q (w 0x3ce2f783168103 0x185c65c8081101e 0x18046f240818736 0x312c2c685850102) (w 0x1e143f940818c2e 0x17bc40782bd082a 0x207454e841b083e 0x206c30b85c10826)) (q (w 0x11a41cd858d0b0a 0x20440408647104e 0xc5e2c488190336 0xc5c1cdc3430e3d) (w 0x92441343178c2e 0x66c40880810c8e 0x185c62586588103 0x20604083170f3a))) (q (q (w 0x185a0cdc5e7161d 0x10ec06c42498736 0x206404080870b16 0x36dc5b140878c2e) (w 0x66c58b81e70f7e 0x208c32185ff0c2e 0x209c2eb88270102 0xd5c3f940d98c2e)) (q (w 0xc5e40e81e78992 0x203c3f982bd0991 0x358c40e8b4d0a36 0x4342e0871f0f3a) (w 0xfdc625865907ea 0x161455b80470c2e 0x36412480811046 0x92420c4087810e)))) (q (q (q (w 0x3cc30b40d98c2e 0x11c18b40f3810e 0x203c15e845b0492 0x209c2c28ab701e6) (w 0x364248879d091e 0x2dba023c617010e 0x11c2f5850f0c26 0x21c1ea86170f7e)) (q (w 0x66a023c0811046 0x11a040c579091e 0x12ba023c61707ee 0x342423f82750dce) (w 0x2e22043c6430c2e 0x258451840d98c86 0x105441340f385ce 0x104422d835d0bce))) (q (q (w 0x205c1fb8b61021a 0x1e740188029084a 0x203c0798a3101f6 0x3ce021815f02b6) (w 0x3760c580dd0311 0x66e4648d650741 0x66c4138471017d 0x11c416240bf887e)) (q (w 0x66c0bb8ba08493 0x206c05f8249104e 0x264c411802d0a32 0x205c30b882501e6) (w 0x203c6c1879d005e 0x9ec40c80af1582 0xb6021877d1792 0x2fe25a81770965))))) (q (q (q (q (w 0x179c0cdc3f712b1 0xb9c4b0827b0136 0xaf44074249805a 0x34ec0f6840f0e8a) (w 0x14641ab427b8316 0x2d3440782bd0686 0x170440e83cd04f6 0x109440b809b07ee)) (q (w 0x209c07d879d08d2 0x2584082875b0492 0x10c079802d05ce 0xb44c98822805b) (w 0x2d62016c0f30086 0xd2c60240f38bce 0x9ee32889268493 0x17643ce82bd03cd))) (q (q (w 0xcac279882709ea 0x358c2f3845b065e 0x207420f841b06b6 0x1142e0809b021a) (w 0x20945a68343101e 0x32a2086c3f7008e 0x43438f41e7857a 0xb16391877c821b)) (q (w 0x209218bc64d017d 0x1d340d0434b808e 0x17640c14357978e 0xd763258b2e8307) (w 0x15121bec44b06f9 0x60a1cdc045068a 0x9621faca7513d6 0x103e2f486410b9e)))) (q (q (q (w 0x3162208c097059d 0xe72209c29309f6 0xd14427439d9576 0x16f43f444158bda) (w 0xa6c36c4419817a 0x13d605e87e88877 0x1822a2c4570c45 0xb3418440618bda)) (q (w 0x1d9c07687a88b0b 0xc6c18e87208b13 0x15bc388868f0cd2 0x7342c8838b0352) (w 0x2e3457f83ab0856 0x18ac17785f11396 0x1ae439487430c5a 0x1a7c4ab866f11d2))) (q (q (w 0xa1c2fa85d90c12 0xeac21589b08637 0x18b431581cd0b1e 0x23a439986bd05de) (w 0xe2c3048aff0e4e 0xa1c4e585f5171a 0x73639488d30bb2 0xc76225845119c5)) (q (w 0x16821d5c4250ffd 0x2ed429987f3050e 0x2024193832f1002 0x200408b872e8adf) (w 0xf0c279850b0be2 0x36ec2b7835b06be 0xeaa08bc5d91012 0x10402281170ff6)))))) (q (q (q (q (q (w 0x1ff4009880b068a 0x1063cd86c917fa 0x62c08bc23904e5 0x172402785a304ae) (w 0x80c05842738a26 0x284406882568adf 0x1c4a068c1650736 0xc7c3b6858b884a)) (q (w 0x1e722c8c43b0642 0x95c072822d0302 0x5945088a6701a2 0x10f2068c5d90b22) (w 0x100403080d301ae 0x172c2e985d1071a 0x10546b184eb06be 0x1860228165068a))) (q (q (w 0xd7a069c0fd03f9 0xc8418f843b0a1e 0xcac1f0836281af 0x25406480d08303) (w 0xe6a068c2e700de 0x221428786e100c2 0x34440b887d17c6 0x303a030c09517fa)) (q (w 0x12f42858d9d065e 0x1860b7806101a3 0x1040fec15d04e5 0x1bc04a80c900c2) (w 0x2ccc3ef404185ce 0x2f43f4811f0152 0x1f4c212835280c3 0x276a030c2c700c2)))) (q (q (q (w 0x2f61128bf903ba 0xa2c17781a90c1d 0x97c0eb8b84823f 0x776074895c8353) (w 0x363a139cd6f1a85 0x192c4c2428b8c8e 0xd4e2298d06858f 0x9d21c6c09d0ab5)) (q (w 0xb244ad427588f2 0x10562288df08737 0x1cd22adc6551a69 0x181416c45918a32) (w 0xc561fd831485b3 0x355a1d9c5150765 0x17a405645a181f6 0x15562f08554815b))) (q (q (w 0x31ea0d8c5b30361 0x194410745a38132 0x5860038160841f 0xbfa256c5910959) (w 0x178430d42ff86f6 0x1d627c80748b67 0x14a140c5010501 0x255c6ec405381ce)) (q (w 0x132627f84c881cf 0x1eaa02fcb1500bd 0x22822dec7ad09ee 0x2f722e0c8ab09ee) (w 0x184e32a85d78212 0x15220b9c52102e5 0x18146a44549865a 0x10c4354461b8c92))))) (q (q (q (q (w 0xb5a320c1090c26 0x276232cc06100de 0x2b24112466d930e 0x1a3e1ec83c0844b) (w 0x32b42498449072d 0x1b8c1b385f50bb2 0xa545dd43678cea 0x1d8a14ac3970306)) (q (w 0x19244c0444989fe 0xc8c1c186e88927 0x366465643838642 0x17d4237846b0306) (w 0x1c9c474872911a6 0x17dc21586108d8b 0x1b1e3638a488857 0x247236dc09b0e25))) (q (q (w 0x1b8e2f584bd0a16 0x16aa377c64f149d 0x13cc29888e9158e 0xbc451688fd0d6e) (w 0x68a2d5c5d90bea 0x68e2e98239197e 0x1c9c36288e91949 0x176452a85f1054e)) (q (w 0x1b16009880a8473 0x24520cfc47b033d 0xe4c43346f58b9e 0x5061fc81408727) (w 0x2a6c0ac854b00c1 0x8a20acc2210c96 0xc340d982f5077e 0x2252114c2cd0622)))) (q (q (q (w 0x192c59242f5884a 0x1bee0728762877f 0x7ba384c2bd11b5 0x1c4615485f112da) (w 0x2f9238cc33f06c1 0x1c862ed84f70976 0x124a391c15d1255 0x11438f473587ce)) (q (w 0x139450b83f08e83 0x2e140d486150a7a 0x120c41385f5072e 0x116c46e8b05073e) (w 0x18643be843f06fa 0x205c08486a9017e 0x204c40f8655021a 0x1fcc2798047104a))) (q (q (w 0x143c40e84bb0a36 0x23a439488d312d6 0x43440b41a98e4e 0x2fa3a2c42507e3) (w 0x1d1e324875f1ad2 0x2074101c2030891 0xd8c659850f0fe6 0x2abc2ec87410656)) (q (w 0x120c30b8cb9104a 0x39423f84a908f2 0x2064083875b12c2 0x1b9c4eb80bc8893) (w 0x1efc2b9861b0c7a 0x1d0442c40bd8c92 0x13cc05e8d770953 0x20444b083168e83)))))))) (q (q (q (q (q (q (q (w 0x75c17743179032 0xf3c35e871d0b2e 0x325c29b87330e5e 0x7dc2be86d50fe6) (w 0x14e42db881b0cea 0x184420485f70a66 0x7de2ec8813103e 0x5dc1be839f02a6)) (q (w 0x192441185d9087e 0x24121e7c819017e 0x8241de45378c92 0x12bc07283e90eb6) (w 0x82405843bd817e 0x14e45f4875a8a73 0x17642f887330d7a 0x1b563a288188b6f))) (q (q (w 0x4ac2fb81d50361 0x140c56683f30812 0x6c646986f70a66 0x17dc0eb8125098d) (w 0xde443282ef0b72 0xe9439986bd0bbe 0x30fc34a82050456 0x234c299872f0e3a)) (q (w 0x2abc28187290dee 0x204c28185df0be2 0x1df2092c34b103e 0x204c40f81d78502) (w 0x17de1a58c9706f3 0x1bdc46986950361 0x75c41341b18a06 0x25840d8843f1192)))) (q (q (q (w 0xe941e187451032 0x1cbc38e822b0b32 0x204c40f8c970e52 0x49440885330a06) (w 0x22412841b18696 0x9dc2c28a09101e 0x4ac0b888270bf2 0xe5c1f984070812)) (q (w 0x140c409881f159a 0x1d6c08281ed0a66 0x1ccc35681b1040e 0x205c64b872911a6) (w 0xd2c0928811021a 0xe8423c82148113 0x209a095c1051192 0x1d1440c812b0bee))) (q (q (w 0x81c3ad8089087e 0x22609288110362 0x4962b2814309b9 0x1a22095c0891035) (w 0x15f43f9417194de 0x13cc2948dac8363 0xac40608ca90eb6 0x1043ce40c188e2)) (q (w 0x11c41288270182 0x95c0b2871e8183 0x1c7a0ebc0950596 0x205c06089611422) (w 0x3772060c819021a 0x1954188821b1582 0x18fc40889610546 0x209c40c87bf1516))))) (q (q (q (q (w 0x8f210ac10d102e 0x104408422b887e 0x208c10a879d03ae 0x1c9c474881b0112) (w 0x5bc0608d3f0be2 0x1d1402388250bb2 0x75e3df81fc8183 0x30656080c10fe6)) (q (w 0x18f20ebcac103ad 0x206432487470892 0x22441185730e8a 0x85606081d70fe6) (w 0x186c32488751971 0xe644db43a58ae6 0x185c1978267099e 0xe641d286d48733))) (q (q (w 0x75c060850b17ea 0x43410a881b097a 0x12bc1a3837c842b 0x11fc32486e7185a) (w 0x208c3a288190c36 0x1fcc0bd881b0112 0x7bc3bb875a82f7 0x13cc2f887330d7a)) (q (w 0x20942ec8649017a 0x2abc17740bd8c2e 0x81464b87330d7a 0x8740f7875a85df) (w 0x154439980510d7a 0x120c2798cb90be2 0x192437380bd13ae 0xbbc41185730c36)))) (q (q (q (w 0x185c41285d9102e 0x1e743f9817b0daa 0xb3432c82dd1022 0x3040eb82150546) (w 0x32cc09b40518bda 0x145457c832d035e 0x2abc11583bc817b 0x43430b88250bb2)) (q (w 0x116c5228a148183 0x17d42ec881d0182 0x195c6c08823104a 0xb9c313810d0c2e) (w 0x35da060c7451032 0xf9c2f884ff0362 0x20942ec8051103a 0x1aba0bdc10d0c2e))) (q (q (w 0x116c07e84b1087e 0x2a2c3ce85d904be 0x43440b8617104a 0x1d1449488188363) (w 0x7be1f384b083af 0x10fc07e81d711ba 0x1e743be828d1396 0x1c9c46988e91516)) (q (w 0x1d1440c817b0e52 0x176440b80510182 0x3060868617104a 0x133428d82030fe5) (w 0x3943ad837d155e 0x1d1c3bb84a90a6e 0x5ee41285d90c92 0x41c35e85390eb5)))))) (q (q (q (q (q (w 0x2abc0fb83cf0e86 0x24a443c41d78efa 0x209c3be871f0b6e 0x185c41286d50182) (w 0x1446c08823021a 0xe7c24181d683ef 0x8040fb843f06fa 0x14440e88231b02)) (q (w 0x1b5424e80c1104e 0x75e0868617104a 0x75c3a3844902f5 0x14440e810d0c2e) (w 0x1b5424e80c1104e 0x1efc55887f28183 0x121c0f4417b8182 0x209c07280e90f3a))) (q (q (w 0x1df455782390ec6 0x173440e8813040a 0x185c41285d9102e 0x360441180c107ee) (w 0x2b040bd41d780a2 0xffc1ad41d783ae 0x1b9c3df83331782 0x7de06083f903ae)) (q (w 0xa8c3a381b1104d 0x4fc3ad8261020e 0x206c3be81130ade 0x171c3df8bc110b2) (w 0xfe40eb86e70baa 0x234c39986bd03ee 0x1c9c47486ff0e52 0x20740bd84ff0be2)))) (q (q (q (w 0x185c41285d900a2 0x1b5456080c107ee 0x44e5d684368183 0x5ee1cd81a304b5) (w 0x1fcc060855b1021 0x68e028881d09fe 0x23d4188817d04ad 0x1d1a0bec2cb012a)) (q (w 0x206406088110212 0x145440d41d78e8a 0x75c413806b0352 0x20942ec80510be2) (w 0x68c060881104d2 0x1ae1f887451032 0x32e41be83df1191 0x68e32680bf0906))) (q (q (w 0x6a64b08ac106c9 0x2f5440d80890fe6 0x1ac41187450182 0x1d1406081a883af) (w 0x68c1fa88268353 0x14c42ab810919ce 0x1cbc1ce88d30e3a 0x2242f8881b0e52)) (q (w 0x176440e87bf0fe6 0x3044088269104a 0x1440358d811046 0x32e419583df0ba2) (w 0x20641be81d707f2 0x32920ebc1a90e8a 0x68c258882708b6 0x9a44128051103a))))) (q (q (q (q (w 0x1ac41180c11022 0x20640eb83d306e6 0x3409941f78e8a 0x2c1c0e7817902ea) (w 0x2c1433a89430cfe 0xe5c3be83810a76 0x17d454e8a7d191a 0x68c0fb8827087e)) (q (w 0x1a3446988e90212 0x17c439987290e4e 0xe7c0d487f30112 0x43440b81d706e6) (w 0x176403588231b02 0x1d1440c8269104a 0x14440e8813103e 0x2622006c0c11022))) (q (q (w 0x14441df40518c96 0x1d1c36a406b8442 0x185c04080868113 0x1e743a082c5104a) (w 0x203c04480fd0892 0x20636a849d001a 0x11c44128aaf0d8d 0x43440b8617011a)) (q (w 0x203c07280fd0f3a 0x204413800d0daa 0x116c0f740879022 0x10fc35b88e904be) (w 0xaac36a89ab05e2 0x204413800d101e 0x1c7a060caaf0bb2 0x1d6c1f689f900b6)))) (q (q (q (w 0x30407480f10f3a 0x1b3a02dc77d0daa 0x30636a86170c9e 0x21c060805b1049) (w 0x1fec38f405b9022 0x1b542f884ff103a 0x6c2043c5d90fe6 0x203c15586d507ce)) (q (w 0x1c9c46988e9001a 0x185c41280870e52 0x204413805b021a 0x345c043405b9022) (w 0x2374519874b12d6 0x203c0868619102e 0x209432a80bf001a 0x258404488270182))) (q (q (w 0x1b5424e805b05ce 0x1b546b483a080b7 0x21e6b486d48103 0x16da044c3d30da9) (w 0x8ec2f28be1154a 0x3e41fc843d103a 0x20440448cb90c0a 0x208c0068081010e)) (q (w 0x5dc30b882500b6 0x1b541ef86d50efa 0x2fc18c88c88103 0x22636a864d0216) (w 0x209400682c5101d 0x328c6a040bf8c2e 0x1e7419580bf09e6 0x204402d8487010e))))))) (q (q (q (q (q (q (w 0x21e36a80810112 0x3504552804d1b59 0x13602d86d509e6 0x16dc3ce8101079d) (w 0x1df4557804d058a 0x203c0448811010e 0x209436a849d001a 0x20402d88230c2e)) (q (w 0x1af429c877c809b 0x20942ec85f10e66 0x1d6c02d88230c2e 0x296c38f404d809a) (w 0x16c6a08d81154a 0x20440408d22810f 0x20636a8087009a 0x2041be8483062d))) (q (q (w 0x1b5424e8087009a 0x4aa026c10d104e 0xcac65387f301a2 0x16c41186d507be) (w 0x16c1bc88228103 0xb40684087809a 0x21c40d402d8e3e 0xd2c2ec85f1005a)) (q (w 0x2042fd402d9022 0x182402d802d0103 0x1824040402d8696 0xa52040c05b0696) (w 0x2a3c53e846f0a76 0x204c40f810d102e 0x17d41c086d5093a 0x234c34282bb056a)))) (q (q (q (w 0x1c9c4748b850e52 0x208c2ec8d810be2 0x203c026805b153a 0xd2c0168087801a) (w 0x2a746c08684805b 0xb4155834b00b6 0x226026800d101e 0x234c4748aaf06e9)) (q (w 0x1ccc39487270d7a 0xb404480810be2 0x34407834b0bb2 0x3602d8823009a) (w 0x3600683450e3d 0x3402380871049 0xb6107861e801b 0x8da023c2930e79))) (q (q (w 0x17942b984bd0a12 0xc441818a42809b 0x20623c83a080b7 0x115c5a540878896) (w 0x143c11240898862 0xf9c66d40bf87ce 0x113422a8b4a8183 0x3e61c3867081a3)) (q (w 0x40623c84831695 0x1fbc1dd89b50b4d 0x12140e5410d87b2 0x7f45da412b88f6) (w 0x14cc24f4133955a 0x5de04d824882eb 0x1e4423482bd0f2d 0x68e0228bc282f3))))) (q (q (q (q (w 0x10ea0d4c7570e85 0x2e545bc41b18346 0xc9c3e041d7831e 0x7f62fa89a483ef) (w 0x15b40a58aed03b1 0xb3a0a5c2bb03a2 0x74604b86d9008a 0x22140e881790f65)) (q (w 0x1b620bcc8bb084a 0x13d430581d18136 0x1b620ecc3f70bce 0x8061fb841f0686) (w 0x22f40ec84251109 0x13b421d417982f2 0x321c62c41d98682 0x100444f8aad0e42))) (q (q (w 0x80e4548327065e 0x37a41ad83af16f1 0xd0c20d83cb0406 0x7445fe86d9008a) (w 0x80e00988851896 0x83e2f384890db9 0x251a0bcc20302f1 0xd14556420389ea)) (q (w 0xa4c0a086d918b2 0xbcc1b842158f22 0x114536421d89ea 0xf7c19586d918b2) (w 0xa4c10a821d16f2 0x22f443887b30f22 0xe8210ac0131176 0x16740c781d70896)))) (q (q (q (w 0x80c4428215195e 0xb3a0c7c8930212 0x1b64101c0450126 0x22140e88a62842b) (w 0x22ec10a87b310e2 0x112c04088bd1876 0x87643888ba842b 0x11dc3d988850026)) (q (w 0x20445e821508f6 0x16740eb42158896 0x8720ebc893195e 0x1fbc44287b308a6) (w 0x1b6210ec2eb14f6 0x196084848500ca 0x21c444281d10841 0x194c45d80650f66))) (q (q (w 0x1b62032c109043a 0xf7c195835b008a 0x75c45e806516f2 0x224c084818f042a) (w 0xd62032c00d02f2 0x17bc1004179867e 0x63e2128885013a 0x7461fb8b4d0875)) (q (w 0x224c032818f1075 0x75e50886d8831f 0x1aea099c4f50265 0x8c1ad42018bde) (w 0x29421d42158062 0x63c08481d6843b 0x782032c0651076 0x54c0c141d784de)))))) (q (q (q (q (q (w 0xcec23e83c083c3 0x177414981e0844b 0x8e610d82328457 0x16a11dc33d0ed9) (w 0x2fc18f80c10212 0xb64600837b0012 0x2fe32a85e9059a 0x424309817d0935)) (q (w 0xc7c190876d0caa 0x30605f837b0012 0x5f6011802104ad 0x9be4ec85751ad5) (w 0x234c30882770619 0x32a42f882a30e52 0x9ba14ac5f50bb2 0xdc2137c4f318ca))) (q (q (w 0x9bc14a87ed1422 0x12d421f845b076a 0x9a401d81090d52 0x3042ad83e70caa) (w 0x19432a8641017e 0xc5421080088077 0xe0a052c5ef014a 0x2412052c0a50496)) (q (w 0xb8c1bd829908ee 0xec2f780a507ee 0x181a01dc0650caa 0x154470140a58a1e) (w 0xb0c67382c916ea 0x4242ce40bf86d2 0xee03286550076 0x8fa060c2db0159)))) (q (q (q (w 0xafc4a141ad835a 0x143c05f426f856e 0x2fe16683e10466 0x4ec0e1810500ad) (w 0xb0c5ba8ce7017e 0x153c164814d1772 0x308202bc65119ce 0x19205fc49907aa)) (q (w 0x13c391405780ae 0x153c02b851b15fa 0x1943288ce716ea 0x1f4a02bc2c90586) (w 0x15a09dc0130e5a 0x15e164813b131e 0x21ea0a6c01310fd 0x10cc60141c38026))) (q (q (w 0x2dd42e1805504f6 0x25145dc830b03ae 0x156032865100ae 0x86c39280ab1545) (w 0x143c3288bb90616 0x156032805700aa 0x33c01383eb00d1 0x174c0f585af04c2)) (q (w 0x2d242bb81631a66 0xc2a034c50f0bda 0x19432880550426 0x1a45dc405580ae) (w 0x331a034c2130ca2 0x4c3fe887d1622 0x5342f887290dee 0x182a055cd6b0bba))))) (q (q (q (q (w 0x58e2f780cf813a 0x2fc12d843116a9 0x2ac5d68162817f 0x2fa055c98f00d2) (w 0x194453c8113013a 0x2d2a05fc5ef0426 0xf841aa84251bd2 0x70c2d485ad07aa)) (q (w 0x58e009887c8227 0x1ff431485bb0fc9 0x157c0b180131112 0x1c9c33788e90226) (w 0x70c23085f10e66 0x2ac2988a79017e 0x177401d80691ad6 0x84c13b80570ca2))) (q (q (w 0x340328055131e 0x17142e9817080d3 0x151c5e5890b0b52 0x15c32880690a2a) (w 0x1544c78213053a 0x5546f7405780ca 0x19402a898f00ae 0x1acc16040558276)) (q (w 0x25cc67240578cd2 0x2ae2dd8b8c80d3 0x90a05fc0150a59 0xcac67140ab8156) (w 0x4ee1f28ce28227 0x13aa0aac3e70725 0x15720b8c575068e 0x4a43e841eb8382)))) (q (q (q (w 0x234c4f1421b845e 0x8ce29985df0dee 0x12dc3f784790275 0x37da09dc1070966) (w 0x25c5814261845e 0xb0652b8a72852b 0xc8a161c2851261 0x333440542c584e2)) (q (w 0x6d402c42c98fee 0x178a02cc07d00ee 0x2470240778012 0x6d613c8cb680fb) (w 0xb3e227845700ed 0x1da16dc2a90d69 0x12dc25983e508f2 0x23ac580410b8216))) (q (q (w 0x2ba44b842dd994a 0x2f54162836285c7 0x1c62175c32f0282 0x2022177c07704e2) (w 0xfa41f387590a72 0xc0e23b8ce285e7 0x338a18ac2730d09 0x13bc0cf86191c12)) (q (w 0xd3218bc2e70f36 0xdb44cc40db81b6 0xcb6271877a8633 0x26ca18cc44f0631) (w 0x179c24788cd076e 0xe3c1a184ec8667 0xcac1fb84030d92 0xd2e406848919c6))))))))) (q (q (q (q (q (q (q (q (w 0xfdc2f38c2f0d91 0xfdc573880d0696 0x10943fe434b901a 0x35aa1a5c34b06ab) (w 0xc721b2c5f10176 0xdb625a84b70906 0x20341a587ff0c9a 0xf4c0a08ce286eb)) (q (w 0x2021bccbb507be 0xf7c1e98ce3063a 0xdd41a587ff101a 0x2061a587ff0212) (w 0xc7467184790965 0xd2e3af836d07b2 0x184c320810d0935 0x32a446984f30212))) (q (q (w 0x11c451982bd0e92 0x17642fa83170192 0x20431387fd0d8a 0x163401d87f50caa) (w 0x11dc0898138821b 0xc745ea89051ad6 0x44e086865507ee 0x10bc20a85831015)) (q (w 0x1fd40898081057a 0x40c3cd858d0076 0x40e086865507ce 0xc7408183031209) (w 0x2902081c10d0caa 0x195408681030212 0x40c1aa87fe8207 0x4341a486c8821b)))) (q (q (q (w 0xd8402286c8821b 0x4341da84f307aa 0x18846f5800c821b 0x17cc14480550fea) (w 0xb9c12f862d1016 0x19bc040858d0c4e 0x44e39388e90e66 0xaf43fa80551761)) (q (w 0x1634313843f0226 0x20408187ff08d2 0x441bf81d48273 0x14c425284c7098a) (w 0xa243bd802d01d6 0x117440585f30b72 0x20143fc825f0c5a 0xe7c2c682e70f76))) (q (q (w 0x1bdc2ed846907aa 0x1bc439388e90e52 0x1ffc086865b0e62 0x289a016c0810206) (w 0xb415e87f5013a 0x319c400865b0272 0x1ffc21287fd0676 0xb608680810206)) (q (w 0xd54086c33b0529 0x40c3ff802d0f36 0x2ff404d86c8805b 0x176c09c836503ab) (w 0x4e621f80bb1002 0xaf43fa8b4d0d91 0x11a40ea83650226 0xfdc04081030ffe))))) (q (q (q (q (w 0x44e05d88010bb6 0xcbc27e836f072d 0x1d242798d6b11a6 0x1fd415e88d11952) (w 0x202c5778437161a 0xfdc09c81131b1a 0x11a4064802d0c4e 0xd5404081030ffe)) (q (w 0x369a089c1030ffe 0x312c671848b125a 0x1b146c687fd07ee 0x1fd209cc7bb1016) (w 0x19bc36480470b46 0x3ec04084e30e86 0x4e421287fd001a 0x1ffc01681130f36))) (q (q (w 0x200a016c77b0206 0x25c0068bfd0826 0x1dec1aa802d1012 0x44e50886c88207) (w 0x40e07d81030fea 0x1fd415e87970fe5 0x1e6c234835503a2 0x204016877b0206)) (q (w 0x1ffc08481128207 0x158418a41138206 0x74640480811006 0x9c46718021169d) (w 0x744511877917fa 0x10e41a1879b057a 0x40c3ff802d0102 0x1b241fb81130fea)))) (q (q (q (w 0x28cc4b9879a83a3 0x1c9c11988e9087e 0xcbc2f888010e52 0xbbc1ad84f3064e) (w 0xda41b983d3067e 0x1764040802d1012 0x7443fe81130fea 0x11408187ff0212)) (q (w 0xbac5da42338d92 0x68c3cd428989e6 0x17c439388e91466 0x114119831d0512) (w 0xb43dd81090d92 0x40c3ff85d90102 0x7443fe81130fea 0x9ac16a8ce28207))) (q (q (w 0x1ff462584530ca6 0x44e081880b0d8a 0x2f1c2b48cab0fe5 0xaf4571824d00be) (w 0x1b2400a8b4d0fea 0x4e43cd8469113a 0x1ffc1fb88050ff2 0x1ca437b85db0226)) (q (w 0x200432d872711d2 0x40c36287fd0176 0x44e040802d1012 0x1141a4851d1705) (w 0x1ff4016833b03aa 0x1b2409cc1030d8a 0x1b143fe80bb0226 0xcec63641138206)))))) (q (q (q (q (q (w 0x1b2409c832f0347 0x1ff440581131b1a 0x139a089c1030d8a 0xd042f584bd043a) (w 0x13cc5da827317fa 0x40c36287fd0226 0x2ef41b1402d805a 0x7ba081c32f06b2)) (q (w 0x44e3ff80fd063a 0x2f436480bf1001 0x19bc02082c9001a 0x1fdc3998063055e) (w 0x338c65486190be2 0x116c243847b101a 0x176440287f90226 0x1ffc07e8dd11016))) (q (q (w 0x254c1a28d6a80c7 0xcac364804504ce 0x12f463b40bd89e6 0x2fe29885331002) (w 0x1b24201802116a5 0x179c6718a250656 0x44e5c383f715ce 0x1c9c35688e90b35)) (q (w 0x196a09cc2ab0e66 0x25ba0e8c8011ad6 0x202c2ec87f70592 0xa1c0dd41ef8ef6) (w 0x1dea10ec7f30bc2 0x1fda10ec21d01d2 0x28ba10ec21d005a 0xa1c55e87fd0136)))) (q (q (q (w 0x20343f986c90bc2 0x8ce10e80810fee 0x3102133c6090591 0xbc435c87f312ae) (w 0x8cc3ff80ef04ce 0x87404087f70552 0x8ce2f0866a843b 0x138a135c49119c5)) (q (w 0x1bba144cca511d6 0xa5613b82c90a9a 0x2afc00686c11295 0x17c415187330cde) (w 0x1dec4b787f5145a 0xb9c14a8a97101a 0xb5600988b2852b 0x3c4175c6e50019))) (q (q (w 0x2d2a177c3e50eca 0x10a43c382ef07a6 0x141c22d84530962 0x3f46e88885040a) (w 0x2114235846d0f4e 0xa4c00642ef88d6 0xc5644387870607 0xcbc2a4823b1695)) (q (w 0x221418784ff10fe 0x1cfc4b58c970be2 0x221c2ec83150856 0xc56235816f0852) (w 0xc542298c3b05dd 0x26c5fe42ef88b6 0xb6e04682da862b 0xf9c32a8ba10d51))))) (q (q (q (q (w 0x13443f43178212 0x11cc236826e8693 0x1c9c474819684df 0x1a5a0cbc72f0e3a) (w 0x19dc04882b30572 0x992002c0050cca 0x24624182cd0c9a 0xe3412b8a3106e1)) (q (w 0xa4c3c342658fa6 0x1e1a1aac43f0c22 0x1434140c87d0502 0x9a444388571102) (w 0xec2b0887f0abe 0x32b4115878686cb 0xdb62b4856710ae 0xdb413fc27f1b55))) (q (q (w 0x17c400687330cde 0x9a4443803b0bb2 0xe3460f436d90f6 0xa8c13283310806) (w 0xdb421482ef04be 0xb9c4b1800d06aa 0x23a439488d30bea 0x17c41b287fd0e4e)) (q (w 0x17b413488870bb2 0x21ec01d856110fe 0xec42b88810502 0x9a444385d90be2) (w 0x2c1c648426590f6 0x2f342ca8c1d04c6 0x1c7439488d303c2 0x23a45c286850e5e)))) (q (q (q (w 0x17642f883810e4e 0xafc1b342638bea 0x1b82140c475056e 0x2542d080e1003e) (w 0x11b42398280803f 0xa8c22d801f0f4e 0x9943428b850702 0x1ca439388d311d2)) (q (w 0x215c44085f50be2 0x176401d82e712c6 0x7e43d8269110e 0x42c1c680710451) (w 0xb640d9807708a2 0x1934048830d0622 0x7a038c5e9059a 0x2bc2bf87fd0a0e))) (q (q (w 0x16340388889071a 0x258c43d87d30076 0x17745f6401f85ce 0x24629c876880e3) (w 0x138a085c3d30c05 0x13520d9c4450dda 0x8a620185d11352 0x17844ab88d30155)) (q (w 0x23f426186c28157 0x17d42ef82ab045e 0x14cc1314265850e 0xa6c01d42638ac2) (w 0xe0a140c3f7169a 0xfdc5a6824b00de 0x163403b42818502 0x26c20d42b785fe))))))) (q (q (q (q (q (q (w 0x11dc3ef8da70686 0x22aa16cc3f71446 0x4e4342884b0772 0xaf4279855f0cb6) (w 0x9c3d68361044a 0x20d4379843913a2 0xcec45680831132 0x10841e9847d0ef2)) (q (w 0xa0405d83f70cc2 0x9c16c82b6804f 0x22013c3f71252 0x26c1a1842114c6) (w 0xfdc0548403063e 0x1ca2013cbeb004e 0x2ee14985f10466 0x2f5a09cc33915c1))) (q (q (w 0xdc2112c6550442 0xa06200835b13a2 0xa0215bc06510a1 0x1dc085894708fa) (w 0x9c228844b09ea 0x9c3ef828085b3 0x11f43bc82d907ce 0xa02177c3f70676)) (q (w 0x11f417780a90676 0xa0616c83e7004e 0x1ca446983030c21 0x2bc427985f50be2) (w 0xc7c2ec800306b2 0xa646658cd90642 0xb641f382810012 0x10fc229844b08a2)))) (q (q (q (w 0x1ca2001c3f7004e 0x176414985f10b66 0xa0648882e8804f 0x179c30284890c6d) (w 0x240414b88f28533 0x95c0b286d085b3 0x28c40b5883d123e 0x1ed441e809504ae)) (q (w 0x59620282d90026 0x1ed444381991079 0x66414b42d9912a 0x20ba0ccc2690f42) (w 0x8020ccc1990006 0x21ec3d488310fae 0x5940ccc2d90332 0x20f43da88951936))) (q (q (w 0xafc15d81990026 0x59615181c5055e 0x5160a2808b04a1 0x24f41188cb50f45) (w 0x1a3433789c11672 0x32643998039006e 0x4a428285dd0cb6 0x8bc1428b7a806f)) (q (w 0x66614287868073 0x18445c6838b0a81 0x32100c2870bc2 0x35458842318b4a) (w 0x63409a887c81ab 0x221462c84f30a02 0x15fc443864b0526 0x1f4c6618cbd042e))))) (q (q (q (q (w 0xc3c1a48884826b 0x9a63fe850709fe 0x19bc44380d50489 0x17c462c87330526) (w 0x8bc3c3813504d2 0x184125800d0bba 0x9a462c40d585a2 0x3413b824b026b)) (q (w 0x63214bc2d101aa 0xa5c62c857f09e6 0x9dc00682f70372 0x3206ac06101aa) (w 0x105a14bc27718b2 0x14c4299887d139a 0x1cbc337871d177e 0x221411785f10e66))) (q (q (w 0x1d9400688870bb2 0x19340f6821f10f6 0x14414b830d0612 0x22243e98cc301aa) (w 0x21fc2c8887c843f 0x221410f84fb0a02 0x87e44480d500a2 0x19bc14bc0470f0d)) (q (w 0x1ff464b82d98e66 0x9dc09a42ef843e 0x192c188830d0426 0xc3209ac0d50496) (w 0xbbc44386470d0e 0x35409a88850a0e 0x3410f87fd1112 0x17c4140887c81ab)))) (q (q (q (w 0x9dc50984f30a12 0x15cc2468af51696 0x192c3e9835d1592 0x4d62ee82c705a6) (w 0x4d443f84ff0d0d 0xb4c02887fd001a 0xa5c443421f81f6 0x1ec43e821f05c2)) (q (w 0x13fc2f887330cde 0x1ff42ee813510fe 0x3ec00682d300a2 0x17a4060805a80f7) (w 0xb4c028807b105e 0x14632587d301f6 0x1ee3e9850f0159 0x146c28a8b11004d))) (q (q (w 0x137438384a4815b 0x12ec2d8813f0786 0x157c43e81eb17ce 0x10d431c8bd5071a) (w 0x36d424b882d0c0a 0xb3400f805108b6 0x1f4c5a8807b10fe 0x3063258c610bd2)) (q (w 0x281430282391695 0x2b463080c1176e 0x2d444438445001a 0x7c32587d30602) (w 0x39444285e90076 0x75a056c8450f0e 0xe340bd40c1928a 0x13fc27b87fd10fa)))))) (q (q (q (q (q (w 0x1ec060887f015a 0x221432582cd0bd2 0x16a056c7d3108a 0x17a403d80ad1926) (w 0x211432587d3059a 0x189c06a405b910a 0x2c4449e407b905e 0x20bc168804d015b)) (q (w 0x221c2f9899a8183 0x234c060810f060e 0x17c439987290cde 0x342b9864b0bba) (w 0x211403d878712c6 0x48c09380048183 0x27cc0a28085127a 0x1ccc356866f1912))) (q (q (w 0x342ee822f0be2 0x2204060887f028e 0x211402887a710ae 0x2d2a060c82f0ffa) (w 0xcf41838a130c0a 0x22d416882130af6 0x13fc187826910fe 0x192c3fe80c109e6)) (q (w 0x6f458d40c1908a 0x14445098cdf0aba 0x1f4c2b981591536 0x1209ac2210c96) (w 0x26fc4f9817b810a 0x3684263813f025a 0x146c2ee85a90a62 0x1bdc37f83290036)))) (q (q (q (w 0x1ca439386ad0cde 0x13dc25d85f10e66 0x192c42b888110fa 0x177411080510f4e) (w 0x4d443f800d045e 0x20b46c8401b908a 0x18431e8c571696 0x16a42d78a130a96)) (q (w 0x144325801b0a2e 0x6e42282210212 0x37bc02786d71a15 0x192c28b832f0766) (w 0x4d411081050212 0x4fc6f7405180f6 0x17c439386ff022a 0x15e4028887d09ee))) (q (q (w 0x4d443f801b0abe 0x1ec060800d0bba 0x2214422805b105e 0x1460cc88448037) (w 0x2f041ad833f06e1 0xd3202dc32f0832 0x6fc41d407b9452 0x3942ee8c590ec6)) (q (w 0xbc40a807b015e 0x16ec307407b869a 0x3164121883d0183 0xa4c41e41358bba) (w 0x2344f941998efe 0x1e343bd8937028e 0x19bc35682970526 0x51c54889f2837f))))) (q (q (q (q (w 0x214c40588ab01f6 0x4d40cc81bf110e 0x1ccc33786ad04ba 0x17742f8872911a6) (w 0xfdc2ea85c7015e 0xe74298855300f6 0x854017800d07fa 0x142c02d807d069a)) (q (w 0xd8c1ad84f30a2a 0x17542e3832f0afa 0x2f041fb83f90ba2 0xbd4443405b8832) (w 0x210c2df812480f7 0x19bc37f8b810486 0x325c14987330e4e 0x22344498789111e))) (q (q (w 0x209ac5dd0ffe 0x48c09385bf024a 0x1e1a000c23f0486 0x19bc0008293084a) (w 0x17c439386ff0e66 0x111411941238bba 0x48c3c841258526 0xe8c092878d0ef6)) (q (w 0x17c4394872f0e3a 0x1ec2ee83c3026a 0x13cc28a850b002a 0x2e41fe82110646) (w 0x106402d82c507ee 0xeb403e407b87f2 0x146448d835f0722 0x2f041fc85d1065e)))) (q (q (q (w 0x1512091c05b0832 0x1f416783910452 0x188a0dfc3f90b9a 0x75e2e683fd0452) (w 0x1d942f882070e55 0x177400987fd110a 0xf5c0eb853103d7 0x20ac2798515037e)) (q (w 0xf0c1fb832f00f6 0x16e006812300b6 0x165c58485611111 0x4103827700a2) (w 0x1ff444287650a62 0x30c009814d03d6 0xf0c1c783a307de 0x1c9c37f87330cde))) (q (q (w 0x17742f8872f0e3a 0x1e1c09288868003 0x4d444a407b90f6 0x48e167807b084a) (w 0x54000835b067e 0x62ee85f10e52 0x11441388ae500ed 0x1145ea832f0282)) (q (w 0x2b9209ac05b0876 0x17c4394812307ae 0x11400a80b90002 0x142c62840018bba) (w 0xb3c21887048247 0xd0c0d1841b06b6 0x20a0c0450136 0x62a000c14104e6)))))))) (q (q (q (q (q (q (w 0xc41f780af00e6 0xd7c061838f005e 0x428c84ad0afa 0x5040228123001a) (w 0x16c5ea843b026a 0x1141904001865e 0x2112039c36306b2 0x240a061c7871242)) (q (w 0x30c21287891242 0x62c0c481ed0242 0x38c06d82a301ca 0x3c416d40c38192) (w 0x1d9c42387a91062 0x36e43d82270f12 0x1443d386b91181 0x230c462878700f6))) (q (q (w 0x37bc06180db084a 0xf9c00684c105f6 0x113c219843107d6 0x1cc1ea838f0012) (w 0xbc02d8bd50832 0xd7c1a1802b0062 0x11409180010a2a 0x13fc603402b865e)) (q (w 0x10943fe887f00f6 0x2ec3c4402f8bba 0xac0178d6d044e 0x48c1af844f0686) (w 0x10fc26080450012 0xf541f38bd5071e 0x420c851500e6 0xcbc02d800d0bba)))) (q (q (q (w 0x11640278c148057 0xc841bb832506be 0x1cc1c783e70056 0x16c5ea80010a2a) (w 0x70a000c32f0832 0xf540bc402b88a6 0xf84012402f8012 0xfe403e4025805e)) (q (w 0xc616b8638805f 0x162028c0011ad5 0xdc4083803d00ba 0xf61ed83690f76) (w 0x1e6c519808103dd 0x23a455f8ba50fea 0x1b142ec85f10e4e 0x16e3248c0080b3))) (q (q (w 0x8f4223844112f5 0x7fc151805b101a 0x3c405882f11012 0x20143fb82c90a72) (w 0xb43bd839f0ff2 0x17c439986bd0026 0xc3fe86c50bb2 0x16aa01ec03d0eb2)) (q (w 0x1760ee82b103da 0x39402e80fd0f35 0x3a402e40738d8a 0x1cc25884850f36) (w 0x203401687f70592 0x4c36283d90222 0x1ce3bd80030ffa 0x1ee5da83790205))))) (q (q (q (q (w 0x1ce01e84f300e6 0x59a03dc4f300f5 0x1a3c3cd80670082 0x8c40684a711da) (w 0x1fdc16484cd0cda 0xcf411d8a7f1982 0x1764009802d0002 0x13cc00187fd0d8a)) (q (w 0x15d41ec8073087e 0x8e01e807b00a2 0x1b1407483e700b9 0xf63bd80030ffa) (w 0xb2401e80d30f35 0x1fdc00187fd0026 0x2f4031405d805a 0xc7424e805d19c6))) (q (q (w 0xb2401e879b0046 0x1fdc00187fd0026 0xa5201ec3e7005a 0x11e43cd8ce3017a) (w 0xd2c0728537090e 0x1fdc01e880d0c92 0x1ff436285d9005a 0xf6011831d0006)) (q (w 0x99c3b1813b1b75 0x1ff436285d90956 0x2024011831d0006 0xb43fb803d00f6) (w 0x14bc3ac405d81ca 0xc7402e8be90ef6 0xb43fb87330d7a 0x202403d85d90be2)))) (q (q (q (w 0x1ff43628023007a 0x1b0445c405d8006 0x1b240068059042a 0x1dc10e832b0fea) (w 0x18cc24384790f36 0x4c02e84b70962 0x99c399866f063a 0xf403d85d90be2)) (q (w 0x1ff4362802d0046 0x329440140598006 0x78425780bf08b6 0x4c02c880d0cae) (w 0x99c39388e9063a 0x202403d85d90be2 0x1b140168023007a 0x1dea011c0030ffa))) (q (q (w 0xb43fb802305e6 0x1ec2f887330d7a 0x1ff436285d9007a 0xf61d580238006) (w 0x16601181250ffd 0x1fd404e8bfd00a1 0x1ae439488c10be2 0x1ff4473879b00b2)) (q (w 0xa1c40685d9007a 0x1663bd80810fee 0x227202ec48b04d5 0xcb402c406388d2) (w 0x16600680230ffe 0x1ff400081d503a1 0x16439f896b007a 0x19e2ee8c4680b3)))))) (q (w 0x1fdc01182310ffd 0x251c0894023805a 0xb601e87fd0f76 0xb440680230ef5) (w 0x47 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,1843415),(2,17614015394803177156301048845757890564),(4,119860593524871),(5,1097756),(6,52),(7,886396201694690895436865437737),(9,2072663),(11,49187399129987718660769329979488239625),(13,1148535560240545856),(15,963876435411075158),(17,11274616863),(18,1085495068176449671),(19,4612154443369726378013),(21,139103053725792),(23,14161658060),(24,633902378359595186575514108066),(26,628943061603883831368224251945),(27,2150185501824244306465206688882705),(28,19647332212729982784610326),(29,123708011634800),(30,11275001896),(31,13208949690512576405571),(32,1040432129907859521),(35,1387177408398270493),(37,17047003262),(38,77077913371533558110601384),(40,15436415081),(41,47189744013587044282383003897085272081),(42,1144053406526529648),(43,262462633466165444101101944862),(44,11275313192),(45,1148550411231813822),(46,8228216242955806302248),(47,4259926916113691908810741788105534876766470175),(48,140200686117036),(49,1720444883153936415),(50,16107708528),(51,1387144422915194909),(52,557139516642199178836859674678),(53,9408924972109620846761),(54,1004398385019617423),(55,1573027),(56,38387231988294922868613149),(58,3800484180133484576809),(59,131956026753228),(60,468410099065856029),(63,37783101291044111051563044),(67,140202833830081),(68,9335056925524334592086),(71,4828255632155160073100154185134072239816556584),(72,792350539227586715109288321053),(79,127008023134391),(80,1108003719927292039),(82,132506654629974),(84,1335399),(85,15385147566805177827381),(86,93095700789486743013744693),(89,1032478867289171909012273487901),(91,1753254225954763819422961832527388271059811970501207703556),(92,67),(96,14020088509751603200051),(101,15302271141),(102,9482446177196128600118),(103,1108003719927488674),(104,9335065932723589333078),(105,123709756670111),(106,7896075746245157240887),(107,127004465758342),(108,140204713058509),(110,8560316177030487261320),(111,111234310058345647269781549),(115,1878056573977665577),(121,77077913330993465621053602),(123,711647912471830561),(124,14020088513050675093573),(127,210023767433310),(128,9408852910117939150934),(133,131956496613585),(134,14430101663),(135,1148557009375518910),(138,1612349146651205670),(139,860288146155643045),(142,1720444884026351671),(143,940931148534693700615275003949),(149,8412728730136951906404),(151,7221102354620742551817084098486313),(152,421971238626495623837783361260723659489286),(153,1080989267176636521),(155,11544101029),(156,59489565134428437384166937531401969670),(158,15302230181),(160,8855446083207580647559),(162,11437229051169969790983),(165,1052364497245899770231578312751),(166,139103657705574),(167,11806208975238309601309),(168,7181353014),(169,25569427560),(170,77380144830938617149128840),(171,38387674926353516323389502),(172,77077913371533558848757922),(176,76471679385118692879810695),(177,139103523487844),(178,572025328839942191),(180,1035927981531660455),(181,1035923583082487942),(182,1035927981531652230),(184,8892375605649576943782),(185,1711473419906662507),(186,881451091072486303439392251945),(187,127008023134343),(189,17614015394803177156301053244139945988),(190,104465886683271),(191,13208422760010325221414),(192,132506722082952),(193,1711437685778645052),(199,131956429299824),(202,139654150996065),(203,113945944534685604750417968),(204,1135007165749575733),(205,135254359851143),(206,1396207697866973237),(207,1153045214363123871),(208,945894393560867997995703713830),(212,1715935233729552437),(213,307041168638461097597651427356),(214,1387168612640792621),(215,76775681921134051743604901),(216,16107438239),(217,314474552489441279634735104029),(218,17614339910880350967769306588158156806),(221,38387674710156541732233248),(225,139103255052384),(229,1026940575633997924),(230,933445177628094913627862581301),(236,1080990918592037060),(237,130857387729111),(239,9408979020804250853545),(240,4686036008454570442812),(242,9372026984762030350542),(243,4686036001856560750623),(244,631424986754742959874925396127),(248,11363757363134139375652),(249,106389051208812818512216095),(251,13134969046239419998249),(253,15237582609869884022815),(254,38388006981259840396443708),(256,7708216907519667890909367100678188),(257,12953313415),(263,140202431144086),(269,31435797993673398440861737),(274,1085497267669442729),(277,4686036004056255078429),(283,609138438975003871658447847592),(284,9445818460806594437293),(286,572025879132864572),(287,169328817643556),(291,1108009217821139103),(292,1040449725516660871),(294,13909417040410885677094),(298,1148557008301383839),(299,104465886920854),(303,1720444885033271358),(304,1950114167680049193),(305,314474553079791146386464743490),(306,314474552784620701765276704800),(311,314468810017930061362114166815),(314,140204712927451),(317,9335137989766461898914),(319,1387177412491960373),(324,314474553079777631738687561757),(325,1148557007093506231),(332,1153061708313092311),(333,1097841),(347,16107044928),(352,9076843046387410665607),(353,314471832295536067992036311069),(359,139104328851662),(362,8322375767),(364,13909808870622507753525),(366,38388006967746293205286972),(367,16980295843),(369,77380587633869427754893522),(370,1144019320927789214),(372,11363649245956488470569),(373,468410098595921949),(374,933438225492970886117168898080),(382,34155991763765507312132125),(391,1026938374059794518),(394,15503908999),(395,1085491218543550600),(396,1153060608935755995),(397,93394205601230858849075253),(399,13221773446),(400,13355991174),(402,1859718),(404,1387164214124494853),(409,9445881522746920943823),(411,11437445226701668032534),(412,1468220762757849094),(422,1035945575865442438),(423,106389641527148872808505361),(425,139103053660256),(427,7748766888976957276835357435682910),(430,9408924972110560370878),(437,13758644358),(443,14698168454),(445,119860593524899),(448,933444573054567718107344601165),(449,118208372719670),(454,12282159190),(467,2150170653798176453410861072367660),(468,9482495749231247278216),(476,139103322169537),(479,77077913376038258994585776),(483,111225344864159682825822285),(485,138003139313814),(488,277330608654923736974124138512),(494,1153060607593316540),(516,1711436585126035516),(519,9408911456361728368806),(520,118210453299336),(521,4612194981813821022237),(524,1876131),(525,122060220711062),(526,14094442994028134785086),(534,14093884496544365289527),(535,139104395993293),(541,1966214),(545,38387674926353513772736529),(558,1720444883154198590),(560,1144031963700273247),(561,9408884439714182652111),(562,14093884496543895789647),(563,38388006850631808615440401),(585,1148550411231821983),(586,124826276857168573564903465),(593,124827752659750363341840478),(607,15436906723),(612,38387674881312019739762729),(614,77078319244940828349309135),(616,572025879736934462),(619,9335178533711067709628),(624,108202919607636518030991401),(625,14020097521897922011165),(626,314470321470415540720478142508),(629,1071984270166769830),(655,13208337187768711503919),(661,11363649248705133223965),(667,1148550411231936732),(673,9408979020254294057170),(674,1139548160517578940),(682,11363757328498919055401),(684,4564094347063854228714687981609013),(686,1135037413527748780),(689,3837341632337058996253),(696,13503584177088541343790),(704,9408979015304142626978),(707,633902378470275652120437309614),(708,8264852992934283845665),(709,15033483351),(718,140752589529248),(719,9408924972109419520162),(720,106115154305160),(730,631425893818038048723517841570),(734,1035953269224841246),(736,1135033565236396137),(740,8560329682331811217570),(747,1153054010859307201),(774,13208765033582005379170),(777,132506252460225),(778,2535603289261842429467073706270749),(780,1085491219013312672),(781,1148550411634614491),(786,96718677764131257546350633),(792,135254359949462),(794,11806208974137992667153),(797,127008022913183),(798,1153061708313116862),(812,140200551833772),(813,25233784933),(814,1143983578947231797),(815,1787965337157812228),(817,1751958533056086060),(819,1842030525603495980),(820,1769972931565568044),(823,3547445),(825,262460819745340580137078677510),(828,1008926177124515936),(829,3547421),(830,3547423),(833,3252519),(834,572025879535616062),(837,3481897),(838,3547433),(840,14942340130748496445506),(841,1783483730447679532),(843,1819512527466643500),(844,279253417023815716),(845,1148557008704381135),(848,57730487823990608393289760),(849,37783433305389451108974621),(851,1108005919286091926),(852,1153054010859290784),(854,3547447),(856,1139543211977179296),(862,3547457),(863,3318087),(868,11275386920),(869,15301918820),(870,12885999680),(872,16912531580),(873,17046749310),(877,123159731953760),(880,14362394710),(881,127008962699430),(882,3837215530447645442077),(884,12214911030),(887,1139543212715417788),(888,3514721),(889,15436136550),(890,1148555905970987158),(891,3416421),(892,4612194980714644938793),(893,5940374066470217809968),(894,9408965510005369061569),(895,3383655),(897,1143983582973763637),(900,115463853326531619520241686),(902,107605761626497342771732521),(903,37480832969660160073408558),(904,35062685984355792753778705),(905,15033483360),(909,87970997739655),(910,3481969),(912,59380540940356),(918,14429905059),(922,140203907621023),(923,105565398425664),(925,9408979023553701355727),(926,169328817659957),(936,123705862881296),(938,9371914378822118522934),(943,1153054010859167904),(944,118209782030471),(945,4280113035200017334304),(955,1153054010859307153),(967,1035953271506542656),(971,38388006895683748747452445),(978,10604298270),(990,126459138875433),(992,13134545706772720951337),(996,14899929271),(1004,9408979012556504391863),(1021,132506655137927),(1034,138542827675701),(1040,1148524020133937302),(1073,1040453574143000726),(1074,14020088513050473963580),(1075,1085495068646211720),(1078,8560329705973257527465),(1080,4686035992508094652447),(1084,1148541615004549255),(1102,1720444882952609823),(1107,14093884491595489198127),(1112,59847953106111429574983815),(1116,9408695262138332397718),(1120,11806208974138932191261),(1122,123159665098806),(1127,3383607),(1128,14093884498192760234015),(1129,3416445),(1131,1153061708313116883),(1135,1396149973036736534),(1137,1153061709319864540),(1139,17114521759),(1140,3383679),(1147,13208364209916567396422),(1149,1148557007965921468),(1151,864759852227338293),(1152,106113677393950),(1153,675614717339238430),(1154,1153054010859307228),(1158,7932847631706153353351),(1159,3837377666631636164637),(1161,1148518521434792086),(1164,1139543212245663940),(1167,10671546422),(1169,127008023134358),(1172,15101214925),(1174,122060220391559),(1177,1148557008301686972),(1178,1035953273654026336),(1180,19647258425752038611853334),(1182,169328482099236),(1184,1080989267780247616),(1185,262470492037476332793191841836),(1187,14430036130),(1188,1153060609606778941),(1191,104465886945415),(1192,1153061709319733421),(1193,127557107761288),(1195,3416373),(1199,1148557009173881015),(1201,963858837386477632),(1202,8892375584755768656008),(1206,3088705),(1207,35062685984358542472372253),(1208,77380587633869427754893516),(1210,13577312602188096593959),(1211,116010759012502),(1215,140204712927420),(1217,15385071003414905135145),(1222,14429642782),(1223,1139516821281816738),(1225,1085473624411127944),(1226,38386863053417298511839264),(1233,135254830145686),(1235,11437553318590417354790),(1245,11363716799950899028004),(1247,1396149973036736550),(1248,89464348029142593159110694),(1250,106113677393948),(1251,11437553318590417379366),(1255,8855464076159572877366),(1259,9445818464106941382829),(1263,11437553330685045284895),(1268,1720444882952634419),(1272,9445881522749001547966),(1273,1396146124611698710),(1274,7261830578286269596025549368918022),(1275,1387176312980340789),(1277,11437274089915827929119),(1279,11363649248705133297709),(1280,14020088513050473570349),(1288,12282232967),(1289,9445818464106941358256),(1290,14093884496544566927454),(1294,5192923331756370241040753789149225),(1295,13171538285660035973180),(1297,127008694296791),(1298,135254360244374),(1301,1080989269927731296),(1302,4280113035200151650336),(1308,1153060607928934560),(1316,11806488200064943783967),(1327,633901773896658352168423358624),(1330,131956697014313),(1332,8855256897381701705751),(1333,9445881521099733713007),(1336,13208364209916567396390),(1341,140752589545631),(1343,1085494518890414216),(1344,16912982191),(1345,9445881518900173586611),(1347,7748489604918071411913246125047870),(1348,1085494518889906311),(1349,14093884498192089227295),(1351,2576128491667288936085707345477676),(1355,38387674885799676314124319),(1357,77380661380311127124476073),(1360,767595366621231942009599991839),(1361,1044935729736769672),(1363,1144046262049292393),(1364,1080989267109158966),(1365,1135039062794535017),(1366,131956832239721),(1369,16913301621),(1380,9408924972108614082722),(1383,9445881522749001416894),(1387,11806425149670160670752),(1389,1153060605445120093),(1390,1035953270835454006),(1391,1080994217999442092),(1392,108202698242201285109932073),(1393,14093884489946423025695),(1396,16980263117),(1401,9408979023552426025150),(1404,132506520756388),(1405,1157565308946088000),(1411,1720444884831576111),(1412,1148557009039663292),(1420,277331515939669825596911108140),(1422,1724914395572043808),(1430,1720444882952659003),(1434,107602773289988398068310052),(1436,1387164214124494889),(1437,11806479192865621934111),(1440,118203875909655),(1441,14093884496543492988990),(1445,981902380337037398),(1448,77078356160951919358484642),(1451,15237582613718174720022),(1455,13208332683068297371689),(1458,1044962121573073032),(1459,1085494518219407496),(1462,2941239),(1465,8228216242957416915008),(1470,127008492937366),(1472,1387137825308483613),(1474,1720444885033402462),(1477,1108003718585311410),(1478,14020088513050138124341),(1479,1148557009375502556),(1487,1035950524204638342),(1501,262472305979671133941301526556),(1504,14161297545),(1511,123157584470112),(1512,1085495067438268552),(1513,14765711556),(1516,12886450351),(1523,1148524020133838998),(1527,11437553318590417354774),(1529,1108018014988288207),(1534,15503909014),(1539,27918237800),(1545,11437553318590417379350),(1554,1148557009039925468),(1557,140204713017569),(1560,11806353092075787255839),(1561,135254360342663),(1569,1387177409069375541),(1572,132506252263593),(1573,16980304077),(1575,11806488200064943972400),(1578,37783211975992361860980765),(1579,1153061706366836926),(1580,57178631626805),(1581,563007131717378077),(1582,127557309087913),(1584,9445881516150992003248),(1585,1026943871617933408),(1589,11806353092076257116189),(1593,819750800968704151),(1598,20871807080),(1601,123707340349576),(1604,11437445230550093045801),(1612,4280113025852893331464),(1620,572025879132880958),(1621,17614340000011127101951973209923690502),(1622,309519165997544756919495245870),(1623,1157565304919687264),(1625,132506252247209),(1627,262474118076930293647676858374),(1634,106113676853276),(1635,107598678076772488547999780),(1641,123705863176220),(1642,1085476375002161288),(1644,119860593524764),(1648,1144040764491153513),(1653,34155991619643720757125137),(1654,792729753027379335),(1656,14093884496544566591535),(1657,115464222261428487545389103),(1664,108203030288100962167349295),(1674,1107994922022486178),(1682,9445881522749001294014),(1684,51177630859696522518938014278855401478),(1699,752191851641364533),(1701,1153060608063275196),(1702,1130507972356915350),(1704,77078356138428975969394850),(1706,63473212966837899587181743815665393708),(1710,105565935607980),(1726,131956697014300),(1748,130306893562061),(1751,11807303351597028188192),(1754,1008928926440464542),(1758,1387144423049437213),(1767,1153045214430617793),(1768,139104395993248),(1780,16980336836),(1785,864791188107345973),(1787,1950114167545806889),(1788,3984960646211910934569),(1789,1153060609606910013),(1790,107601666449312979251273769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c02e892d0d91 0x1644058ae90046 0x8e01e87fd07ee 0xe2016c0fd0969) (w 0x2c7201cc2a9011a 0x19ca01eca8b0562 0xabc453401d803a 0x1760d289ba80b3)) (q (w 0x1ce4df801911bd 0x373c6e8831900ed 0x42451c84530002 0x3a401c40778ca6) (w 0x161c5ec86208073 0x2b7c310407b8bfe 0x176462a407d8c3e 0x2c615581cc8103))) (q (q (w 0x2ee21f82930c21 0x52426e855f12bd 0x316469485bf105e 0x9dc42b88810486) (w 0x5343c3898f038a 0x1c9c37f87330cde 0x141c3e985810be2 0x2f62ee82e70036)) (q (w 0x20bc0b780010159 0xa2c2f887330cde 0x163405e88fb059e 0x1774173801b0a0e) (w 0x3640808536815b 0x27fc00640bd88a6 0x18bc00c81d3196e 0x2d5c4ab8b2d13d2)))) (q (q (q (w 0x1ae428284f711d2 0xbc451689950d6e 0x2114155888104ee 0x6643e85db00ee) (w 0x2d2c3908bf30299 0x14c42e18601064e 0x1bbc6a5862107ba 0x2414072845b0032)) (q (w 0x114c43e86a9085e 0x20bc05e88890c9e 0xedc62440198002 0x146c1ec864f0b4e) (w 0x13141938cb2817b 0x1bdc05e85310bb6 0x443e865b0e52 0x4fc4d3882e817b))) (q (q (w 0x15d4275888910da 0x12ec0a6869b067a 0x146c05e85bf0972 0x21f432d87330d5a) (w 0x2f603b88450002 0x253c28d834d18b9 0x8c2f48d2503be 0x18d41518889105e)) (q (w 0xa140a78a491182 0x3943c383e70c9e 0x3f43d381070eca 0x53427b865a817f) (w 0x1ae405f800c8187 0x153461240bf9ba2 0x36e13a80d11696 0x13dc38880bd0045))))) (q (q (q (q (w 0x1ddc0a6882f0eca 0x1cec241869b0bd2 0x193c24987a701b6 0xf9c000887d0bb6) (w 0x3422d82c2817b 0xac4074802b120a 0x193c24e8a7b0f4e 0x1e1c000887d0bb6)) (q (w 0x6206dc0bd1112 0x14c426581210b92 0xc9c2dc855f0b4e 0x534659862d0c5e) (w 0x13cc27b830f11d2 0x1f4c5248a970d6e 0x1bdc000887d0bb6 0x12bc22d80e5017e))) (q (q (w 0x1e9c15883e70c9e 0x2f444486b101fa 0x3f424d86011292 0x193c06886b1095e) (w 0x6606d80bd07ce 0x66a05ec0d5105d 0x63401140bf8db6 0x1dfc0f3879481a3)) (q (w 0x2a43ef40db8eea 0x35c052843a8153 0x38e082871a81af 0xb72081c20d19d9) (w 0x10c011411188e2 0x44e00088328087 0x1022091c0010f15 0x228a092c293088a)))) (q (q (q (w 0x179c31841358002 0x4ee05483830136 0x2a41c1809b0c61 0xdc50a870e8293) (w 0x2ce45c083890b76 0x40c01187c11306 0x2e40c881c5027a 0x9201bc6f7001a)) (q (w 0x9ec28d844f0802 0x5a40d0818f004b 0xdc036890d027e 0x23a4271889d107a) (w 0x1c9c33788d30dfe 0x10140a887330e52 0x2b74089877f106a 0x11a44a3841b0002))) (q (q (w 0x1e7c071875d001a 0x2bc08488310822 0x53e05483830136 0x40e0c8813d0205) (w 0x456e814f0be1 0x1d540a485ef0bba 0x3405483830276 0x1ba439683828277)) (q (w 0x5240bb813a8293 0x187418286228277 0x59e0c48022829f 0x238a0b4cc5b1129) (w 0x2bec33c83531b52 0x920bcc20f091e 0x194450e80230206 0x5a415e81571126)))))) (q (q (q (q (q (w 0x271444b888b126a 0x424003888d1202 0x5a600685dd0002 0xcc011810300d9) (w 0x934042813f0262 0x3405c82bd0e12 0x1ccc356845b002a 0xada019c72711d2)) (q (w 0x1b4012890d0946 0x1eac00780370046 0x3fc01987ad0ea6 0x19bc37f88e9127a) (w 0x9f439987290e4e 0xb9c62c85f1051e 0x177400080e30822 0x179c20d845b001a))) (q (q (w 0x26c0038947144a 0xca40bd400f8c12 0x1ab433789bf13e6 0x17c409f828f0e66) (w 0x40c036890d18b2 0x8bc20884050172 0x106c00080e3002a 0x177404d8007128e)) (q (w 0x5040a74025801a 0x1d42988327032a 0x228c0128023006a 0x3c45b88ad0f6e) (w 0x4084822f0822 0x106c22d8169001a 0x251c1e58a250bce 0x3e04d80af000e)))) (q (q (q (w 0x4fc3c889930045 0x17c412681570992 0x1e543c68cc5057a 0x24f2012c00d0bba) (w 0x22fc01980358cde 0x9f439987b51166 0x3c62c85f10526 0x40718411004a)) (q (w 0x106c22d800d0bba 0x1c4a38a250bce 0x351a007c09b015e 0x2ab406e8965057a) (w 0x13cc02885bd19c2 0x4208800d001e 0x1c4a38a250bce 0x3e09d81770136))) (q (q (w 0xae4345870f1381 0x18241c486a50566 0x116403a8b390d32 0x4a427b822f0806) (w 0x146c01181471bf2 0xc841b5837706be 0x35c05486f3063e 0x1b2c14d843b0f4a)) (q (w 0x340008003001e 0x35a012c411080a 0xc8466a4033880a 0x1bf201bc43b063e) (w 0x19e424784630b96 0x2a6c03585110722 0x192c14c87d71592 0x31cc27840518ae6))))) (q (q (q (q (w 0xb4416685cb0846 0xd1c1ae86fd11ae 0x192c2f28573091e 0x1ac2cf867880d7) (w 0x192c2b980510532 0x13c4b240518fae 0x8dc0948b3480d7 0x1bdc035802318c6)) (q (w 0x6f400688df0d56 0x130428785a90a62 0x2b2432585e50ae6 0x70c44a85d90fae) (w 0x23416880610546 0x14443d82d30f52 0x132028c2cd1062 0xb34028888b02b2))) (q (q (w 0x19e2026c7d705a2 0x2b2450983bf18ae 0x13431c86050fae 0x143c32585730bca) (w 0x1460008934809b 0x13ec51586e31119 0x254c33c406b9126 0x174421a8bc117e6)) (q (w 0x4e2036c50f0fae 0x19e203ac4bb16be 0x33c2046c4910916 0x5c64c40d782ca) (w 0x37607b8588802f 0x225a071c0130f0d 0x4c41740f78006 0xde02780368207)))) (q (q (q (w 0x2ce44ab87290cb5 0x4c3708383045e 0x4e601186cb0a0a 0x320a0c419063d) (w 0x196c374873304c2 0x89401185050076 0x1dc0a086cb0aba 0xc7c0c9829b0876)) (q (w 0x50618f806f0656 0xc7c21d80a50151 0x2940a0858a814b 0x10ec28780a8814b) (w 0x5c46f4837a8283 0x29421d80a905be 0x2f4c16f414f8236 0x2940a0814f08ae))) (q (q (w 0xdc09c41418da2 0x246400686d10282 0x1b4405283250876 0x4e628d8022806f) (w 0x402085c3e70215 0x1204046410188fe 0x5062938172811b 0x16d20a7c5e103e1)) (q (w 0x17a401841598bfe 0x5962908b188063 0x2aa038c0e900e1 0x17d467940ab850e) (w 0x1605c800482d3 0x8a0b8c559006d 0x8640114173842e 0x626110802282f7))))))) (q (q (q (q (q (q (w 0x8a0c6c5110045 0x88c011418f8a26 0x12602480228323 0x8a027c04f0045) (w 0x574011415f82be 0x56e0ad802282bb 0x8a0c3c1870045 0x62c0114185830a)) (q (w 0x5ae0b7816a8047 0x147209bc16f026d 0x6f409b416f82de 0x8a0c5c4cf09a6) (w 0x442441938312 0x20a40ad86cc832b 0x13c09c835e8337 0x2a40c681868343))) (q (q (w 0x962054c1190236 0x2a208cc5e91506 0x682037c06f0312 0x29421d806f0642) (w 0x17c46fb873280df 0xdc2ec80010d96 0x1b840a4822f00de 0x141400086ca8153)) (q (w 0x2a603780a90237 0x48426a85310155 0x19bc07386cb047e 0xa1c2f887330e52) (w 0x176419280a50d9a 0x296037811b006e 0x2c354843f004d 0x10ec01b81090caa)))) (q (q (q (w 0x1b2c09480a50236 0x2a42c5806f0002 0x11fc369400b801a 0xaf446f402782e2) (w 0x296027816680df 0x7ca054c15b0015 0x1104656411b878a 0x2bc04c800a8293)) (q (w 0x5c40be800a82e3 0x61e027817082fb 0x106a0d0c5331305 0x20c22d85b90c1a) (w 0xaf446f81570c56 0x23a437f87330d5a 0x15842ee85f10e4e 0x68e02480ae82af))) (q (q (w 0x20c409d87610e25 0xca0d2c3f70772 0x1ac027888d02be 0x1ae2c6850709f6) (w 0x7941d882c10015 0x17ac0ed850b097a 0x2740378830837f 0x2ff42ee8c7d0106)) (q (w 0x218a037c89300d6 0x1bc36d892300da 0x1b63eb85eb0682 0x211a037c6db1449) (w 0x24d43c48071001e 0x11403785c700da 0x1afc00a807480df 0x1c9c34b86ff0016))))) (q (q (q (q (w 0x17c415a82bb0c2a 0x225c4188ca90bea 0x21ec44785e70bde 0x1d625d88950bb6) (w 0x1d451280210015 0xd6c1ac87890272 0x10fc2188679071e 0x222c43d83f70806)) (q (w 0x2a010c45b0002 0x39c60340758126 0x24e28285db050e 0x17c444981a10e51) (w 0x211c28285db009a 0x123c20d41c58126 0x83c3eb89470cf2 0x9442068ae083a3))) (q (q (w 0x7560a388cf0dfe 0x1f5c0ac86db02f1 0x1c4a0acc84707ee 0x75434f417982ee) (w 0x13e425d822f05d2 0x179c05f871283ab 0x173c5358114817f 0x17a45f38821027e)) (q (w 0x39c3808bcf059a 0x75441880011116 0x714423888d195e 0xa4c44580930df2) (w 0x21ec0e188950002 0x4560068789017e 0x234c43289f70019 0x4840ad80a4838b)))) (q (q (q (w 0x1c4c62c823f1062 0x7140eac8930272 0x196c39487330cde 0x44458ab3051a) (w 0x3447381c3112a 0x75e3d481150f12 0x75e0eb84d900a1 0x76e1a2815f09d5)) (q (w 0x28ac0eec5730e26 0x223408a84f303bf 0x77444941e583ae 0x1ccc394866f038a) (w 0x22540c7828d0cb6 0x70c4458ab303ca 0x75c44688e70002 0x75e08a87890f52))) (q (q (w 0x57401181ed05d5 0x13c074896f1062 0x63c0e18895051a 0x176c3c4818f03be) (w 0x8a0eec0011116 0x1d8c38981ed02b6 0x24d444585db009e 0x7b40c241df8002)) (q (w 0x1fc0ad86e50242 0x222c0278713001a 0x4e4449828d0002 0x24d44b7883103be) (w 0x225414681dd111a 0x176c3c480e90386 0x45405f80011116 0x56c5f3407f83ae)))))) (q (q (q (q (q (w 0x20c438980998132 0x22541498a2b18b2 0x400687890386 0x29c45b689be817f) (w 0xa8c166855f1062 0x6e40de830b0b52 0x8c068813d027e 0x62409c888d126a)) (q (w 0x222c05f804d0c96 0x4540068001009e 0x74205fc07f108e 0xb440b682390136) (w 0x192c02682cd00c2 0x254c1a1816c80c3 0x122413686791716 0x6e454080f30542))) (q (q (w 0x344030830b16a2 0x13c09c8c610046 0x62402685e70fae 0x1fc42381150c96) (w 0x454027404d817e 0xfdc0bc80be80c3 0xd4c17140f3817e 0x17fc57d833302b2)) (q (w 0x4ec423411587ee 0x45444a841307ee 0x224c03080f3111a 0x1fc00680bf009a) (w 0xcac010404d8f12 0x223414982dc8043 0x27c44a878908b6 0x225c41881a50f92)))) (q (q (q (w 0x224c423800d009a 0x186000888b07ee 0x52c06f811d0cd1 0x1ea203fc71d0ac2) (w 0x22340368923012e 0x1ab437b88e900fe 0x1ccc39487270e5e 0x1b7c030822f0cb6)) (q (w 0xfdc00084271116 0x225c202800d111e 0x186026889300d6 0x3a035c04f1205) (w 0x82007c3f70ec2 0x1ea4086808d1896 0x2ff40378935111a 0x101402688970002))) (q (q (w 0xd0c20d800d00c2 0x342010c00b0136 0x6bc09b40618312 0x114389406d95f2) (w 0x1ea4101871280df 0x34026889710e2 0x8443d81c3112a 0x5740c9407f908e)) (q (w 0x13cc2828a2b126a 0x5cc09e408d9116 0x57405fc02302ce 0x56c38940df831e) (w 0x98c44981390326 0x223c42d80df111a 0x225c44581c3112a 0x1fc418808d009a))))) (q (q (q (q (w 0x211c010800100de 0x39c149878881e7 0x23407985f10e52 0x222c037807f1062) (w 0x840e18001112a 0x86423800d0bba 0x1ccc299866f03a9 0xa1c2ed85f103c2)) (q (w 0x225c00988950126 0x372037c021009a 0x1ea4011803d0322 0x28ac49a804102ba) (w 0xa1c049806f09e6 0x13444b8013112a 0x25da037c0211116 0x24d403fc09f02ba))) (q (q (w 0x23604e888b0a0a 0x19a03fc09d00fd 0x289468a8789045a 0x2342f887330cde) (w 0x1bc43d85ef013a 0x222c2ed80210fae 0x1e22037c001001a 0x251c5e8408d80ce)) (q (w 0x5e204fc7d70cf2 0x2d9c1f0809f07f6 0x42798a2b126a 0x1ccc337808c813f) (w 0x4445809f0cb6 0x1bc418822f0042 0x3e4262408d801a 0x8d40e98a8f0a7a)))) (q (q (q (w 0x2fbc129811f0b7e 0x1af435686f711a6 0x1a1439987290816 0x176c155865b1952) (w 0xc6c621409f8bea 0x27c27b800d01bb 0x23443d81c3112a 0x20c415580011116)) (q (w 0x225c447885b00de 0x1c4c0228021009a 0x97408b80228043 0x14144e0404d84ae) (w 0x23604c800a80df 0x59a008c0111279 0x56c021804d809a 0x2e1428f83a68087))) (q (q (w 0x12ec272862b11ee 0x4b4263409f8bea 0x14fc50f85e10a7e 0x612079c5e10522) (w 0x15cc0ed40f98242 0x42e041158272 0xc2c07d82e4822f 0x9208ec29d0626)) (q (w 0x5f2012c3f7009e 0x2a08fc2cd0212 0x1d7c04380098012 0x15442d640878212) (w 0x1c005413787c6 0x56615e8c88800f 0x22fc455883d0f6a 0x5b6084818682cf)))))))) (q (q (q (q (q (q (q (w 0x5ce0cf84850011 0x5e6259844b0215 0x12d2043c483010d 0x11e4004417982f2) (w 0x6462ce81790906 0x64e0db81bd01a1 0x1bd20a0c1411165 0x3f424381e9012a)) (q (w 0x3c60788a2c833f 0x59613f81650155 0x6964a1827d18b1 0xc5a092c5330249) (w 0x4e4027810902aa 0x1cc0d381b482ab 0xaa461881c705e2 0x4da0d3c9fb01de))) (q (q (w 0x18dc018810102f6 0x17940ae84e90b96 0xc6324818d0ae6 0x1b9209bc0ad1089) (w 0x78c0b5417b81d2 0x17c401a873282d7 0x49c49e40358bba 0x322419b8085000a)) (q (w 0x1ab411781450cde 0x3534014816a800b 0xa604a80e103d2 0x25ba070c22f0aa9) (w 0x17743d98791050a 0x1cf413b8544824f 0x5ae22b8403072a 0x1e02067c3f7019d)))) (q (q (q (w 0x2a075c0ef01d6 0x3be1fb85e71866 0x6020d7c81518b1 0x240c0c139009e) (w 0xfdc0bb800a836b 0x6e614388fe836f 0x2a002c0e10009 0x10b40a840e18686)) (q (w 0x9120a8c5270a46 0x244a0d5c2430356 0x19bc6d741bd82ba 0x51c4e341c78d7a) (w 0x74600088a0828f 0x68a0eac0030041 0x23a404f41a3820e 0x12ec10d409f8dfe))) (q (q (w 0x75e456883f1146 0xf42065c0cb0045 0x119405a838500a6 0x23a415f80c5018e) (w 0x1ce40d987970cf6 0x138c2fa84690e86 0x1a9c00440538526 0x3160038aa2816b)) (q (w 0x3542063c0070b01 0x1c01841b3800e 0x17bc00380ce8063 0x1b628a806c800f) (w 0x22e04580850cbd 0x224a067c4510011 0x64c03e41db8006 0x17fc0c780c71612))))) (q (q (q (q (w 0x171c6da8af280fb 0x23ec171897105f2 0x47409e40c78bfe 0x2a60548256823b) (w 0x642021c0430015 0x3f40c3413d8c9a 0x2540de819e8323 0x55632a81548327)) (q (w 0x5f2074c0e90079 0x42409e419f8596 0x1bfc4748356837b 0x77e000889883bb) (w 0x5c20f1c001113d 0x1962024c1070092 0x16e02d857913ae 0x177411781ab1911))) (q (q (w 0x6ae0a688aa820f 0x2112071c0e30f25 0x7426e41e580ee 0x794443401d89b6) (w 0x34a42dd80d683cb 0x22fa06bc5dd0486 0x30412141e78026 0x6c44440c18bba)) (q (w 0x20bc077883e8037 0x22b4077887e83d3 0x22fc077888683d7 0x1484292812e83df) (w 0x14fc0c1412f8bba 0x3bc3db41838522 0x3bc42241f18f4e 0x3bc44b41f390aa)))) (q (q (q (w 0x40c41e420790f6 0xa440d680c08207 0x177402e8c4e8183 0x12ec079405d8506) (w 0x74c0e7868481e7 0x1ccc3468b0700de 0x17742f8872711d2 0x79443d406f8bea)) (q (w 0x3bc03b8896835b 0x2d9203bc1ef035a 0x74e51181cf8216 0x83645180ef10f9) (w 0x1564228055105d 0x83e44280ef1179 0x100a0d9c50f0365 0x1dc0f941f783ee))) (q (q (w 0x27d42b5833880ef 0x1a0434b86bf003a 0x3bc07b42118cd2 0x171c6ae807a81ef) (w 0x12bc08080d91252 0x9d432281c10216 0xac4448c251266 0x1ee07b81c30026)) (q (w 0x15b40a1817f0c51 0x5e42ce817281ef 0x1e5407787868203 0x1ccc33780c08287) (w 0x8aa060c72911a6 0x28520bcc5330a02 0x23a4500803f04de 0x1c9c1c088d30dfe)))))) (q (q (q (q (q (w 0x13ec26885f10e52 0x17d42ee858d0ac2 0x33e22580ce807f 0x111c39382a7013d) (w 0x17c451680f30882 0xa1c2ee84f7047a 0x1334067409f8bea 0x33e09c80010a6e)) (q (w 0x1ef43d5863b1065 0x53c02b40f38a0a 0x116c094806f04be 0x19bc05189a30f16) (w 0x3cc39388e90e66 0x2d0c34840a38bde 0x15c34b853d08ba 0x4a40378983029e))) (q (q (w 0x17d405187ab00af 0x23a4399866f0e52 0x20ca037c0f30e4e 0x1ca42fa806f00ae) (w 0x1c9c47487330cde 0x3040b2405781e6 0x1ccc33787290bba 0x22e045869280df)) (q (w 0x28e0278a890015 0x1382055c5330155 0x30624a83371682 0x21fa079c38d0099) (w 0x820a7c88d0006 0xc5401941658146 0x640d64033809e 0x221200cc021110e)))) (q (q (q (w 0x53e0a7816503b6 0x28ac43e804f03a5 0x5fe280858d09e6 0x70e19e83d306c1) (w 0x5fe0a7800102fd 0x5fc0a7850103bd 0x222403887a6829f 0x13c0188c830f0e)) (q (w 0x6d2018c155108a 0x17c405888890c36 0x70c4228031105e 0x2e42ee804f02aa) (w 0x64442887f031a 0xc60a78021110a 0x20a20bfc1ed0df5 0x73a0c6c83d0772))) (q (q (w 0xc20dac04f031e 0x91c3d640318006 0x27415182b104b6 0xa1407841c38bde) (w 0x68c3b581c30f1a 0x1e3204ec5dd013a 0x53c04e883500f2 0xc4010409d83d6)) (q (w 0x3c60bc87868063 0x1e1c03881910f4d 0x8443e80f1035a 0x20bc03c87868347) (w 0x21f407881ad0346 0x68e0558c0681e3 0x22e40f441c38bba 0x31646ae815f014e))))) (q (q (q (q (w 0x9dc0e0800b14be 0x150c4bf802b0baa 0x221c61586450bfe 0x21f42c682e70386) (w 0xae01080f11112 0x21144b1811f0179 0x21fc07888890056 0xae018814f0042)) (q (w 0x274053ca230369 0x19bc023409d8056 0xfdc0bb843a817b 0x29e053802a81e3) (w 0xee445581790f19 0x27405388991096 0x7aa04ec02b0062 0xc404e858d01e2))) (q (q (w 0xae00080210056 0x1dbc3d980ed0079 0x22ec0248191050e 0x8400981651076) (w 0x5b442840318056 0xc401081651076 0x130c0d48b8c8063 0x27614385dd0f56)) (q (w 0x84053c7fb0015 0x18640b985d681e3 0x40208fc1090caa 0x3f431382e70cae) (w 0x21c43d982b70203 0x8400980f11176 0x119a018c0310056 0x6443b487ab0412)))) (q (q (q (w 0x163455485010092 0xac40c887aa81e3 0x7840e68533139e 0x177414380f10be2) (w 0x163401580210172 0x1dc422187b481e3 0x2aac41e80490322 0x4c2c685dd01e2)) (q (w 0x26ea078c02b0042 0x40418d85f1013a 0x17d443880b1050e 0x4c01080b90bba) (w 0xb204ec2ab0056 0x1643da83c308b6 0x7ec38e89c712ea 0x1cbc356808f11d2))) (q (q (w 0xb542f887330e4e 0xaac04e8aab1142 0x1774173865701e2 0x4c2c686270172) (w 0x1e82016c02b0042 0x1aa02cc16d0322 0x1ae02c879f123e 0x5740b687370099)) (q (w 0x1360c7804f0bda 0x20a4005815f017d 0x84027818f009a 0x163407e81b0811f) (w 0x5e43ba409d8042 0x4c04e87ab0f6a 0x2aac63e409d8056 0x23c04e887113be))))))) (q (q (q (q (q (q (w 0xac2ee8013005a 0x312016c0310b1a 0xc62798133009e 0x8b4120804f01f1) (w 0x7b4151866f04b2 0x17c43b18a2d0e66 0x1ecc3b780ed0062 0xa1c0ae81930092)) (q (w 0x22f445d883b0bca 0x2ba047c5dd0146 0x13c01080fd00ea 0x1ecc49c8d7c813b) (w 0x8bc125809d14d2 0x59445d8287011e 0xac010802d0026 0x2a8404e87b28147))) (q (q (w 0x28c2f887330d5a 0x1774047824b02ca 0xac010802d0026 0x20cc55481a2811f) (w 0x163420285dd0206 0x8c40a817e813b 0x1774027818f02e2 0x1634009803102ba)) (q (w 0x22c435c80908047 0x1cf40af834512ae 0x14046be80750016 0xc62c6804f050e) (w 0xc43d580391af9 0x16340098aab0a02 0x2740d78023013a 0xac009808f0046)))) (q (q (q (w 0xc6010804d0047 0xc441481bd107d 0xc60118021005a 0x215419e861b0011) (w 0x13c0aa8a7f0302 0x2a9c0de89408073 0x79c3818c58809b 0x3162047c021009a)) (q (w 0x4c42980a38372 0x23c01081bd0056 0x8c0188039009a 0x8e0158021005a) (w 0x1e02016c04f015d 0x40114031808e 0x16c43c834c8047 0x60432480cf06c2))) (q (q (w 0xe602783e70272 0x22a455682090ec5 0x39407488ad0072 0x5c43b587ad0f1a) (w 0x5342ee80490322 0x8c0d582870042 0x11e027802b080a 0x10140d582ab01b9)) (q (w 0x21e45cf404d906a 0xd8402688ad019e 0x5341f381390302 0xac01084050046) (w 0x2ab462c404d809e 0xa1c0238835009a 0x8c01584050356 0x4f445640478002))))) (q (q (q (q (w 0x20d403a87ad10e2 0x212c084816d005a 0x8401181ab008e 0x3ca011c02b080a) (w 0xcc41785ed02ba 0x8c212804f031e 0x1094011402b89b2 0x8a023c4d9005b)) (q (w 0x1774121404d834e 0x130c25081fc80b7 0x140462c407584ca 0x2224087820f015f) (w 0x1a84142800110fa 0xa1407a822f0bba 0xcc01584d90046 0x45400540b18286))) (q (q (w 0x221c14380af041e 0xac444887d0162 0x8c21280330002 0xa140dd40b189b2) (w 0x17c205fc5dd01ea 0x73418d824100ea 0x21f405f80e3050e 0x136401180b90bba)) (q (w 0xaac0198001045e 0x8c212802b0162 0x191c03e402b89b2 0x7bc14980ae80eb) (w 0x222400d858d00ea 0x4019804f041a 0x1d601581f30286 0x1d2025c04b01a1)))) (q (q (q (w 0x1d626c8023084a 0x7cc046807f1111 0xac03a804703d2 0x1f6101800a80eb) (w 0x11c01580331089 0x4840308064811b 0x21f43c386a302f2 0x4019804f031e)) (q (w 0x136401185f5011a 0x186117804700ea 0x624328811d01a1 0x9342b48caa815f) (w 0x2b8c031805f00e6 0x1f43d38461057a 0x1c9c35686f711d2 0x14042f887330e52))) (q (q (w 0x220444380af00ca 0xcc027818f10fa 0x92c030808d0002 0x136401180b90bba) (w 0x18602380750c4e 0x1d6422807f1051 0xcc02780df105d 0x11c03080750002)) (q (w 0x43405a402b8056 0x19bc0184033812e 0x1e3c2f880318e66 0x4c0d780010bba) (w 0x11e40e540478056 0x2ab40678181099a 0x11c2798ce109ee 0x401584250042)))))) (q (q (q (q (q (w 0x214a016c013005a 0xb408b8047835e 0x23a016c0130056 0x840848155027a) (w 0x109401682e70002 0x13dc16c85f0805b 0xb40f58001041a 0x38a030c02b0bba)) (q (w 0x19bc42280611b7a 0x83427b85f10e66 0xb40f585dd0002 0x6740c240618056) (w 0x166431e81ed0546 0x6941e385350abe 0x129408d845b08be 0x221c32380c7087e))) (q (q (w 0x48409683cd024a 0x424082893d0eca 0x34043d380e512c6 0x1f406a87870b1a) (w 0x1c7403082e70036 0x19bc46986ff0de2 0x1c9c398872f0d5a 0x12ec2f887330e52)) (q (w 0x22040f5820d09ee 0x4027802d1112 0xb601580b90bba 0x1ccc394866f0389) (w 0x6e442885dd0be2 0x65421280210072 0x215441488530f1e 0x4009802d0056)))) (q (q (q (w 0x21e45cf836080c3 0x109401080cf07ce 0x27441d81390302 0x4c016802b107e) (w 0x1d6030804f0002 0x1e5410480390f21 0xe4025407f8ea2 0x103a025c04f0272)) (q (w 0x137c09f81190956 0x157c38a8571066a 0x7fc25d801d0cce 0x1dbc44f88bd1676) (w 0x24200ec0e50f66 0x1fc025801d0156 0x1af446986ff0282 0x1c9c15181c903da))) (q (q (w 0x28b43b187330e52 0x4c01685dd0be2 0x61c07282870002 0x840c880490046) (w 0x1d40158061084a 0x338401c8aac803b 0x1d42128021003a 0x7600080130056)) (q (w 0xe602780c50085 0x1243c98ceb0ee1 0x4e445d84250042 0x61c2f480e50072) (w 0x7408b8103117e 0x4c016802b00c2 0x20fc0de88c4803b 0x12e21280208087))))) (q (q (q (q (w 0xb4021806182da 0x12fc3ec401d803a 0xbc5c78951053e 0x27c4692808909ae) (w 0xa1463582a3159e 0x17a406c86430f0e 0x2a2017c5ff108a 0xa1463582a3071a)) (q (w 0x2ac443807b0f0e 0x83c39987290d7a 0x83427981390be2 0x177442280010072) (w 0x20bc44485e90056 0x1b8201cc02d003a 0x222441780390132 0x2eea00ec02d003a))) (q (q (w 0xe2c237846b0ac6 0x8f46548a2d0a42 0xa1c05c85dd03c2 0x17742f880310556) (w 0x1004258402d884a 0x6041f3812b01fa 0x2ab42de84f710ce 0x13c438802d09e6)) (q (w 0x421280210046 0x1a2016c02b003a 0x2a2c3cf80fd01a6 0xf9c393843f11d2) (w 0x20ec2f8823d0302 0x20a404e8add050e 0x17742128021005a 0xb6000801d0056)))) (q (q (q (w 0xe64388c5b0ee9 0x1ac08981990221 0x55455680650072 0x1f421280230042) (w 0x74015802d05ce 0x40a016c0010026 0x1ed403e8013008e 0x17c439986ad13be)) (q (w 0x177401681170206 0xb6009801d0056 0x4e40cd80cb0149 0x65423882dd10a2) (w 0x13c000824b00b2 0x109401081b90046 0x355201cc02d003a 0x14f42208a8f11d2))) (q (q (w 0x7d40ff82a70e4e 0x28b42f881e1047a 0x17d405c85dd0ec6 0x1dd43a987ab0b7a) (w 0x6e401c803d0f5e 0x8c01080490322 0x40c380e5084a 0x184016801d0056)) (q (w 0x1c43da4023805a 0x109401081910f26 0x45c016801d10a6 0x184009802b0046) (w 0x13dc62c4023805a 0xb6143800110fa 0x21f4072809f0f0d 0xb44178001030e))))))))) (q (q (q (q (q (q (q (w 0x21fc440801d0172 0x316a016c02b0046 0x443e878709ee 0xe6011802b10fe) (w 0x1184144844500a5 0x16843c380e50f4e 0x20bc00f804f030e 0x2e401688450072)) (q (w 0x21fc440801d0c4e 0x38a016c02b0046 0x21f443f84f700f2 0xac011802d0002) (w 0x1c24096808a8073 0x118449e832900c6 0x21140d6807d0f4e 0x19bc474814b0072))) (q (q (w 0x1ccc393872f0d5a 0x8bc000887d0186 0x220400e86270172 0xb4443802b10fe) (w 0x56c01b40398046 0x1e9c151809504ae 0x17741428071145a 0x61c0728787003a)) (q (w 0x13dc01680390206 0x8c43f800110fa 0xea456d40378056 0x56c0b0834f0b26) (w 0x77400586eb0e2e 0xe341e68561030e 0x168408284610eca 0xdc42281ad00aa)))) (q (q (q (w 0x61c43e878709ee 0xe40818001009e 0x8c43f802d110e 0x76015801d0c4e) (w 0x7cc077865d0e79 0x1ccc337840503d2 0x8e00e85dd0be2 0xb65b980e10835)) (q (w 0xde00580150421 0xb2018c0311051 0xfdc57487a1131a 0x18c0458708805b) (w 0x24f4096802d08d2 0x52c01888530652 0x21344148195045e 0x1ab439780b91096))) (q (q (w 0x1c9c47487330cde 0xac00e85dd0be2 0x138c3bf402d8046 0x1ccc3378c430063) (w 0x17c4016872911a6 0x24b201cc0230bba 0x43466c800b0916 0x19bc0d7816b0eea)) (q (w 0x20c20e807907ee 0xaac39986ad1826 0x1c9c4748023005a 0xf600e85dd0be2) (w 0x188c09385470f15 0x10fc1c5872103a2 0x1a7410583c9094a 0x2dc27286690022))))) (q (q (q (q (w 0x11a457180850296 0x3ac02681571862 0x9dc13c803d0192 0x1174041805b083a) (w 0x1e402e8c1300e6 0x1cbc05c822f0556 0x19bc33e86ad0d7a 0x54439886f10e66)) (q (w 0x17c439388e9005a 0x7420280230bba 0x71c01b40118072 0x3d463582ed054e) (w 0x44c25d877f1be6 0xb40a88011106a 0x1bfc39986bd080a 0x17742f8872711d2))) (q (q (w 0x754011801d0056 0x13dc0914011803a 0xac05f878d017e 0xac02840238022) (w 0x44011801d0006 0x440008adc8047 0x652011c0230056 0x8c015884b09ee)) (q (w 0x467040238022 0x3bc01580110046 0x9400e4011803a 0xfdc09d40238022) (w 0x740118011009e 0x1e32008c01d000e 0x443bf8781028e 0x37cc1308194803b)))) (q (q (q (w 0x17742f88733050a 0x4a408940238022 0x740118c59047e 0x17c4399866f0d5a) (w 0x50a00ec0110bba 0x7a40f9822f00ce 0x1ccc3378405003a 0x765fe85dd0be2)) (q (w 0x1c00e809b0015 0x17f413e80b2800f 0x93c01a80850262 0x2e411782bd028a) (w 0x17c439986ad0e52 0x77a00ec0110bba 0x13fc28283f70492 0x8e005809b0022))) (q (q (w 0x14140ef4007800e 0x5643d4402589fe 0x44103888d1062 0x234400e81068057) (w 0x1ccc33786ad0022 0x37ea016c72711d2 0x34a42988167019a 0x1dfc0948cc709c6)) (q (w 0x4405c85dd1066 0xd600382e701de 0xd4130802d0f55 0x1bdc337800705ce) (w 0x1ab4015872911a6 0xf2c00a84050e66 0x23a407b800101fe 0x17742f887270dfe)))))) (q (q (q (q (q (w 0x106c22d80ef0022 0xae2c683430136 0xac106826103d1 0x17742f88733080a) (w 0x1e32015c0010022 0xb641a801d803a 0x3fc01587ad115a 0xd0c04d841b08b6)) (q (w 0x17742f8872711d2 0x1254419402b81de 0x1eb201ac0110f82 0xc9c0eb8035005a) (w 0xac032816f06be 0x106c22d80ff0002 0x1c04d80450686 0x1c9c47487290dee))) (q (q (w 0x442ee80ef0be2 0x1ccc35680c08057 0x17742f887270dfe 0x72016c5610022) (w 0xac005401d914a 0x2ec06d402b836e 0x184c32a845b0d52 0x3bc2f8872911a6)) (q (w 0x1c01581090bba 0xb400e87ac806b 0x59c2fa803500ca 0x17742f887330d5a) (w 0xac1dc801101de 0xfc41a401d800e 0x19400e88370f3e 0x1ab40b385f5006a)))) (q (q (q (w 0x3bc2ee85f10e66 0x1c01583b90022 0x22b400281e8803b 0x59c00e88b703e2) (w 0x1ccc33786ad080a 0x442ee80ef0be2 0x16003802b0772 0x1c30987fb004d)) (q (w 0x116c2e88a86803b 0x4fc0418b7d1246 0xd042f589bf11be 0x1eac0ba87b4804f) (w 0x7641938027057a 0x1ab400e8065037e 0x23a439486f70e66 0x177407785f10e4e))) (q (q (w 0x42c00383b90022 0x9e01580051446 0x76441989cf1bf9 0x6342fa8035037e) (w 0x1bdc00382e7004e 0x177407785f10e52 0x14511810b0022 0xc9c0ba40278056)) (q (w 0x1940df81d9041a 0x9c03b81e9003a 0x12740028a230216 0x17c439486f70056) (w 0x3bc20280110bba 0x2a002c00705ce 0x940028007001e 0x742002c1b70022))))) (q (q (q (q (w 0x122c0048b3902d6 0x44050892d0b86 0xfdc1178005021a 0x4413088a0801f) (w 0x3c005401d8e66 0x1e2a007c7330cde 0x400784e304c2 0x1ca446987330022)) (q (w 0x62c1a88410801f 0x242e2848b0836 0x4403685150066 0x434003809701de) (w 0x3c2f84025800a 0x312c00440278bba 0x26002810d1bd2 0x20f4271818300ad))) (q (q (w 0x20d43e083270012 0xb9c05c80271066 0x234c00280c9000e 0x1ca437b8025025e) (w 0x2600885dd0be2 0x2441882611115 0x17742f88733004a 0x3c44640098022)) (q (w 0x1942ee85f1005a 0xb3c0fb400f800e 0x43400883f70226 0x1ca437b883d000a) (w 0x20c401885dd0be2 0x234c004800f106a 0x262ee85f10e52 0x7a413080010419)))) (q (q (q (w 0x17c439984050012 0x25c5fe80110bba 0x8c0cf8003000a 0xe003800501f6) (w 0xc3d380130f69 0x741308162800b 0x439980030022 0xc08185dd0be2)) (q (w 0x2600180e2800f 0x1a007c00110f9 0x24c089401d8146 0x1c008801d1052) (w 0x8e001800e803b 0x1ca446984e30f0d 0x962ee85f10006 0x4400081a110f9))) (q (q (w 0xc012801b0006 0x17742f882e70e52 0x9e00087aa804b 0x21f2012c4250049) (w 0x17c4399800104c2 0xae00180110bba 0x19408f8261004d 0x442ee85f10e66)) (q (w 0x1ab44ef80250042 0xac2ee85f10e66 0x48c05e87328057 0xac00887290342) (w 0x4d2015c5dd0be2 0x19432a85d7010e 0x17742f8873304c2 0xac01280210022))))))) (q (q (q (q (q (w 0x4d2016c007003a 0x6840158109027a 0x17742f88729005a 0x7401280210022) (w 0x664073401d800e 0x17742f887290226 0x7400386090022 0xc00c8884800f)) (q (w 0x15429587868033 0xc44380070496 0x17c4399866f0c4e 0x40b180110bba) (w 0x30a00ec003110e 0x6cc0b1802f12da 0xc00880ad0002 0x1c442801d1112))) (q (q (w 0x760018021110e 0x18a4341858f002d 0x1c342dd8693142a 0x1c1258b391702) (w 0x1bdc399866f0d1a 0x17c439388e90e52 0xafc00881290bba 0x2e4031846900be)) (q (w 0x23a439486f71102 0x4a42ee85f10e4e 0x5f200bc0030022 0x5c00282cb01f6) (w 0x58c3c382fd108a 0x221c00380110002 0x2200bc0030042 0x5c444813705fa)))) (q (q (q (w 0x221c0088021003a 0x5406b40178006 0x1c9c33788e90016 0x2e42ee85f10e66) (w 0x127400c88810022 0x5c0f28787050a 0x5ec00240158006 0x1e1c00a888904aa)) (q (w 0x12740f28019040a 0x221c0038011002e 0xc3c340058006 0x4049887c802b) (w 0x5e00280030022 0x177400d815309c5 0x211400f8015000a 0x3a00cc003000e))) (q (q (w 0x4400b80190df2 0x1400a82930006 0x48a002c04b0007 0x2600480110126) (w 0x334c005ca110015 0x260038009000a 0x19bc429852b03a1 0x442ee85f10e66)) (q (w 0xec00480030026 0x1ba007c005000e 0x1af411e8169088e 0x17c439388e90e66) (w 0x19a00ac2930bba 0x198c38582010b76 0x5ec15282ad03f2 0x19bc39a80270102))))) (q (q (q (w 0x4c46981410e66 0xec0ca8015026a 0x3c149800501ce 0xc2f887290012) (w 0x78c00380110bba 0x1ca4007829301ce 0x2400885dd0be2 0x564878010801f)) (q (w 0x214c005c1090015 0x4c00381d1002a 0xe00280090006 0x5a40cb82a70291) (w 0x23a405c822b047a 0x1af431282930e4e 0x8142ee85f10e66 0x10401440138022))) (q (q (w 0x9c0098135090e 0x2b5c151817b01ca 0x1af40038625040a 0x1ccc00280e70b1a) (w 0x240018293001e 0x177400885f10e52 0x3c0058194801f 0x1c001829301ce)) (q (w 0x442ee85f10e52 0x8a001c0050012 0x109400880030a0a 0x299405387bc800b) (w 0x8400880030002 0xd000a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h60 h64 h74 h76 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4026,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1197,(R u106 (R u74 Z2161 74) 106),(R u121 Z3137 121)⟩,⟨⟨(R Z429 u10 10),Z4127,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1510,Z2415,Z3500⟩,⟨Z812,Z1646,(R u60 Z2658 60),Z3786⟩,⟨Z1028,(R u37 Z1907 37),Z2850,(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4045 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1226,(R Z2221 u108 108),(R Z3207 u122 122)⟩,⟨⟨Z556,Z4146,Z556,Z556⟩,(R (R Z1551 u78 78) u90 90),(R u44 Z2442 44),Z3564⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),Z2893,Z3966⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4065,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1310 u28 28),Z2339,Z3263⟩,⟨Z687,Z1574,Z2541,Z3633⟩,⟨Z941,(R u100 Z1799 100),Z2776,Z3877⟩,⟨(R u85 Z1111 85),Z2009,(R (R u57 Z2929 57) u59 59),Z3985⟩⟩,⟨⟨⟨Z336,Z4088,Z336,Z336⟩,Z1393,Z2388,Z3322⟩,⟨Z775,Z1600,(R Z2619 u59 59),Z3737⟩,⟨Z979,(R (R u100 Z1869 100) u108 108),Z2811,Z3904⟩,⟨(R u85 Z1166 85),(R u100 Z2049 100),(R u57 Z2953 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1202,(R u44 Z2175 44),Z3158⟩,⟨⟨Z528,Z4132,Z528,Z528⟩,Z1514,Z2420,Z3509⟩,⟨(R u76 Z822 76),(R Z1653 u92 92),Z2674,Z3792⟩,⟨(R Z1039 u92 92),(R u37 Z1911 37),Z2856,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1231,Z2276,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4150,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,Z1559,Z2470,Z3572⟩,⟨Z898,(R (R Z1734 u36 36) u42 42),(R u101 (R u85 Z2736 85) 101),Z3859⟩,⟨(R u21 Z1080 21),(R u37 Z1970 37),Z2907,Z3972⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4071,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1314 u10 10) u28 28),(R Z2351 u42 42),Z3298⟩,⟨Z724,Z1584,Z2565,Z3649⟩,⟨Z946,Z1809,Z2791,Z3882⟩,⟨(R u21 Z1131 21),Z2026,(R u121 Z2938 121),Z3989⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4092,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1470,Z2392,Z3330⟩,⟨Z780,Z1609,Z2642,Z3756⟩,⟨Z984,(R u101 Z1889 101),Z2815,Z3910⟩,⟨(R u85 Z1171 85),(R u100 Z2055 100),(R u121 Z3038 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4035 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1216,Z2188,(R Z3181 u64 64)⟩,⟨⟨(R Z534 u12 12),Z4136,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1518,Z2426,Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1657 u92 92),Z2680,Z3820⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),Z2866,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),(R u101 Z2304 101),(R Z3237 u59 59)⟩,⟨⟨Z619,Z4155,Z619,Z619⟩,Z1563,(R Z2483 u108 108),Z3602⟩,⟨Z906,(R u106 Z1755 106),Z2753,Z3863⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z2911,Z3976⟩⟩,⟨⟨⟨Z247,Z4075,Z247,Z247⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2366 106),Z3305⟩,⟨Z758,Z1588,(R Z2589 u122 122),Z3668⟩,⟨Z959,(R u100 Z1848 100),Z2795,(R Z3896 u78 78)⟩,⟨(R u21 Z1141 21),(R Z2034 u36 36),(R u121 Z2942 121),Z3997⟩⟩,⟨⟨⟨Z353,Z4096,Z353,Z353⟩,(R u85 Z1487 85),Z2401,Z3341⟩,⟨Z791,(R (R Z1629 u28 28) u64 64),Z2646,Z3762⟩,⟨Z990,(R u101 Z1894 101),Z2830,Z3916⟩,⟨Z1188,(R u57 Z2076 57),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4041 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1221,(R Z2217 u108 108),Z3193⟩,⟨⟨(R u76 Z546 76),Z4141,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1525,Z2432,Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),(R u100 Z2689 100),Z3827⟩,⟨(R u85 Z1065 85),(R u101 Z1939 101),(R Z2885 u64 64),Z3962⟩⟩,⟨⟨⟨Z153,Z4060,Z153,Z153⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3259⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z4161,(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,Z1570,Z2488,Z3615⟩,⟨(R Z932 u66 66),(R Z1787 u36 36),Z2767,Z3873⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),(R u57 Z2923 57),Z3981⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4084,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R Z1389 u92 92),(R Z2379 u78 78),(R Z3315 u124 124)⟩,⟨Z771,Z1596,Z2594,Z3701⟩,⟨Z969,(R (R u100 Z1865 100) u108 108),Z2802,Z3900⟩,⟨Z1154,Z2045,(R u60 (R u57 Z2947 57) 60),Z4001⟩⟩,⟨⟨⟨Z402,Z4102,Z402,Z402⟩,Z1501,Z2411,Z3445⟩,⟨(R u76 Z808 76),Z1635,Z2651,Z3778⟩,⟨(R Z1014 u28 28),(R u101 Z1901 101),Z2840,(R Z3942 u78 78)⟩,⟨Z1193,(R u121 (R u106 Z2096 106) 121),(R u57 Z3112 57),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4027,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1199,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1511,Z2416,Z3501⟩,⟨Z813,Z1647,Z2660,Z3787⟩,⟨Z1034,(R u37 Z1908 37),Z2852,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4046 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,Z2222,(R Z3209 u122 122)⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,Z1553,(R u44 Z2448 44),Z3566⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z2901,Z3967⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4066,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1311 u10 10) u28 28),Z2343,Z3292⟩,⟨(R Z692 u10 10),Z1580,Z2554,Z3635⟩,⟨Z943,(R u100 Z1800 100),Z2777,Z3879⟩,⟨Z1128,Z2011,(R u121 Z2935 121),Z3986⟩⟩,⟨⟨⟨Z343,Z4089,Z343,Z343⟩,(R u21 Z1449 21),Z2389,Z3323⟩,⟨Z776,Z1603,(R Z2620 u59 59),Z3742⟩,⟨Z980,(R (R u100 Z1870 100) u108 108),Z2812,Z3905⟩,⟨(R u85 Z1167 85),Z2051,(R u57 Z2955 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4032,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1205,(R u44 Z2177 44),Z3167⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,Z1515,Z2421,Z3512⟩,⟨Z823,(R Z1654 u92 92),(R u100 Z2676 100),Z3810⟩,⟨(R Z1040 u92 92),(R u37 Z1913 37),Z2858,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4051,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1232,(R u37 Z2278 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z596 76),Z4152,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1560,Z2471,Z3574⟩,⟨Z899,(R u106 (R u100 Z1749 100) 106),(R u101 (R u85 Z2742 85) 101),Z3860⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),Z2908,Z3973⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4072,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1341,(R u106 Z2356 106),Z3299⟩,⟨Z747,Z1585,Z2566,Z3661⟩,⟨Z954,Z1811,Z2792,Z3883⟩,⟨(R u21 Z1132 21),Z2027,(R u121 Z2939 121),Z3990⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4093,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1475 85),Z2394,Z3331⟩,⟨Z781,Z1614,Z2643,Z3758⟩,⟨Z985,(R u101 Z1890 101),Z2823,Z3911⟩,⟨Z1180,(R u100 Z2056 100),(R u121 Z3039 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z4036 u90 90),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1217,(R Z2196 u59 59),(R Z3182 u64 64)⟩,⟨⟨(R u76 Z543 76),Z4137,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1519,Z2427,Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1658 u92 92),(R u100 Z2683 100),Z3823⟩,⟨(R u85 Z1061 85),(R u101 Z1936 101),(R Z2880 u64 64),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,(R u57 Z1245 57),(R u101 Z2311 101),Z3247⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,Z1565,(R Z2484 u108 108),Z3608⟩,⟨Z908,Z1765,Z2764,Z3864⟩,⟨(R u85 Z1104 85),(R u101 Z1988 101),(R u57 Z2915 57),Z3977⟩⟩,⟨⟨⟨Z261,Z4077,Z261,Z261⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2367 106),Z3306⟩,⟨Z764,Z1589,(R Z2591 u122 122),Z3670⟩,⟨Z962,(R u100 Z1854 100),Z2796,Z3897⟩,⟨(R u21 Z1142 21),(R u100 Z2042 100),(R u121 Z2943 121),Z3998⟩⟩,⟨⟨⟨Z399,Z4099,Z399,Z399⟩,(R u85 Z1490 85),Z2402,Z3351⟩,⟨Z792,(R (R Z1631 u28 28) u64 64),Z2647,Z3763⟩,⟨Z995,(R u101 Z1895 101),Z2837,Z3917⟩,⟨Z1189,(R u57 Z2080 57),Z3105,(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4042 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1223,(R Z2218 u108 108),Z3204⟩,⟨⟨(R u76 Z547 76),Z4142,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1530,Z2434,Z3540⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),(R u100 Z2692 100),Z3828⟩,⟨(R u85 Z1066 85),(R u101 Z1940 101),Z2887,Z3963⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4061,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R (R Z1282 u73 73) u90 90),(R u101 Z2322 101),Z3260⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z4163,(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,Z1571,(R u57 Z2490 57),Z3616⟩,⟨(R (R Z933 u66 66) u90 90),(R u100 Z1796 100),Z2768,Z3874⟩,⟨(R u85 Z1108 85),(R u101 Z1998 101),(R u57 Z2925 57),Z3982⟩⟩,⟨⟨⟨Z331,Z4085,Z331,Z331⟩,(R Z1390 u92 92),Z2382,Z3317⟩,⟨Z772,Z1597,(R Z2615 u59 59),Z3722⟩,⟨Z970,(R (R u100 Z1866 100) u108 108),Z2803,(R Z3901 u90 90)⟩,⟨(R u85 Z1156 85),Z2046,(R u60 (R u57 Z2948 57) 60),Z4002⟩⟩,⟨⟨⟨Z403,Z4124,Z403,Z403⟩,Z1504,Z2412,Z3458⟩,⟨(R u76 Z809 76),Z1640,(R u60 Z2652 60),Z3780⟩,⟨(R Z1015 u28 28),(R u101 (R Z1904 u69 69) 101),Z2841,(R Z3943 u78 78)⟩,⟨Z1194,(R u121 Z2102 121),(R u57 Z3117 57),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1200,Z2170,(R u121 Z3143 121)⟩,⟨⟨Z524,Z4129,Z524,Z524⟩,Z1512,Z2417,Z3505⟩,⟨(R u76 Z820 76),Z1648,(R u60 Z2662 60),Z3789⟩,⟨(R Z1036 u92 92),(R u37 Z1909 37),Z2853,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1229,(R u60 (R u44 Z2229 44) 60),(R Z3210 u122 122)⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,Z1556,(R Z2459 u64 64),Z3568⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),Z2903,Z3968⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4069,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R (R Z1312 u10 10) u28 28),Z2345,Z3293⟩,⟨(R Z694 u10 10),Z1582,Z2562,Z3639⟩,⟨Z944,(R u100 Z1801 100),Z2778,Z3880⟩,⟨Z1129,Z2019,(R u121 Z2936 121),Z3987⟩⟩,⟨⟨⟨Z344,Z4090,Z344,Z344⟩,(R u21 Z1458 21),Z2390,Z3325⟩,⟨Z777,Z1605,Z2627,Z3745⟩,⟨Z982,(R u37 Z1878 37),Z2813,Z3908⟩,⟨(R u85 Z1168 85),Z2052,(R u121 Z3036 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4033,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1213,(R u44 Z2179 44),(R Z3179 u64 64)⟩,⟨⟨Z531,Z4134,Z531,Z531⟩,Z1516,Z2424,Z3515⟩,⟨(R Z827 u78 78),(R Z1655 u92 92),Z2677,Z3816⟩,⟨(R Z1041 u92 92),(R u101 Z1932 101),Z2859,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4052,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u37 Z2281 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4153,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,Z1561,Z2476,Z3579⟩,⟨Z901,(R u100 Z1750 100),(R u101 (R u85 Z2745 85) 101),Z3861⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),Z2909,Z3974⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4073,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1363 u28 28) u59 59),Z2358,Z3300⟩,⟨Z748,Z1586,Z2567,Z3663⟩,⟨Z956,Z1817,Z2793,Z3885⟩,⟨(R u21 Z1133 21),Z2031,(R u121 Z2940 121),Z3991⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4094,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1478 85),Z2398,Z3335⟩,⟨Z785,(R Z1627 u28 28),Z2644,Z3759⟩,⟨Z988,(R u101 Z1891 101),Z2824,Z3913⟩,⟨Z1182,Z2057,(R u121 Z3040 121),Z4014⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4037 u90 90),Z88,Z88⟩,Z1218,Z2213,Z3183⟩,⟨⟨(R u76 Z544 76),Z4139,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1520,Z2428,Z3522⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,(R u100 Z2685 100),Z3825⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),(R Z2881 u64 64),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R u57 Z1248 57),(R u101 Z2313 101),Z3257⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1566,(R Z2486 u108 108),Z3610⟩,⟨Z922,Z1782,Z2765,Z3866⟩,⟨(R u85 Z1105 85),(R u101 Z1995 101),(R u57 Z2916 57),Z3979⟩⟩,⟨⟨⟨Z262,Z4078,Z262,Z262⟩,Z1379,Z2369,Z3310⟩,⟨Z768,Z1591,(R Z2592 u122 122),Z3689⟩,⟨Z967,(R u100 Z1856 100),Z2797,Z3898⟩,⟨(R u21 Z1143 21),(R u100 Z2043 100),(R u121 Z2944 121),Z3999⟩⟩,⟨⟨⟨Z400,Z4100,Z400,Z400⟩,Z1496,Z2404,Z3408⟩,⟨Z793,(R (R Z1632 u28 28) u64 64),Z2648,Z3775⟩,⟨(R Z1011 u28 28),(R u101 Z1896 101),Z2838,(R Z3940 u78 78)⟩,⟨Z1190,(R Z2086 u42 42),(R u57 Z3106 57),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4043 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1224,(R Z2219 u108 108),(R Z3205 u122 122)⟩,⟨⟨(R u76 Z548 76),Z4143,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1541,Z2435,Z3546⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),(R Z2695 u124 124),Z3829⟩,⟨(R u85 Z1068 85),Z1957,Z2888,(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4063,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1293,Z2325,Z3261⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z4164,(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,Z1572,(R u121 Z2516 121),Z3619⟩,⟨(R (R Z934 u66 66) u90 90),(R u100 Z1797 100),Z2770,Z3875⟩,⟨(R u85 Z1109 85),(R u101 Z1999 101),(R u57 Z2926 57),(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z333,Z4086,Z333,Z333⟩,(R Z1391 u92 92),Z2385,Z3318⟩,⟨Z773,Z1598,(R Z2616 u59 59),Z3724⟩,⟨Z971,(R u100 Z1867 100),Z2804,Z3902⟩,⟨(R u85 Z1157 85),Z2047,(R u60 (R u57 Z2950 57) 60),Z4003⟩⟩,⟨⟨⟨Z404,Z4125,Z404,Z404⟩,Z1506,Z2413,Z3467⟩,⟨(R u76 Z810 76),Z1641,Z2654,Z3783⟩,⟨Z1021,Z1905,Z2842,(R (R Z3944 u78 78) u90 90)⟩,⟨Z1195,(R u106 (R u74 Z2150 74) 106),(R u57 Z3118 57),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1201,(R u44 Z2174 44),(R u121 Z3144 121)⟩,⟨⟨Z525,Z4131,Z525,Z525⟩,Z1513,Z2418,Z3508⟩,⟨(R u76 Z821 76),Z1652,(R u60 Z2665 60),Z3791⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),Z2855,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4049 u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1230,(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3211⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z4149,(R u76 (R u74 Z592 74) 76),(R u76 (R u74 Z592 74) 76)⟩,Z1557,Z2464,Z3570⟩,⟨Z897,Z1712,(R u37 (R u21 Z2720 21) 37),Z3858⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),Z2906,Z3971⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4070,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1313 u10 10),Z2349,Z3294⟩,⟨(R Z697 u10 10),Z1583,Z2563,Z3642⟩,⟨Z945,Z1808,Z2790,Z3881⟩,⟨(R u21 Z1130 21),Z2025,(R u121 Z2937 121),Z3988⟩⟩,⟨⟨⟨Z346,Z4091,Z346,Z346⟩,(R u21 Z1462 21),Z2391,Z3328⟩,⟨Z779,Z1606,Z2641,Z3752⟩,⟨Z983,(R u37 (R Z1888 u5 5) 37),Z2814,Z3909⟩,⟨(R u85 Z1170 85),(R u100 Z2054 100),(R u121 Z3037 121),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4034 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,Z2181,(R Z3180 u64 64)⟩,⟨⟨Z532,Z4135,Z532,Z532⟩,Z1517,Z2425,Z3517⟩,⟨Z830,Z1656,(R u100 Z2679 100),Z3817⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),Z2863,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1239 57),Z2299,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4154,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1562,(R Z2482 u108 108),Z3591⟩,⟨Z903,(R u106 (R u100 Z1752 100) 106),(R u101 (R u85 Z2746 85) 101),Z3862⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),Z2910,Z3975⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4074,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R (R Z1364 u28 28) u59 59),(R u106 Z2361 106),Z3304⟩,⟨Z755,Z1587,(R Z2588 u122 122),Z3665⟩,⟨Z957,(R u100 Z1845 100),Z2794,Z3886⟩,⟨(R u21 Z1140 21),(R Z2033 u36 36),(R u121 Z2941 121),Z3992⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4095,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1481 85),Z2399,Z3339⟩,⟨Z787,(R (R Z1628 u28 28) u64 64),Z2645,Z3761⟩,⟨Z989,(R u101 Z1892 101),Z2829,Z3914⟩,⟨Z1187,Z2061,(R u121 Z3041 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4040 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1219,Z2214,(R Z3184 u64 64)⟩,⟨⟨(R u76 Z545 76),Z4140,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1524,Z2430,Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2686,Z3826⟩,⟨(R u85 Z1064 85),(R u101 Z1938 101),(R Z2884 u64 64),Z3961⟩⟩,⟨⟨⟨Z147,Z4059,Z147,Z147⟩,(R u57 Z1251 57),(R u101 Z2316 101),Z3258⟩,⟨⟨(R Z643 u5 5),Z4160,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1569,(R Z2487 u108 108),Z3614⟩,⟨(R (R Z930 u66 66) u90 90),Z1785,Z2766,Z3868⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),(R u57 Z2918 57),Z3980⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4083,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,(R Z1388 u92 92),(R u106 Z2372 106),(R Z3312 u124 124)⟩,⟨Z770,Z1592,(R Z2593 u122 122),Z3690⟩,⟨Z968,(R u100 Z1857 100),Z2798,Z3899⟩,⟨(R u21 Z1144 21),(R u100 Z2044 100),(R (R u121 Z2945 121) u122 122),Z4000⟩⟩,⟨⟨⟨Z401,Z4101,Z401,Z401⟩,Z1500,Z2409,Z3427⟩,⟨Z797,Z1634,(R u60 Z2649 60),Z3776⟩,⟨(R Z1013 u28 28),(R u101 Z1898 101),Z2839,(R Z3941 u78 78)⟩,⟨Z1191,(R u121 (R u106 Z2093 106) 121),(R u57 Z3111 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4044 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1225,(R Z2220 u108 108),(R Z3206 u122 122)⟩,⟨⟨Z555,Z4144,Z555,Z555⟩,(R (R Z1547 u78 78) u90 90),(R u44 Z2436 44),Z3563⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2700,Z3830⟩,⟨(R u85 Z1069 85),Z1958,Z2889,Z3965⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,(R (R Z1309 u10 10) u28 28),Z2329,Z3262⟩,⟨⟨Z681,Z4167,Z681,Z681⟩,Z1573,Z2537,Z3620⟩,⟨Z936,(R u100 Z1798 100),Z2771,Z3876⟩,⟨(R u85 Z1110 85),(R u101 Z2000 101),(R u57 Z2927 57),(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z335,Z4087,Z335,Z335⟩,(R Z1392 u92 92),Z2386,Z3321⟩,⟨Z774,Z1599,(R Z2618 u59 59),Z3726⟩,⟨Z972,(R (R u100 Z1868 100) u108 108),Z2806,Z3903⟩,⟨(R u85 Z1159 85),(R u100 Z2048 100),(R u57 Z2951 57),Z4004⟩⟩,⟨⟨⟨Z405,Z4126,Z405,Z405⟩,Z1507,Z2414,Z3488⟩,⟨Z811,Z1642,(R u60 Z2656 60),Z3784⟩,⟨Z1022,(R u37 Z1906 37),Z2849,(R Z3945 u78 78)⟩,⟨Z1196,(R u106 (R u74 Z2152 74) 106),(R u121 Z3132 121),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
