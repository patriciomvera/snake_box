import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 139649252048936) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 16174686383) (lf 8255135771) (lf 141304224522429)) (node (node (lf 29139004497941) (lf 16108052592) (lf 29139004497941) (lf 29139004497941)) (lf 12684992669) (lf 123709890896033) (lf 3211559)) (node (lf 34636696838159) (lf 56630687948871) (lf 909419) (lf 3178861)) (node (lf 1384489) (lf 13893165199) (lf 9445818464107210014928) (lf 125354526933016))) (node (node (node (lf 4765048839) (lf 15301640259) (lf 4765048839) (lf 4765048839)) (lf 1532083) (lf 68725718491165) (lf 1153061709118554334)) (node (lf 10256524826167014998022) (lf 2089151) (lf 130307766132933) (lf 3244351)) (node (lf 18144022470673) (lf 114912455614601) (lf 110016824881924623630434348) (lf 3408249)) (node (lf 10994736881380318609442) (lf 132505178595529) (lf 811091) (lf 125354795368476))) (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 12752142502) (lf 140202833862875) (lf 141304224751841)) (node (lf 87971199107220) (lf 12685025441) (lf 57731273498697) (lf 3293515)) (node (lf 88521223381137) (lf 1679437) (lf 62129856897071) (lf 3383707)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 8523817079) (lf 10604036126))) (node (node (node (lf 113260302041231) (lf 138553498501216) (lf 113260302041231) (lf 113260302041231)) (lf 9224227824150620029082) (lf 9371954918371161194654) (lf 3350935)) (node (lf 51131384569883) (lf 1459208065542299714) (lf 62129453998121) (lf 3408225)) (node (lf 10773132750418941878306) (lf 15906611405) (lf 62129856946257) (lf 9664512016)) (node (lf 12819243183) (lf 1761367) (lf 8389615675) (lf 16107044899)))) (node (node (node (node (lf 1613961) (lf 123157382692916) (lf 1613961) (lf 1613961)) (lf 132503030833321) (lf 14832853147) (lf 1153060609606779068)) (node (node (lf 12147957909) (lf 16913358972) (lf 12147957909) (lf 12147957909)) (lf 139100905971869) (lf 1153045214564941984) (lf 3522857)) (node (lf 122606352326811) (lf 13826064583) (lf 1958123) (lf 3309935)) (node (lf 26940786663433) (lf 1712209) (lf 9445818464106941382832) (lf 131951596797976))) (node (node (node (lf 40134926016521) (lf 16643981379) (lf 40134926016521) (lf 40134926016521)) (lf 4094074901) (lf 16980353243) (lf 1148555359906676926)) (node (lf 14429708439) (lf 17114325179) (lf 1044961022799544484) (lf 3178821)) (node (lf 53328528793617) (lf 936859236700815496) (lf 139104396091597) (lf 3506553)) (node (lf 1532079) (lf 132505178595473) (lf 2056403) (lf 131951865233436))) (node (node (node (lf 10537279629) (lf 14362173526) (lf 10537279629) (lf 10537279629)) (lf 104465551376534) (lf 140202833862863) (lf 17249050849)) (node (lf 1269787) (lf 104466222547104) (lf 62129454243881) (lf 3359063)) (node (lf 10805780625) (lf 5436448781) (lf 69826438291503) (lf 3506559)) (node (lf 15906349229) (lf 6107619411) (lf 8523800663) (lf 136350046027806))) (node (node (node (lf 82209907356971112272592904) (lf 15772450916) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 68723570810925) (lf 1843297) (lf 3227913)) (node (lf 85837127663781805736230924) (lf 13758963909) (lf 132506789388457) (lf 3514795)) (node (lf 12148088997) (lf 5436465223) (lf 13577312605488510992464) (lf 136349106503696)) (node (lf 11745419407) (lf 1540295949585891350) (lf 16980599003) (lf 98967321215016)))) (node (node (node (node (lf 1351829) (lf 15772057652) (lf 1351829) (lf 1351829)) (lf 11879653521) (lf 9224371956933029675162) (lf 69827243663423)) (node (node (lf 12147990677) (lf 138554572243056) (lf 12147990677) (lf 12147990677)) (lf 69823216705567) (lf 1859683) (lf 3309867)) (node (lf 122606218043535) (lf 44535120453701) (lf 68727060930661) (lf 3441009)) (node (lf 128104447402149) (lf 53331750395977) (lf 958547) (lf 86871887822876))) (node (node (node (lf 11342585993) (lf 123158724870216) (lf 11342585993) (lf 11342585993)) (lf 103915996881045) (lf 16980386013) (lf 17249067261)) (node (lf 1677910025) (lf 17114325151) (lf 108203214782563847118798918) (lf 3408201)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 139104127590573) (lf 3375485)) (node (lf 1417261) (lf 132506252353741) (lf 1728691) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 8120508441) (lf 122610245099679) (lf 17248952545)) (node (lf 10404369013426501148690) (lf 140750240481440) (lf 66528037642341) (lf 3490135)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 140203907735759) (lf 86871082516496)) (node (lf 3288719399) (lf 14698602707) (lf 17181909224) (lf 12080021539))) (node (node (node (lf 7674638247921714299016) (lf 139653278580836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685107381) (lf 193520556802080) (lf 3375385)) (node (lf 121508719730829) (lf 15369609413) (lf 136905372803273) (lf 3424613)) (node (lf 125906229502117) (lf 7449731087) (lf 13577312604388730732592) (lf 86871619387416)) (node (lf 16040452239) (lf 122609976533143) (lf 2072701) (lf 123156577386536)))) (node (node (node (node (lf 1543577607) (lf 139650057355316) (lf 1543577607) (lf 1543577607)) (lf 1466419) (lf 68725718605853) (lf 1720444884832075838)) (node (node (lf 47830836387863) (lf 139654889193596) (lf 47830836387863) (lf 47830836387863)) (lf 12819325087) (lf 107598678076773038304280644) (lf 3522869)) (node (lf 8191210140627843072142) (lf 12101532526851584983048) (lf 68727060930605) (lf 3359091)) (node (lf 1044931881915957412) (lf 62127843385361) (lf 974899) (lf 10469531676))) (node (node (node (lf 13490266249) (lf 15772221512) (lf 13490266249) (lf 13490266249)) (lf 846776247694688404) (lf 14832738461) (lf 141304358904033)) (node (lf 84122774184073) (lf 17248542909) (lf 108203214782563297027211302) (lf 3162443)) (node (lf 88521357598865) (lf 1794255) (lf 9298226494919463764140) (lf 3473789)) (node (lf 4094009381) (lf 123709085524113) (lf 8121131061) (lf 109961766567966))) (node (node (node (lf 43432789811215) (lf 15033262176) (lf 43432789811215) (lf 43432789811215)) (lf 8254873627) (lf 140202699579551) (lf 3252619)) (node (lf 119859250954395) (lf 680003) (lf 66527500738601) (lf 3490139)) (node (lf 811043) (lf 15906513101) (lf 1080995317913600174) (lf 9664225296)) (node (lf 7449468967) (lf 14765670548) (lf 17181909224) (lf 15033172003))) (node (node (node (lf 82814444134824463330082835) (lf 16643981414) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100906021021) (lf 123710025212113) (lf 3522845)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 1117024664621449416) (lf 3424615)) (node (lf 56627600613383) (lf 16040730831) (lf 141303419347153) (lf 10201096216)) (node (lf 62125695639569) (lf 122060220711062) (lf 14020088513050138345532) (lf 15771959336))))) (node (node (node (node (node (lf 1155209) (lf 12080144436) (lf 1155209) (lf 1155209)) (lf 132503030849681) (lf 12765696388745191374874) (lf 139104127525053)) (node (node (lf 10537345173) (lf 16643981419) (lf 10537345173) (lf 10537345173)) (lf 16980091053) (lf 141302345474209) (lf 3227943)) (node (lf 10551816850933027127318) (lf 56630687883271) (lf 876643) (lf 3211631)) (node (lf 26940786663461) (lf 16040845519) (lf 9445818464107210014896) (lf 10201382936))) (node (node (node (lf 1122313) (lf 835651) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 12839492372788972978204) (lf 1153061709118554302)) (node (lf 10671562903) (lf 12819226783) (lf 130307497435301) (lf 3309887)) (node (lf 53328528793629) (lf 128106595147913) (lf 139104396091621) (lf 3424633)) (node (lf 1433773) (lf 114912858284177) (lf 811059) (lf 10469818396))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 12752142486) (lf 123710025195679) (lf 17249050873)) (node (lf 84122707067016) (lf 17248526513) (lf 57731273498665) (lf 3342667)) (node (lf 10805813401) (lf 5436448837) (lf 69826572574799) (lf 3408255)) (node (lf 12684992677) (lf 8855378520966094717072) (lf 8121147495) (lf 10604077086))) (node (node (node (lf 113261375783055) (lf 139653010145376) (lf 113261375783055) (lf 113261375783055)) (lf 1548349) (lf 9371954918371161129118) (lf 3416479)) (node (lf 51131384602653) (lf 1459221259950268482) (lf 66527500509225) (lf 3440993)) (node (lf 99517413531813) (lf 14832738445) (lf 62129722695761) (lf 9664552976)) (node (lf 11879702671) (lf 47834326425623) (lf 8523833435) (lf 16643981347)))) (node (node (node (node (lf 1220749) (lf 125356405981236) (lf 1220749) (lf 1220749)) (lf 11879686289) (lf 16846151899) (lf 1139548160517701820)) (node (node (lf 1253525) (lf 17046683755) (lf 1253525) (lf 1253525)) (lf 139100905906333) (lf 9445746397716005126304) (lf 3162411)) (node (lf 122606352326807) (lf 14362935495) (lf 1925347) (lf 3342703)) (node (lf 3288670245) (lf 53331750412361) (lf 9445818463007429755056) (lf 136349643374616))) (node (node (node (lf 40134926082057) (lf 16912449603) (lf 40134926082057) (lf 40134926082057)) (lf 3557072917) (lf 14832853149) (lf 141304359002361)) (node (lf 117658348617879) (lf 140200551866527) (lf 1062975421309026468) (lf 3227973)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 139104396091565) (lf 3539321)) (node (lf 1925295) (lf 123709085556937) (lf 2056371) (lf 136349911810076))) (node (node (node (lf 11611021453) (lf 15772336214) (lf 11611021453) (lf 11611021453)) (lf 3557105689) (lf 123710025097375) (lf 141303956250849)) (node (lf 17044376608787) (lf 140750240579760) (lf 66527500755017) (lf 3408215)) (node (lf 123705863905425) (lf 6241755205) (lf 110620845065368920025317422) (lf 3539327)) (node (lf 15906218125) (lf 5839151123) (lf 7986798679) (lf 138549069316126))) (node (node (node (lf 82209907429036952849072136) (lf 131956697071716) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 68723570810909) (lf 53332555735073) (lf 3522833)) (node (lf 121508719730843) (lf 15369576645) (lf 136904835899593) (lf 3539297)) (node (lf 125906229469349) (lf 7449747535) (lf 13577312605488510992432) (lf 138548129792016)) (node (lf 16040452263) (lf 12618104419007622332438) (lf 16980598971) (lf 11274838056)))) (node (node (node (node (lf 1613973) (lf 131953475846196) (lf 1613973) (lf 1613973)) (lf 16174686377) (lf 1810525) (lf 1720444884832141422)) (node (node (lf 1482901) (lf 139654083887216) (lf 1482901) (lf 1482901)) (lf 69823216607263) (lf 6913040483) (lf 3326251)) (node (lf 7010483411371519295630) (lf 57729796874249) (lf 62129722662989) (lf 3457393)) (node (lf 97318121824393) (lf 62128917192781) (lf 1007735) (lf 10469269532))) (node (node (node (lf 13490069641) (lf 125357748158536) (lf 13490069641) (lf 13490069641)) (lf 103366241173668) (lf 15101304989) (lf 141304358969585)) (node (lf 2214797321) (lf 140200551768223) (lf 108203214782563847118798886) (lf 3424585)) (node (lf 88521357631641) (lf 1695949) (lf 130307497500845) (lf 3391869)) (node (lf 3288703013) (lf 123709085556881) (lf 137454121795762) (lf 92369580261406))) (node (node (node (lf 11611119757) (lf 139652339056726) (lf 11611119757) (lf 11611119757)) (lf 171527303921688) (lf 140202699612319) (lf 9482770506747171700960)) (node (lf 102815008792731) (lf 140750106263712) (lf 62129454227529) (lf 3539287)) (node (lf 303139) (lf 7315496973) (lf 140203907735727) (lf 9663963152)) (node (lf 4228259887) (lf 14832787605) (lf 17181909224) (lf 548899))) (node (node (node (lf 7674638256168252850316) (lf 876646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685107357) (lf 1585320401323032608) (lf 3522841)) (node (lf 8117288054694580748428) (lf 1679557) (lf 136905372803241) (lf 3457381)) (node (lf 15369347237) (lf 12322920481182758518798) (lf 132507192107217) (lf 10200834072)) (node (lf 8781505959783715618958) (lf 122060220809414) (lf 14020088513050675347548) (lf 125355600674856)))) (node (node (node (node (lf 2617319431) (lf 13422362691) (lf 2617319431) (lf 2617319431)) (lf 3557187603) (lf 68725987057741) (lf 1720444884563640382)) (node (lf 47830433718279) (lf 17114325179) (lf 107598678076773038304280612) (lf 3326265)) (node (lf 8191210140077751713934) (lf 12101532530700077023240) (lf 68726792429645) (lf 3391859)) (node (lf 1044931881915957384) (lf 62128917192721) (lf 1007715) (lf 109961632350236))) (node (node (node (lf 92919001391241) (lf 131954818023496) (lf 92919001391241) (lf 92919001391241)) (lf 103366241058964) (lf 16980353181) (lf 17249067249)) (node (lf 88520954929289) (lf 12819243169) (lf 1908841) (lf 3195211)) (node (lf 10805829785) (lf 1925327) (lf 1957999) (lf 3506557)) (node (lf 7315365933) (lf 132505178546321) (lf 8389566565) (lf 117658348077086))) (node (node (node (lf 96217938927759) (lf 15772418144) (lf 96217938927759) (lf 96217938927759)) (lf 12819341499) (lf 140202699514015) (lf 3260675)) (node (lf 119859250970779) (lf 811075) (lf 57731139051561) (lf 3277149)) (node (lf 1351717) (lf 14027432077) (lf 1144045712696787118) (lf 109960827043856)) (node (lf 7449600047) (lf 14094467220) (lf 2056315) (lf 15301640227))) (node (node (node (lf 1220629) (lf 16912449638) (lf 1220629) (lf 1220629)) (lf 12685058221) (lf 141302345490653) (lf 3359007)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 1080992018976014504) (lf 3457383)) (node (lf 10846892702916925472774) (lf 14027448463) (lf 132507057660081) (lf 109961363914776)) (node (lf 11215841098488869093392) (lf 999917328870719638) (lf 14020088509751603462204) (lf 131952670539816))))) (node (node (node (node (node (lf 1220745) (lf 109963242962996) (lf 1220745) (lf 1220745)) (lf 11879686313) (lf 14967087323) (lf 1153060609606910172)) (node (node (lf 99516339658901) (lf 16644923512) (lf 99516339658901) (lf 99516339658901)) (lf 16980091037) (lf 1153045214564942032) (lf 3309863)) (node (lf 10551816850933027094542) (lf 98530627489893313900199942) (lf 1007723) (lf 3244399)) (node (lf 2751782949) (lf 14966972559) (lf 8892402629997261095088) (lf 10201423896))) (node (node (node (lf 40133852209159) (lf 1925187) (lf 40133852209159) (lf 40133852209159)) (lf 4094074931) (lf 15101305051) (lf 1153061709118423230)) (node (lf 118208171548823) (lf 17114325167) (lf 1062977070778040516) (lf 3350935)) (node (lf 18144022437905) (lf 128106595131529) (lf 132507057823949) (lf 3449251)) (node (lf 1532077) (lf 132506252353743) (lf 111830139851395718072385586) (lf 10469859356))) (node (node (node (lf 24740957921293) (lf 125358687682646) (lf 24740957921293) (lf 24740957921293)) (lf 11946737814) (lf 123710025162959) (lf 141304224686305)) (node (lf 87971199107208) (lf 17248526497) (lf 66528037642343) (lf 3359055)) (node (lf 10805813393) (lf 6241787981) (lf 69826572574767) (lf 3441023)) (node (lf 15906218149) (lf 8855446076609906966672) (lf 8121147479) (lf 15771877406))) (node (node (node (lf 113261375897743) (lf 15301656676) (lf 113261375897743) (lf 113261375897743)) (lf 68723570860085) (lf 9371954918370892693662) (lf 3547567)) (node (lf 85837127537679366701088780) (lf 13758963909) (lf 136905372803301) (lf 3473761)) (node (lf 11611218085) (lf 15906480269) (lf 62129722695729) (lf 15771762704)) (node (lf 16040468655) (lf 1540295949585891398) (lf 8523833403) (lf 16912449571)))) (node (node (node (node (lf 1351821) (lf 12080431156) (lf 1351821) (lf 1351821)) (lf 16174686381) (lf 14967070875) (lf 1153060608667254972)) (node (node (lf 12147957909) (lf 17047576702) (lf 12147957909) (lf 12147957909)) (lf 9298010295745849426076) (lf 1153045214564843680) (lf 3195179)) (node (lf 105014032031895) (lf 14362984647) (lf 2056427) (lf 3375473)) (node (lf 89464347790445215167578120) (lf 62128917192783) (lf 974965) (lf 138548666662936))) (node (node (node (lf 9740205152083120300038) (lf 17046683715) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 93091568025196665124454420) (lf 139103053766813) (lf 141304359002353)) (node (lf 1253401) (lf 12819226783) (lf 1062977070777794724) (lf 3211591)) (node (lf 53328528777241) (lf 1044945627757707400) (lf 132507057627309) (lf 3187075)) (node (lf 1925307) (lf 132505178579145) (lf 1859795) (lf 138548935098396))) (node (node (node (lf 13758505101) (lf 131955757547606) (lf 13758505101) (lf 13758505101)) (lf 8120606761) (lf 140202833862815) (lf 17249018097)) (node (lf 32437673631771) (lf 140750240579744) (lf 66527500754985) (lf 3424599)) (node (lf 15100813465) (lf 7315497029) (lf 110621361578709332567638062) (lf 83572547584016)) (node (lf 8707709976289488437388) (lf 1761491) (lf 2039929) (lf 139648580960286))) (node (node (node (lf 6493974569610265067656) (lf 136354743648356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570745373) (lf 193520556802128) (lf 3522835)) (node (lf 121506840682645) (lf 1646789) (lf 136904835899561) (lf 3375461)) (node (lf 15369314469) (lf 7449731143) (lf 13577312605488510795824) (lf 139647641436176)) (node (lf 12819226767) (lf 1540295949585793046) (lf 17114816731) (lf 109962437656616)))) (node (node (node (node (lf 1613989) (lf 136351522422836) (lf 1613989) (lf 1613989)) (lf 16174686353) (lf 68725987057755) (lf 14093884496544902529086)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 1432179320012783646) (lf 15705342179) (lf 3178801)) (node (lf 8191210140627843104918) (lf 12101532530700077023300) (lf 62129722662957) (lf 3482023)) (node (lf 128104447385737) (lf 62128917192777) (lf 974947) (lf 92369446043676))) (node (node (node (lf 11342651529) (lf 13422608456) (lf 11342651529) (lf 11342651529)) (lf 103366241173652) (lf 139103322218701) (lf 141304358969569)) (node (lf 10330320810210796666888) (lf 12819341489) (lf 108203214755541699262988326) (lf 3457353)) (node (lf 88521357631633) (lf 1794253) (lf 8855504637150434525356) (lf 3416479)) (node (lf 4094042157) (lf 132505178579089) (lf 8389599349) (lf 98966650126366))) (node (node (node (lf 918828892453732493) (lf 125359358771296) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228358203) (lf 140202699579599) (lf 3195139)) (node (lf 120407194837147) (lf 565315) (lf 62129454227497) (lf 3391835)) (node (lf 319523) (lf 14027432133) (lf 132507191861423) (lf 92368640737296)) (node (lf 7449485359) (lf 14832672917) (lf 2097401) (lf 13422362659))) (node (node (node (lf 7674638256168252850312) (lf 1925222) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16980091067) (lf 193520556703776) (lf 3277083)) (node (lf 8117414157133615939732) (lf 1876165) (lf 132506789159081) (lf 3359079)) (node (lf 15369412773) (lf 14027448519) (lf 132507192107185) (lf 92369177608216)) (node (lf 1450033) (lf 122060220809366) (lf 14020088513050675347516) (lf 11275124776)))) (node (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 1482931) (lf 53332555702301) (lf 14093884496544902529086)) (node (lf 47830836371475) (lf 1564847) (lf 107598678058756990325784612) (lf 3178813)) (node (lf 1318945) (lf 12101532530700077006856) (lf 68726792429613) (lf 3252619)) (node (lf 1044931881915941000) (lf 101553901283135817486237712) (lf 1007699) (lf 117658213859356))) (node (node (node (lf 110511187435657) (lf 136352864600136) (lf 110511187435657) (lf 110511187435657)) (lf 12013854871) (lf 9298167940976811278492) (lf 17249067233)) (node (lf 720660063086346376) (lf 17248542897) (lf 62129454243941) (lf 3244363)) (node (lf 10805829777) (lf 1925339) (lf 69826572574823) (lf 3539325)) (node (lf 11879686309) (lf 132506252353681) (lf 8389566517) (lf 123155906297886))) (node (node (node (lf 113810124972175) (lf 131956428636256) (lf 113810124972175) (lf 113810124972175)) (lf 12685107355) (lf 9371954918371161194702) (lf 3293443)) (node (lf 1286173) (lf 1613893) (lf 66528037642313) (lf 3318163)) (node (lf 55528894308389) (lf 14832738501) (lf 1974385) (lf 117657408552976)) (node (lf 7449468943) (lf 120960373522580) (lf 8523849851) (lf 835619))) (node (node (node (lf 29138736029715) (lf 17046683750) (lf 29138736029715) (lf 29138736029715)) (lf 12685058205) (lf 123710025212065) (lf 3522847)) (node (lf 1302559) (lf 56630687899719) (lf 1117020815994978472) (lf 3506535)) (node (lf 11745435815) (lf 14966972615) (lf 141303419314385) (lf 117657945423896)) (node (lf 11879702697) (lf 1794139) (lf 141304224768221) (lf 136350717116456))))) (node (node (node (node (node (lf 1351817) (lf 117659824472116) (lf 1351817) (lf 1351817)) (lf 97318390276241) (lf 14832853203) (lf 1153060609606910140)) (node (node (lf 10537345173) (lf 16912449643) (lf 10537345173) (lf 10537345173)) (lf 139100905971885) (lf 1013431976714698912) (lf 3326247)) (node (lf 88521357615255) (lf 118211393167559) (lf 1941739) (lf 3285391)) (node (lf 3288670247) (lf 16040714383) (lf 9445818464107209818288) (lf 15771828248))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 4094074917) (lf 139103322218715) (lf 1153061708313116862)) (node (lf 14429659287) (lf 17114325151) (lf 1062977070778040484) (lf 3547567)) (node (lf 53328528793625) (lf 1044949476249747652) (lf 132507057823917) (lf 3473785)) (node (lf 1925293) (lf 123709085573265) (lf 2056419) (lf 15771861020))) (node (node (node (lf 42333143965709) (lf 14362132566) (lf 42333143965709) (lf 42333143965709)) (lf 12752044182) (lf 140202833862871) (lf 17249050865)) (node (lf 87971199090824) (lf 17248428193) (lf 62129454243913) (lf 3178833)) (node (lf 15100813469) (lf 7315529805) (lf 69826438291535) (lf 3473791)) (node (lf 12684992653) (lf 1728595) (lf 8523800679) (lf 131951999451166))) (node (node (node (lf 26940249612297) (lf 15301697636) (lf 26940249612297) (lf 26940249612297)) (lf 68723570860061) (lf 9371950412022486253726) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 125907840344261) (lf 132506789388489) (lf 3490145)) (node (lf 125905692598437) (lf 1695823) (lf 62129722499121) (lf 131951059927056)) (node (lf 12819226791) (lf 1540278906820018198) (lf 17114833147) (lf 17046683683)))) (node (node (node (node (lf 1613965) (lf 12080472116) (lf 1613965) (lf 1613965)) (lf 132503030833297) (lf 14698569883) (lf 2089087)) (node (node (lf 1286293) (lf 136355548954736) (lf 1286293) (lf 1286293)) (lf 1564735) (lf 1153045214430625952) (lf 3244331)) (node (lf 122606218076311) (lf 1646665) (lf 1941613) (lf 3408241)) (node (lf 97318121824421) (lf 53331750412305) (lf 1007733) (lf 139648178307096))) (node (node (node (lf 10268844169) (lf 117661166649416) (lf 10268844169) (lf 10268844169)) (lf 103915996995749) (lf 15101305037) (lf 141304359002337)) (node (lf 18143619768329) (lf 17114325167) (lf 61029942616135) (lf 3375433)) (node (lf 53328528777233) (lf 1044949476249731208) (lf 139104127590605) (lf 3219847)) (node (lf 128655344124076) (lf 114912724066449) (lf 1859763) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 8120606745) (lf 140202699612375) (lf 17249018081)) (node (lf 50029859676187) (lf 1153025970829394080) (lf 57731273269289) (lf 3473751)) (node (lf 15100813457) (lf 5167947789) (lf 110621361574202983892762670) (lf 85771570872336)) (node (lf 1433647) (lf 1794259) (lf 1693419988264583272) (lf 11274616867))) (node (node (node (lf 7674566190327676371080) (lf 138553766936676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11658617006051033448476) (lf 1585320401323032608) (lf 3326231)) (node (lf 121506840682637) (lf 15369576645) (lf 128108474212521) (lf 3391845)) (node (lf 12148121765) (lf 5302181903) (lf 13577312605488242360368) (lf 85772107743256)) (node (lf 16040583343) (lf 12618104419007622332438) (lf 17114816699) (lf 117659019165736)))) (node (node (node (node (lf 882795696851353736) (lf 138550545711156) (lf 882795696851353736) (lf 882795696851353736)) (lf 8855234388183685070992) (lf 53332555816989) (lf 1720444884832141374)) (node (node (lf 47830433718291) (lf 139654620758136) (lf 47830433718291) (lf 47830433718291)) (lf 1564859) (lf 1876069) (lf 3391797)) (node (lf 8191210140627843104910) (lf 12101424440460528091144) (lf 68727060930637) (lf 3506545)) (node (lf 792726454291169416) (lf 53331750363153) (lf 974931) (lf 98966515908636))) (node (node (node (lf 13490135177) (lf 13422649416) (lf 13490135177) (lf 13490135177)) (lf 99517749035156) (lf 16980353229) (lf 17249067257)) (node (lf 88520954929301) (lf 12819341473) (lf 108203214782563847118569510) (lf 3490121)) (node (lf 10805829789) (lf 1925325) (lf 9298240007368015970476) (lf 3441021)) (node (lf 7315267629) (lf 132506252353737) (lf 8121131109) (lf 10603749406))) (node (node (node (lf 25840603766799) (lf 15033221216) (lf 25840603766799) (lf 25840603766799)) (lf 8254906427) (lf 122609976598687) (lf 3227907)) (node (lf 119857371906203) (lf 581699) (lf 66527500738633) (lf 3440987)) (node (lf 417827) (lf 14832771277) (lf 140203773255855) (lf 98965710602256)) (node (lf 4228243495) (lf 14765670596) (lf 2040040) (lf 14362001443))) (node (node (node (lf 7674638256168252833928) (lf 16107044966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139100906021045) (lf 1585320401323032608) (lf 3391773)) (node (lf 8117414157133615939724) (lf 1630279) (lf 136904835670185) (lf 3408231)) (node (lf 1368103) (lf 14966989007) (lf 132507192074417) (lf 98966247473176)) (node (lf 62125695688745) (lf 118211594469526) (lf 14020088513050675216444) (lf 11275165736)))) (node (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (lf 12550840499) (lf 68725987057693) (lf 141304358756543)) (node (lf 47830836371463) (lf 1564831) (lf 107598678076773038304034852) (lf 3211583)) (node (lf 18144022470681) (lf 110514274869385) (lf 68726792233005) (lf 3375481)) (node (lf 368675) (lf 123709085573321) (lf 1007667) (lf 123155772080156))) (node (node (node (lf 110512261177481) (lf 138551887888456) (lf 110512261177481) (lf 110512261177481)) (lf 12819161239) (lf 123710025195735) (lf 141304224751857)) (node (lf 720660063086346376) (lf 17248542881) (lf 66527500755045) (lf 3260747)) (node (lf 15100813471) (lf 128657491869900) (lf 62129856897103) (lf 3359103)) (node (lf 12685025453) (lf 8855446076609906966728) (lf 7852564533) (lf 125354929586206))) (node (node (node (lf 113811198828687) (lf 136354475212896) (lf 113811198828687) (lf 113811198828687)) (lf 16845873339) (lf 8265145767599913156766) (lf 3326211)) (node (lf 33537319477275) (lf 55530505183301) (lf 66528037642281) (lf 3375457)) (node (lf 55528894341157) (lf 15906480325) (lf 62129856946281) (lf 125353990062096)) (node (lf 11879702695) (lf 14765555860) (lf 8389615707) (lf 1925155))) (node (node (node (lf 29139004465171) (lf 16107044971) (lf 29139004465171) (lf 29139004465171)) (lf 16980091061) (lf 141302345474257) (lf 3227941)) (node (lf 34636831121431) (lf 47833655336967) (lf 893035) (lf 3539303)) (node (lf 11678318759) (lf 16040714439) (lf 141303419314353) (lf 123155503644696)) (node (lf 11879702673) (lf 6241869907) (lf 141304224653501) (lf 138549740404776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9244dc2fd07c9 0x874121489d8602 0x22862ee8616913f 0xa6e14d82a5035d) (w 0x228e2cb859d0c2d 0x1bba452c63d091d 0x229e38786ef8e6a 0xf9e1f6859707cd)) (q (w 0xfca1f6c27d0469 0x1d0436448a988aa 0x1cca456c6af1157 0x22c637088af8e6a) (w 0x22d623888b38be6 0xb2245bc51b0836 0x14f430a48b98326 0x22f62d486209177))) (q (q (w 0x22fe1eb801307b1 0x97406d48c1879e 0xf62461c0f301f6 0x1812462c6050b52) (w 0x2941fa48c78bce 0x232e3a0873e9193 0x17dc30b88cd8e62 0xf6a467c5dd0b92)) (q (w 0x234e04988d185da 0x15a42f988af0e1d 0x235e11080d891ab 0x218246cc09907cd) (w 0x6ba46dc6430c9e 0x312151c2990546 0x124c25848dd8276 0x1b8439a867691bf)))) (q (q (q (w 0x1cfc3a0871e8cef 0x179c318860891c3 0x239604683d891c7 0x239e42f813f0f91) (w 0x23a631b86431131 0x1ef2475c72f0d75 0x44a476c14d0276 0x179c30448ef854e)) (q (w 0x23ce13f88e291e3 0x1cfc47ac7410dbd 0x169247cc47511ef 0x15ba333c6670e32) (w 0x18c444b4719898a 0x1b3a47dc8e9112a 0x90a47ec6fb0e2a 0x13ac3c548ff8562))) (q (q (w 0x1292480c77b0f02 0x23d4364490389de 0x1b9a482c3e511eb 0x96406846e78dd2) (w 0x167430942598802 0x23ba483c3e50803 0xb941eb48ef8276 0x242e2f386069213)) (q (w 0x2152478c62f11e1 0x50c3c8490d897e 0x24460998112921f 0x6ba489c08d0f2d) (w 0x84c1694915840a 0x24661db848e922f 0x1c3248dc08d1009 0x13dc2eb491d8e82))))) (q (q (q (q (w 0x24860468814923f 0x204a491c08d1031 0x1b743604925811a 0x249e0d083310d22) (w 0xdbe1b78371120d 0x18221b8c2130595 0xa9c168490784fe 0x198434949298276)) (q (w 0xf341ec46938342 0x24b615082429257 0x225a497c2890c11 0x17ac0d749318b92) (w 0x232622c88c89267 0xf62489c0871225 0x87411a49358876 0x19be330866e926f))) (q (q (w 0x1a5a49cc1bd035d 0x5f412346978e6a 0x24f60a688089277 0x1c8a49fc14d1085) (w 0x1d0437a49418e4a 0x250e2f186168deb 0x6824a2c5b10489 0x104c24746918d22)) (q (w 0x1cfe48e873e928f 0xfa248ec21305a1 0x21406349499146 0x107c074494b8286) (w 0x13d4109819a929b 0x50c14282d2929f 0x254e392873692a3 0x11ca4aac41f0bed)))) (q (q (q (w 0x104c2fb4957825e 0x256e17a83da92b3 0x31a4aec3cd07e9 0x103422e495f8106) (w 0x258e17584a892c3 0x152c19888eb0e05 0x1b3639286cc91d7 0x1aca4b2c3e50e8a)) (q (w 0x259e37186b38e4a 0x25ae23a89698636 0x6724b6c5e70c41 0x25be29b81c1038a) (w 0x9de13b8287035d 0x17da459c8b308d9 0x17da331c6630e66 0x25c623b87339162))) (q (q (w 0x1af24b9c16f046d 0x166c24d49758e3a 0x25e610e823692ef 0x12924bdc5c907c9) (w 0xa2c0d7497d8a5e 0x57424e427984f2 0x25fe47b86168517 0x16ca32fc6610cbd)) (q (w 0x1b9c23646618442 0x1b4637486d09303 0x11da4c1c221035d 0xa5c16649859162) (w 0x24164828470930f 0x11c24c4c39508ed 0x23d4238498b8e66 0x263e2f781ae931b)))))) (q (q (q (q (q (w 0x19ca35bc6e90d6d 0xa0415146738cca 0x264609b82d305a2 0x24c9c39b08e9) (w 0xb2a32bc6590cae 0x160232cc1e703be 0xd6429c45818782 0x16224cac5830b12)) (q (w 0x34c08a49978712 0x266e1a685f29333 0x1a224cec21d0465 0x14443fd46898cca) (w 0xc6a4cfc7f30c9a 0x3da4d0c39509c2 0x199434c40f781a6 0x1a6610880768ccb))) (q (q (w 0xc524d1c1711339 0x1a3c0d049a5872a 0x269e2ce85f28d1f 0x6ba35ec6bd0661) (w 0x1c5438949a984e2 0x10424d5c6e50e27 0x17b422980d581aa 0x1ac637786b08823)) (q (w 0x1ad24d6c0110469 0x259c23a46b58e2a 0xe541cd875a935f 0x26ce29884a69363) (w 0xb222cfc59f0c2d 0x4b423849b5853e 0x26e61508622936f 0x263a4ddc09507cd)))) (q (q (q (w 0x4f4164498f8a1a 0x26fe4c6897a937b 0x26824e0c5e70c45 0xf624d0c395135e) (w 0x11c24d7c07b0826 0xbd425449c38dbe 0x4b420f89c2938b 0x271e15886289387)) (q (w 0x11d24e4c02300e9 0x1ee24e5c3e711ea 0xbd41ef49cd8132 0x274604a80bc939f) (w 0x16f413581231315 0x275628885f293a7 0x17d24ebc4130be5 0x11b24ecc51904d2))) (q (q (w 0x23d423649db8722 0x18e0f4806293bb 0x26a24efc041018d 0x1cfc2b549a984f6) (w 0x15140fb89e18c26 0x278e16e83de83ef 0x1bb24f2c3cd07b5 0x26b44ce49e78e82)) (q (w 0x27a610e89a9135b 0xf9a4f5c64f0ba9 0x168425849ed85fa 0x26a24f8c3eb13df) (w 0x27ce16882cd03fe 0xb34169820b0535 0x16ac0de823293eb 0xc6a0dec1c10c0e))))) (q (q (q (q (w 0x17c08b49f78732 0x27ee00a83da93f3 0x26b24fec093046e 0xa7c12049ff843a) (w 0x280e29e86129403 0x281606680cf124d 0x184c503c73f0add 0x6bc0b7899c9413)) (q (w 0x90414b829d1352 0x27ac4428815043a 0x1d120b7c2510496 0x192c2e94a0b8e4a) (w 0x18d631a85d48c97 0xb340f281bf042d 0x254c3784a0d85a2 0x2792508c5f5141f))) (q (q (w 0x1a240c64a13802a 0x8745098236831b 0x284e40a86898126 0x213a50ac3cd07ed) (w 0x94412589eb1426 0x20540f389e89427 0x27a612888850496 0xf84056813f0155)) (q (w 0x286600a83de942f 0xf3c06c447b88f6 0x11ec05589fd022e 0x77c0f48a1705a2) (w 0x8d413e89a904e2 0x2b41218093046e 0x27a410e888507c2 0x5bc128824b102a)))) (q (q (q (w 0x22244d4416f9426 0xa040d7447b84fe 0x19cc05a49e984e6 0x284e27585d693fb) (w 0x17620b7c9eb02dd 0x56c11d4a178c9e 0x28760ba82369437 0xae44ff4a1f843a)) (q (w 0x151c2a489269443 0x288e0498a1c8a93 0x1c42512c5a10969 0x79c0bf47118e4a) (w 0x289e2d889450486 0x31c514c007046d 0x8041684a2b8112 0xb4c14e89e8945b))) (q (q (w 0x27a44c34a2f85a2 0x28bc1068201035e 0x28ce2cd84b09463 0x123a51ac08d046d) (w 0x28e621a8a378756 0x39a378c7250de1 0x282c37c4a3b819e 0x282251ec61d1417)) (q (w 0x8341514a098bba 0x1bea51fc2cd05a6 0x111424646fb8e2a 0xa5c1204a41874a) (w 0x804106817f035e 0x29160ef817e9487 0xdc4af4a478482 0x15e02b8a049493))))))) (q (q (q (q (q (q (w 0x912525c5110be9 0x1bca526c177012a 0x1406046f38e2a 0x241ed4715818a) (w 0xf7a528c0c7149f 0x23411a4a538826 0x295e0ef82d094ab 0x296613d89a90546)) (q (w 0xb34169820b0545 0x297602d81f294b7 0x26a452c82a303fe 0x8d252cca5b04f6) (w 0x8340d74a5f8b56 0xb341698297053a 0x17dc4a9872294c3 0x1774531c5cf12a7))) (q (q (w 0x22ac38f4a658b6a 0xbf42e783e714cf 0x29ae2e08a6494d3 0x24c11b8a190826) (w 0x8743c184cd0f1a 0x9343bb827f04c6 0x111c0554a198f16 0x7ac313844d14db)) (q (w 0x1e3c31e889f0482 0x1e1c4d4829d1432 0x1e2c1268777043a 0x29be47085ce9433) (w 0x29c62e78a6707d1 0x982539c297035d 0x10c43064a7581a6 0x29e6150824094ef)))) (q (q (q (w 0x29ee2e08a6f1141 0x286412689ff0eed 0x1c11d4a198f16 0x34c07a4a7d800a) (w 0x27ac0b78a1894ff 0x286610e8a5482df 0x2a0627184cd1069 0x2a0e10e814d1455)) (q (w 0x20ea542c5230c0d 0x1b22543c84d05fa 0x78449c46c993ce 0x8d411d821f1273) (w 0x87451549e785a6 0x299e53385ce9513 0x8da545c08d07b5 0xf345454a8d8b5e))) (q (q (w 0xb440f28622951f 0xd642474a918536 0x139c1db85889527 0x197e32f8000952b) (w 0x39c07480451409 0xa418e4a978242 0x2a6e14782cc9533 0x90254ec2011351)) (q (w 0x21aa52bc29d14ae 0x26a254fc4df09b2 0x2a8616982d1053a 0x2a8e44981f90ed9) (w 0x462552c2fd096d 0x154c0bf4aa780b6 0x97c554c6230482 0x14ec31142a98552))))) (q (q (q (q (w 0x2ab60f582409557 0x87444f81e70489 0x2ac624984b2955f 0xfd2388c7110e45) (w 0xa3c1234723888e 0x14f42b54ab382ee 0x286e1318a1a956b 0x90255bc53b0c51)) (q (w 0x77c1234ab9851e 0x2af624984b49577 0x8ca55fc5cb05fa 0xa8444f4ac18022) (w 0x5be541816e9587 0x2242541c98f0c45 0x1d6a562c76b03f2 0x1be2563c83b03f2))) (q (q (w 0x10c41ec46f98e4a 0x9042d8808b0e4b 0x6bc14e82d103be 0x24f4324828304ea) (w 0x5bc126881108d2 0x6bc11082a89593 0x263a154c1bf0402 0x104c5324acb83ca)) (q (w 0x22c063800907be 0x13344064a658b8a 0xf6c2d88a56959b 0x31c0178009042e) (w 0xb440df82a90116 0x204453288190542 0x299440c4acf84c6 0x6045668acf0c7a)))) (q (q (q (w 0x205c1318469127a 0x2996126816f1592 0x2b261418275035d 0x201c566c0a70e29) (w 0x11a449e8a65159f 0x29ea532c16f049a 0x2b4640b8a7b8b6a 0x31c00483df0862)) (q (w 0x204c40c84df0116 0xb34530828f0542 0x9344088469127a 0x2032532ca6502de) (w 0x31c01b880514d2 0x16d42e280950116 0x205c409871509be 0x24f453286490ca2))) (q (q (w 0x2b3c0b7824d08d2 0x5bc234824d127a 0x68c0d4828c94cb 0x2b240f289c08353) (w 0x2b4e2d58622959f 0xa841688a5703ca 0xa5c0e481ae95ab 0x2b66168858715af)) (q (w 0x6fc14682211485 0xe94246838315b2 0x5bc0d488850302 0x282429e88789487) (w 0x2b6627081f90732 0x19444428a4314c1 0x22542e48ad9111e 0x6fc15482169487)))))) (q (q (q (q (q (w 0xa8456a82cd05a2 0xcfc52188970c7a 0x10c4219842f084a 0x2441e876907be) (w 0x22c0638037005e 0x29940a688850302 0xa7455d82d08553 0x2aee14f82469487)) (q (w 0x2b344274ad582ee 0xaa6532814d0552 0x257233ec6a70cf9 0x27ac1544a65814e) (w 0x128625086048553 0x2b663bb82511029 0x2b6e126824b0f15 0xaa44f58ad995b2))) (q (q (w 0x1714498416f82de 0x18942a9898e8553 0x25d435549318c4e 0x28c47f49758662) (w 0x2a7453048ff843a 0x8341694a9d9542 0xaac3124aa184f6 0x181a155c98f035e)) (q (w 0x8d44f385ab0a0e 0x156a4f3c27f059a 0x14242ac455b8a12 0x14d628385348ab3) (w 0x14e229bc5070a6d 0x2141f645398a0e 0x148627f852087db 0xb8a0bdc15502f5)))) (q (q (q (w 0xb5c18242e385aa 0x5860a98160860b 0xb822a6c5010a99 0x14042a742e185aa) (w 0x152e280854a8a9f 0x226a55fc4c1157d 0x172c44e489b8b96 0x2b7604c89ec913b)) (q (w 0x22820dec2870379 0x141c4b74adf8b92 0x296e09e8a5a92df 0x274a45bc5bb116d) (w 0x172c53449d3883e 0x2b3e1618ace94d3 0x29622a4c5010a91 0x19740004a59827a))) (q (q (w 0x195632a80008cbb 0x1e2000c65b0001 0x1a2c0d040798cda 0x68634681a08cb7) (w 0xcc2336c6b90661 0x1afc198468b8d76 0x1ae636083308d1b 0xdca198c6c30661)) (q (w 0x1b5420143738d8a 0x1afe36c84028d77 0x1692201c6d70805 0x1d0433d45a58e36) (w 0xdce3a083728cf7 0x169235dc7350d75 0x1ba435f45a58e6a 0x19e635386788d7f))))) (q (q (q (q (w 0x1e2335c6a70cd5 0x1cb432d40798d4e 0x19b6396866c8cb7 0x68232ac72f0ca9) (w 0x1cbc34541a18e5e 0x19a638e86688d17 0x1a0a33fc71d0cfd 0x1c7435546838e3a)) (q (w 0x638380008d4f 0x1972346c7070d19 0x1b7435c465d8dba 0x1a1e35286868d57) (w 0xdba34dc6a50d35 0x132c534436f8b92 0x1ae615a8ace8d4b 0x139c360c2eb065d))) (q (q (w 0x221419f46c3876e 0x1b562dd8a4a8d8b 0x14d436bc1c90c11 0xf7c1af85a90db3) (w 0x1b7621888c507b2 0xf6a374c29b0485 0xbf4406470785ba 0xbfc32b471b900a)) (q (w 0xbfe1f483e70796 0x1c76409853d1019 0x874396c169046d 0x12fc26888768e5f) (w 0x1b6636c86048e6b 0x1d062da85b710dd 0x202a525c3a50909 0x1b62534c5b70b72)))) (q (q (q (w 0x412567c3d706be 0x41402c810300ae 0x173c388857080af 0x4160df8aca80b3) (w 0x1ae4388c2a505a1 0x82c53946b99592 0x29ce16982cd03fe 0x7fc565c29d05a1)) (q (w 0xf72570ca731592 0x1ae41664ae385ba 0x2b0610f8ac08d73 0xb340de81e1035e) (w 0x3ea572c9e705a6 0x17ca573c23b001a 0x1bbc457849b0b36 0x7044994ae98b76))) (q (q (w 0x1892499c60d0c12 0x9fc5724aeb8bce 0x18242d589ac95cb 0x87c560823495db) (w 0x82c0ff81ae9583 0x2bc614782c895df 0x2bce1c683930661 0x11c257ac5130ad1)) (q (w 0xa7c1214af791ee 0x87457dc0a915f3 0x1f3257fc7c915fb 0x1b12580c29f0542) (w 0x17ac3044b03889e 0x2c1e20b8470960b 0x1b12584c3071151 0x242c30483610852)))))))) (q (q (q (q (q (q (q (w 0x10dc4844b0b8bce 0x1240198076961b 0x2c463188aea961f 0x2c4e249853d0961) (w 0x1f6a58ac2910c2d 0x2c5e0a981590936 0x40a58cc8cb0ce1 0x126258dc74b0cfa)) (q (w 0x20844158b1d8a22 0x1b5258fc2d505b6 0x1a741374b218bba 0xb24150865284df) (w 0xa84314469d85a6 0x2c962f085f69647 0x75430a4b2784ce 0x75430d4b2983a6))) (q (q (w 0x18c44854b2b83a6 0x19b43808520965b 0x19b4363452189fe 0xab452e439d873a) (w 0x1b1e316896c855b 0x2572380c2b115d5 0x140c24d4a5d8152 0xb2c13d8930965f)) (q (w 0x17ea598c63b0542 0x7c25a4b33836a 0x7540e88ab0803f 0x2cde3798726966b) (w 0x7a59cc27f126d 0xe2c35e401f803a 0x2cf613f899c9677 0x182259fc2a10595)))) (q (q (q (w 0x184a11cc2390b56 0x224a5a0c5050a02 0x22625a1c6310c8e 0x2d0e5a188910c76) (w 0x2af25a2c3cd07b9 0xac18d4abd8b86 0x2cbe27f8b2e968f 0x6d628e81b50be9)) (q (w 0x6d25a4c3970639 0x2cca5a5c51d12ee 0x170c5584b33836e 0x297622c8a5c969b) (w 0x127a5a7c6b70e51 0x1c142a5449f82b6 0xf6c1ae843c8e0b 0x2d4e37d872696a3))) (q (q (w 0xb3a5aac52b1215 0xa9c09b8931041a 0x1c2c2a54b578c76 0x2cc410689308a97) (w 0xcfa598c63b0542 0xa741654b599096 0x2d7614f82ca96b7 0x11d45afc9670639)) (q (w 0x2d8e09a8b0e96c3 0x18624b4c96908ed 0x282c30cc61b0b26 0x18ec14d89308c37) (w 0x80414d8a8296cb 0xf5a5b3c63b041a 0x24449b4b698b52 0x10dc3624b6b84fa))))) (q (q (q (q (w 0x17cc507849896db 0x2dbe2dd851b0686 0x98c5b8c28f0595 0xe841d686c496e7) (w 0x2dde2f5860696eb 0x181a57bcaf71141 0x2de60d782770a56 0x24c25bdc5dd1315)) (q (w 0x11643db4b7d8566 0x14442b84b7f905a 0x2e0e1ba83be9703 0x29644f981ef1351) (w 0x6ba52cc13d14b6 0xb2c5c2c20d0402 0x2e2632685d4970f 0x2e2e4c585db0c45))) (q (q (w 0x11ca5afcb5f08d9 0x2e3e2b88b8d9356 0xcba5c8c3cd11a5 0x177c2f942e985d2) (w 0x125628584949727 0x11c25cac1ef0ab1 0x60c2b54b978dce 0x2e66389849b1562)) (q (w 0x23de23888f70c25 0x184a5cdc53d0b8e 0x154c3114b9d8bba 0x14a421b88c6973f) (w 0x80c02d80728a53 0x2e8655782768407 0x2e2a5d1c6330ba1 0xb2c13189a90aa6)))) (q (q (q (w 0x2e1e5608b869717 0x12625a4c0271691 0x146e2dd82df0a36 0x12c2182c0210609) (w 0x11d45d2c36b06d2 0x2ea6381854c974f 0xb5c16a83151035 0x1d400180729757)) (q (w 0x2eb60be82408007 0x166c314853b0965 0x22bc37a85f70bb6 0x170c2e787210e3e) (w 0x165c2ce8a62975f 0x298e4a085ce8b2f 0x11c44c586e30b26 0x2ece1bf83089763))) (q (q (w 0xf6a5dac6e70e51 0x107c45a4bb785d6 0x19342ec4bb9825a 0x11d25ddc4f10bb3) (w 0x91a5dec131072e 0x22c0634bbf812a 0x12325e1c0371783 0x23525e2c44b073e)) (q (w 0x27825e3c53d0bba 0x27862e3853d0bba 0x192320c6410ba9 0x2c0374bc9870a) (w 0xdc04480c69797 0x14ec25d856a979b 0x2f460a68bc2979f 0x18125e9c4cb0b9d)))))) (q (q (q (q (q (w 0x2b241664bd58a46 0x2f5e051829f1486 0x119a35cc2a10d71 0x12241bb8acd1182) (w 0x2b2a5ecc431091e 0x298413a8ac9170a 0x2f5c35c8bd897b7 0x2f663fc814d0c92)) (q (w 0x2a2a5eec5d50ff9 0x2f7e51580090b62 0x2f025f0ca890fd1 0x14942c54be3829a) (w 0x2f9e26587f497cb 0x1fb425d8a170ffa 0x5345664a1797a2 0xc6c17e87f497d3))) (q (q (w 0x2fae31e848d0712 0xb745f6c08b07bd 0x8c1c48479063a 0x2294217833e88f3) (w 0x2fac220844908f2 0x1ca435b80230ff2 0x2fa43f785c50b9e 0x5345e887ed142e)) (q (w 0x2f643ff85b517c6 0x29ac134868e88f3 0x104c17f82930522 0x243d983df15be) (w 0x1f3c04a80b90146 0x232c45587f70fd6 0x16d42e085cf0e3e 0x1fbc5f08be70e2a)))) (q (q (q (w 0x2f643ff8bd10fda 0x11e44008be3029a 0x27ac0a68acd0ffa 0x11e631b85d48173) (w 0x22ac1f483c707b5 0x4a4209846f0dbe 0x1fb43aa83df072e 0xbc00487b30b8a)) (q (w 0x2b3405187ef006e 0x25406380b90fe2 0x200250bc08b0182 0x22ac1f485c908f2) (w 0xf1c209846d0dbe 0x1d541ed83df072e 0xdc01780090fda 0x2540638acd0fde))) (q (q (w 0x22c50b87fd0182 0x175a50bc0b90fe2 0xe6c4b84acd8976 0x1fec2de85dd04d6) (w 0x20043ca87550ffe 0x50c0a486430c9a 0x1ffa5ecc11d08f2 0x190c5ec8795083e)) (q (w 0x16741f44bd98286 0x11c447a83e897c3 0x1fc45ec85d497d7 0x17525ecca170172) (w 0x2fc63ff8bef8c86 0x104c5f9c08b07b1 0x173c2e187f497eb 0x16e423886e31282))))) (q (q (q (q (w 0xadc3044bf597ea 0x104c20f82430ffe 0x1b9c1f48471012a 0x107c1358bb097ef) (w 0x2ed423a4bf98b72 0x17145384bfb8b9e 0x18225fec09514e3 0x104c12182b7057e)) (q (w 0x1b9c1f48471012a 0x1c7c39487ff1156 0x16e408e85cf17f2 0x1b445fb4bff8b8a) (w 0x13443fd4bf7823a 0x14c42958c018fe6 0x200456f87ff0c0e 0x79c14b82a1035e))) (q (q (w 0x90c4a2828f056e 0x300e2d885a90ff2 0x11d417683970fd9 0x22ac20986df07be) (w 0x25405b83e917d6 0x1d246014c05823a 0x301412182bf17ee 0x1d540a1879517fe)) (q (w 0xf1c2d885a90292 0x2fde1e687ef0b8a 0x2b2416585751659 0x23422bac9c10aa6) (w 0x300e3f68bff8116 0x274a602c07b0459 0x22c1ed4c078bba 0x302e17a84a49813)))) (q (q (q (w 0x2ffc5f3cbe70fd9 0x2fd608e8bf717ea 0x22842ee86630e85 0x1ff25fbc41f04d6) (w 0x1fc450b8bd917ea 0x18c435c4a178172 0x2fd631889c097b3 0x2f6a606c4dd0b9d)) (q (w 0xe545fd4c0f8c8e 0xbc0634c1189ba 0x30561cd85709827 0x2a461408a9113d1) (w 0x29f64a5827d14f9 0xfd460bc37d0611 0x4e46094c1987ee 0x14fc17d84b09837))) (q (q (w 0x307629e861885f7 0xb325c6cb8d0add 0x173a60fcaa10536 0x22bc4a085f30b26) (w 0x2faa610c6e10dc6 0x30961e38c238826 0x309e50b827f0fd1 0x8ec2d880151515)) (q (w 0x1fa40468c27046a 0x28643f44c27942e 0x5411b4c29942e 0x30ae47283df0b62) (w 0x28aa616ca0f0bf5 0x16c411a8c2f858a 0xb1411d4c31811a 0x2a2c0048015018e))))))) (q (q (q (q (q (q (w 0x285c3f4808d1862 0x30ce2ce8bea9863 0x2ecc1f94c359316 0x48c53e87949767) (w 0x23243d98bb114fb 0x22ac44d87ef079a 0x132c2cb85cf0e3e 0x1ff42da87f50b86)) (q (w 0x30c461387ff0baa 0x2e43f88a170fd2 0x29f44c548c984c6 0xe5c2364a7d8bba) (w 0x29f43d98c1b0eaa 0x17742fb873b0dce 0x23413188c91002 0x1ff461387ff0b6a))) (q (q (w 0x285c3f48c310baa 0x30aa464c0b90fe2 0x285c3f4808d0826 0x29f44648c2894fb) (w 0x2545f548c99806 0x28ac0618c03823a 0x8dc3f785c5000e 0x23242d883c7079a)) (q (w 0x30c42ea87fd14fa 0x1fc450b87e9011a 0xd9429b40b98172 0x285e31d89289193) (w 0x249a515c9850bf5 0x185c1b685450bca 0x22ac46583e50c32 0x173c5da846c94fb)))) (q (q (q (w 0x289444d4c1b8b8a 0x22ac37a8177144b 0xa3c04a871f048e 0x16d453d86a50b9e) (w 0x309e17e84cb0b8a 0x2f2614c71f0b9d 0xf72615c083005e 0x7bc5564c31802a)) (q (w 0x30de17683de955b 0x1dd43f4824f17b9 0x2bbc10b4bdd8172 0x2fd416581e50382) (w 0x2dac3f44c398ff2 0x30ee05c8775049e 0x1ff2569cad314f1 0x1e5461ecc3b08f2))) (q (q (w 0x18dc2e94c3f883e 0xa843fc8b869883 0x16ec2688c20970f 0x2f3c3114c218a22) (w 0x7d461087fd0ba6 0x17cc2ed82a10596 0x16ec5c387fb0a22 0x1b9438986e1115e)) (q (w 0x30f43ca812d08e2 0x2e1e61f80b90eea 0x18ec3fe8c210ff5 0x8045c54bcf8c6e) (w 0x17ec15285110ff6 0x1fe45c382631352 0x2f3c37088af0b76 0x30f43ca812d08e2))))) (q (q (q (q (w 0x2f7461f80b90eea 0x1e540968471179e 0x2e43ba8c3f187a 0x9cc5778990970f) (w 0x107c61d87949717 0x2f7610e8a22979f 0x2e43ba824f0fd2 0x2e1c3f984790ffa)) (q (w 0xa1421d88e2970f 0x3b420280d69877 0x15d461c810b04c2 0x1ae459c8b2d15d6) (w 0x23cc1508ac3043a 0x1ff412787e904fe 0x1ffc31885e708f2 0x2e43ba87f9170e))) (q (q (w 0x2e1e4bf847081db 0x30e630384130bb6 0x1dd412789ff0fd1 0x262a61ec7fd0172) (w 0x17742da8bcf025a 0x9fc13e87ff0f2a 0x93c3f48c3d04c6 0x200405c87750ffa)) (q (w 0x14f43fa4bcf81da 0x23dc2ea864d0ff6 0x3b44008bcf0bba 0x30f42e387f4987b) (w 0x2f3c5f880ed1002 0x30f613f8aec97e3 0x197a61fc5d5179d 0xcc417f80970136)))) (q (q (q (w 0x7041654c438d7a 0xdbe1b78372988b 0xf9c1b9c8fd0961 0x280e2e38a02988f) (w 0x1b7c624c8cb0fea 0x1fec2ee839508ea 0x1754321864d0ffe 0x312e0768801179e)) (q (w 0x31360a28aef05a5 0x2c7624985bb1639 0x89c0b0867f0d79 0x126c36a81b5174e) (w 0x1bbc45786f90dce 0x184c3a187450e92 0x124c4f085c70a7a 0x1fcc4cf87f50b76))) (q (q (w 0x106c2eb84bb09d6 0x1ffc3fd85dd082a 0x1fb461f86430c9a 0x1fdc3f58bf11896) (w 0x5865e780ed1002 0x1b4418d80b107cd 0x23f425a40b18d6e 0x90404a817707ce)) (q (w 0x312439841b58486 0x11ae2ee846b0be6 0x14f4501873f0ad1 0x175c25d87f50cff) (w 0xf5a235c5dd08d6 0x16ec235473f85ba 0x1fec0b087f3133e 0x2f3c32187ff0c9a)))))) (q (q (q (q (q (w 0xf5a235c0ed1002 0xb743f7899f879a 0x1fb418d831d05fa 0x104c56685d709d6) (w 0x1d2435986e708da 0x2cc3fa8a030e8a 0x177405c877502c2 0x1fec23586430ffe)) (q (w 0x3b44008bcf0c9a 0xe5450987ec8167 0x2f3c32687fb0166 0x2e2c52d40b388d6) (w 0x4b43ca80b301db 0x49c3d981310eaa 0x1fe405c877502c2 0x1894556898e8167))) (q (q (w 0x1b20b0c29b0c4e 0x18dc312431d801a 0x58409f8a6c88d7 0x1fc431e8ac314ae) (w 0x2e410e827b0166 0x1fb23aac7f91352 0x132c3fd87f3152a 0x77c3fa84c5097e)) (q (w 0x2cc3f88aad0482 0x1ffc1318a6b0f2b 0x26a414e821d04fe 0x29b63aa88010ff2) (w 0x1fba54ac2eb07ad 0x30dc3f68add1256 0x1fd43d9871f1156 0x1e5409f85cf0126)))) (q (q (q (w 0x1fc4536841314ae 0xa7410e85b50166 0x1fe44d480b90eea 0x20042e0827f0ffe) (w 0x288c3f947958eaa 0x173c39088af0daa 0x8742da87ed09ba 0x30da536c5dd0b82)) (q (w 0x13143fa4b8b8126 0x1ffc5c5841314d6 0x19443fd8a6d0ff6 0x98c05987f10f2a) (w 0x1d54400827f0ffe 0x22ac37a89f08eab 0x27c64f587fc8f2b 0x27fc05987f10eaa))) (q (q (w 0x29b6357831a8eab 0x40a5c5c3b70b15 0x53c57040e181c2 0x1fa412789f08207) (w 0x1fc405c87750eaa 0x12f424d40b38166 0xf245f540b98926 0x17ea3bac4150eab)) (q (w 0x106c28b89891162 0x2b8659b85ce93e3 0x2cde41084d1163e 0x11da5e7c03512bd) (w 0x5411d4bf1825a 0x31262a98626987f 0x2faa625c1291325 0x23c61b4c4f8246))))) (q (q (q (q (w 0xb5c26e89a498a3 0x5ac11d4c5385aa 0xc665a7831898ab 0x3625a7c4490c4d) (w 0x35a12ec25d04fa 0x35e06381430276 0x35a62bc0410185 0xa1430440d78082)) (q (w 0x316e17a83dc98b3 0x31762a8845b0c4d 0x181a62fc43b0c15 0x318629885e70506) (w 0xa2e16d82d50515 0xfda631c3a70919 0x118a632c3f506fa 0x2f2633c3f706fa))) (q (q (w 0x31ae09c8c698076 0x31b61ec835d07b5 0x12c25a8cb5107b1 0x282c2584c6f8a76) (w 0x31ce0b787ea98e3 0x31d641085bb163d 0xb5c29e8c711405 0xfca63bc5dd05b6)) (q (w 0x148c2534c79879a 0x1264453856898f7 0xc543588b1e914f 0xb5416b882109a6) (w 0x18845ca8624963f 0x31f617584a4972b 0xf7c2d886010469 0x2c3263fc08d1516)))) (q (q (q (w 0x4c44c94c81879a 0x321604389349907 0x1ca42e74c87879a 0x314e62984dd0d6e) (w 0x1026207840907b1 0x104c207c11d08e1 0x35e20480d69913 0x1832204c12708e1)) (q (w 0x5342444a939526 0x11342454c8b8c92 0x3236109858a8917 0xb42647c2eb07bd) (w 0x2dda648c19903ce 0x209419f4b778a46 0x32560e585369927 0x173a64bc649120d))) (q (q (w 0xc6616a82d70632 0x32661bb83790c4d 0xf5c64dc5a90c09 0xd5c64ec35506b2) (w 0x31d663a882a993f 0x2eaa650c5bf0515 0xe5444d84c7115a 0x1862651c2d91036)) (q (w 0x21c4954ca591f2 0x32a61d08588994f 0x32ae2c583790b05 0xe8427382eb064d) (w 0x15542c14cad860e 0x32c61bb8328995f 0xfca659c08b12b5 0x2344954cb58612))))))))) (q (q (q (q (q (q (q (q (w 0x267e175899e996f 0x30a65cc3d107e9 0x32f601b8cbb8116 0xdf450a4cbf814e) (w 0x208a660c0a714ca 0x10141eb4cc38996 0x330464983d107ea 0x48c5bf4c93814e)) (q (w 0x20ac1358bf914d6 0x104c2178437103e 0xfd440183d70f32 0xf3454783db010e) (w 0x16b42524b7f814e 0x330c5bf8c929983 0x32fc40d85d71052 0x93401a87ea96ff))) (q (q (w 0x5ac51a4c939006 0x12941b0843c9987 0x16b41e78b3907be 0x8741f68a8b011a) (w 0xcbc40d43ed9926 0x1d6423a8389072e 0xfb45e0811d0292 0x207c1f288ab0dbe)) (q (w 0x20742e282d905ae 0x1b0c40d43ed96fe 0x208c26284cb104e 0xfac455871f0b9e) (w 0x171416c82d7012a 0x324c0a680c49927 0x2dfe1f68b7f103a 0x2dfc1f6803518e5)))) (q (q (q (w 0xf7c3018cc087db 0x87404682351516 0x16d42dc882b1006 0x175c41443ed87da) (w 0x328c40f43ed87da 0x2dfa649c64116ff 0x20ac63b882d0c6a 0xf3440e85cb1926)) (q (w 0x12ec045882307b6 0xfb427284eb104e 0x3140a587588c6b 0x30261e68c0896ff) (w 0x200a513ca271515 0x2edc2d88a1d049a 0xfb427787eb0116 0x30a50ec6351052))) (q (q (w 0xe643ac4cc5806a 0x207c35b814b1756 0x16e42e78c530e52 0x23401a8803018a) (w 0x207a062c81b198a 0x314c011802916fe 0x2e8411a47598632 0x20ac401821d011a)) (q (w 0x1fac3ac85b50b72 0x20a425d8825018a 0x22ac1f240c59036 0x20962e7871f0eb3) (w 0xb5c51388030b72 0x209c27485c505b2 0x17141f684bb018a 0x207431a8829143a))))) (q (q (q (q (w 0x22c50f40c59812 0x173c2dc8803143b 0x2541f588ab0e3e 0x302440e85c5018a) (w 0xfb425d82d905ae 0x1812062c6351052 0xfb62f385230c5a 0x200a315c62b0ba9)) (q (w 0x1bbc3f58c7f1942 0x31dc37b891f1056 0x208416b8b131946 0x20b42e484bb0baa) (w 0x208c06285d708f2 0x16dc26888248c6b 0xb5c31a88290b8a 0x18d6062882105b2))) (q (q (w 0x171416c82d70eb1 0x16dc41184bf1852 0x18cc2ea48258b8a 0x169410c81b48c67) (w 0x16ec56f85dd051e 0x1d242ea863f1056 0x20b44bd86cb0da2 0xb6c16c82d70c66)) (q (w 0x20a44118acd0b96 0x208431a8827104a 0x279440e41b5818a 0x91a0dac08b036a) (w 0x2d4c2e742db8542 0x13ea412cabd0c6b 0x27ac40f4a1f8c9a 0x1041974a27836a)))) (q (q (q (w 0x209c40d87eb076e 0x208426884d709b2 0x20a40da881f018a 0x1046394abd944e) (w 0x207a566c1b5103e 0x2f025a9c1b5029a 0x16c41214b7f8046 0x1c8e05382a10e46)) (q (w 0x17142e0881d105a 0x289c41481b5103e 0x2b3418c881a9743 0x5345e080231742) (w 0x16dc0da881f157a 0x3144108a271052 0x2d4c5bf8318957b 0x208451388290b6e))) (q (q (w 0x31655e84bb018a 0x6d440f8acd17c5 0x6d4062881a836b 0x3142e18822818b) (w 0xf5a062ca271052 0x18bc46341b58862 0x4c06143198862 0x175a317c0c50012)) (q (w 0x48c5fc4a2789e6 0x2b3627285d6957b 0x2ce25a9c21d1985 0x31144854b7f811a) (w 0x135c53383ea9743 0xb6416b85c50b6e 0x2084053881d012a 0x18bc176881b05ea)))))) (q (q (q (q (q (w 0x1b2463a4a67818a 0x208c2e58c9307d6 0xb6416b8a27104e 0xbd4053881d012a) (w 0x12ec062862f05da 0x1b2653388290bae 0xa2c37688ab07cd 0x12ec2df86c90fd6)) (q (w 0x20a44bc85d71006 0x22c17a882114ce 0x254053881d002a 0x31606282d70c5e) (w 0x30a145c4130c15 0x5ac4bc462f9452 0x1fae2d582428d93 0x8ca533c0330651))) (q (q (w 0x245210fc16b043e 0xdfc186491583fa 0x169c6054bab864e 0x18fe31f85230c0a) (w 0x12c425a81d902f5 0x144457084989813 0x2bc23a4ae18b6e 0x131c17d40af8636)) (q (w 0x30a63c3833e85f7 0x311626584dd10ed 0x1812629c29b1381 0xcfa56bc60915ae) (w 0x28c0304c739102 0x65a030c063048e 0x279a63ac011000a 0x9ac4aa4c778c86)))) (q (q (q (w 0x4a423a49558bba 0x14cc2554c7f872e 0x242621789088a67 0x324e0f883870ab1) (w 0x2a44650c5ab14ad 0xa8431e82cd13d2 0x2afc47e83e69523 0x17745cd4cc385fa)) (q (w 0x33161ca89689737 0x12d2663c29d1759 0x5640aa85cb05fa 0x332e288849a9993) (w 0x1d1e37d87471405 0x5640aa853d0966 0x287c2ea4ccd8b8e 0x1f8427984e509e2))) (q (q (w 0x1f942ee84bb199a 0x11e43f387dd17de 0x234c3ea4a1f8bae 0x333e29e84b2999b) (w 0x254a396c0930e59 0x9fc4d649538bb6 0x226044872e99a3 0x1cb2397c21d1469)) (q (w 0xa7449d4a35843a 0x33560f0819899a7 0x1f740aa8cc31999 0x29c3eb8a1d0fb6) (w 0x33363b98aaf012a 0x25466683c714e1 0x28743ed84d90b6e 0x29c3eb8a350f9e))))) (q (q (q (q (w 0x287c3f18aaf0ee6 0x1f8c51a87cf04a2 0x26a450c4ccd943e 0x1f8c3ef82510ee6) (w 0x333451a87cf143e 0x100620083e8999b 0x1f8266bc17f0481 0x332429e87d509e2)) (q (w 0x12ec0ac81550966 0x332631a8cc899b3 0x181a66dc5b1046d 0xb3266ec4350a6a) (w 0xf345db4cdf8276 0x338e1a6831499c3 0x175a30dc61b0965 0x13cc5d14ce589da))) (q (q (w 0x339e2ee8a029747 0x333a674c6370fcd 0x244a667c15902aa 0xd40634ceb883e) (w 0x1f6c2888b1699db 0x87e138821e99df 0x2a844d4829b1459 0x9ac3c94a2d983e)) (q (w 0x55c03d8087045a 0x33343e885bd02a6 0x22bc4ac83d89543 0x33343e885bd1542) (w 0xa8448e49598d2e 0x16941e38958983f 0x56466687d10b7a 0x132c664495982ae)))) (q (q (q (w 0x33c600480c69993 0x9ac3c9814314a1 0xf1c34b8aa112b2 0x33343e885bd0b4a) (w 0x1f820abc15702b2 0x13cc3ed8b170a22 0x1f442de84bb09da 0x92c3e785d7199a)) (q (w 0x25663778ccd0fa2 0x33343e885bd19dd 0x33be17583dc94a3 0x1f82679c4cb0fb9) (w 0x93c3f14cf594a2 0x1dcc66687d112b2 0x308c3ec415782ae 0x4740a6809507b2))) (q (q (w 0x1dcc02089df0186 0x167466687d1049e 0x308e2a88ca892b3 0x12fc3ed816d12c5) (w 0x32a625d85ad0fba 0x2564550824f0ee5 0x256666687d11952 0x2564654c5d70fc5)) (q (w 0x13343ee49598976 0x25643e78c410fc6 0x256625d85dd0fce 0x25643ea8cf31951) (w 0x11e43f349598976 0x5940ce4ca98bba 0x24540d7803519ef 0x90c123822102fa))))))) (q (q (q (q (q (q (w 0xcb267cc2a10fbe 0x18ec67dcc23061a 0x294466487e10faa 0x67400a816d0fba) (w 0x33343e885bd07c2 0x232400b4cfd806a 0x294417a816d095a 0x33f410982050fc2)) (q (w 0x1f3c3b98aa1006a 0x33343e8824d049e 0x25642ee87e70be2 0x55c65487e30dde) (w 0x13bc67a48c98d2e 0x1f7466487d509ea 0x1f442de824d0f9e 0x1f8c3778959199a))) (q (q (w 0x232434b81571952 0xa8456f87e682af 0x301c3c94697851e 0x4ec0a187d90f62) (w 0x232666687d1029a 0x27a40be80350335 0x9343e784bb0fbe 0x33343e8824f0ee6)) (q (w 0x2a84635875292b3 0x1ec4332812f0146 0x107c603873d1316 0x1f644ac879312aa) (w 0xb44164865104c6 0x1dcc2de85dd1192 0x9343e78213049e 0x33ea3a9cccd0fa2)))) (q (q (q (w 0x33cc05d87d505da 0x1f9c31d8cf905a2 0x1dcc10986970ea6 0x12ec126824f0f9e) (w 0x1d0c1f08ccd0fa2 0x16f42e7469782ae 0x55c3908ccd0fa2 0x13143ee46978d2e)) (q (w 0x22c4ef47538fc2 0x1a5c3a985ce8f63 0x1c8466687d10b7a 0x3364674469782ae) (w 0x1bdc2ea85d70fba 0x55e34b87e302ae 0x25440a189871229 0x9343e782850fbe))) (q (q (w 0x14d234bcccd0fa2 0xb2a37bc3650396 0x190c2e9475384c6 0x256603d89e29193) (w 0x261e0ab8bef0fc9 0x2b224f1c14905a1 0xddc2474a518aa6 0x17a454a86d89543)) (q (w 0xddc1e18467079e 0x123c35c8bdb193a 0x5340818c8b17ae 0x108a35cc4310fbe) (w 0x88453a4bd7868a 0x2f6e1ba830c94eb 0x13bc64ec32d065e 0x1f54654c04105d6))))) (q (q (q (q (w 0x1f3c2dc83e11992 0x1f8c1278773049a 0x1f7466687d1130e 0x1ae632486b88fab) (w 0x1f9c664c2a117e9 0x5542598ccf0a76 0x1c7c37a87dd02b2 0x1f543ed84d10b9e)) (q (w 0x1f9466687d10b72 0x5564c387e302ae 0x11c41a684170a41 0x1b9c58b849d174e) (w 0x1c7c39486ef0dea 0x1f7425f85cf0e42 0x4743c987d50fb6 0x1f843238c0f0d2e))) (q (q (w 0x1dcc35c87d902aa 0x261c3f185b9049e 0x54c3ef81570fca 0x1f443e9819f02b2) (w 0x14d20a9c3e1199a 0x11e43f141558382 0x54c2e487e70b8a 0x333412787d082a7)) (q (w 0x2a4a0abca1f0fc6 0x9343e74159886a 0x14860538c64833f 0x1dcc05380351975) (w 0x67c0a987d702ae 0x33343e88a1f0fc6 0x316062877882a7 0x32520abc1111791)))) (q (q (q (w 0x18c4630419f86ca 0x1ae625f8b4c8d2f 0x2c4a3b9c4291181 0x16f44aa4779897a) (w 0x1f3e1a28b6e8f27 0x28b22cbc5910b2d 0x1d0459b47d18c76 0x1f4e0fe8c908e83)) (q (w 0x1e52081c6490205 0x50c54847958b96 0x1f5e2688ae08fab 0x10023ecc1b31695) (w 0x16d45d844018b92 0x15d631885748fb7 0x11923eec5b5175d 0x1de2230c4610672))) (q (q (w 0x17245ce44658b8e 0x1396272863e8ef3 0x2fda31fc5bb0fb1 0x136443247d98b7a) (w 0xfc3b447df899a 0x58c59e47e18ffa 0x186e2e3861a8fc7 0x124c0ae85bf0939)) (q (w 0xa2452f892e8fcb 0x2f9a144c43b0122 0x1bdc07d47e79502 0x1af435382e08def) (w 0x14ac107858a9183 0x24be29d8996841f 0xbf41e5809707d5 0x144451549558b96)))))) (q (q (q (q (q (w 0x172c43c4987872a 0xbf425849978b8a 0x2b8a516c493143f 0x22ac1f28315078e) (w 0x297e39486b70e3e 0x2a061288b7f0f01 0x5ea548c869067d 0x25c1f4401b8036)) (q (w 0x262457486e09527 0x13644004ae18a22 0x173c5da84769627 0x172c17e83ea962f) (w 0xb7c2898498966f 0x31a5a5c5a10b22 0x107c5bd4b4d829a 0x2e9e1cb8b1696df))) (q (q (w 0x30425d7c41f14d5 0x16ec4c34bb18246 0x25de4bb86d4930f 0x209617e882510a9) (w 0x1e425dacc2d0171 0x1d3a5e4c751025e 0x2f265e481230252 0xe6c41c8aef0eb5)) (q (w 0xe5c41d4be7872a 0x1d9419f4bf78736 0x2a865508488985b 0x31860e881d90add) (w 0x27e2648c8f91405 0x281c30c49f98566 0x299e1768a66940f 0x100264ac5e30c25)))) (q (q (q (w 0x2641f44ccd8132 0xecc1d3833e999f 0x33a62d683dc99b3 0x33ce23a834508e1) (w 0x2a5a502c1531409 0x54c2a44a9782a6 0x60a980008a93 0x197a32ac1530ca9)) (q (w 0x54c32b465f82a6 0x19760a9865c8caf 0x15a348c1530d21 0x54c349405782a6) (w 0x1a3e0a9868e8d27 0x68232dc1530cb5 0x54c17f41a182a6 0x249e0a9892685ff))) (q (q (w 0x310a53ec15314f9 0x101422f415382a6 0x33d61c589269887 0x21922ccc5990b3d) (w 0x1a3436d459f89da 0x118a36dcbd70d1b 0x319c4ae4bd7880a 0x319e0538429079a)) (q (w 0x33e641f83970ed5 0x124c29e84bd0c35 0x1a3c341817a99f7 0x33fe1ca856e99fb) (w 0xcc2680c85b067d 0xe0c6144d038cbe 0x18c45fa8aeb080a 0x9fc59688f306c2))))) (q (q (q (q (w 0x1b8c2c88a629a0b 0x34161508d049a0f 0x3e607c810901f5 0xca2084ca5117e9) (w 0x1c0cc4a5186ae 0x2b640594d098336 0x17042e1887c9a17 0x16c405382429a1b)) (q (w 0x2bbc025806c9a1f 0x5cc2564d11805e 0x232c2a186129a27 0x5f44c14d158e3e) (w 0x18a24c1c2470dd2 0x72c02a4d178536 0x346e1768bec9a33 0xf7c68ec0050651))) (q (q (w 0x17246674d1f85da 0x348e15e85d49a43 0x349644082130ff1 0x181a693c4d109b2) (w 0x2232694c5070a1a 0x232c14782a115be 0x16e42e285cf0e3e 0xa8453d888c9a57)) (q (w 0x22246918885051e 0xaf615e82b51a52 0x12ec6938c0b10d1 0x22142858507057a) (w 0x9343fc42bd9a46 0x94450c87869817 0xad44ff4d23910a 0x349e01a8bc0856b)))) (q (q (q (w 0xcdc28482150b01 0x34922c0c5070676 0x22ea692c4c5099a 0x141c63e48bb8bba) (w 0x5bc2c04c7d8a16 0x2c5a2c0c7f918fa 0x11ec3d3841f025e 0x20440d58d2316d6)) (q (w 0x34b64428397049a 0x16d4444847b0c0d 0x340412688111a5a 0xcec19b81ab0a1a) (w 0x22142e18507067a 0x204413f86069a5f 0x14342da85b91112 0x5bc6974d318a0e))) (q (q (w 0x1fe42c084e71072 0xcf419d8215185a 0x2b344428d25066e 0xbac69688388b03) (w 0x340444484a50b6a 0x160432886470afe 0x30b43fc850b0a0e 0xcdc19e833b042a)) (q (w 0x2b344428d250b86 0x160663e88388aff 0x2822696c3cd1969 0x13240d681f517ce) (w 0x14f42e386431112 0x31f25f3c637111a 0x20425f3cbe709d6 0x2f9c442824d1a46)))))))) (q (q (q (q (q (q (q (w 0xcdc161816f1a02 0x22043fc833d0676 0x188a5f3c8690afe 0x2042691c5090a1a) (w 0x1fe4694827f049a 0x1c7c46586129a53 0x173c2ee853d0b86 0x348c4468d291112)) (q (w 0xaf444285c31a62 0x21a42bf88810992 0x249a2bfcbe70ff2 0x2f9c2ea4d298a32) (w 0x18dc311457f8afe 0x142415e862297cf 0x87466b4d2f8a1a 0x2044699c1ab1a63))) (q (q (w 0x1c8437780b902ba 0x1fe426185c30b9e 0x16dc31888890a22 0x142415e8be7110a) (w 0x18ec440857f0a1a 0xaf46994d2f9a5e 0x302e60588109a67 0x14444f04d339a66)) (q (w 0x222469ac64d1102 0x63269bcbef0baa 0x34dc442418d8052 0x223426181f51a66) (w 0x15fe2bf87f91a5e 0x3404288839b00b1 0x188c5fa863d1112 0xcec1088c2d03ea)))) (q (q (q (w 0x84c4408337067a 0x16dc69285c30afe 0x142415e8be7110a 0x13bc63e40598a1a) (w 0x1043604c7d9072 0x304441c86c189de 0x18a422c87c50252 0x2f2697c5090a1a)) (q (w 0x235c45c8d33810e 0x28c4778abb0486 0x34bc030862908be 0x22142da88690b86) (w 0x3404286850917ce 0xcec6168d230c7a 0x2fea030c337067a 0xe6c0308c290262))) (q (q (w 0xb1c31e8d01078a 0x30b42da8d230586 0xcdc19e833b0422 0x170c2bf82131102) (w 0xaf45f388851a4a 0x16602c850d0a12 0x142402c8bf51111 0x93c4084059857a)) (q (w 0x6ac286860708f6 0x11da030c8890a0e 0x1c6438b86e70516 0x1924680839b0262) (w 0x141c28681f50586 0xcf419d8211185a 0x84c440853d066e 0x18402c888d0afe))))) (q (q (q (q (w 0xb0469340619112 0x2224283850d0c0e 0xa2e03087870afe 0x1e1c14582c71a4d) (w 0x2212030c57f00c2 0x186444806117de 0x131c145c58110d1 0xc5215ec4bb097a)) (q (w 0xe6450442c385fa 0x11ee29e85c7098e 0x142c28683cd0b65 0x247c41c450b843a) (w 0x31f4434447b88f6 0x2ad438c85110732 0x16d42e787270e26 0x171c15e847b110a))) (q (q (w 0x18444688810a7a 0x8441098c2d00b2 0xcec19b81f50afe 0x104c4ac4059867a) (w 0xaf62ee85f280c3 0xf7a02cc05910e9 0x107c3d3808719e2 0x14442ee88b30826)) (q (w 0xcdc19e8a910b76 0x93444243378676 0x12417a80168733 0x15fe17a84aa88f7) (w 0x2f022c0c16f0165 0xf3445f45b38292 0x91a45cc4310e2f 0x6ec24d49598146)))) (q (q (q (w 0x132c14541b98372 0x76c493428b897e 0x28c053845e9523 0x289255ac33d0676) (w 0x2941fc4c2985fa 0x2efe1478bbe985b 0x30a20c9c19302fd 0x1c2a63ec8ab0dea)) (q (w 0x1504493470b8d26 0x348e2ee85f499e3 0x1b7c2cd86f5143d 0xe5426384751922) (w 0x1a12692c53d0b8e 0x1522697cc090cba 0xe544c04d37882a 0x107c0a187a69303))) (q (q (w 0x16ec24b88b3066e 0x177441c83950a22 0x2e40c184b2866f 0x1d143fc86ef0df2) (w 0xcdc3bc84f70e86 0x16ec2eb84bb1a6a 0x14f428885c70926 0x18dc446864d1102)) (q (w 0x20e41ca867e866f 0x177443a85d70976 0x1bc45cc44978a22 0x1cc439b87390dea) (w 0x329c3d34b998926 0x2e642f98413083e 0x212c24b84f70ff2 0x175c2dd84bb066e)))))) (q (q (q (q (q (w 0x14f428885c70bba 0x18dc446864d1102 0x168450f433790ea 0x1d1436686f91136) (w 0x324269ac5c70ef2 0x107c3d34d39824e 0x142e285884a9a77 0x21a269ecb891101)) (q (w 0x175c27684f7092e 0x193c42d8637111a 0x1c5224bc6431112 0xcec231813b014a) (w 0x20e469a884b067a 0x216c19b886909d6 0x18dc446853d0c9e 0x190c44488751a7a))) (q (q (w 0x34b42eb84bb0baa 0x13ac41c8d351096 0x12ec19d833710d2 0x2224327885b0bae) (w 0x18dc446853d0c86 0xcde69e85d510ea 0x92c4088a211a61 0x125c3fc83370f0e)) (q (w 0x6ae0d58d3d0baa 0xc5219bc39508d9 0x30224bc4990d62 0x259450146b1810e) (w 0x1be450f48698b8e 0x280c43487450b42 0x259617e853d0b8e 0x332a510c2dd14a5)))) (q (q (q (w 0x294e2de849302ba 0x26e6284850d1371 0x1fe40d582511109 0x9f469d8a6a9997) (w 0x34ee0d5888504c6 0x2bca69ec5470c25 0x34fe2388475082a 0x350604b809b0cbd)) (q (w 0x350e2f082650be9 0x351620a838d124d 0x15a2665cccb0f0d 0x26e26a3c56f036e) (w 0x107c4db49b98c62 0x352e02180769a93 0x2c8a6a6c29f05a1 0x332a286c5090a1a))) (q (q (w 0x93c408821d0e5a 0x1e1e0d588850f0e 0x23c4e74b23811a 0xc8c18f84ac9997) (w 0xc8e6938580863f 0x216e42d8787029a 0x1e1a693c3bd0b0d 0x166c2594d4f96fe)) (q (w 0x354e29e8a031aa3 0x346a6aac0290635 0xb2416886530c02 0x216c234878700b2) (w 0x264c3b24d578356 0x216c3c3811d0292 0x22226abc55d1aae 0x160a6acc5870c8e))))) (q (q (q (q (w 0x220441c84f50c8e 0x222443a8c1d1136 0x34ec49b4d5b9146 0x216c6a788891646) (w 0x287c41c4b23911a 0x280c29e8d570b36 0x1b9c38f88cb0dea 0x17142dc85cf0e52)) (q (w 0x2c8c4088875111a 0x277a69dc1ab110a 0x22246138839010e 0xb441648647051a) (w 0x1e1c02c81ad034e 0x9343fc8875111a 0x6ac4428b231022 0x3562444cd3b1102))) (q (q (w 0x11d43d383890f26 0x2204444811d0286 0x16428385091a76 0x1b9c39088af0f0e) (w 0x20442dc85cf0e52 0x216c44685c51646 0x356a3d3c1ab110a 0x232c3d3828f1a56)) (q (w 0x173c3fc871f1156 0x2c8c40885b9049a 0x171402c85070a12 0x141e44681ab110a) (w 0x34ca1ccc1ab0731 0xe643fc8509806a 0x4ec40882c9051a 0x26e422f8ab511fe)))) (q (q (q (w 0x6b40d3850d0542 0x1e1c02c833d0676 0x141c42d83e108d2 0x75c0ed84b280b3) (w 0x6b602c850a834f 0x75e3b2814918d1 0x302a146c30907ed 0xcf60d58885035a)) (q (w 0x75e3e28c7f03ad 0xa321ccc08b0f0d 0x1e1c62b833b1a1e 0xa3414f81d6851b) (w 0x216c1cc8c571072 0x212c39486e70f0e 0x21d20ebc33d00b2 0x173c0d588850b86))) (q (q (w 0x16e40eb81ab110a 0x6ac44281ad1022 0x1644258787014e 0x6b61c4832880b3) (w 0x21d20ebc1430d61 0x12ec0d588850516 0xe04186405980b2 0x17d20d5c32b00ea)) (q (w 0x176c309428b8a3a 0x15a443f428d8c16 0xcf60fa82ce8677 0x44a1cccb3910dd) (w 0xa04498450781a6 0xbe4198450b96ae 0x60e0c18ab08a1b 0x216042827d15cd))))))) (q (q (q (q (q (q (w 0x1ac613f864905a5 0x1ddc3c68d050f1d 0x2160a180848ecb 0x1e1e6a98ab31839) (w 0x90c14b829d035d 0x143c24f47a780b2 0x221a11cc60d0472 0x2c5224fc4ff057a)) (q (w 0xa7c16647c58bca 0x204659c87768ff3 0x20e62f282550c2d 0x12b2425c2a11381) (w 0x218242dc52309ce 0x21d6431880911e6 0x2062245c63d0915 0x922440c8991672))) (q (q (w 0x189c2d5855302fe 0xe1c31448858c4a 0xac444248898232 0xa8458848858146) (w 0x18c43248862911b 0x277e15086249373 0x2ad64308b3d1011 0x2b9e40486451025)) (q (w 0x279a58ac5a70949 0x26e43c78863029a 0x16414d49e79032 0x6be02c81ae8537) (w 0x2642151c0590545 0x1644ca499180b2 0x9e602c8278932b 0x27a24d4c0591351)))) (q (q (q (w 0x16451749e980b2 0x28fe02c8a3e945f 0x24e254ec0591539 0x164530493980b2) (w 0x296e02c8a5a94c3 0x9da564c0591591 0x164155427780b2 0x27ce02c89f28557)) (q (w 0xcfa374c0590dd1 0x164572433f80b2 0x29ce02c8a7295cb 0x24ca4fac05913e9) (w 0x164577493380b2 0x2c8e02c8b6695df 0x2d925abc05916f1 0x1642ba4b6580b2))) (q (q (w 0x296602c8a588aeb 0x1f425b3c0591709 0x16460747d180b2 0x2e1602c8bd896f3) (w 0x582518c0591461 0x164076416180b2 0x40e02c810281db 0x1f525ecc0591899)) (q (w 0x16456b47d580b2 0x302e02c8c5295af 0x336248ac0591229 0x16468b4c0f80b2) (w 0x314e02c8d10989b 0x260a084c0590211 0x18ec409405980b2 0x1dfc09f87709307))))) (q (q (q (q (w 0x9f449b48ed91da 0x5343cf4c698f5e 0x194454e4cd98286 0x2ba450d85fa9a0b) (w 0x34460a187ae9437 0x3532137c65b04dd 0x18ec42e4d178426 0x32c03c4d2b8c7a)) (q (w 0x1c844578a1a80f3 0x26a250dc5110b9e 0x81414d4d3b82fa 0x129a6a7c2cd05a6) (w 0x355e27481670a4e 0x12b26acc0950181 0x356e27481670a4e 0x24c26aec0190635))) (q (q (w 0x245416449318542 0x9d448a4d5f8546 0x4ec4948d4f1ac3 0xb42494c6310f6a) (w 0x9d46b1c29b122a 0x35963188d4f0506 0x3594487c13b121d 0x87c2f58cdc9acf)) (q (w 0x7f40de89151266 0x6f613f86b1122e 0xb4c16682971229 0x2b2448a8aca8d63) (w 0x312248bc6b104ea 0x124c24d4acb8566 0x98408380aa9893 0x41e02c81af0442)))) (q (q (q (w 0x12b200fc01f1811 0x2e2a66ec4e90a46 0xa046b14d6989ea 0x353e31e8d4f04e6) (w 0x249a6b1c05b00d9 0x5ac4ce4d6b966a 0x30262498c089adb 0x41a6a6cd611a99)) (q (w 0xa8416581fd040a 0x27041c1845e820f 0xa6c02c4d6f95d6 0x35c6277880a80b3) (w 0x35ce1db84f50b11 0xb2a03cc21b00f1 0x2c04121421b9592 0x6ba6bac099012a))) (q (q (w 0x20443c64d77852e 0x35e6287849a9023 0x81407a80d31abd 0x19240de4d5f8592) (w 0x4fc6a686b0837b 0x5f40c946b18c92 0x28c4ac82c9017a 0x8141514193853e)) (q (w 0x35da66fccdf05a6 0x112c19f4d77853a 0x19445184d7b8886 0xa8c4cc81ae9afb) (w 0x35fe2a2856a9333 0x2f5427485231629 0x360634186bc962b 0xc526c1c3a10ab5)))))) (q (q (q (q (q (w 0x2d9c1674d85868a 0x5ac5978866859f 0x23f455f4b2f82b6 0xabc56b48fd966e) (w 0x12b40cf80169b0f 0x362e4d5856e9b13 0x76c0ddc1bb04dd 0x87466389a884df)) (q (w 0x1bec3a48d529b1b 0x26ca6c7c6cf0da2 0xecc36249b382ce 0xef424743b3874e) (w 0x364e22586c49b23 0x1da26cac5550b0d 0x14f45194d9780ea 0x366629881ae9467))) (q (q (w 0xfba0dec14d0379 0x300c0634d9b85ee 0x5141644c038186 0xe5428884969b3b) (w 0x35fe5948d7e892f 0x272a0d9c1b30ad5 0x21f26cfc38d0602 0x49c5f54da18c6e)) (q (w 0x34a628b8d289b47 0x18a26d2c2850f2d 0x1044362845b0aae 0x2df41554da78b62) (w 0xa042a989948557 0x10d419f4b7d93d2 0xbf42324427884e 0x17241808c46886b)))) (q (q (q (w 0x5b417784ac9b53 0x164c4c54dab89de 0x22b645683149b5b 0x4366af810d01e9) (w 0x126a578c26315e1 0x277444d4d5f8456 0x166c1b949dd872a 0x4c41cd847686e7)) (q (w 0x7b60f682d09b5f 0x353a6d8c3ad0b15 0x27a41694d4f828e 0xe942ad4db38286) (w 0xc0c1808d029b6b 0x36e610889b49b6f 0x337e09d8d4d19bd 0x254414281fd1265))) (q (q (w 0x38607180e09a9b 0xb2a071c88d112d 0x36ee109852b1aee 0x41e48b85e7020d) (w 0xf926dec03f0339 0x14f417e886906e6 0x26ac23a43738b92 0x78449949ab8ad2)) (q (w 0xfa404a878683c3 0x172445586f51196 0x1a5e34b829a8f0f 0x15dc5914dbf8c4a) (w 0x188c1c18aea8aef 0x92c0594b238bce 0xb4413a8aee9b83 0x370e14f813d14e6))))) (q (q (q (q (w 0x3716120865919ad 0x287a6e3c1eb048d 0x7ac2ac4a1f8b96 0x372e295829a9b93) (w 0x86610c8ab90b31 0xfa22ccc13b0ff1 0xdc69947f9812a 0xbbc0ba84a89b9b)) (q (w 0x37460fe82ca9b9f 0x374e3f884d910a9 0x30026eac24d0165 0x24540cd4a9f953e) (w 0x2c4e58988709803 0x375e40584d90fd1 0x376640984df0fd1 0x376e3fa84df10ed))) (q (q (w 0x377637a88cb1aa5 0x377e09d80a31485 0x2a5e0748047152d 0x9026f0c29f0f91) (w 0x1f8c6bb4de39aee 0xb3e15182ce9bcb 0x21926f3c17d1a11 0x2d9a6f4c86b098a)) (q (w 0xb9c4be4deb96ee 0x37b629581ae92fb 0x302a53aca75035d 0x130c6244def8aa6) (w 0x17a4216860a9893 0x2fe05180be885b 0x31ca6f8c5591381 0x1c06380845308b6)))) (q (q (q (w 0x29d2639c5eb1b31 0x29d630585310546 0x109c2448a391af5 0x5045244427978a) (w 0x36661ac86d89af7 0x9e43048c730c19 0x37c65918df098e7 0x33c26cccd990c09)) (q (w 0x20c07a4cf18a7e 0x34661b28d189be7 0x27e23f2c4c30fc9 0x172464a49f988b6) (w 0x2d2e2698b4a992b 0xaf26fac5c11739 0xf2466742bd8b6a 0x28b62e58a2c9bef))) (q (q (w 0x22ea606c5b51819 0x16f44ec48bb8b8e 0x294e25e8a5293b3 0x275269ec5c71a79) (w 0x51c6be4df98b6e 0x307e31d8c1e9afb 0x275203cc07f00f1 0x172c63e407f8b76)) (q (w 0x31f627f8d2893ab 0x36ea694c2d71b6d 0x171c6c74db78c8e 0x36ee2e38ddc9b1f) (w 0x311a678c50119e1 0x171c6a94c478b96 0x142e153850a9aa7 0x173a4b2c4c712c9)))))))))) (q (q (q (q (q (q (w 0x131c1b94ddd8b72 0x41e318810686e7 0x2e62570c4d315c1 0x16ac6d34b998992) (w 0x43609b810c9b4f 0x15a5bec63b16f9 0x16dc50d40578242 0x29f62e48a7c9437)) (q (w 0x314a516c4c11459 0x4ec0c94c538292 0x142e31d850a8327 0x37726bac60f1ae9) (w 0x2646d14ddd8b82 0xace1598da69b47 0x29d25bec28516f9 0x134450d427984f2))) (q (q (w 0x138426788769437 0x18342f58dec94eb 0x13ac4384da78c12 0x5541694ded9082) (w 0x16ac12441558c0e 0x110e2218d929bf7 0x26661518aa71331 0x12aa2a7c70b0a9d)) (q (w 0x14c430385a705de 0xb3414b8d771272 0x16bc52b470b85a6 0x1ecc26c87be9273) (w 0x1fcc25f87f48f67 0x13343fd47df8fbe 0x133443e47f5898a 0x16bc1214a579002)))) (q (q (q (w 0x202c25f880c954f 0x243648688569b27 0xf926fec28f0c31 0x12fc3c14dff895e) (w 0x2c140d74e018f02 0x12fc41a427784ee 0x132c4324b0589ae 0x37a2582cb051066)) (q (w 0x13144064de98e6a 0x33541204e039026 0x17fc301827702fa 0xa1c10e816b095a) (w 0x131441a42879ada 0x17a436c45ff9076 0x38161e786c499ab 0x11d21d3c3a7090d))) (q (q (w 0xa8459144879b16 0xa14097876e9b17 0xa7c6e182cd0e9a 0xa145394e07823a) (w 0x48c094876f0e9a 0x381e08e8e070ee2 0x2714704c01107bd 0x110c2444e0b85ea)) (q (w 0x192447387c91472 0xee43b4444390be 0x10c4221848f024a 0x49608e885f0c92) (w 0xee62f386d7118d 0x218a221c36d1521 0x3ea36bc6450c5a 0x1d2548c049011e))))) (q (q (q (q (w 0x383602e811906ee 0x78616681e105a5 0x1b125b6c42916d9 0x2c362d485e9161a) (w 0x383e1098db70b15 0x100e1e485e30805 0xbfc1e48b4b0d79 0xdb43824b4b87d2)) (q (w 0x17241f3840105fe 0x384635482e28e0b 0x1ed2709c0951565 0x76c4514e15824e) (w 0x1724382840107d2 0x17a41e780d48e0b 0xb644bd40d58876 0x17244a4497b85ae))) (q (q (w 0x22ac46587049293 0x385e1bc833e8e0b 0x3866199833508bd 0x386e2148437067d) (w 0xbfa70ec3c907d1 0x2cea70fc657013e 0x2cee6798475160e 0xcfa710c64903c1)) (q (w 0x2a843b98e238762 0x5343228431091e 0x152e349854a8c8b 0x18342f5852b059d) (w 0xa842ba42cf8c12 0xb4c0f38ac89c4b 0xb046ca41e785a2 0x2eda713cac90c06)))) (q (q (q (w 0x148c17584e71982 0x38a621486d89983 0xf5a585cd8b1615 0x24ea715c429079e) (w 0x245c4468df10216 0x93c3c44e2d854e 0x2cb46e582ca9c5f 0x2b22718c2131b97)) (q (w 0x38c46f7c2831bde 0x2aa719cdd51c63 0x88c6854e3587c2 0x38e609d8b789c6f) (w 0xb3e21d8137059d 0x383a71dc5b10481 0x20d2707c4f50742 0x46271ec761072e))) (q (q (w 0x16c706811312c2 0x10a41508d6e92c3 0x11a41f08def11c6 0x6bc2298aca9bdf) (w 0x31741418275067e 0x10a419f4acb854e 0x317456588e31c1b 0x1c02565c2a70a52)) (q (w 0x2b2c40988f3086e 0x58e0b182328e03 0x23ce3b480271079 0x422565c0931671) (w 0x161a084c2830536 0x38fe1bb852b037e 0x330a720c52f067d 0x9041218177012a)))))) (q (w 0x39162d38a849c87 0x2c5262cc43b18b1 0x24bc5a34b1585ea 0x13f4406871b145a) (w 0x20546eb880b0fd2 0x92f900a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510701574),(1,936845490254913678),(13,1324083581899038729),(15,7261830582517546880698291272876055),(43,47522050972915565068371924547673440273),(44,140199276650646),(48,6241689621),(49,113260906021007),(60,130869245478019521155612691),(63,14020088513050473963612),(66,120958427046041),(68,12148088985),(87,7140220300586809537348531535421463),(88,129661131468293463519838233),(89,1376296),(92,107598678099293235598630948),(95,720663361822556296),(98,548888),(106,1139532766213562525),(107,905316444237144212),(112,86441627476100410050322454),(113,1139547060065779832),(118,140748159950993),(123,66497856896837421320347788),(124,67405731857672160349945996),(129,16980385937),(130,1148555909729329329),(131,9408979005957958082712),(132,140204713058493),(134,66497856815772078137598100),(146,76473708580975357479624729),(169,56826890406608876833274516420419928089),(170,633901773896658352167013810336),(171,122607224676495),(172,9445872500153832145056),(176,1153061707239014572),(177,846776247694762153),(183,1843241),(189,1324083581899038726),(193,7261394825205866787613916289900581),(198,1072087508785890128507431059473),(201,846769649349763220),(207,138554573168781),(208,1769972931565568044),(211,108203214755541699262930991),(212,1135011022027219100),(213,4706048929255560774994062174462088),(214,905332389907071057),(215,12483674284),(217,111225344864161882049978405),(218,139103322128580),(220,107598678058756990325727277),(221,32947139568993738032529436),(222,1139534412930949273),(235,10537345174),(240,1153060607593250976),(243,1153060604640288928),(246,1153018273375453327),(251,314473646569925403548160745513),(257,72845455265533977341075596),(263,77380587593332631719485585),(268,210017862017075),(269,1153060605579886766),(271,125906632220841),(284,484604630923275869447128457227154668429380),(300,1270082716897075218),(302,119859452485787),(311,274855635860932423614562992156),(315,9445872497403442348204),(316,76473782494107422701117597),(323,9335097462317819273385),(324,140754468380829),(325,114852565098911131977089069),(326,945862663279975253389777748078),(333,17114325164),(337,12819202207),(340,139654620700759),(341,9445881516150320627871),(342,8781442908838572581009),(345,5172628533689108663350128387793016),(346,12819275953),(350,14020097521899533074524),(353,99135754595085519656919108),(359,9445872508948784079005),(365,17114120342),(368,178125984563269),(369,178127595208773),(372,1044949476518207624),(381,108203214796074095909396553),(383,119998505701170952607907862),(386,12027664488512367419431),(396,140204713017569),(398,6493997095854940471432),(399,8707894637619850805385),(401,15100805273),(408,15053020595190753755202),(411,1585329197751697481),(413,111230030337156604477898832),(414,1153025970829262897),(415,14631420108),(439,8377581055865997461109547511439430),(440,1153054008510218409),(441,4685981958110806949961),(460,1026920230775914596),(462,2271892346101135253292025345753104),(467,8302034753246746378385),(473,9150598490336890331256),(476,1153061709319733421),(499,188022327394326),(502,1148557009375502556),(512,14094852773213029195798),(513,15495837029652341907482),(516,1585320401322631193),(519,193524851810396),(520,9408830389920510238877),(531,9445872500153563480223),(534,1139540462795194525),(538,108203546837467422882717769),(545,2251609936497299083896645445173292),(560,1144037465621446814),(562,13208440776058035019846),(565,1148555360644874430),(572,2089209),(573,8449347462419459481736),(579,34156213156237183216386080),(581,9408852908468268695711),(586,1868003),(587,20771540473459218784380794667799199812),(591,14020660472952130461788),(592,77380587633865579531305157),(626,1139547611097506012),(643,57430876234641815261855886),(644,761196308493181078),(645,1148550411030093981),(646,1010191111911895880212456988738),(653,107599010100150317097787465),(656,118211594543257),(660,1153061709319905485),(665,8449626711987856973988),(666,1080994217999302828),(667,1135039063399170220),(668,1135037413527748780),(676,314470321470415540720478142508),(677,277332120402588641210264829996),(678,13503584177088541343790),(679,311994441502579288907440308268),(684,131957436039342),(685,139654017433774),(698,140204713058494),(699,140203907686577),(703,129757741858980),(704,1843368),(715,4612231011163079073852),(716,140750106124441),(719,1121524411662123108),(722,126035018231867610875183154),(729,10268844168),(748,16712081640),(767,1080973869852729416),(780,210015244632126),(781,38387453524891685070815270),(789,17114833145),(791,815249399357816980),(793,17114800369),(794,1616858794599284840),(799,114861087508177387602190381),(800,16980582625),(802,139104395993241),(805,136905372795105),(810,216058464190470),(811,218257487446022),(812,140750106255527),(813,1751958533056086060),(814,222655533957126),(815,224854557212678),(816,137454121795771),(817,15385147574505182036028),(818,3547445),(819,124826092412252981700476978),(820,3252489),(821,3547409),(822,14352044320389790793794),(823,3350807),(825,3547417),(827,2892061),(828,3547421),(829,3383583),(830,3547423),(831,38387896287284599928447056),(833,3252519),(835,3350823),(836,1761461),(837,14499618272979467206722),(838,12876304794493026664514),(839,1783483730447679532),(840,1819512527466643500),(841,1842030525603495980),(843,140204712960191),(844,7674606730970861240456),(845,3350841),(846,76171477301769266433228960),(850,4464634540025174368278),(851,3252549),(853,14942340130748496445506),(856,139103321792671),(857,3449161),(858,3481929),(859,3514697),(860,13208413752811003355174),(861,15385134047211947704346),(862,14610298737421724516418),(863,15827855904980976943130),(864,1031438677367398553),(865,1085493419378811016),(866,1117012568181407864),(867,1148557009375576286),(868,125906229469332),(870,3449175),(872,3514711),(874,14020088513050473963580),(875,1157564208629399648),(876,77380587633869427754893516),(877,2515281262251981717995589676318748),(878,9445872508401713160340),(883,3514721),(884,140199679328406),(887,3416421),(888,3449189),(889,3481957),(890,3383655),(891,594282856124500891624589729940),(892,3449191),(893,3481959),(896,9445881522743162044468),(898,1022576859977026959049560178710),(899,14094073925),(901,9445872502352586965152),(904,1153061704151982240),(905,3481969),(906,10738671766),(907,1802455),(908,111225640025578959729721392),(909,900818887359651892),(910,1080962875139153972),(913,140202833797273),(914,139103322128532),(918,12148162729),(919,12148048025),(921,13023964333070359429180),(922,131949516365925),(927,14765670469),(928,9298185900393027739715),(931,1616862093402579047),(937,140750240481341),(938,35666890761363059642728470),(940,1860051523129196614),(946,684616420914790424),(953,2072795),(954,37783285731457754636484630),(956,1720444885033402455),(963,124826276857169123924959314),(969,14020097521897922011165),(970,124825649627337670324174870),(979,11946786966),(984,110512261300377),(985,8412471989218493407262),(994,1720444884563222559),(999,37783433336941040001228877),(1000,140203907260576),(1001,9445777897071450554528),(1002,140202833322137),(1003,37783396506509884636545092),(1004,38388006990260990189674525),(1005,37783396443450693156044832),(1006,42373645531031202444530924789579612198),(1007,125355600846953),(1008,9150490359409638965264),(1009,139100369035433),(1010,13134545706772720951337),(1011,109962438058089),(1013,16845881494),(1018,1080956277666685031),(1020,1540314093608165458),(1032,684628515542695960),(1042,310374739470241607276848575133075726999590),(1052,1720444884563238971),(1061,140754603188462),(1069,9335137994714801275044),(1076,38387896287281850008354886),(1082,8265132206217455468596),(1088,1143995677669294132),(1090,77380661380303426315083929),(1092,631424986090556572836222460054),(1094,17114833118),(1101,1540287703248683081),(1102,1540287703248683087),(1103,12752167062),(1104,1720444885033467966),(1105,210015244410942),(1106,1148541614803255456),(1107,2353039321721917269672125079879748),(1108,1148536116574019782),(1109,3383639),(1110,12654934852911363571780),(1111,3416445),(1112,3121505),(1113,37783433390988083753353296),(1114,37783433390988083753353248),(1115,4612235513113774497824),(1116,16980386007),(1117,14093884498193834369086),(1118,1153061708313116883),(1119,1802450),(1120,32039854985043498058162242),(1121,66498963579883554308522124),(1122,1153060608667254932),(1123,1153061709319864540),(1124,16980582632),(1125,3383679),(1126,3137917),(1127,38388006981251043833659452),(1128,14094508180),(1129,14094508213),(1130,2535603292889062664220725840937040),(1131,119858781192347),(1132,1540278906014392345),(1133,141303955292256),(1134,87421443293320),(1135,108203214782563847118823494),(1136,3137913),(1137,140204712886460),(1138,120960373399705),(1139,1116981226327769118),(1140,141303955308668),(1141,2271904730338006202848682145497134),(1142,88517128732696),(1143,9408555634605287456910),(1144,1148557008301686972),(1145,9150485859658302169097),(1146,2892119),(1147,38387896309803697107075104),(1148,210562986934304),(1149,141295700902008),(1150,31133566489237843035340822),(1151,140199880548505),(1152,8596867351469420511256),(1153,8707894651363880632489),(1154,35666890761360860284239904),(1155,1153060609606779061),(1156,123709152665801),(1157,1153061709319864508),(1158,1026943868463816800),(1159,88520953937948),(1160,57429843203460139597349006),(1161,84122639171612),(1162,12483698857),(1163,140754468282528),(1164,9445818456959310438560),(1165,900804048113434676),(1166,1153054008510062752),(1167,16711753897),(1168,1116976830227611700),(1169,1143998427991883828),(1170,1080948033208582196),(1171,262470492037476332793191841836),(1172,77078355863674758847954974),(1173,14765711508),(1174,17114218646),(1175,32704756805981866500538254559278469825622777954329),(1176,1153061708514443436),(1177,9445872497403912134830),(1178,139102315061396),(1179,12617949332),(1180,140752723501216),(1181,104465350074518),(1182,810736453881167924),(1183,963858841211764822),(1184,3449209),(1185,1720444884563484734),(1186,14161330326),(1187,1153045213624926301),(1188,14094852773211485487126),(1189,99516339658888),(1190,703187724824897537175839735820),(1191,1085478022457639048),(1192,1153060604640207001),(1193,13909975503810734030908),(1194,12618036865012607426579),(1195,12986944727638283100177),(1196,104464746012825),(1197,15369650324),(1198,14899929238),(1199,87971467567240),(1200,345764107516461582118808967110381446242440),(1201,1044961022799585444),(1202,4686022496006085206089),(1203,2892105),(1204,257520848017045989606123896840),(1205,31435650338658765257310216),(1206,1153061709319880926),(1207,76171182140357687318487176),(1208,309521886338924839761984585760),(1209,99517749108884),(1210,11990861078954968186946),(1211,63145550647122476797166260155119534116),(1212,12148048020),(1213,188025011888195),(1214,9335097462319832735945),(1215,1589840495638396990),(1216,1932106369059225673),(1217,1157565304047271988),(1218,1715924790516776992),(1219,309519165702428384634585186336),(1220,12987016787981905764384),(1221,37783433390982036103594016),(1222,188572754477088),(1223,140204578291884),(1224,140749300818077),(1225,1585329197751205905),(1226,633901471333153050184327233708),(1227,16643973207),(1228,67101729389236637372956817),(1229,114852565098911131373248581),(1230,12617949348),(1231,125908847091913),(1232,34155733401264832295206920),(1233,125906699329709),(1234,99136086640987943144570948),(1235,14020088509751603462227),(1236,12685058222),(1237,34156213174255431157678112),(1238,12617949362),(1239,14093623317),(1240,900799097895395409),(1241,9335097462319832473769),(1242,103365905481887),(1243,1585320401322614809),(1244,141304223744096),(1245,188026622500934),(1246,855787295105867921),(1247,38386973855493775927328800),(1248,1153061709319880894),(1249,1855551772463177753),(1250,127558718603428),(1251,1148555359906676895),(1252,7674638256168252850185),(1253,3579060207452397240342),(1254,7379409246058533036055),(1255,15369732244),(1256,720660062952030231),(1257,4612235510911798075421),(1258,15237479035876024066086),(1259,14020520860264573075564),(1260,14020088513050473570349),(1261,1585320401323008073),(1262,34155954870292205582041161),(1263,140754603163870),(1264,38388006967749042185756720),(1265,1153025970023899281),(1266,14430011540),(1267,76776124264632270153220120),(1268,12685000861),(1269,2040033),(1270,1540287703248609302),(1271,108203214782563847118676038),(1272,309520072839514945129158246432),(1273,1153025970359500945),(1274,1153061704957165713),(1275,99136086640974748803276808),(1276,9408771818932743168154),(1277,14094213268),(1278,15975024496765919461384),(1279,1540277),(1280,11946737823),(1281,1720444884832100455),(1282,2150128559605231334346751075393563),(1283,38387564232378273640202288),(1284,314474553264290115619553673264),(1285,3137895),(1286,77380107968956423587758224),(1287,3121509),(1288,13171538285660035973180),(1289,16711983305),(1290,14430027926),(1291,1148550407943086233),(1292,12617949337),(1293,448179029088864419654016999516),(1294,15369412761),(1295,108202919607636519910301769),(1296,9932873797),(1297,15369412786),(1298,7261949424761318277198634476421158),(1299,16712081577),(1300,99517748904073),(1301,309520072655047512638869700640),(1302,13208364209366677250121),(1303,140749300826269),(1304,140753662902429),(1305,886403456061535570322036416582),(1306,1482921),(1307,9445746396615486808224),(1308,9445872500153832251552),(1309,703177750965524787600768081940),(1310,13245334269154263154750),(1311,1153054008375771295),(1312,9445818456958974943392),(1313,140749233717398),(1314,11879645351),(1315,104465551466664),(1316,110511657296025),(1317,9445818456959444811983),(1318,11945697303),(1319,14094073993),(1320,8154384229017440518280),(1321,107599010140683813456879657),(1322,103366241173657),(1323,1144006672785547369),(1324,140749636362385),(1325,140750106124433),(1326,17114521759),(1327,7647013158928574542913939639443526),(1328,140753663131808),(1329,1896081971496255592),(1330,14899929241),(1331,114362699792529),(1332,125356406153333),(1333,4686036011203080978492),(1334,15200585535083281694728),(1335,1724945185656176744),(1336,4464634540574930255894),(1337,140750106132625),(1338,131948442361897),(1339,1153060608667295932),(1340,17114218662),(1341,572025880273813566),(1342,562167573939998182885985502073618254250028),(1343,66497856896837421320347796),(1344,9335079421525996896297),(1345,9445881514498905718956),(1346,9445872513900143747260),(1347,8855401035659521876039),(1348,12148015257),(1349,115461875736729),(1350,124806717800596),(1351,118210654806169),(1352,990895282853224593),(1353,12618104419007621963795),(1354,125908847050953),(1355,3166850113202627106908418604445470220431294481),(1356,99135754491495030840434705),(1357,140750106132543),(1358,140753663074464),(1359,1080989266169765993),(1360,1153045214430617760),(1361,9372026932528314458153),(1362,886400735498763035596462563366),(1363,15235268758),(1364,77380661420846269798432936),(1365,1153061709118161007),(1366,16040476847),(1367,12148138134),(1368,108203214782563847118823462),(1369,10066845735),(1370,1008896484806754356),(1371,1148555358832672879),(1372,11946737727),(1373,11141374102),(1374,37783396443450690538561565),(1375,13208332683068834390054),(1376,12617998517),(1377,17114243222),(1378,9298239956233342033961),(1379,8855337954475728314409),(1380,16980091054),(1381,2072757),(1382,16712081637),(1383,633901773896658357116427010258),(1384,76168968035611853554434100),(1385,1153061708312854694),(1386,10671538215),(1387,9445872513898734149806),(1388,136351522684969),(1389,136349642825769),(1390,12618036865012607475737),(1391,1720444885033214014),(1392,309519165702428384634584989728),(1393,120960373129285),(1394,140754468380832),(1395,9482765963555997745204),(1396,126035128867289459990429732),(1397,1153061709319749822),(1398,1153060607593250997),(1399,12483698833),(1400,96767761178685),(1401,123314603042287727034376258),(1402,111225344864159682825683021),(1403,38388006990260992203014176),(1404,11946680470),(1405,14429864095),(1406,14429888671),(1407,1117010917235556382),(1408,12818825246),(1409,77078171589914098054824056),(1410,125357748330601),(1411,1585320401255530525),(1412,1148536116574019785),(1413,9445881522749135356024),(1414,9335183041156771029112),(1415,7674750854956036890769),(1416,140204712902846),(1417,9371972902526926135401),(1418,9445872508951536042153),(1419,299617157098853710880593018912),(1420,3137817),(1421,14130485201232680140822),(1422,107599010140684363347304516),(1423,76170738873498934113280067),(1424,14020097521898996146236),(1425,1153061709319626942),(1426,14020088509750529458235),(1427,14020088509750529450013),(1428,14093884496544902029359),(1429,1720444884563140655),(1430,140204713017532),(1431,107601076428255733926944872),(1432,140203907596469),(1433,14020088509750529368109),(1434,108203214755541699464142895),(1435,12618036865013211799574),(1436,16980025492),(1437,980554900497293898014364270621),(1438,16980025508),(1439,140754602655920),(1440,210015244697707),(1441,141295700902000),(1442,120960709066900),(1443,99135754491495030974652441),(1444,99135754568056224505602065),(1445,484618917385840316845448538649183665012758),(1446,123705326993544),(1447,9445881514501254799550),(1448,9298167939327006572692),(1449,125906229469337),(1450,9445881522748665594029),(1451,77380587633869974691815598),(1452,981902380337037398),(1453,140750106263727),(1454,140750106263711),(1455,31435650392705809278074888),(1456,31435650338658765123092488),(1457,7674750854955969781905),(1458,140203907596460),(1459,16174760113),(1460,16846127300),(1461,1482909),(1462,1139547059999326328),(1463,38388006981253790800543773),(1464,140750106263615),(1465,140749300031549),(1466,9150670547930928717944),(1467,9445872508951535780027),(1468,16980517024),(1469,38388006981253792948256800),(1470,77077913376036608451936413),(1471,16980025497),(1472,111225787599528250737033264),(1473,8855446076609772716231),(1474,17114833056),(1475,38387896309796549945704480),(1476,2040049),(1477,77380144848956865694474416),(1478,279807698175895011507852148768),(1479,279807093712985204193264795680),(1480,14430052533),(1481,14020088509751603462235),(1482,9445881521099331322062),(1483,235851754471456),(1484,7727890247903576009709022910128169),(1485,38388006967746292936835104),(1486,1720444885033468014),(1487,9445881521099398168751),(1488,9445881522745243041965),(1489,140204444623017),(1490,108203214755541699263078479),(1491,2454463750953809599533817541165073),(1492,14462814868921438027822),(1493,8818588620008420090052),(1494,104465551450281),(1495,38388007003775639711350813),(1496,299617157098894243275963883549),(1497,1076482371162357960),(1498,2535588436701712375976671587041316),(1499,125908175888532),(1500,37783433390988083752837145),(1501,16712081609),(1502,1585320400047513617),(1503,11140587543),(1504,10738671752),(1505,13490192537),(1506,9445746389468392456351),(1507,2576175539736601708340871393149008),(1508,711654512695975969),(1509,7674566192526900969608),(1510,110513066606745),(1511,92919471251609),(1512,15101141145),(1513,13872496543863466156105),(1514,9445872513900143747292),(1515,9371954918371362455710),(1516,1153024871183392913),(1517,14363009223),(1518,1876149),(1519,99516540985481),(1520,1540298700445376534),(1521,15100747912),(1522,77380144830940816776732848),(1523,1148555360645005502),(1524,15101255833),(1525,35666890761360860283928598),(1526,14765555865),(1527,2072825),(1528,12986944727638283100185),(1529,14765670553),(1530,140204713033918),(1531,1080973868241920017),(1532,37783396443450690538569757),(1533,36574359997418665878880288),(1534,5571461709593850863698),(1535,14094508185),(1536,1044937379474096264),(1537,378854387294697971536112574546),(1538,93092785762510957579747364),(1539,4686035998005518393373),(1540,7261830582517546880699940540317702),(1541,1153061709319880876),(1542,13872514559911377379401),(1543,123709689569425),(1544,36574359997423613681147936),(1545,87971199090833),(1546,111225344855152483302244369),(1547,14966915271),(1548,118211594485910),(1549,36574286156395326886043728),(1550,1720444884228038718),(1551,140203907162272),(1552,13023964332520402362460),(1553,77380661380308926490812592),(1554,66800936591185455515697174),(1555,4686036011203013828681),(1556,886468435639809360009598935078),(1557,720662262310944913),(1558,999917328065093785),(1559,1157529020231205017),(1560,120960373268628),(1561,37178822821650989804945430),(1562,2535593389368158004291826824249366),(1563,14765596820),(1564,42540427899121530436320076342999105568),(1565,17114833053),(1566,140754468700341),(1567,108314513285268),(1568,17114800360),(1569,8265145769249180598430),(1570,131949516365897),(1571,33249297426094277419122710),(1572,107598678076772488547999780),(1573,1585329197751197713),(1574,1148555359906676908),(1575,292183169117068167445876023318),(1576,14765596829),(1577,837764648715559054),(1578,1031427680908943508),(1579,905316444102901908),(1580,140754468946077),(1581,125908847050900),(1582,9445881516149314142367),(1583,1139548160517439645),(1584,13577312602188096593959),(1585,9445746397715132317841),(1586,118211594543254),(1587,76776124606958076622520473),(1588,1144013821087563804),(1589,6235715653377287422097),(1590,14094540948),(1591,108207678930658481849253958),(1592,115759001155155279460712518),(1593,9445872502353861918877),(1594,96768366002325),(1595,1139547607070408852),(1596,14899929286),(1597,9335137996365948010660),(1598,309519165997544756919495245870),(1599,1585320400047562769),(1600,139102650998985),(1601,1585329197751148561),(1602,139102315061401),(1603,139102650605721),(1604,193528878866529),(1605,1139534415682830489),(1606,9445818463007429755049),(1607,125908846977172),(1608,38387896287281850679427104),(1609,16108085391),(1610,1720444884026613847),(1611,1139548159779504309),(1612,1153061706366836926),(1613,1153060608667254995),(1614,1044952774784614536),(1615,140754468610253),(1616,140754334113952),(1617,7379206592873072615491),(1618,4685968444012920029216),(1619,120960708747417),(1620,1031441975902281881),(1621,9445818463007429746864),(1622,1085493418707771593),(1623,77380144848956864486310063),(1624,8228180212511533465736),(1625,15369650329),(1626,999917328870785224),(1627,120960708944025),(1628,122060489285782),(1629,10268885128),(1630,13490135190),(1631,14430052505),(1632,1139543212245459092),(1633,3800484190580187119638),(1634,279805884528888644087987830792),(1635,11946811561),(1636,17114833134),(1637,15369732253),(1638,115465033918161135172050969),(1639,12618104419007622012953),(1640,16980025522),(1641,11745435798),(1642,77380587588826833874542796),(1643,104465551442088),(1644,88520954478620),(1645,116010624778388),(1646,9335137994714465509540),(1647,1153060604170461337),(1648,125908511432852),(1649,99135939067026007887781958),(1650,16711983273),(1651,1720444885033427047),(1652,124809335308436),(1653,5645374791625588056116),(1654,92919471218836),(1655,1031445275041407124),(1656,279808000370424893023302664236),(1657,193520556679200),(1658,17614238560735380151456110419145769004),(1659,1044931882184417416),(1660,9298059812248247607377),(1661,4685981958111746310182),(1662,32038674249289998237229062),(1663,111225344864159682557190192),(1664,1008926177124515936),(1665,32039854985043497655091206),(1666,132506252124320),(1667,1589837196834963539),(1668,127555161366694),(1669,136351522816152),(1670,17046642807),(1671,118211661512857),(1672,1144002826306830364),(1673,1062977070777794733),(1674,13909417055807807037519),(1675,1153054007100702879),(1676,130302598054029),(1677,14765596825),(1678,936859236700815509),(1679,120960239345862),(1680,12618144951404268347417),(1681,14020097521899197530172),(1682,38387564200849228427763744),(1683,77380144857966263972266129),(1684,32040334654438657617354770),(1685,141304357847136),(1686,122060220776648),(1687,59485346393230877836646692311019962374),(1688,104465752768680),(1689,720662262310944904),(1690,38388006954236044213149769),(1691,21104030009139818081447655068085469228),(1692,314473646385412920765866827801),(1693,103915996913831),(1694,1720444884832018511),(1695,1010265462141191375150966652960),(1696,1842020080779730967),(1697,14020088509751603191861),(1698,170159960956085300133604519592278347857964),(1699,13577312605488242360365),(1700,1585335794820947993),(1701,7674638256168252801037),(1702,9445872497402636902553),(1703,140202833420445),(1704,108203399286036679835312166),(1705,115465624213973144286584870),(1706,99135754491495030974652433),(1707,1085493419445690537),(1708,87971199090711),(1709,1085493417432424617),(1710,99135754491495030974504967),(1711,881448370804924729788666912789),(1712,139100905939113),(1713,53199193144132843315757192),(1714,140204712468640),(1715,9408978981216596508700),(1716,77380144848953015792959657),(1717,32702415023542671729334191421990178057594792714284),(1718,125906699329705),(1719,633902378470176560832933511326),(1720,8597088060841141239860),(1721,77380144857960215047700649),(1722,1148515767353024535),(1723,1564844),(1724,107603142224867673034735652),(1725,110511455936657),(1726,16175079581),(1727,7748791630851748451635522859499567),(1728,10884056434532395089986),(1729,9372031488360315429038),(1730,99135754550044025355288644),(1731,9445881522749269835967),(1732,623994323909329218578687361160),(1733,140754603188431),(1734,12685058217),(1735,12655038453846815596582),(1736,9445818456959310102673),(1737,1026919679208005684),(1738,77380144848943670346776751),(1739,614081130122143145027645145104),(1740,77380587633869427754893521),(1741,12618469227620205215766),(1742,855787295105851537),(1743,34155954870289456265691158),(1744,141303955308646),(1745,35666890761360860283920409),(1746,1139514621653581852),(1747,9445872508950931800238),(1748,314470019275912684101796749334),(1749,129757741654185),(1750,37783322710517593846284320),(1751,12987016787981905371153),(1752,77380144848956864352297136),(1753,1153018273308319897),(1754,9372031488361389236398),(1755,1139543212782223529),(1756,846769649416921233),(1757,15237582624166152822822),(1758,8560194570494699405457),(1759,9445881522749269909726),(1760,11274723353),(1761,140754468200593),(1762,1153025970829410472),(1763,131404391637142),(1764,131957436039335),(1765,9445881522748665594032),(1766,905311496569036950),(1767,1044961022799585461),(1768,1153025970829385897),(1769,8412724196295184293984),(1770,11275280437),(1772,8855247895680609230900),(1773,1080956277666685030),(1774,1693423287000694837),(1775,140749233709209),(1776,136352260620318),(1777,11946786982),(1778,139101040189609),(1779,127555161415849),(1780,131956697145449),(1781,9445872508951535780017),(1782,9372067513853228646472),(1783,77380661434357066532397143),(1784,9445881522748598501550),(1785,8117414157133615939737),(1786,1720444885033492590),(1787,12618104421206980812825),(1788,114852565098913881561800796),(1789,138001461330070),(1790,210019539738734),(1791,103367511508609479803068498),(1792,1026904286045216792),(1793,1080962874736451636),(1794,1117008719890710648),(1795,9445872460014408704024),(1796,14765555877),(1797,127558718603484),(1798,139103053660364),(1799,77380587593318887354499241),(1800,213311967297605),(1801,4228177943),(1802,6641539488606366998553),(1803,131406270963916),(1804,1008928926440464542),(1805,16980353230),(1806,1540295949854367766),(1807,983027758703992443763981279250),(1808,1139534415548350624),(1809,1085491219885859022),(1810,17114833137),(1811,633901773564531379452406898849),(1812,77380587633869427754885324),(1813,16980336836),(1814,9445881522748598329503),(1815,1080947481573720117),(1816,1153061709319905449),(1817,9445881522748665045045),(1818,86871620378711),(1819,136350717378613),(1820,139104395452569),(1821,14161526950),(1822,900799097157197905),(1823,633901773564607948892409405613),(1824,1139541013222342862),(1825,7010564445374929100873),(1826,9445872508951536099516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x375e4048dd510bd 0xf72723c3830b0d 0x3652724c4ab0022 0x365613a8ac916ce) (w 0x15446058e3f12d9 0x38fe128877e9817 0x9fc54285ab14aa 0x9fc57182389c97)) (q (w 0x92211cc9070b52 0xfa404a817d1aee 0x124c24c86ed1156 0x143c16e8857121a) (w 0x23141ef85b1078e 0x21542db85c507b2 0x2b246d348c58346 0x2b8c04588c495c7))) (q (q (w 0x369e127877e918b 0x30f442f8809118a 0x7cc1bd8e26918b 0x245c0be8d7706e2) (w 0x34042aa81a30426 0x2afa0f9c4370852 0x22ac37a83e7149a 0x1c1c18a4a4d85fa)) (q (w 0x293652686af05fa 0x161c29d8a3d1459 0x22c2e28a4d0712 0x16ac2ed8e0f1062) (w 0x36dc30388570b52 0x372c4318371051e 0x21540f98ac90426 0x10dc2148d01121a)))) (q (q (q (w 0x28f61538c5c83e7 0x293621484371a01 0x32bc5644c5d962a 0xa945a74caf8426) (w 0x372e1d88586969f 0x35dc713c0ab1275 0x2b8c726c1a30d62 0x17c46ea88749c9f)) (q (w 0x337c6d34e5190be 0xcd414d8e511ade 0x17c436c88750772 0x217c43185e707c2) (w 0x93c5f9877e9ca3 0x231c2978d01079e 0x218c2f88a4d10ea 0x2fce6c5886290eb))) (q (q (w 0xcfa680c14d1149 0x10c46458e538882 0x1b7218cc3190a5e 0x5345504e558116) (w 0x2d3e2ab8b4e9caf 0x10c468083191b31 0x2ac02c43198bce 0x10c41dc86b100b3)) (q (w 0x31142ff4d0187c2 0xc6618c8d008bff 0x8ca622ca351031 0x9fc483816b0b56) (w 0x23c45a78ac88467 0xe7c24248f18862 0x2d3e54a8e05120f 0x9fc0b1853514ed))))) (q (q (q (q (w 0x29de21886d90b56 0x38aa702c6450f05 0x6d2250c5e90942 0x10c417a8e411936) (w 0x20ec2648834836b 0x8045644a7594ea 0x1c063808dee9937 0x2de2167c285059d)) (q (w 0x32245724def8292 0x396604682391913 0x1e0a11cc0930471 0x1dda72dc7a3025a) (w 0x1d5c10a8def125e 0x396272ec7b518fe 0x48c3b74e598dce 0x104c72fc4710812))) (q (q (w 0x398e56588049cc3 0x9443b88e610471 0x398c72e82891cb2 0x1bd439086ef0b9a) (w 0x1c7c39486e70d6e 0x16dc05984d90b9e 0x1d5a144c5c51baa 0x1ddc4978bbd042a)) (q (w 0x474572492f9c72 0x322411c4ae588e2 0x1c8437785cd125e 0x1ca437386b70dea) (w 0x2cc26c85cf0e3e 0xa242e28dd50b6e 0x38fa11ccdd51cc6 0x1fc4404828996fe)))) (q (q (q (w 0x11da11ccdd50472 0x1fca497c391083a 0x375411c880b1502 0x1c062ae87008473) (w 0x346a72cc11d16f1 0x39862388e5d8826 0x104c7308c3d1a15 0x1ca43738e5908e2)) (q (w 0x16dc05984d90b9e 0x8e611c85c50b9a 0x1fcc6ea8a811015 0x2dfc40442398472) (w 0x1fc41288dd50efe 0x6ba11cc2390fe7 0x37ac59e8b5b02e2 0xcfa0b8c27f16ee))) (q (q (w 0xbd47244a819b2a 0x148c5ea85a70b52 0x1c6c01489689bd7 0x4743ab84cd100a) (w 0x2de46f7880d0742 0x9fc1c48d0b067e 0x375429185cd1502 0x5c440c4a818166)) (q (w 0x11c4147897e82e3 0x2de45b3811d0596 0x2ddc48585db02e2 0x148c2e28a81150a) (w 0x37ac21b84290826 0x341c48241719baa 0x8e24bfc5c508e2 0x392c6eb417182e2)))))) (q (q (q (q (q (w 0x5c43f882390b9a 0x8e609e807282e3 0x2b2414d85570c4d 0x2bbc4f145578506) (w 0x1b9c3da8c4b0eae 0x2b243948d771bbe 0x204c2e782750506 0x2a7c2e68a691a16)) (q (w 0x5c42e2827f1baa 0x375457688189503 0x179c0aa4b7791c6 0x296c3e64155823a) (w 0x1ebc1cd81230eda 0x11c423681551126 0x29a42e787290dce 0x10dc21d84130b8a))) (q (q (w 0xe620aaca9f16ee 0x9442db8765011a 0x322252dc2230b9e 0x55452d87290dce) (w 0x2a7c2e285f116ee 0x375438e41558166 0x173c38f88cb0c26 0x176c2e28a9f14d2)) (q (w 0x2a040aa8aed0c12 0x29f4409461382e2 0x126c24c815d0686 0x29f21a1c8cb1146) (w 0x6c41a1886b0726 0x166c303850f0a6a 0x185c4a188a30bb6 0x232c5a088ab12f6)))) (q (q (q (w 0x11c4236811d1536 0x1c7c39486ef0dce 0x171453485cf0e42 0xe6404687808687) (w 0xe662e782510b6e 0x250e3b7812f0e99 0xe6439486e715c9 0x184c20984370686)) (q (w 0x2cc54f85c50be2 0x5560b88a8102aa 0xb5e16b82d907c9 0x38aa16cc27f1b49) (w 0x14bc6c5833f05ea 0x248c4404343918e 0x9443b283430733 0x55405985f11baa))) (q (q (w 0x155e2ab833e8687 0x155c19f83831095 0x375412887650732 0x2cc1a18429086e) (w 0x4ec6b743438be2 0x9443b28697059a 0x182421483e10be2 0xd0c0598dd50bce)) (q (w 0xe643b2434382aa 0x2cc2f88dd504a2 0x95c14a43438686 0x278a12bcc1d1406) (w 0x1c74243455783fe 0x184e3ab839b03f2 0x37646bb8ac90aae 0x17346ea8d0b1026))))) (q (q (q (q (w 0x220613f82830166 0x4bc56485570ead 0x375468582d91aee 0x1734141827f1102) (w 0x1e1a2abc1710686 0x1fe2440ca030b3a 0x16741b947f9878e 0x1b9c4c9437392ca)) (q (w 0x204c5bf878892cb 0x296e692880c92f7 0x201438581490c25 0x9444bd84df14b6) (w 0x24c408461396fe 0x944309870b9a16 0x17342f88dd50166 0x155c1a1815502e2))) (q (q (w 0x166421d8bc882ab 0x5c608e81e114e6 0x381a1a1cb690c11 0x554059825102e2) (w 0x10020aac7f30aae 0x14f4232878707c6 0x5c646586f51156 0x1bdc62f85a91909)) (q (w 0xa1421d80870286 0xbfc04e8e1e87c7 0x108e346842285ff 0x1eba2abcb7f1019) (w 0x237a2ccc63107c6 0x222a309c53f0602 0x18c4445468d9682 0x1e1e2d684aa8def)))) (q (q (q (w 0xbf42d0801f07cd 0x228c44d47f39136 0x296e1e38c5a9147 0x29f6234864702a9) (w 0x29f440983730aad 0x11a40aa86310732 0x155a540c5f11baa 0x25042e7858f1406)) (q (w 0x171436f86e31196 0x398408e8bc28aaf 0xe6454088050aae 0x29f42f888130c62) (w 0x2dfc23481551baa 0x9442e685f10e16 0x25ea0aacdd50166 0x94453e815509be))) (q (q (w 0x38ca0aacdd50166 0x48c3e643998c8e 0x105c57944df8f5e 0x32522abc47508e2) (w 0x2b24164470b8a7a 0x29f6149861892f7 0x2372540c11d122d 0x25844bd48dd8146)) (q (w 0xa7c4b0c2110076 0x1f1c3b3897b8146 0x11a43d48123025e 0x5c43e04a9b823a) (w 0x25843b04a9f8f7e 0xa7c55d81771b76 0x48c0978a9f0146 0x474307846907c2))))))) (q (q (q (q (q (q (w 0x2260448818953f 0xf243418d3d0d79 0x22ac44d87f30b3a 0x1fce4658b410dea) (w 0x20ea55dcd1b0f71 0x1fe40614ae59a36 0x31aa576c04107b2 0x2da63ad87b90146)) (q (w 0xbe45a54aed95da 0x2dde3238c8c9697 0x353262dcd651125 0x17c43d48b430876) (w 0xa1408685089687 0x1f1c21d810d810e 0x317e3238a808a13 0x2a6e08e8b851535))) (q (q (w 0x224635c3731019 0xe4452f40899252 0x21dc38f82fd0fe6 0x24a65a1843b010e) (w 0x1ebc5a1c3730f45 0xb22644cb85190b 0x844646c04f1aee 0x341e08e81290ec2)) (q (w 0x2dda0c9c1930f81 0x1e6a6a6c4e90a46 0x43655d810d1a36 0x11b43cd83890d81) (w 0xcfa55dc4130876 0x1b041d78e2b0746 0x35be3cd874f05d6 0x2f404a8a5b07d1)))) (q (q (q (w 0x1d6c01d81490116 0xe243608d4d17ee 0x2bb60458aec94b7 0x1b043dc897b0eb5) (w 0x2bb4209846d0712 0xf84091812f170a 0x1d6a4bdc11d08d2 0xa1464780fb0092)) (q (w 0x4340948d6f010e 0x43608e897b1576 0x1ed4409864719bd 0x28d4534497b946a) (w 0x1db43f98e3c9577 0x3140c08e251bde 0x2bb61cb830f015a 0x2bb443f82ff0d79))) (q (q (w 0xe2c45580ad018a 0x2aec2e7871f082e 0x1ea26a6c5c502aa 0x173c38f8aed07c6) (w 0x35be2e281551576 0xa7c051863112c1 0x1d9c3e38cdf0292 0xe5c23483e115da)) (q (w 0x11c46798d6f1a9a 0x1c7c39486e708ea 0x171455d85cf1822 0xf8c3cb4aed82aa) (w 0x317c0aa4cdf946a 0x2d0c2cc4d4d95da 0x48c1f187a91502 0x16660aa8aed1a9a))))) (q (q (q (q (w 0x2a063e683730f81 0x5dc4b089d50ec1 0xf8414f80a312b2 0x2a044accb8508d2) (w 0xf8454d8961970a 0x2aec2e7871f023a 0x35342cc85c502aa 0x2a06576812f01ba)) (q (w 0x359c1f18c851535 0xf842cc8d4d1502 0x2c522cccaed02aa 0x2ddc2c183791c36) (w 0x148c27486470426 0x2bb62cc81551503 0x52462d87f310ed 0x1b9c6798c7f0ece))) (q (q (w 0x16e42e7871f0e52 0x3140c085c51026 0x1c6c3ac4b43815a 0x16442dc84750dbe) (w 0x28d45a18c11072a 0x2bb418781550b8a 0x22ac46588a28eb3 0x204c49286c89147)) (q (w 0x11d41cb89588d93 0x1ca43e386e70276 0x17142e78c110e3e 0xf9451a871a924b) (w 0xe5423a86df1156 0x24942c885b90d92 0xc3c0aa85c515da 0x2a42364c7590b32)))) (q (q (q (w 0x31543cb87570876 0x48c094891305b2 0x31ac40c4759823a 0x1d64044897a924b) (w 0xf844948a9a8113 0x48c05680c50302 0x1b243ac85b90b9e 0x2bb42e281550b32)) (q (w 0xa1468380fa9253 0x10ec0438a5f05fa 0x173c49483951912 0x171409187590b72) (w 0x1664364811d02aa 0x317c2848a9a8eb3 0x4bc4b04509823a 0xbf40c94929823a))) (q (q (w 0x3224043828514be 0xe5423684131252 0x1c7c39486e70a12 0x17141f085b90b9e) (w 0x1d64364811d02aa 0x64c5a980888327 0x2262cc86c902aa 0x22fa0c9ca351009)) (q (w 0x5f414e82470ff2 0x20d2284c64715c6 0x5246b2884102e2 0xe6c68d88330eb6) (w 0x2240aa850915ca 0x104c23a871f1156 0x173c39486e708e2 0x337a0b8c5c50b72)))))) (q (q (q (q (q (w 0x14244078ae50aae 0x104c05680c5146a 0x1ca445586e708e2 0x171455d85cf0e3e) (w 0x604129869b0112 0x25fa129c0ad02aa 0x13bc19682f71cba 0x64c020825305d6)) (q (w 0x5c4129c08902aa 0x11d4238841314b6 0x1c7c39488ab0dce 0x171412985b90b9e) (w 0x1e6a0b8c08902aa 0xf8c54d8841153e 0x4741f08c5f1aca 0x142608e87b084a7))) (q (q (w 0x22ac12986e70219 0x16e42e7871f0e52 0x2240b885090326 0x21ca044c1550b8a) (w 0xcea086c501145a 0x2ea20b8c4ff0a02 0x28b455f868b03b2 0xb8c18a410d821a)) (q (w 0x94e17e887c8327 0x16203ec07d0cbd 0x1d941cc8e2d0506 0x17c43078631020e) (w 0x2b8a02cc15507c2 0x191c10984f51bce 0xb8e4408788820f 0x104c3f9877b020e)))) (q (q (q (w 0x232c373847119e6 0x377438f87290f06 0x1643c780c50b8a 0xcee04481550302) (w 0x554284ca350eed 0x2de417145998112 0x1c7c08e87831196 0x1e3c2cc8ddd0676)) (q (w 0xcaa02cc08900b2 0x173a171c4ef05d6 0x93c02c433b8b6e 0x38b47138df08b33) (w 0xf8431882a11c62 0x2012044c08902aa 0x33cc20987f3020e 0x1c7c39486e708e2))) (q (q (w 0x17145408a690b9e 0x41e40181550302 0xb8a34dc8cb1101 0x29a401f886905ee) (w 0xe243ab858f0b22 0x1c7c23a89930b9e 0x3494402869b0dbe 0x166440c81071026)) (q (w 0x2260aa85c50112 0x22604485991019 0x9fc6f2864706e1 0x22451a8154820f) (w 0x166627789628113 0xb62364c69b0e3d 0x36e43ab42d9849e 0x55416c824f0f6a))))) (q (q (q (q (w 0x4c4093812d023a 0x16656580590112 0x22631883990e01 0x129216cc24f1c05) (w 0x25221aac35906aa 0x1b7c1ccc8ab1196 0x13143c44701851e 0x2f6c19647598f06)) (q (w 0x1b0617580410d82 0x12ec6f485ff0eb2 0x383c2ad85828fe7 0x2240be8ac91b6e) (w 0x1044a782130c8e 0x55402c84bb160a 0x2c5421b83c08113 0x2ddc6f7858306f2))) (q (q (w 0x1fe629182130c8e 0x11a41f080890d82 0x22602c84bb02aa 0x3804083824f1b25) (w 0x226044805902aa 0x160c3b98c9f1c2d 0x148c109864716ee 0x37fc64a48698976)) (q (w 0x21a404448818792 0x2012044c05902aa 0x1dea434c80d0996 0xb62494c7830996) (w 0x17fc3f982eb050e 0x12ec0aa83e11bd2 0x202202cc08900b2 0xa2402c87f1049a)))) (q (q (q (w 0xf0a044c0590fe2 0x395c2478c9f0206 0x2220aac431029a 0xf3c20840898b02) (w 0x1ed409f8426850f 0xa2640c871d199a 0x231216cc9230f1d 0x1642e6864703e6)) (q (w 0xb0429a890a83e7 0x359421b8d09040a 0x5dc4dc88631ca2 0x1c7c37a8abf086a) (w 0x173427c88310b9e 0x16dc48680890b8a 0x104602c885d10aa 0x16c456482b71759))) (q (q (w 0x34640e28016884f 0x16a421386070a6a 0x1041f182ed07b6 0x10dc04589170292) (w 0x1dfc47687b08a6b 0x1a44181865c8f63 0xa4c1f781b100f2 0x363c0d786ff0522)) (q (w 0x5dc0be8ab119f6 0x16c41e3824104c2 0x25415f82ed07b6 0x216406b80c3018e) (w 0x14f40208a351012 0x18042fe87b10116 0x104468d85351372 0x7cc42e83e30f3e)))))))) (q (q (q (q (q (q (q (w 0x171448688550efe 0x1e6062808900b2 0x2b8c06bc3e11c99 0x22432286470862) (w 0x192472a41f380f2 0x22fc213834284c3 0x10c41f1c9170026 0xd0a208c6490dba)) (q (w 0xd0e53b827f05ca 0x22403c81f30821 0x7ce127880880f3 0x16403c8089020e) (w 0x2b8c05680d68823 0x1044218808900f2 0x362c52640d78c8e 0x11944dc88631ca2))) (q (q (w 0xbf42e7871f0dea 0x215442e88310b6e 0x104602c85c50b9a 0x28d440284351025) (w 0x1c7c37a824f188a 0x34042e285b70b9e 0x109e05684110c92 0x21ac419837310e1)) (q (w 0x10443248d01084e 0x28d40f94411815a 0x7ce03c808900b2 0xd0e32484310685) (w 0x22ac465824f0511 0xd0c53485cf0e3e 0x10440f986491a02 0x1e405680890b8a)))) (q (q (q (w 0xcfa03cc0d71bd2 0xf9a06bc3a1075a 0x2a4a0f9c09b0606 0x255469742898796) (w 0xc0c3ca434385fa 0x10c458a44118136 0x31746578b2c884f 0x148c274842710c6)) (q (w 0x2fcc43a44358dae 0xc6229ac0591372 0x3584168431991e2 0xc643c7814d1c42) (w 0x26e421a85350862 0x1a5c431453580b2 0x1f4c25186048bfb 0x2b242f484a11c56))) (q (q (w 0x395c6458e2108ce 0xc643c786b1029a 0x26e429a85fd0862 0x1e402c843507c2) (w 0x13a43fc44358112 0x12841b9885c8943 0x1dfc65480591062 0x1e4044805907c2)) (q (w 0x191c21344a1886a 0x19240a689168947 0x1b242e745358112 0x14d43c485fd8b8a) (w 0x128425184350b72 0x1dfa21ac08900f2 0x132c25188310d82 0x279a29ac4bb0fe6))))) (q (q (q (q (w 0x1644dc831905b2 0x6f440946b18946 0xdcc0de88048d83 0x14d421a86b10d82) (w 0x32a425084a300b2 0x6f61f0808900f2 0x1662119c6490465 0x1422250ca950b5a)) (q (w 0xf8429a8435037a 0x6f603c808900b2 0x93c404816b1569 0x128221ac0590be2) (w 0x8cc40c44a182da 0x26e425184310632 0x6f4127843500b2 0x204a18cc08900f2))) (q (q (w 0x128c218823306e6 0x2012251c24f086a 0xc6425182330942 0x6f421a8431049e) (w 0x55203cc08900f2 0x381413086491952 0x16442b808907c2 0x6ba0aac0790f06)) (q (w 0x17ac0b1891516b6 0x203413f8c970b56 0x10c40448649049e 0x55403c805910ae) (w 0x1e610889bc80b3 0x2e5a044cb4b07cd 0x1bd41a141558826 0x9436f81bd9156)))) (q (q (q (w 0xbf42e5896b08ea 0x98632d86948467 0x304a18cc913018d 0x156209cc1390116) (w 0xe540b8434386fe 0x11e4441417190fe 0x1286127880e886b 0x362c12385751b91)) (q (w 0x222c37b82a117ea 0x94439687f68947 0x222c21a84a1043a 0x29c25144358f0a) (w 0x14260eb87a48947 0xa8444f880f13a6 0x141453284590f86 0x1c8c42c8887014e))) (q (q (w 0x107c65387a48a6b 0x128c29a45758826 0x10d6424888b086a 0x170439888cb1681) (w 0x127c20f85088947 0x221c2da80a70946 0x127c5f48858893f 0x128e4d98866893f)) (q (w 0x24ec43981af0d72 0x1be42e78dd50976 0x16e434687451282 0x2a9c407822102ee) (w 0x140444f8243048e 0x127c2e080a70c1e 0x104009832c8a13 0x132c3fb883718ae)))))) (q (q (q (q (q (w 0x12cc17b84bb099a 0x29c28185010972 0x12fc2518d768973 0x16e42e78dd50976) (w 0x9142d7821d101e 0x21cc05384b902ee 0x18543a289410df2 0x14042828509051e)) (q (w 0x91a24fc49f0b82 0x32f418444a39bfa 0x16c41fa83f706fa 0x21ca1fac0a70486) (w 0x140428184bb0c36 0xfd414781770bae 0x2fa42ba885887eb 0x128c3a188af0be6))) (q (q (w 0x91410e880f0b7a 0x13fc5f7888707ea 0xfd605385010a0a 0xfd61fa849f1105) (w 0xcfa24fc37518f1 0x63c16544a3884a 0x9fc3248241031f 0x203c10e8de5167a)) (q (w 0x16043208883049e 0x1426597899c8973 0x219c28484bf10e5 0x98c25085811ada) (w 0x1d0c37788af0bea 0x27ac44185b51bea 0x141427f84b9110e 0x10d41fa87850a02)))) (q (q (q (w 0x2dbc44344a19092 0x98c13e827f0f4a 0x2bf43e18127135a 0x17e225cc849043a) (w 0x221c20f8b9d119a 0x13fc13e827f0f4a 0x27fc13185010a0a 0x2d0225cc4b90b1a)) (q (w 0x130455885099416 0x91443981770b8e 0x12e43c242458a02 0x93c3c244b990b2) (w 0xfd425084b9101e 0x203a29ac4351092 0x339443345759b82 0x16c41fb4245848a))) (q (q (w 0x3242122c0a9048a 0x13cc43f8873072a 0x1f0c09385d70a0a 0x9164418575048a) (w 0x139401589a110fd 0x171c43944e58fee 0x139420988f70aeb 0xbdc280850519ca)) (q (w 0x1636209871689cb 0x139444385bd116a 0x1396407850509fe 0x171c2608c711681) (w 0x219c43985030a02 0x139617b883709ca 0x2bbc1c083750005 0x2a457c82210612))))) (q (q (q (q (w 0x49c09887c30ec6 0x20dc12284e5023a 0x176443f42459106 0x142446f84650976) (w 0x284c43385c70a02 0x22fa272c87305ee 0x2d043a188af13ae 0xf342de850509fe)) (q (w 0x14161bb8d1c8a07 0xbb4715833f07b6 0x221c1e683f31902 0x9142ba84e50a06) (w 0x12e440785351106 0xfd43c284a110b2 0x262a122c849086a 0x4b420f83f584d6))) (q (q (w 0xe9e22583a6886b 0x112e5d285a107c9 0x1832250c6511a2d 0x213a25cc52b0506) (w 0x277a272c77d049e 0x192472744418882 0xdcc43c45038862 0x109c29ac88f0a13)) (q (w 0x109e2c080590c92 0x2d3c1cf837d1a3d 0x15d619984310c92 0x225c2ba84271079) (w 0x1dcc32481b51b16 0x1b720dac0590c82 0x19242c0850307c6 0x6d60da83e10862)))) (q (q (q (w 0x241a1f1c30707e5 0x6d42724427888a 0x6d60da88070c82 0x1f8c6f28dd104ed) (w 0x160432481b504fe 0x161a0dac8b90862 0x11141f1427786fe 0x213c26c884487c7)) (q (w 0x2a8419f45038fde 0x1dcc3248a390862 0x119a2bac1b5029a 0x2b246ef8a43014e) (w 0x2a8424783c302b2 0x2e143b986490912 0x40c3228575029a 0xc22081c431036a))) (q (q (w 0x1114631415986ea 0x17e42c785fa8787 0xa1e215828688cf 0x126a161c4c70585) (w 0x1d1437786f90306 0x339c29e89e10e86 0x60e28885bb0926 0xf7c1ed84070879)) (q (w 0x1d5c01e8804880f 0x15d62d88c6c807b 0x27122ecc12f17f1 0x2bd22fcc175151a) (w 0x193451845fb8726 0x8845b346158286 0x19061cb896a8c37 0x15a2322c9d50dbd))))))) (q (q (q (q (q (q (w 0x27a4166464999e2 0x1a361e4889a8cb7 0xcfa250c13f0941 0x201a34ac455089e) (w 0xf4c60146b180b2 0x272a360c3c70826 0x3612364c2fd072a 0x159c0c946d78696)) (q (w 0x305c1fb45678a22 0xfde1e680a714ca 0x16a42a8830907f5 0x28da36ec6250c4e) (w 0x130c0c146f7885e 0x22ec5df87948dff 0x37d2391c8cb0a7a 0x9840fd47b194de))) (q (q (w 0x1b8c2c78a6283f7 0x9862e0847111ee 0xc1625983050961 0x1222258c4151725) (w 0x189a2c7c43f084a 0x111c184837f0542 0x2a44cc47d38c7a 0xc4618884988fc7)) (q (w 0x8d224cc2fb124d 0x26723f9c21d1352 0x8746c68241031e 0x1fde6c68d6c831f) (w 0x1fae15087eb13bd 0x189c16881050599 0x9b46bf8926820b 0x1fe6210841904ce)))) (q (q (q (w 0x21d62c9859d07d5 0x32ca443c3af0655 0x1fe436a48b98b5a 0x14442ee82bd1a2a) (w 0x1c7c4658721115e 0x21023fcc7270e26 0x2546ea8c5704a6 0x274c2ce8c4f120a)) (q (w 0x107c2e682a90f9a 0x173a129c11d0276 0x30bc2ea44d989b2 0x231640c8a19045e) (w 0x6f601285cb0379 0x2002476c1691031 0x7a412048f182de 0x101c199845d022e))) (q (q (w 0xae4162827d04ba 0x172c6d187cd1352 0xf3c209860110a6 0xf6c1ef83c7079a) (w 0x23c400a88630f1e 0x175443e8231045e 0x106c23b422f912e 0x8bc4ff42318722)) (q (w 0x225c40c88c511da 0x97600a8e08845f 0xae603b837b00d9 0x7fc4f44601828a) (w 0x23c66e0878e918b 0x1444375818d1bd9 0xe6c5c7817708e6 0xafc4498aa30482))))) (q (q (q (q (w 0x17543b684bb0c9a 0x16c408e81490bae 0x9741ed80c70826 0x218c0458007002a) (w 0x56c5f7889913d6 0x114465c418d9002 0x242e1ab83c4920f 0x63644b818d11e1)) (q (w 0x11da0cac1950bad 0x9742098b3711ea 0xf3408e809510a6 0x27ec06380c3078e) (w 0x224c42083950116 0x21f42eb84f309ee 0x225c4f58863032a 0xe2c4e54195831a))) (q (q (w 0x23d609b89b491e3 0x175a489c5b107b5 0x244a48bc2410322 0x2c0448b80150022) (w 0x244e44b818d01fa 0xf3400a801107b5 0x244e489822e922f 0x49c04c86c910f9)) (q (w 0x245c42949238f1e 0x224c48f88411246 0x1754327864d10c6 0x6540c688970f9a) (w 0x6ba0c6c22f1226 0xcfa0cac7a70442 0x8be21c842b0c02 0x10e43d3c42b067d)))) (q (q (q (w 0x248e21784a29227 0x2a3c3c7494984ba 0x375440c494f84a2 0x6344008015129e) (w 0x118c202825c929f 0x31944a487150276 0x118e1e68a65014e 0x118c3c7824f11d9)) (q (w 0x2002231c18d129e 0x634128824f11da 0x16d420f8ba691db 0x33b41298d109293) (w 0x218c02c88990022 0x33b24a7ca351032 0x6344a7814d0022 0x23b43c7846310a6))) (q (q (w 0x25560918470929f 0x4bc4a44959883e 0x23b4060878e9293 0x63412682d892c3) (w 0xb664a7880111da 0x2c4c20f8597189d 0x287463487cd04c6 0x375440c80a3126e)) (q (w 0x1e3c2e28961012a 0x16444c894f11da 0xb642318853031a 0x5d4438496190c6) (w 0x2064371894109b2 0x1ebc20f825308e2 0xb644b0811d0286 0x22642da85c510c6)))))) (q (q (q (q (q (w 0x634231885300b2 0x253c40088ed0f1e 0x6620bac94f0b02 0x2eec420418d8426) (w 0xb6646d85d484a7 0x109445f446388d2 0x14b46d8480187a2 0xccc19c843c8a5b)) (q (w 0x23b6183833e91b7 0x10141bb8357067d 0x7c60f88064929f 0x188a4b0cc79100d) (w 0x10bc19f497b941a 0x52e0a58d9092ff 0x6ba4ccc30d14a1 0x178c50149a183de))) (q (q (w 0x205a2f1c6ad0d16 0x2a43da46ad97de 0xe9471149b392ba 0x1224247843f074b) (w 0x26d4520897e936b 0x2b424bfc9b5084a 0x26824dac3e10d62 0x96c2c585890392)) (q (w 0xedc43489b484b7 0xb44169828f04b6 0x16044f588150426 0x268653788ba84b7) (w 0x205c2da880d0b8e 0x28224dac3e10d62 0x26e61c482d103ea 0x1d0c45789470bed)))) (q (q (q (w 0xb344dc82631bea 0x1c7470189b5051e 0x20342e3825b1026 0x1ac440b85b50bba) (w 0x96e4f5881507c2 0x20344098e030bf9 0xf8435888170b6a 0x98c5b880e0928f)) (q (w 0x19f445785f50be6 0x14ec6fa874b0e86 0x84c6b48d730a1e 0x2643528805128e) (w 0x4fc3bb87970f6a 0x160412d814d028e 0x205c2da85dd101a 0x27ac40a83e10d62))) (q (q (w 0x12dc0bb872281c3 0x26d64658ce684b7 0x20540708651128d 0x109c19f40e193d6) (w 0x8846e244278862 0x237a15dc2bb0582 0x1cdc37a86f10622 0x19fa188c4930e62)) (q (w 0x13b4406880b0a22 0x1ab42ee85d70976 0x20245138813072a 0x2062218c81513d6) (w 0x205421888df88f2 0x11bc4b38a988863 0x204c23c8924928f 0x15fa492c5d50c9a))))) (q (q (q (q (w 0x1be42598491122e 0x202c3a2850f030e 0x60c501867f1412 0x1774406871d0b8e) (w 0x204c1ca84e10d5a 0x20643f48925100e 0x20242ea864d08f2 0x61e40a843113d6)) (q (w 0x204c3f485c70305 0x2eec48f880d0976 0x284c40586ad0bae 0x237c40a8187100a) (w 0x1ccc2364183902a 0x10c630d82ca830f 0x12460a187111b65 0x27a2182c5e30609))) (q (q (w 0x264409b8a3f0402 0x28bc4628a728aff 0x1c461d68be48bc7 0x672399c0390659) (w 0xc840b68dab0af6 0xcba190c2eb0e66 0xc8617583210072 0x203470184cd0fd2)) (q (w 0x15ee6c984bb10d2 0x2022399c0110955 0x2a41fd48c58b02 0x7c61c381f091bf) (w 0x16621c3cc2d0f69 0x27f4395459982da 0x127c3584925804e 0x31e24b3ce1b129e)))) (q (q (q (w 0x10941d249b99706 0x1e5c1d187a6937b 0x2c5c6d7812d0eae 0x1ddc1ab84130712) (w 0x173c39486e7197e 0x205c2da857b1026 0x271640685c312ce 0x2714404839f0945)) (q (w 0x4c458b44a386ae 0xeec1db87571012 0xe2465f87770946 0x259c40b85b50826) (w 0x128e40685c30af6 0x1e5c3ab83a90f4d 0x2c5c1ab812d0262 0x16d42bd880d0b86))) (q (q (w 0x104c1c48967102e 0x2940ac83f88f4f 0x253c3cb81230f6a 0xea419f842b0946) (w 0x20342e18b1706ae 0x259c40b85b50af6 0x1e9c3bb84130712 0x4a41ba8386938b)) (q (w 0x1ddc4e287570782 0xe242348b170f4e 0x16d41ab894f0826 0x170c2bd8967102e) (w 0x25fa1c3c4a3101a 0xe1c404847f0902 0xf0645e88a8870f 0x98c2b7828f0679))))))))) (q (q (q (q (q (q (q (q (w 0x2064535871d1176 0xcfc0ac83790782 0xe2423f8481084a 0x15ec1ab894f0826) (w 0x1c9c389871f1196 0x20141c38813181a 0x205c40685c30946 0xd5c4a789b912ce)) (q (w 0x306a19ec4a3070e 0xe1e40b85b50826 0x11fc2128c99067d 0xe2415083871012) (w 0xcf4403896706ae 0x280c409433d8af6 0x1b9c2368809137a 0x173c38f87291196))) (q (q (w 0x170c19e88190bba 0x205c2da857b101a 0x60c209838912ce 0xe1e1cd8956867b) (w 0xf062288457067d 0x17c4356857b1029 0x1ac419e899e88a3 0x11fe2f886ad102a)) (q (w 0x2054240c5c31019 0x2c8a251c5f10d5a 0x16c00147a78d2e 0x36fa454c1ff027a) (w 0xbac68e48bd8c62 0x2054358830719c2 0x11fe23f85f10d5a 0x1ac44a7ce1b133d)))) (q (q (q (w 0x11fc2f886ad102a 0x255e093847488ff 0x8f62d8823d07f5 0x1ab440a83cd0d61) (w 0x320435849678be2 0x26e62f886ad102a 0x29605283c107f1 0x1b9c23884131a3d)) (q (w 0xddc19d83c18e52 0x11fc405845107e6 0x170447681031012 0x1ac419f8b091032) (w 0x17c4356881512ce 0x1ed4076875687f3 0x4b409381310f2e 0x3b61fc81031012))) (q (q (w 0x1ed40918c870f2d 0xfe40768777014a 0x1ab440a86b111da 0x29608188090be2) (w 0x11fc05285e91c51 0x20543588c810aba 0xca2052c5f10d5a 0x386c45f40ed85da)) (q (w 0x124c2fd830506ce 0x232c389880d0e3a 0xcec38f87270dea 0x29431888190b82) (w 0x1ac41f0880f1006 0x11fc4058451061e 0x40c40489670aba 0x2962f886ad102a))))) (q (q (q (q (w 0x1ac41e6801307ad 0x24ac2f886ad102a 0x17c435688150d62 0x1ac418383059c36) (w 0xfe62f886ad102a 0x2b9c3b989b9084d 0x20543588809014a 0x1ac2213c5f10d5a)) (q (w 0x17c4356881507e6 0xf042e7492b87f2 0x11fc5348451024e 0x29440983a107f2) (w 0x20642e084570f6a 0xc14358892b08aa 0x109c2f886ad102a 0x2942908776814b))) (q (q (w 0x17c435688150d62 0x115436340a5860a 0xf3405243058aa2 0x17c435688150d62) (w 0xf063168528814b 0x37d21fcc1350fc5 0x22bc46585f304de 0x29ac390871f04aa)) (q (w 0x17042ee85cf14f6 0x17144a4881684df 0x1222213c8070d62 0x2d52228c48d067a) (w 0x11fe3238b650212 0x2b8a290c6571675 0x34a440645298c8e 0x1b9c67983e7101e)))) (q (q (q (w 0x1c7c39483cb1156 0x60c2e285cf14e2 0x1ab604c8d7d1012 0x1b1e0b680390339) (w 0x12ec6c983211c05 0x173468588690fc7 0x1ca44b288129257 0x16d43ba85cf0d5a)) (q (w 0x1ac42e28099102e 0x19446934965900e 0x22c5274967842a 0x31a4dec3cd1373) (w 0x18f422849c58286 0x1da4f3c44713af 0x282e0a489fd842a 0x283605389bd1975))) (q (q (w 0x2ec23b9c773067d 0x17340c14a2d8b82 0x173c4ad8a68946f 0x27f251cc57b079a) (w 0x1d5c004800f081e 0x2012007c2dd1692 0x3c40949fd85da 0x3e40585dd00fe)) (q (w 0x205c21d89b70f2d 0xcf417a89fd001e 0x1c84457857b0826 0x28e439486e70d6e) (w 0x170450687771012 0xf341ec8a37102a 0x26de096826e801f 0x3e1e6800f07b5)))))) (q (q (q (q (q (w 0x2d9a4adc3cd12b5 0x25fc2c382130576 0x2e7429d871d0ca2 0x22bc46582bd0a1e) (w 0x15ec2e787210e3e 0x1c9440b85b50b82 0xcf41e68a37102a 0xf341ec800f0826)) (q (w 0x173c5cb8728801f 0x205c3cb85b5025a 0x10bc21b84391012 0x15ec50687770826) (w 0xaee51b88150b82 0x1ca437389b708e1 0x1c962e085b50b9e 0x2e740ed88390529))) (q (q (w 0x1aac35185dd0c2e 0x27f60478796936f 0x1a6215dc2bb0e2d 0x107c3924699829e) (w 0x29a466e871c9473 0x98437189410b9e 0x441eb84130812 0xf3405487b50026)) (q (w 0x4b4685800f0b82 0x20542bd8a39102e 0x203c5068777146e 0x4c63287728027) (w 0xf344078a39102e 0x28dc40a82bb0af6 0x3c4fe8a0d0eee 0x10fc222833e8027)))) (q (q (q (w 0x10fe04a895c84c3 0x1a642e789250ead 0x141ba88050b6a 0xfcc1f188170016) (w 0x47c21f8d0b036a 0x20542bd8777079a 0xcfc4d98a0d00f6 0x3c51b88150b82)) (q (w 0xaec009880904c2 0x27f400988091002 0x2acc6a9400b801e 0x27a4164400f983a) (w 0x3e410189e88027 0x3e609e808f00a2 0x3da0dac5b51a45 0x3de0ff8aef13d2))) (q (q (w 0x116407d828107f1 0x7fe047800b1032 0x80e00589e71031 0x202409381ff0f69) (w 0x28343bb811d0406 0x1d5c09687970092 0x47410188090262 0x30420ffca0d0eee)) (q (w 0x2c8c2278e4114d2 0xa0c409829b15d6 0x201425186050212 0x2942f388e30c62) (w 0x2c40c841f102e 0x1e5c20981ff0306 0xcfc2f68b948407 0xdd40ac83ab076e))))) (q (q (q (q (w 0x111c31e8c79090a 0xf620acc00b1032 0x2d12130c3cd011e 0x144461428185ea) (w 0x202413082028577 0x25b2101c41302b2 0x179c3128ad703de 0x248c0ac41ef8c5a)) (q (w 0x107c2de83f484c3 0x16ac12043d98bba 0x112a1fcc62907eb 0xa64283436986d2) (w 0x173a14cc13515de 0x16ec258443f89ae 0xf942d0801e8897 0x7e37a88ab07ce))) (q (q (w 0x128e44782510f11 0x12c66bb89a91345 0xcba283c2a10591 0x6ea1d6c2e5075a) (w 0x53c1e141bb84aa 0xccc19a845c8787 0x11d420a8cf488bb 0x18a234cccf308e2)) (q (w 0x1dce2ed859b18de 0x1b5c15e834719c5 0x1ca435b8721115e 0x24962da85c10b9e) (w 0x249c1b58d5d0cad 0xf9c1f283c90796 0x232c455868f173a 0x2b7c0ed8b9c92bb)))) (q (q (q (w 0x109421786c492db 0x26ce06981169347 0x362a3fac7f51bb5 0x18ec51e49e78c62) (w 0x6960d28c5293fb 0x17e20b1c27b02c5 0x18b45aa45f98126 0x11062f68440947b)) (q (w 0x1c4251fc5bd1a85 0xa74258471189ce 0x29063168c0a8963 0x184a167c647059d) (w 0x134419d46138b96 0x11ee047847a8677 0x127a26cc5b709b1 0x13fc0dd449f86ee))) (q (q (w 0x13fe280854a8377 0x36522a5c5471b51 0x172c1b44a4d8c8e 0x23c617c88f086d3) (w 0xbfa07bc14501ed 0xd1436d42ff85ae 0x10d62de84348db7 0x2202188c4c10621)) (q (w 0x13443fc48818b96 0x6f601581bc8ff3 0x159a090c121152d 0x1f4c18545658aca) (w 0x22616b80888617 0x19216bcb41136d 0x78e03b806f03c6 0x159e41f84cb10f5))))))) (q (q (q (q (q (q (w 0x1f4e3e084bf0f7d 0x26de43d84bf10dd 0x2e72527c4c510f5 0x293c44845438a86) (w 0x1e6c26587a2949f 0x20fc27187fe94a3 0x1fe2ee807e89c7 0x76c2b0836b09fd)) (q (w 0x29ec6fa846d0a92 0xdae1b58df48ac3 0xbd452dcce90951 0x355c0d74a6382da) (w 0x24ee553893b14df 0x29be2d7822114dd 0x2fea53bc2111b79 0x2a062e2839b0252))) (q (q (w 0x25e451480150651 0x10cc6284a8d843a 0xf3c2128a949527 0x87c48a8198952f) (w 0x4c43b5416b82d6 0x87e01c8cf68333 0x85a173c2e7110d 0xb340df897b1942)) (q (w 0x189210bc2a105a2 0x20fa443c5ed08a6 0x26e24bdc87b06e6 0x18be061862f0b62) (w 0x22542ea82c5126d 0xbb436083de9537 0x2a6c2e280bb11a6 0x1b060a688610c5e)))) (q (q (q (w 0x1b7c54c8a2108dd 0x2a6636788ab0d6a 0x239416e8413128d 0x2a641f483c71516) (w 0x1b0441f84e319f2 0x21843b58a9b0b8a 0x1ffc08e814d0292 0x2a243178095146a)) (q (w 0x1e3412887fe89c7 0x18be046862e8d83 0x23405384e310a1 0x1c66d44e38c5e) (w 0x2992317c08d1372 0xf9a472cb51080a 0x22ac45189d51c26 0x56c5da494785fa))) (q (q (w 0x144411a823704c6 0x2a2e1418ba09513 0x2a66051813b0e29 0x2a6e0e583650a71) (w 0x6d254fc4d90fd1 0x22bc377851d0372 0x29ac06f826e8373 0x250420a840308e2)) (q (w 0xa06fc7290dce 0xcfc02e89b315de 0x10ac3ab8459054e 0x4c43da833d0872) (w 0x1ddc08e812703fe 0x7fe0058819141a 0x1b8c4a084810b9d 0x116470a84708807))))) (q (q (q (q (w 0x4b40ff87968903 0xb420ffca0d0eee 0x80c2384aa1827a 0x15ec2da840303fe) (w 0x120423f44038306 0x1ca41ca86e71026 0x20342e185cf162e 0x1ddc0c1857b0406)) (q (w 0x7fc0058819141a 0x100c40b80a5100a 0x386c720860483ff 0x179c45e87a7089e) (w 0x2c40c86310407 0x11fc53481fe88ff 0x60e0c18403102e 0xe6c0ffc12908ed))) (q (q (w 0x380c2e185ce8807 0x33ac52f447f901a 0x120639486e708da 0x1aac3848c270a99) (w 0x12041b483950722 0x16841e48a1f03b2 0x200c407889b13aa 0x1c7c37a88ab05fa)) (q (w 0x12062da85cb17a6 0x1af43418251003d 0xf2405783690722 0x1adc373889b07ce) (w 0x1c7c39488ab0dea 0x170c401880f17a6 0x16d417e87770996 0x2be1f086b1102e)))) (q (q (q (w 0x15ee404893d13ad 0x15c40c58c491019 0x1c8439386ef0e26 0x60c40385c5153e) (w 0x16dc26a8805072a 0x20540c085811012 0x1e5a384c511146e 0x2ba43ab841f1af6)) (q (w 0x1c24288818b03f2 0x171454f87211a16 0x16044048183100e 0x13540c08a37102a) (w 0x1d5c01e85b28317 0x1c9c389818b182a 0x60c40385c5153e 0x16044048d0b09aa))) (q (q (w 0x144451b88150302 0x1ac20c5c709061e 0x62c40b85b38306 0x16044048a37102a) (w 0x242419f418b8302 0x188c31385a90892 0x1c26150863d0882 0xf7a3d3c00b100d)) (q (w 0x2ab466b48bd85e6 0xba601c82e89213 0x258a4ebc00513c9 0x29a62d68963800e) (w 0x25aa331c59d0cc5 0x241254fc38b05f2 0x6f436f49058792 0x125e2dd8496837b)))))) (q (q (q (q (q (w 0x18a2551c0990d91 0x91a559c559131e 0x6ec2fb4ab58156 0x2aee2ee85b5057a) (w 0x2466328813f1231 0xcfa565c63d0881 0x2fc2299c2f50a66 0x5cc2994ad1883e)) (q (w 0x2b5e1c584748a67 0x11fa571c3971aa9 0x20542da877911c2 0x3732470c71d146e) (w 0x282572c7970266 0x226c337801d0796 0x22ac1c8833113aa 0xbdc38d89608143))) (q (q (w 0x11b41a385f28cdf 0xf418c43478836 0x1ddc08e81290246 0x120201ec40908e2) (w 0x104c68d880510d2 0xf843588817101a 0x206218cca37102a 0x203461383951306)) (q (w 0x20541f086b1102e 0x1e5c2f1803d146e 0x47409481230eae 0xf618c846d08e2) (w 0xb2413980ab1275 0x364c1758d5b1aee 0x201407e82130d5a 0x20343bb80990d4a)))) (q (q (q (w 0xf8435888170b6a 0x202a139ca37102a 0x1a7417182630daa 0x7c108803f05ee) (w 0x1a1c3ab859d115e 0x2a0453887210e3e 0x204c701847f1a7e 0x11a4401880f04e6)) (q (w 0x170c3ba8d0b15b2 0x201409384750712 0x16d440680990d4a 0x1ddc204841f0f2e) (w 0xf843588817007a 0x2592139ca37102a 0x9cc0a287570fc6 0x1a9420f88050f2e))) (q (q (w 0x342c09380990812 0x16d4406803d0eee 0x20541f086b1102e 0x24ac40a403d946e) (w 0xf846544273946e 0x203426687e91b26 0x20141398a37102a 0x1b8c4a08bd30b9e)) (q (w 0x1ac440b85b5007a 0x205440685c307c2 0x60c403403d946e 0x103a01ec03d04e7) (w 0x1e5c0528817083e 0x1b9c01e87b5026e 0x60c213440f8e52 0x1e5c207880510d2))))) (q (q (q (q (w 0x205409e81370eae 0x103e01e87b5146e 0xc664038319015d 0xf2405080ad015d) (w 0x11b444d86a506d2 0x22ac01e8803101e 0x1ca4373871f0dea 0x16d4403880d0996)) (q (w 0x20540c186b1102e 0x60c18c40a1946e 0x203451b88150142 0x2be0518ae48143) (w 0x34f440c8c1f1a15 0x34a419883e50b3a 0x203c0f982890cbe 0x205440685c31006))) (q (q (w 0x1c7c46588ab146e 0x1ddc20a841b081e 0x107c01e87b5015e 0x28440280a5102e) (w 0x1e5c0968776815f 0x18ec60f850b110a 0xb5c44080de8633 0xdac2ee83470bee)) (q (w 0x20342e18803101e 0x22ac39088af007a 0x205c2da871f1196 0x11b40508805014a) (w 0x28dc40a87290dce 0x1d5c21c80f886d3 0x1ddc09681310f2e 0xc64443833f1532)))) (q (q (q (w 0xda440c863b13fa 0x2bc238846d0712 0x1b9c01e87b5053e 0x204c139840f0e52) (w 0x7cc144865e815f 0x203c0c188071a7e 0x1c7c45585c31006 0x29440b87290dce)) (q (w 0x205405780a1100a 0x1b207cc80d146e 0x1e44f4805b0092 0x60e14f8211007e) (w 0x1b4037833d01ed 0x4444c789c684e7 0x5cc1398c9300b6 0x124019847b1032))) (q (q (w 0x205c054880711c2 0x1fa40c5880b014a 0x1e5c09887570306 0x20142ae80f9025a) (w 0xf43da840f0142 0x14cc0d74111815e 0x92422985af0442 0x92614f8dfb138e)) (q (w 0x232c139cce71031 0x201405288170e3e 0x92440680af0142 0x324c02d805d02fe) (w 0x60c3f4818b1016 0x4b43cb81310eae 0x284402855d01f2 0x2bc01e87b5081e)))))))) (q (q (q (q (q (q (w 0x14403941838222 0x206422d833f075e 0x44c14c840d19ce 0x1d5c08881830232) (w 0x3e409681310f2e 0xf43da829f101a 0x205c207871f1196 0x2bc0508805014a)) (q (w 0x28c207871480a3 0xf43da80510eee 0x2c358881680a3 0x20542ae847f0b6a) (w 0x16cc40a40a1946e 0x29bc12140a5946e 0xc8440940af99a6 0x12ec5e988050142))) (q (q (w 0x173c26687e91b26 0x170c05288170b6a 0x28dc40a880d00a2 0x221c388833e8143) (w 0x84c40c863b13fa 0x364c3f480a108fe 0x2f4c2e78805099a 0x14405288170b6a)) (q (w 0x170c01e87b5053e 0xf651b8815101a 0x84c25d86c710d1 0x203426687e91b26) (w 0x2572028ca37102a 0x232c56f81b90522 0x1bbc28d87290d6e 0x124c50f81d90e42)))) (q (q (q (w 0x2f4c38f86f5157e 0x2b4a050c5b50b86 0x5dc05088190542 0x1bd450f8abf0a76) (w 0x202c5e984930e3e 0x13d427488050e36 0x20342e18803101e 0x194408188170b6a)) (q (w 0x1ed451b881500a2 0x28601e88090942 0x2642878be10be9 0x22bc45587770b16) (w 0x1c7c0a683a504c6 0x307c2208b3f0e42 0x28407088190b9e 0x170c25082130f6a))) (q (q (w 0x40c40b85b5101a 0x20240288651102a 0x20242c08a37007a 0x2863d38051807a) (w 0x111c313855104c1 0x201c05088190542 0xf4404865100a2 0x12dc0bb8a7880a3)) (q (w 0x277c337853b0b56 0x1c7c37a82a10c4e 0x170c0288e030b9e 0x40c40b85b5101a) (w 0x28dc40a803d1012 0x12dc04a8ad48143 0x333438d87950f6a 0x22ac005871d100e))))) (q (q (q (q (w 0x173c38f88cb0dea 0x20342e180511c06 0x202408188170b6a 0x2e51b8815007a) (w 0x201c3da871b11b1 0x282052c447089a 0x2c40c80a50c7a 0x170c2e7871f1156)) (q (w 0x40c40b85b5101a 0x144701803d1012 0x2a0a005ca37102a 0x11240d481bf0ab2) (w 0x1f542bd82cd05a2 0x202408182a10c7a 0x28601e893d00a2 0x28440c871d04b5))) (q (q (w 0x1c6c2e7871f0dea 0x2c3bb8a0d100e 0x205c2da880d0b86 0x204c01e88090206) (w 0x28dc40a80511c06 0x2862f182168017 0x2292052c63d1a9e 0x112419f89230756)) (q (w 0x248a07cc63d08a2 0x20241e6815907c6 0x1f5a088c00b007a 0x28dc40a85c30e7e) (w 0x40c40b880d0926 0x20240058a951016 0x5660288813007a 0x2c01e8bd11011)))) (q (q (q (w 0x1c242fe88188307 0x16d44068cc70ab2 0x380c4098103102e 0x2c51b881500a2) (w 0x5642d88111100e 0x62e01e88091246 0x62e0c5803d1189 0x205c40680f904e5)) (q (w 0xce402888130206 0xf4404800b0316 0x4fc66787b4837f 0x22ac0ac83c7037e) (w 0x201c2e7871f1196 0x170c0288e030222 0x40c40b85b5101a 0x28dc40a803d1012))) (q (q (w 0x17dc48a875282b3 0xa844ef85db0bde 0x204c23e848304e6 0x1c7c4658721115e) (w 0x170c0288e030b9e 0x40c40b85b5101a 0x28dc40a803d1012 0x60c3bb81590826)) (q (w 0x3843fc8d70837f 0x1e5c0df80f91032 0x1ddc2e781590866 0x170c401880f0306) (w 0x40c40b85b5101a 0x380c409803d1012 0x2c51b881500a2 0x62c19c8111100e)))))) (q (q (q (q (q (w 0x2e01e88090b02 0x7ea01ec63b1239 0x1462b4856f036e 0x2d9a070c3810611) (w 0x181a07cc27f1582 0x1f440054111949a 0x60e48e858082b3 0x62e168861b148d)) (q (w 0x2a0dbc9a90015 0xd2c4cd41bf84fe 0x7ee09e831c83b3 0x38d210bc4e30d81) (w 0x14f4243424989c6 0x2eec4488ac50736 0x4b410e8e43107e 0x138c3c6846310c2))) (q (q (w 0x96e3b58b6b0f5a 0x23ec0b0810b05a1 0x130c12d41619132 0x1c43781fb02c2) (w 0x24c11b82491446 0x2abc0f481df10f6 0x8743ff81a3053a 0x24c3f94161912a)) (q (w 0x24c4b9416182c2 0x87410b81611bc6 0x584344885082c3 0x27a407b8d6282c3) (w 0x82c15189b281ef 0x16441741df95de 0x12403841fb907a 0x92622a8b02842f)))) (q (q (q (w 0x280a12dc5c50b9d 0x2ec5ef42619466 0x94e129889284e7 0x9fe3e38bbb0f71) (w 0x227a14ccb891075 0xafc1628235016e 0xc3211ac5d5043a 0x346c18cc32911b6)) (q (w 0xe2405380bb05da 0x1e4c39d86e708e6 0x1ea4448885d083e 0xc941ed431d823a) (w 0x16c403d85d70186 0xa3c14982430242 0x30e43f80ad018a 0x30c3ec85c710ed))) (q (q (w 0x1b9c239838f063a 0x1e4c39e873b0cf2 0x107c11a800b04d6 0x21743b3827f0f52) (w 0x5340a4813b0286 0x224423c8253023a 0x2f0c14c8bbb17de 0xe2423940c38532)) (q (w 0x1b9c25a82f7151a 0x17dc398873b0dea 0x1ea40bb812d083e 0x25cc131827d1bc6) (w 0x171c2498093126e 0x177443588770b76 0x1e2442e84bb09d6 0x175c44988911076))))) (w 0x11e45f78b8913d6 0x94e005821d0186 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510701574),(1,936845490254913678),(5,1474612),(7,115465624317563632901488743),(9,855780697901891741),(13,1324083581899038729),(15,1022627332851365814698406101032),(30,1148550408882692256),(40,61146779990770191806619566153929130000),(43,47522050972915565068371924547673440273),(44,16979533911),(48,6241689621),(49,113260906021007),(60,855787294636105873),(62,15089733919008555704326),(63,14020097521898996146268),(66,120958427046041),(68,7221384605554346991262563148832790),(80,9445881515596940837021),(82,1148549861475614877),(87,1085493417029738646),(88,129661131468293463519838233),(89,1376296),(92,107598678099293235598630948),(95,720663361822556296),(97,136899466231880),(98,548888),(106,1139532766213562525),(107,132505782591689),(111,513166913346809105450977067959686571679796),(112,13423403151),(113,1139547060065779832),(118,114362699792520),(123,544750744934218374433322664072),(124,139104395632817),(129,2072801),(130,9445881521647878914208),(131,139104395632809),(132,140204713058493),(134,487305287043602413890328299680920874065986),(136,77380587633869978047480015),(144,386578382959305066761281567924922548912145),(146,76473708580975357479624729),(156,10671562897),(165,9445818456959310045329),(169,56826890406608876833274516420419928089),(170,235860076011552),(171,122607224676495),(172,140203907088436),(176,138550613180540),(177,99517749108905),(181,1044961019779424422),(183,1843241),(184,13577884560991651110985),(186,17047003262),(189,1324083581899038726),(193,1153054010859045024),(195,37783433390982036103757884),(197,1153054008510054560),(198,1085495064887869604),(199,140750240522409),(201,812186592599971416576866459718),(202,11678351510),(204,9297807599672186118169),(207,138554573168781),(208,1769972931565568044),(210,95118024646798),(211,108203214755541699262930991),(212,1135011022027219100),(213,4706048929255560774994062174462088),(214,905332389907071057),(215,12483674284),(217,111225344864161882049978405),(218,14020097521899533074492),(219,12685000756),(220,8458079279276121550873565743300653),(221,4021673968383801278492),(222,7159948112750666827519011227639817),(223,16980090932),(235,10537345174),(236,14020088513050675093573),(239,67101913856677374468432014),(240,1153060607593250976),(241,62871743399181896949792904),(243,1153060604640288928),(246,1153018273375453327),(247,1148557009375445212),(248,16040312975),(249,1540287703248216071),(251,314473646569925403548160745513),(253,1139547059529515080),(255,12986944727638283116561),(257,1153061709319807191),(263,77380587593332631719485585),(267,7674638254518985408648),(268,210017862017075),(269,1153060605579886766),(271,1044945626281124009),(279,8154253600435433734280),(280,12987070831176427577376),(281,141574580437472459415200922996715186028569),(282,136901345681561),(284,7674638255618497036428),(286,999917328065257639),(290,876630),(292,9408956492909435781240),(297,136896714440756),(299,115464148474447247454879774),(300,1270082716897075218),(301,1693419988130267223),(302,1802405),(304,945894393560890520941710073926),(311,2576175541247869654316400125575196),(313,99516071207049),(315,77380144848943670346965168),(316,76473782494107422701117597),(320,125908847091860),(323,140202430685341),(324,1540295949585424403),(325,114852565098911131977089069),(326,945862663279975253389777748078),(333,17114325164),(337,12819202207),(340,139654620700759),(341,9445881516150320627871),(342,8781442908838572581009),(345,5172628533689108663350128387793016),(346,12819275953),(348,7637744768020833730696),(349,544759511306622051278887485585),(350,14020097521899533074524),(353,99136086636478846428848196),(359,139104395452573),(363,63473212974270073147089584539260395550),(364,16711123040),(365,17114120342),(368,178125984563269),(369,8449545644995675234440),(371,70126147069782688925884552),(372,1044949476518207657),(381,108203214796074095909396553),(383,14648255090474969800735),(386,1148557009375387855),(389,140202833674439),(392,7727890247903465320234632484626505),(396,5111721884058868474228908288606344),(399,8707894637619850805385),(400,1085495068914688169),(401,15100805273),(408,15053020595190753755202),(411,1585329197751697481),(413,1693419988264558693),(415,14631420108),(417,131957435981998),(419,114860939934234694537453645),(426,1044961022799651021),(437,14093884498194371059791),(439,8377581055865997461109547511439430),(440,1153054008510218409),(441,572019281995948105),(451,12987016787981905403921),(460,1860056470931357718),(462,2271892346101135253292025345753104),(467,8302025738897511932049),(470,1085495067304075400),(473,9150598490336890331256),(476,1153061709319733421),(480,140204713058509),(481,1153045214095073425),(492,4686035998005518401565),(497,1013428127752904905),(499,188022327394326),(502,1148557009375502556),(506,16845881510),(507,14430044313),(508,1148548761762906278),(512,14094852773213029195798),(513,12987016787981905420305),(515,9298167931629485654164),(516,1585320401322631193),(520,124825649627337670323806215),(529,307041169708493860410606764060),(534,1139540462795194525),(536,1153054008510218419),(538,4612235510911798059033),(543,13872496543863466139721),(545,2251609936497299083896645445173292),(549,14020088505353087230043),(558,1144037465621446861),(560,1144037465621446814),(561,16711950460),(562,13208440776058035019846),(563,1711436585126035516),(565,1148555360644874430),(572,2089209),(573,1031414485158600840),(579,34156213156237183216386080),(581,9408852908468268695711),(584,1153061704151834777),(586,1868003),(587,2535581006341135292624876180389956),(588,32702415033070910310111986987623380248706257633324),(591,14430118095),(592,132506252026015),(593,1117024659184681001),(600,15369494709),(604,1153060609002799277),(620,1693419988264460329),(623,9371657643955940237345),(625,138550613057660),(626,1117010365533306933),(639,33854018585804027250196524),(641,9150611998933997396054),(642,8228180212511533465749),(643,140200350449824),(644,9150157083690895335497),(646,1010191111911895880212456988738),(653,107599010100150317097787465),(656,7139670653092861137392399686975494),(660,139104395952302),(662,77380144830927622167199917),(666,9150665994297548660809),(667,1135039063399170220),(668,1135037413527748780),(673,14093884498194169995343),(676,314470321470415540720478142508),(677,38387232159456451411697686),(678,13503584177088541343790),(679,311994441502579288907440308268),(683,1010265461698437987234662842397),(684,131957436039342),(685,139654017433774),(688,285878490688016077615089490522049680797024469264056364),(690,6653432572926306143524798847303729),(691,1135017065582633065),(698,13758783636),(699,140203907686577),(703,140753662894237),(704,1843368),(710,1761373),(711,1153045214363574432),(715,4612231011163079073852),(716,125909249630377),(719,1121524411662123108),(722,126035018231867610875183154),(748,37783396443450690538545169),(753,140748227059857),(764,15571132597),(765,111225344864159682825822285),(766,38387859407310000170524759),(767,131954818097257),(768,7637744766371566289032),(777,108203030288100962368938063),(778,136905372180633),(780,210015244632126),(789,17114833145),(791,12147957897),(793,17114800369),(794,1616858794599284840),(799,114861087508177387602190381),(800,31435650307131916048015368),(802,13023869747030877872166),(804,500914421643819640010504582637496452988972),(805,136905372795105),(810,216058464190470),(811,218257487446022),(812,140750106255527),(813,1153025969889738909),(814,222655533957126),(815,224854557212678),(816,137454121795771),(817,15385147571205036466236),(818,3547445),(819,124826092412252981700476978),(820,3252489),(821,3547409),(822,14352044320389790793794),(825,3547417),(827,2892061),(828,3547421),(829,3383583),(830,3547423),(831,38387896287284599928447056),(833,3252519),(835,3350823),(837,14499618272979467206722),(838,1540287703517159497),(839,1783483730447679532),(840,1819512527466643500),(841,1842030525603495980),(842,140202699579596),(843,140204712960191),(844,58488567378209362339718681320772436000),(845,15237582624166152822871),(850,4464634540025174368278),(851,3252549),(853,14942340130748496445506),(857,3449161),(858,3481929),(859,3514697),(860,13208413752811003355174),(861,15385134047211947704346),(862,14610298737421724516418),(863,15827855904980976943130),(865,1085493419378811016),(866,1117012568181407864),(867,1044961021121659049),(868,34155954870289455863037974),(870,3449175),(872,3514711),(874,14020088513050473963580),(875,12101532537847171063878),(876,77380587633869427754893516),(877,307041169708493862060008423452),(878,633902378027445694214442565782),(883,3514721),(884,140199679328406),(887,3416421),(888,3449189),(889,3481957),(890,3383655),(891,1153045213423935648),(892,3449191),(893,3481959),(895,38388006990269789034553385),(896,1589875680345776150),(898,1022576859977026959049560178710),(899,14094073925),(901,14093884491596093415511),(904,9445818459157327061168),(905,3481969),(906,10738671766),(907,1802455),(908,111225640025578959729721392),(913,8377046200789189599088324385628230),(914,2576175541247500710423878389104665),(918,12148162729),(919,12148048025),(921,1062975421309026453),(922,131949516365925),(928,9298185900393027739715),(931,1616862093402579047),(938,35666890761363059642728470),(940,1080947481573662744),(946,684616420914790424),(953,7261734054629726861080875672330310),(954,37783285731457754636484630),(956,1720444885033402455),(963,1062975420302393508),(969,14020097521897922011165),(970,124825649627337670324174870),(984,38388007003783337568223336),(985,8412471989218493407262),(994,1720444884563222559),(999,37783433336941040001228877),(1000,140203907260576),(1001,1026907584580100126),(1004,38388006990260990189674525),(1005,37783396443450693156044832),(1006,42373645531031202444530924789579612198),(1007,125355600846953),(1008,9150490359409638965264),(1010,13134545706772720951337),(1011,109962438058089),(1013,140754602934422),(1017,12148129940),(1018,131952670613609),(1019,15369412777),(1020,62642445476905408454064726708182335517),(1024,15101288663),(1032,684628515542695960),(1042,310374739470241607276848575133075726999590),(1052,1720444884563238971),(1061,140754603188462),(1069,9335137994714801275044),(1082,1540298698364862486),(1091,1153061707037786271),(1092,631424986090556572836222460054),(1094,17114833118),(1101,1540287703248683081),(1102,1540287703248683087),(1103,12752167062),(1104,1720444885033467966),(1105,15237582618667453587518),(1107,2353039321721917269672125079879748),(1108,114360954642577),(1109,3383639),(1110,12654934852911363571780),(1111,3416445),(1112,3121505),(1113,37783433390988083753353296),(1114,37783433390988083753353248),(1115,4612235513113774497824),(1116,15369789593),(1117,14093884498193834369086),(1118,14765629588),(1119,1802450),(1120,32039854985043498058162242),(1121,66498963579883554308522124),(1123,1153061709319864540),(1124,16980582632),(1125,3383679),(1126,3137917),(1127,38388006981251043833659452),(1128,14094508180),(1129,14094508213),(1130,2535603292889062664220725840937040),(1131,119858781192347),(1132,1540278906014392345),(1133,1135030266232430748),(1134,10671562888),(1135,999917328870719647),(1137,140204712886460),(1138,623989487800159347741639778452),(1139,1116981226327769118),(1140,141303955308668),(1141,2271904730338006202848682145497134),(1142,981902929958609095),(1143,9408555634605287456910),(1144,3579060206902842753046),(1145,9150485859658302169097),(1146,103365905473693),(1147,38387896309803697107075104),(1148,210562986934304),(1149,141295700902008),(1150,31133566489237843035340822),(1151,140199880548505),(1152,8596867351469420511256),(1153,8707894651363880632489),(1154,35666890761363059643039776),(1155,120410952949910),(1156,131404391661736),(1157,8855446083207178076304),(1158,1026943868463816800),(1159,88520953937948),(1160,57429843203460139597349006),(1161,14832746653),(1162,12483698857),(1163,1761445),(1164,1085491220020011167),(1165,900804048113434676),(1167,16711753897),(1168,1116976830227611700),(1170,38388007003775638369280070),(1171,262470492037476332793191841836),(1172,900803496478842904),(1174,17114218646),(1175,12986944719391476154397),(1176,1153061708514443436),(1177,9445872497403912134830),(1178,139102315061396),(1179,12617949332),(1180,140752723501216),(1183,963858841211764822),(1184,3449209),(1185,5756068777312087449624),(1186,14161330326),(1187,15237582619218283257929),(1188,309521584181288440345229762577),(1189,99516339658888),(1190,703187724824897537175839735820),(1191,1139536614236209353),(1192,1153060604640207001),(1193,13909975503810734030908),(1194,1585320401322631197),(1195,1585320400517324825),(1196,1585335794820964381),(1197,15369691284),(1199,87971467567240),(1201,1044961022799585417),(1203,1085498367919530129),(1204,257520848017045989606123896840),(1205,31435650338658765257310216),(1206,14093884498194169782319),(1207,76171182140357687318487176),(1208,309521886338924839761984585760),(1209,99517749108884),(1210,11990861078954968186946),(1211,63145550647122476797166260155119534116),(1212,12148048020),(1213,9298059802902398902359),(1214,9335097462319832735945),(1215,1153054010859249824),(1216,1932106369059225673),(1218,1715924790516776992),(1219,309519165702428384634585186336),(1220,12987016787981905764384),(1221,37783433390982036103594016),(1222,188572754477088),(1223,140204578291884),(1224,140749300818077),(1225,1585329197751205905),(1226,633901471333153050184327233708),(1227,16643973207),(1228,66801047668026046261264520),(1230,12617949348),(1231,125908847091913),(1232,2576175541247943486333639845535806),(1233,1117016417478754424),(1234,99136086640987943144570948),(1235,14020088509751603462227),(1236,12685058222),(1237,34156213174255431157678112),(1238,12617949362),(1239,14093623317),(1240,900799097895395409),(1242,1860056473481912423),(1243,1135032458745421929),(1244,14094114953),(1245,188026622500934),(1246,14429659273),(1247,38386973855493775927328800),(1248,1153061709319880894),(1249,1855551772463177753),(1250,86321931649160),(1252,7674638256168252850185),(1253,3579060207452397240342),(1254,7379409246058533036055),(1255,15369732244),(1256,720660062952030231),(1257,4612235510911798075421),(1258,15237479035876024066086),(1259,14430011529),(1260,14020088513050473570349),(1261,1585320401323008073),(1262,34155954870292205582041161),(1263,140754603163870),(1264,38388006967749042185756720),(1265,1153025970023899281),(1266,14430011540),(1267,17114833103),(1268,12685000861),(1269,2040033),(1270,1540287703248609302),(1271,108203214782563847118676038),(1272,309520072839514945129158246432),(1273,1153025970359500945),(1274,1153061704957165713),(1275,99136086640974748803276808),(1276,9408771818932743168154),(1277,14094213268),(1278,140203907473567),(1279,1540277),(1280,11946737823),(1281,1720444884832100455),(1282,2150128559605231334346751075393563),(1283,38387564232378273640202288),(1284,314474553264290115619553673264),(1285,8892267476372868399240),(1286,1761433),(1287,3121509),(1288,13171538285660035973180),(1289,16711983305),(1290,14430027926),(1291,1148550407943086233),(1292,12617949337),(1293,448179029088864419654016999516),(1294,15369412761),(1295,108202919607636519910301769),(1296,9932873797),(1297,15369412786),(1298,7261949424761318277198634476421158),(1299,16712081577),(1300,99517748904073),(1301,309520072655047512638869700640),(1302,314473344264683517546634403869),(1303,140749300826269),(1304,140753662902429),(1306,1482921),(1308,2576175541247500710423875704561689),(1309,703177750965524787600768081940),(1310,1148557009375166637),(1311,1711436585125765173),(1312,1148557009375322301),(1313,140749233717398),(1314,11879645351),(1316,110511657296025),(1317,9445818456959444811983),(1318,9335137998563561824445),(1319,1135039055815188585),(1320,900805695502098460),(1321,107599010140683813456879657),(1322,103366241173657),(1323,1144006672785547369),(1324,140749636362385),(1325,8560320695475333529748),(1326,17114521759),(1327,7647013158928574542913939639443526),(1328,140753663131808),(1329,1044961022396670100),(1330,14899929241),(1331,114362699792529),(1332,1044961021792952457),(1333,4686036011203080978492),(1334,15200585535083281694728),(1337,140750106132625),(1338,131954817966121),(1339,1044945625811288209),(1340,17114218662),(1341,572025880273813566),(1342,1720444884026253343),(1343,66497856896837421320347796),(1344,299616552525263439123412410385),(1346,9445872513900143747260),(1347,8855401035659521876039),(1348,3671556889649805476351709518012508),(1349,1153061709319487661),(1351,118210654806169),(1352,990895282853224593),(1353,15101141149),(1355,125909182669001),(1356,1302681),(1357,138554371768461),(1358,140753663074464),(1359,31435650370187261385113608),(1360,1153025970023948433),(1361,279805582297411222430007156761),(1362,886400735498763035596462563366),(1363,15235268758),(1364,77380661420846269798432936),(1365,1153061709118161007),(1366,16040476847),(1368,108203214782563847118823462),(1369,77077876437500370198315180),(1370,963874785003290776),(1371,1148555358832672879),(1372,11946737727),(1373,7707630123941009637078583111696412),(1374,37783396443450690538561565),(1375,13208332683068834390054),(1377,17114243222),(1379,8855337954475728314409),(1380,16980091054),(1381,17114603739),(1382,16712081637),(1383,633901773896658357116427010258),(1384,12987070831176628543513),(1385,1153061708312854694),(1387,1585320400450560032),(1389,136349642825769),(1390,12618036865012607475737),(1391,1720444885033214014),(1392,309519165702428384634584989728),(1393,99135754568056224639950865),(1396,126035128867289459990429732),(1399,12483698833),(1400,96767761178685),(1401,123314603042287727034376258),(1403,38388006990260992203014176),(1404,11946680470),(1405,14429864095),(1406,14429888671),(1407,1117010917235556382),(1410,125357748330601),(1411,1585320401255530525),(1412,1148536116574019785),(1413,9445881522749135356024),(1414,9335183041156771029112),(1415,7674750854956036890769),(1416,140204712902846),(1419,299617157098853710880593018912),(1420,3137817),(1421,14130485201232680140822),(1422,107599010140684363347304516),(1423,76170738873498934113280067),(1424,14020097521898996146236),(1425,1153061709319626942),(1426,14020088509750529458235),(1427,14020088509750529450013),(1428,14093884496544902029359),(1429,1720444884563140655),(1432,140203907596469),(1433,14020088509750529368109),(1434,108203214755541699464142895),(1436,16980025492),(1439,140754602655920),(1442,120960709066900),(1443,99135754491495030974652441),(1444,99135754568056224505602065),(1446,123705326993544),(1448,9298167939327006572692),(1451,77380587633869974691815598),(1452,981902380337037398),(1453,140750106263727),(1454,140750106263711),(1455,31435650392705809278074888),(1456,31435650338658765123092488),(1457,7674750854955969781905),(1458,140203907596460),(1459,16174760113),(1460,60452526669360484243980304),(1461,1482909),(1462,1139547059999326328),(1463,38388006981253790800543773),(1465,140749300031549),(1466,9150670547930928717944),(1468,16980517024),(1469,38388006981253792948256800),(1470,77077913376036608451936413),(1471,16980025497),(1472,111225787599528250737033264),(1474,17114833056),(1475,38387896309796549945704480),(1476,2040049),(1477,77380144848956865694474416),(1478,279807698175895011507852148768),(1479,279807093712985204193264795680),(1480,14430052533),(1484,7727890247903576009709022910128169),(1485,38388006967746292936835104),(1486,1720444885033468014),(1487,9445881521099398168751),(1489,140204444623017),(1490,108203214755541699263078479),(1493,8818588620008420090052),(1495,38388007003775639711350813),(1497,1076482371162357960),(1499,125908175888532),(1500,37783433390988083752837145),(1501,16712081609),(1502,1585320400047513617),(1504,10738671752),(1505,13490192537),(1506,9445746389468392456351),(1507,2576175539736601708340871393149008),(1508,711654512695975969),(1509,7674566192526900969608),(1510,110513066606745),(1511,92919471251609),(1512,15101141145),(1514,9445872513900143747292),(1515,9371954918371362455710),(1516,1153024871183392913),(1518,1876149),(1521,15100747912),(1523,1148555360645005502),(1525,35666890761360860283928598),(1526,14765555865),(1527,2072825),(1531,1080973868241920017),(1532,37783396443450690538569757),(1534,5571461709593850863698),(1535,14094508185),(1536,1044937379474096264),(1538,93092785762510957579747364),(1539,4686035998005518393373),(1540,7261830582517546880699940540317702),(1542,13872514559911377379401),(1543,123709689569425),(1544,36574359997423613681147936),(1545,87971199090833),(1548,118211594485910),(1551,140203907162272),(1552,13023964332520402362460),(1553,77380661380308926490812592),(1554,66800936591185455515697174),(1555,4686036011203013828681),(1556,886468435639809360009598935078),(1557,720662262310944913),(1560,120960373268628),(1561,37178822821650989804945430),(1562,2535593389368158004291826824249366),(1563,14765596820),(1564,42540427899121530436320076342999105568),(1565,17114833053),(1566,140754468700341),(1567,108314513285268),(1568,17114800360),(1569,8265145769249180598430),(1571,33249297426094277419122710),(1572,107598678076772488547999780),(1573,1585329197751197713),(1574,1148555359906676908),(1575,292183169117068167445876023318),(1576,14765596829),(1580,140754468946077),(1584,13577312602188096593959),(1587,76776124606958076622520473),(1590,14094540948),(1593,9445872502353861918877),(1594,96768366002325),(1595,1139547607070408852),(1596,14899929286),(1597,9335137996365948010660),(1598,309519165997544756919495245870),(1599,1585320400047562769),(1600,139102650998985),(1601,1585329197751148561),(1606,6936768493220676116621),(1607,125908846977172),(1608,38387896287281850679427104),(1609,16108085391),(1610,1720444884026613847),(1613,139104395698353),(1614,1044952774784614536),(1617,7379206592873072615491),(1618,4685968444012920029216),(1620,1031441975902281881),(1621,9445818463007429746864),(1622,1085493418707771593),(1624,8228180212511533465736),(1626,999917328870785224),(1627,120960708944025),(1630,13490135190),(1631,14430052505),(1632,1139543212245459092),(1633,3800484190580187119638),(1634,279805884528888644087987830792),(1636,17114833134),(1637,15369732253),(1638,115465033918161135172050969),(1640,16980025522),(1641,11745435798),(1642,77380587588826833874542796),(1644,88520954478620),(1648,125908511432852),(1650,16711983273),(1651,1720444885033427047),(1652,124809335308436),(1654,92919471218836),(1655,1031445275041407124),(1656,279808000370424893023302664236),(1657,193520556679200),(1662,32038674249289998237229062),(1663,111225344864159682557190192),(1665,32039854985043497655091206),(1666,132506252124320),(1670,17046642807),(1671,118211661512857),(1673,1062977070777794733),(1674,13909417055807807037519),(1677,14765596825),(1679,120960239345862),(1680,12618144951404268347417),(1684,32040334654438657617354770),(1685,141304357847136),(1686,122060220776648),(1688,104465752768680),(1689,720662262310944904),(1690,38388006954236044213149769),(1691,21104030009139818081447655068085469228),(1692,314473646385412920765866827801),(1693,103915996913831),(1694,1720444884832018511),(1696,1842020080779730967),(1698,170159960956085300133604519592278347857964),(1699,13577312605488242360365),(1700,1585335794820947993),(1701,7674638256168252801037),(1704,108203399286036679835312166),(1708,87971199090711),(1711,881448370804924729788666912789),(1717,32702415023542671729334191421990178057594792714284),(1718,125906699329705),(1722,1148515767353024535),(1723,1564844),(1724,107603142224867673034735652),(1726,16175079581),(1728,10884056434532395089986),(1729,9372031488360315429038),(1731,9445881522749269835967),(1732,623994323909329218578687361160),(1734,12685058217),(1735,12655038453846815596582),(1739,614081130122143145027645145104),(1740,77380587633869427754893521),(1741,12618469227620205215766),(1742,855787295105851537),(1743,34155954870289456265691158),(1744,141303955308646),(1745,35666890761360860283920409),(1747,1008889887535661109),(1749,129757741654185),(1750,37783322710517593846284320),(1751,12987016787981905371153),(1754,9372031488361389236398),(1757,15237582624166152822822),(1760,11274723353),(1761,140754468200593),(1762,1153025970829410472),(1763,131404391637142),(1764,131957436039335),(1765,77380144857966263972503728),(1767,1044961022799585461),(1769,8412724196295184293984),(1770,11275280437),(1774,1693423287000694837),(1776,136352260620318),(1777,11946786982),(1779,127555161415849),(1780,131956697145449),(1783,139104395403409),(1784,9445881522748598501550),(1785,8117414157133615939737),(1786,1720444885033492590),(1787,12618104421206980812825),(1788,114852565098913881561800796),(1792,1026904286045216792),(1795,9445872460014408704024),(1797,127558718603484),(1798,139103053660364),(1800,213311967297605),(1804,1008928926440464542),(1805,16980353230),(1806,1540295949854367766),(1813,16980336836),(1815,1080947481573720117),(1819,136350717378613),(1820,139104395452569),(1821,14161526950),(1823,1008889887535661097),(1824,1139541013222342862),(1825,7010564445374929100873),(1826,9445872508951536099516),(1827,77380144848951916751347888),(1833,1148541615004565708),(1837,702645111599407137),(1839,12987210473002788159519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234213fcdc10f11 0x30c13f4299811e 0x94e41d891f04a6 0x9fe2c58db50b05) (w 0x160a129cb8904a5 0x2e1a18ec58b1b06 0x2b0a192cbeb0b3a 0x247c6e0433d8156)) (q (w 0xa661e6829886d3 0x29521c0cc3f13c9 0x874053889f056e 0x1cd42e7438f8016) (w 0x107c23886e31282 0x21342e280591122 0x223c43585b7071e 0xe3e0a187a9023a))) (q (q (w 0xe3a1d2cbdd0015 0x1fea1c7c00b143a 0x34ec0b543af8946 0xebc6b684ef02d7) (w 0x103e51a800a881b 0x2174129838f075e 0x94c6ea888e871f 0x37a42ec43af871e)) (q (w 0x213465480591122 0x1d9c3d48cbf10ba 0x38bc44781490286 0x94c447838f075e) (w 0x93c447438f9076 0x2f0c3c443af84a6 0xebe1c7883b075e 0x109e02c8d491121)))) (q (q (q (w 0x1e242138b911099 0x21da213cb6b0f52 0x110644785cf0b86 0x110439486e7084d) (w 0x103443585b71bd2 0x2f3441d8253111e 0x20ec1c783af0016 0x164448438f90ba)) (q (w 0x1036127800a875f 0x44e08a83850225 0x4562c0824f081d 0x20ec1c78bd10f12) (w 0x14e21c2c253111e 0x2e2c36382e9043e 0x19442c0821309ea 0x10c46e2421f876e))) (q (q (w 0xd861b0853885d3 0xe3e2e285c3108d 0x87a106c20d0a59 0x2a10fc3850206) (w 0x2cc40054427953a 0x1106127877a8863 0x63a228c4a10b01 0x103410e81631aee)) (q (w 0x11f63bd86510b02 0x23c53f447f829a 0x87c23e83848903 0x15c04a871488fb) (w 0x108433e814b0eb6 0x2284467874b0826 0xa840d887b91082 0x206c1478d77053e))))) (q (q (q (q (w 0x40c41f85b5106e 0x98c6be879b0b8a 0x11f40c1865114c2 0xe14328882f08fe) (w 0x4543bd414b843e 0x456328897f029a 0x52a0c1cd8d0819 0x45610f8385022a)) (q (w 0x14a20a5c30b07e5 0x1f6441f81fb18ce 0xa3c150829d1082 0x50c3cd813b1062) (w 0x313c04a80ae843f 0x2fe42ce87e7160a 0x20d42e1882f13a6 0xfdc0fd883f083e))) (q (q (w 0x20d42e18831043e 0x1e6c09d87b9023a 0x13f44ca40af8286 0xb0410e8909143a) (w 0x29544b982c5056e 0x246c10e8a3516fe 0x2eba057c0af0016 0x1f9c420879b04c6)) (q (w 0x28d43e88b6b14aa 0x20fc418800b043a 0xf2c69441fb96f2 0x29c41783e707d2) (w 0x7ea10fc837012a 0x45412980af1baa 0x18ec168430b870a 0x334c4f4440d8542)))) (q (q (q (w 0x1054455879b043e 0x29ac38f841b083e 0x21042da85c30b9e 0x21c531421f84c6) (w 0x11f6209841f0f36 0x1e6c097808b16d1 0x25407f8cd313d2 0x1de456f84af07ce)) (q (w 0x2dec39888ab1196 0x12ec582847d0bee 0x98c1fb882f043e 0x84c2da88350592) (w 0x20fc60f88410bba 0x28fc49340ff96f2 0x63411f81d6843f 0x173c25d8b0502ce))) (q (q (w 0x185c3cd87451282 0x3fc1478d770fb2 0xc2c60f88410bba 0x2de441f85b503f6) (w 0x94c41a85c3015e 0x2be08a8831070a 0x93c07fcb6b0015 0x17745c3841f0f36)) (q (w 0xa7c3dc8127051e 0x63615088410b82 0x93c2ed8b570015 0xa0c3068413170e) (w 0x63441f86470a56 0x1ee442081270b82 0x35dc14f82a1053a 0x2a0c6c28f052e)))))) (q (q (q (q (q (w 0x94412787ed020e 0x191c61e41078ef6 0xa0e057844083f7 0x98c6c687e70fb5) (w 0x42c0a882150596 0x18ec3e88b311586 0x1fdc5828a388617 0xc2c42082510fda)) (q (w 0x2dac3cd812d083e 0x41c41f82830016 0x20c4057877b031a 0x2be08a8385106e) (w 0xb242c283bb02a1 0xa5405980fd0426 0x68425d869f04a2 0x143c14781db0e4a))) (q (q (w 0x1404131826d04ce 0x262c45a8b870a76 0x16d405685c111ee 0x41e09680dd0bba) (w 0xe120b5c16b1ad9 0x41e0578115020e 0x1c920c6c27d11e9 0x1e8c3d287a1097e)) (q (w 0x2e1c0ed81ba8507 0x49c5bd88f7116a 0x1f0c13741bb8bba 0x5ac141818d0fa6) (w 0x6ec005821309ea 0x1eca0b5c5c10b6a 0x2c3e1872517ba 0x6341008d3084df)))) (q (q (q (w 0xe940058283053e 0x17042da81bb04de 0x2bc1c2810702d6 0x5ae1498926820f) (w 0x874049825d046d 0x2c0838413031b 0x58651a8160820f 0x1e32083c00b020e)) (q (w 0x2dac3b741bb89c6 0xd1c2b0426f8016 0x22bc46586e7057a 0x1c8438f872901be) (w 0x29ac2e7826d04ce 0x107c2ee85b50b82 0x37c5c8877c81bf 0x1e1413783a51c02))) (q (q (w 0x29aa137c0c50016 0x161a141ca7b15e2 0x234c1b083cf01ae 0x8745568a1d1a36) (w 0x9ec16282c11352 0x9bc15ecbcd1432 0x2bc1c281070376 0x9443f841078016)) (q (w 0x152c460849c84df 0x108420c84930dde 0x29ac0ad88570e42 0x374c11b885509b2) (w 0x24c51182630fe2 0x2dac3cf89ad0e5a 0x16d442c881f0b82 0x210a185c21d012a))))) (q (q (q (q (w 0xc2e005830b1722 0x26b44d48cd304dd 0x218415e877f0616 0x2bc08a8385020e) (w 0x2912083c00b043a 0x1c2137c2cb06e2 0x161c2738a9b0066 0x2d4215ec3bb0b12)) (q (w 0xaf40a8830b816e 0x2aa415ec5a90816 0x3634160855303d2 0x42c137827d1352) (w 0x1f445988ac314f2 0x87443182a11a56 0x2aa408582bc86c3 0x18ec3e88b311586))) (q (q (w 0x9ec6bb827d043a 0x7a40be827116ce 0x6820f4c9a903d6 0x1534381868b0a3e) (w 0x177c25984b506da 0x119c2fb8b270b36 0x1c8438f88af0dea 0x34342da85cf083e)) (q (w 0x295c44c87af10fa 0x5f40f4888b105a 0xd840bb89a9039e 0x9ec6f1827d04c6) (w 0x5d44ce41e9843a 0xe1408a80af03d2 0x18ec1378a7884e3 0x41c0f482710542)))) (q (q (q (w 0x8740578115070a 0x2c10e8cd10016 0xc720f4cdd5020f 0x2d9c29581e909ea) (w 0xe1432380af1aee 0x7a2137c29d052e 0xe14323826f06e2 0x9c602c884684df)) (q (w 0xb2a15ec0591085 0x13d46f3431d8402 0x9bc564820103d2 0x34da057c385015e) (w 0x1a7c14a41e98836 0xde41df41a18342 0xd86231886084df 0x9ba205c98d07cd))) (q (q (w 0x51c052435b86b6 0x51e08580aa814b 0x2a2a20cc0871825 0x18dc05044218542) (w 0x21c0a08c128143 0x11f617f868e8883 0x214223fc11d08e9 0x4bc1ec448397de)) (q (w 0x1bbc4578976893b 0x13fa250c5110b76 0x72429c44af83b6 0xcfc48988bc89b3) (w 0x10542ef818689fb 0x87e4ec821e89ff 0x2a1c0c3810015 0xe7c19f408d811a))))))) (q (q (q (q (q (q (w 0x2fdc3b3439f8756 0x10542ef88b28757 0x246048800a8a17 0x1e7228fc4170ea9) (w 0x19b47084533883e 0x339c4668b208a97 0x158648f877a8a9b 0x30aa2bdc2270da9)) (q (w 0x327209ac1350146 0x70468945af85da 0x176621488be8b67 0x293213ec27d0015) (w 0xcd466a461b8752 0x144428b81928cdf 0x19f650c800a8327 0x1fa344c4bd1639))) (q (q (w 0x34b2345cce7119a 0x19ba347c8db080a 0xe5c0ff469d8852 0x1a7e4d6800a83ff) (w 0xf6a356c45b1111 0x2431486b18b52 0x326c166426f84de 0x6cc24d46c185a2)) (q (w 0x116415541b38a2a 0x1c0e544800a8557 0x262a384c4151209 0x1e4a38ac5df082a) (w 0x221a38dcce7119a 0x2ca42b742b18562 0x191c25c45458a8a 0x210c532877e8973)))) (q (q (q (w 0x2a38ec1810b02 0x9ec0054237846e 0x8ee11d800a84f7 0x2a049c0930015) (w 0x874005416982d2 0x1c964a5800a843b 0x2a396c99d0015 0x2b0c005473592f2)) (q (w 0x1d4e47f800a8e7f 0x2a3aaca8f0015 0x27cc005475793fe 0x6a611181a88eef) (w 0x2a111caff0015 0x2ce400547979452 0x1ece49b800a8f4f 0x2a3dacafd0015))) (q (q (w 0x296400547d191a6 0x1f5661f800a8fa7 0x2a15ac2b50015 0x31dc00547d796fe) (w 0x1f8e5c8800a8fb7 0x2a3f4ccb70015 0x21400547ed943a 0x1fc650d800a810b)) (q (w 0x2a3fbcd050015 0x58c00547fb9b9e 0x17e62fc800a82c7 0x2a0c7c18f0015) (w 0x12c400547f38fe6 0x1ffe511800a8963 0x2a271c4e30015 0x1cbc005462f8c5e))))) (q (q (q (q (w 0x8d611a800a8e5f 0x2a0ddc1bb0015 0x9cc005416182c2 0x3e607c800a84e7) (w 0x2a0fdc1fb0015 0x634005433d867a 0x636521865a8017 0x307c1478a7b10a5)) (q (w 0x1394109814d05a2 0x214432885cd0b02 0x211a272c84d0206 0x454272865b8996) (w 0x58c6bb818e89cb 0x5343be82510fde 0x1944272821d0fee 0x24fc1914163909a))) (q (q (w 0x17043d8418f9086 0x1ae335806a8647 0x6da272c19f0f0d 0x1fb443647879152) (w 0x1ec63d388950b76 0x1fde1c4839b1b2d 0x1b12401c5931aa1 0x1e4a402c40506ae)) (q (w 0x2c22403c41f130a 0x22c4e74809879a 0x2036127878c9017 0x10941e683e3067d) (w 0x10fa1f1c717085e 0x113c310442f8b6e 0xc7c1f9480f8bda 0x10863188420863f)))) (q (q (q (w 0x204e109863b167d 0xc72360c6470d81 0x25243ce431d8c76 0x214240ac143127e) (w 0x11e45f78853100e 0x5243ce875d072e 0x1fb408e8143127e 0xe5c1c78b16902f)) (q (w 0x16e408e81490eba 0x33b46ea4819905e 0x202c209865b1032 0x35c1974819905e) (w 0x16646ea486989ce 0xbd41ed85ad1032 0x12aa2ccc7ed031e 0x2354063850f000e))) (q (q (w 0x205c2de8843072a 0x12ec42685dd0a7a 0x214c41788510c9e 0x17542eb8acd108e) (w 0x213c23c8a1317de 0x104c1ed85ad0b32 0x16663f6880b05ea 0x78a40bc9eb109d)) (q (w 0x230c19c8335077e 0x50404181350092 0xe5420f8bc68107 0x247c043882f0f3a) (w 0x18dc42988171086 0x211c25e85110b76 0x1754427864d109a 0x4d64278ce5108a)))))) (q (q (q (q (q (w 0x213a0f1cce5109d 0x288445343358baa 0x247c4178395178e 0xcd431b88530a7a) (w 0x289c4268511097a 0x78c42284930b76 0x205c4218847026a 0x4d64278483109e)) (q (w 0x14f41cd81f9140d 0x2fbc42741e38992 0x11e4427481990a2 0xe6c1cb82529103) (w 0x5243ce875d100e 0x206408e884f0286 0x205c421888110a6 0x2a11ac84f046a))) (q (q (w 0x2343ed400b8826 0x1cc23edc84f046a 0x2c2fb8819936a 0x214c3ed88510bba) (w 0x1fb44224881908e 0x193442688810b76 0x19f413183350c6e 0xcd642787db10a2)) (q (w 0x294c422808b0b31 0x1f6e09a87ef108e 0x1bc43ed8b891099 0x205c42187930e6e) (w 0x213c23c8853066a 0x213219ac84f0906 0xcd43ce884f0c2a 0x1e7404385988c2b)))) (q (q (q (w 0x1bfc42247db866a 0x214c2e387ef0fb6 0x1e7430a855d0142 0x211c09a8235066a) (w 0x2864278483109e 0x564153803d1baa 0x9343f7403d8276 0x310c68d413589ea)) (q (w 0x18ec611803d046b 0x17b41068b58807b 0x308c01e89df1262 0x20544178107026a) (w 0x18ec160810910a2 0x284426838f02c6 0xba201ec1490eba 0x1b1c422413586e2))) (q (q (w 0x196c25f87ef105e 0xb0401e84bb099a 0xa8409a88470142 0x62a01ec84d0c76) (w 0x18ec150803d183e 0x9443f7403d909a 0x204a0b1c03d0efa 0x1df442681630306)) (q (w 0x37040db4163807a 0xcf20c1c77d0aa6 0x16ac121810b1b82 0xb440c18be70c4e) (w 0x174c2bb82a10596 0x213c31d877d1746 0xf6426803d02c6 0x5cc25581cb002d))))) (q (q (q (q (w 0x225c6c783ee82c7 0x5dc46d805910f2 0x9044cb80950286 0x166465e80c717a2) (w 0xc3c62683851aee 0xf341e385b10b52 0xcbc27384eb0976 0x323c1be837f05ee)) (q (w 0xdc194808b02c6 0xca418682eb0b5a 0x60e01b83cd05d6 0x346c0c5c3570879) (w 0x72e1e78183073e 0x72c106c0871389 0xdd419f41cb806e 0x218454087ca85d3))) (q (q (w 0xcd642888910ed6 0x240c196835905d1 0xf3c2d682eb09de 0xba219ec183006e) (w 0xba62d6832d12fa 0x2e321b8ce1b17d9 0x313444b44bf8a7a 0x4bc0fc8163097e)) (q (w 0x223c43c87690f56 0x16b46ea87fd10be 0x2fb421d83d30826 0x5dc55c43d38b52) (w 0xe8c1bb83d2897f 0x13ac273837106f2 0xbac0e582e90976 0x60c1cf8389006e)))) (q (q (q (w 0x2ffc3f6833d079e 0x72e0028bb68307 0xd5c1d0833f079e 0x139c175832d064e) (w 0x60c1908e3685d3 0x253a190c5cd09ce 0x29a40e5433d995a 0xde636184e706e3)) (q (w 0x1eac44b812d100d 0x203c3c5889510be 0xe242b985790ba2 0x44434832f095a) (w 0x139c0c182eb000a 0xc8419e83e319c2 0xc341bc88da8643 0xde619082e9067b))) (q (q (w 0xde61bc80111981 0xbac1bc885b0679 0x382a174c32105d2 0xbac17483d70b5a) (w 0xc8666582e989ce 0xc84215837110d1 0xba627382eb05d2 0xba43fd85ad0fa1)) (q (w 0x6643c642e989ce 0xc861e7833e8333 0x2e7a19ec5b50be5 0xa6c31143718c76) (w 0xe8613187b286f3 0x347a1e9ca9310bd 0xf8c08e83a7061a 0x1f2442f8a97073e)))))))) (q (q (q (q (q (q (q (w 0x1eac0958769023e 0xe9e0c1878b07a6 0x1bc5db800d09c9 0x47417580331796) (w 0xba454b839f024a 0x217c1d389a300ba 0x47c3e4812b0ed2 0x60c3c583d30f56)) (q (w 0x77c1be8a668067 0x1be1d1805d16c6 0x1bc092c91318a1 0x1f240988769023a) (w 0xcc09687ab024e 0x1002019c1830f16 0x72a037c8ab1196 0x38dc1d241cb8b5a))) (q (q (w 0x258c0c184ef06fb 0x59c0ca41cb8396 0x13bc71b43a399a6 0x2a5c1cf832f074f) (w 0x72c0c182eb10be 0x5b453b43d3874a 0xcbc1ab83c50803 0x236c0e582e905d6)) (q (w 0xd5e27783d308d2 0x38da171c30d05c5 0xe940c180dd06ae 0x13bc4b78daa81bb) (w 0x72c0c182e91c6e 0x3743d58439074a 0x1bd44f783e481bb 0xd5e29f83011156)))) (q (q (q (w 0xb8a1bec18306f9 0xba44b7833306b2 0x267c0e58dab09de 0x368a06ec37d01ba) (w 0x22c420d8517134e 0x59c0d742e399e6 0x2454600819d02fa 0x11c433b80e686fb)) (q (w 0xc1c1d3832c8857 0x60c175899f16da 0xcb606e83a50396 0x1b7c64184010ed1) (w 0x223444b853d00de 0x223c1e98e3709de 0xcb4427887905d2 0x60c3c580dd074a))) (q (q (w 0xe8c53b43a7812a 0x320c3b48e3709de 0xf4c0c1878b074a 0x1b7c1d382e9111e) (w 0xcfc02f82788747 0x14bc06a81370232 0xa343e485db051e 0x14f46668a030c32)) (q (w 0x10ec61d8285112e 0x17e46588ab111e 0x15b420e835301c9 0x227433c87130d7a) (w 0x96437586e51656 0x155c12b8af30b3a 0x225c29e8c951406 0x195c3518675111a))))) (q (q (q (q (w 0x2646a0865d0002 0x220c414809b012e 0x38c29e806e81ab 0x17c3d5808101aa) (w 0xba444783d30066 0x3741d2899710f2 0xcb442781830f16 0xe8c46588ab074e)) (q (w 0x386c72088c680bf 0x35631889e708a6 0x1ff41bb80790789 0x2b2425d84c90656) (w 0xa5417b81cf034e 0x16742f2828f07ca 0x333450186190b36 0x225c22e84610a7a))) (q (q (w 0x22ac447884f08d2 0x38da03cc8cb0dea 0x33bc0f581e518ea 0x386470d83211be2) (w 0x1a5c06a89e71096 0x195c35080790c62 0xbac45581f30512 0xf4c23481cb1052)) (q (w 0xe944cb887905d2 0x213c0c1878b01ba 0xdf203cc05f065a 0x238c13a8e3709de) (w 0x104c06e83a50396 0x60c03c86df08e2 0x361a06ac03307a6 0x6aa071c5e70c3e)))) (q (q (q (w 0x38dc09e84ef0422 0x1da41d281cb05d6 0x1b7c23a83891906 0x223c0c1878b00f2) (w 0x354230803305d2 0xf4c234832d00be 0x1f7c17487e68067 0x860108cfc80bf)) (q (w 0x151403ccc611005 0x232c37a853d0b8e 0x35639387130e3e 0x171c59481d11005) (w 0x69e0d3849881cb 0x6ae41e89ed109d 0x30220e5c74708c9 0x151c1b741d18d0a))) (q (q (w 0x7ae46588ab06d6 0x2c1c4978ad70661 0x28b43bd42578d26 0x16a43c58cef0b72) (w 0x183430587890c86 0x1dea12ccac90a52 0x164516877d19c2 0x2fbc3c542758b72)) (q (w 0x40c3bf827504f3 0x176c2e08b8684eb 0x191c5668a850f16 0x96420982750f12) (w 0x40c3bf8ac90246 0x36c15f80f484b3 0x1dbc21d842d18e6 0x1e3c14b828f04b2)))))) (q (q (q (q (q (w 0x2b2414f87710542 0x35dc29884b1053a 0x1cca12cc08f01b7 0x181c30685a707aa) (w 0x14141f942758a62 0x267c7158e1b11da 0x1dec1e68c8105d6 0x16e402c8a2d0efa)) (q (w 0x190c323878b0f12 0x36c12c876f04ea 0xa843c78d770962 0xa74564829f0ee2) (w 0xca206dc1030efe 0xfcc1bb82ed13ae 0x1dbc516877b11da 0x10ec21b84291c36))) (q (q (w 0x1643be83cd0f12 0x16dc02c877d0e2e 0x190c323878b04b3 0xa843c781030efe) (w 0x36c3c0829f0ee2 0x1ca40aa84b884eb 0x17042db843f04b2 0x40c3bf8bef0f16)) (q (w 0x157412c41558f02 0x40c3bf878f015e 0x1e3c703815504f2 0x9d43c081030efe) (w 0x1dc46bb82a101b6 0x380453d40db853e 0x36c3c6828f02ab 0x17543c582a10f1e)))) (q (q (q (w 0x2cc1ca856084b3 0x171c28886ff0cfe 0x1e0c3bf87890976 0x1774327864d0bae) (w 0x9d40aa878a84eb 0x1e343c08259051e 0x556150878f01b6 0x149c2c084e904fd)) (q (w 0x268212cc65116ce 0x1e2c12c87890eb2 0x1e0c2e385bd13d6 0x36c3c681550962) (w 0xa3c14e82971aee 0x29ea12cc2a10f1e 0x9d63c7878d0eb2 0x9d613a8ce50f15))) (q (q (w 0x28fc0fb83931a89 0x16f42ee867f0be6 0x7320fbc4c90b8e 0x13c0fb850f02e6) (w 0x2cc0f1874d15de 0x1e14062878904ea 0x22bc3ec876f0362 0x1e343bf88a10e86)) (q (w 0x5ce3c787830b8e 0x1e2c3bd84cb14f5 0x27a40b98acd05d2 0x9643bf87d90ede) (w 0x55425887830b8e 0x35dc14b829d051e 0x36c3c682a10f1e 0x55651f869081b7))))) (q (q (q (q (w 0x4cc08980631221 0x5ce5778aa08227 0x214a0d8cb1b0c2d 0x308420141e38ea6) (w 0x2343d38851083e 0x1eec3f688450142 0x5243ae81430f3a 0x214c01e81e3127e)) (q (w 0x107c07f879c83c7 0x7dc1c787f083ef 0x63c5c28851011a 0x1fb442280a1007a) (w 0x1734207850283ef 0x7da12cc7ed0142 0x29aa0f1c85303c6 0x78c04682590742))) (q (q (w 0x2143ce41e38142 0x2160f18413083e 0x63c04287d710a1 0x10f4202871c810b) (w 0x1f545a68725037e 0xf3404680ad1372 0x2143f4875506ba 0x7de20780b283c7)) (q (w 0x35c19441e383c6 0x6760ce80b281af 0x1fa41e6872511c9 0xeaa12cc5f108d2) (w 0x23412c42759362 0x78e0f180850c5e 0x138c0df808d0701 0x17e2042c08503c6)))) (q (q (q (w 0x1ddc32987870afa 0xa8c09d84690ed2 0x35645f541e3837e 0x107c1318b7b0b22) (w 0x4ec49087ab025e 0x6fc44a827d010a 0x96644b80850552 0x21b41c485bb030d)) (q (w 0x9643b481e30f0e 0x22543d585dd083e 0x98c0df827d04f6 0x33940594187912e) (w 0x96600380c683c7 0x21b20c3c18710bd 0xdac52f42798066 0x1fd213fc71f1196))) (q (q (w 0x2ff439f405f80be 0x16d4535859702ea 0xa34209825c851b 0x138c131808500be) (w 0x19f4397840f037e 0x2144dd873e80bf 0x5dc47e886c84bb 0x1cfc53c87ed012a)) (q (w 0x2142ce85dd112e 0x87433e81bf09c6 0x61c4aa87c8851b 0x1cec45586e704ba) (w 0x1eac14685f70e62 0x138c02f800b04c6 0xbf433e827d037e 0xb1412c400b810a))))))) (q (q (q (q (q (q (w 0x61e33e872f0baa 0x101c3cb88db1331 0xf8441e8c3705da 0x19f413e81bf010a) (w 0x2160c3805f043a 0x2c02f81870f61 0x21402f818710f2 0x2e02f818710be)) (q (w 0x30400582731699 0x2e046800b029a 0x17e31b810508d5 0x69403b837b00c9) (w 0xbc0a481a30416 0x193c31b8862810b 0x50c0c583188183 0xbb401b80c7079e))) (q (q (w 0x20fc0458d1b17fe 0x21ec326889106e6 0x28423c889908c6 0x4162ea85cd141a) (w 0x4120a6cacf0c09 0x50c5e7410597de 0x22bc3c987a1030f 0x2c6728ce70e86)) (q (w 0x21520d2c1050a22 0x966082851113d6 0x16f42fb89af0459 0x694672825884bb) (w 0x15a41ca8854834b 0x339425d864f1066 0xb7434485d70baa 0xb4a12cc10507be)))) (q (q (q (w 0x7d466c879f0c9e 0x131c2b4856b072a 0x104c12c80870f36 0x17d42f9826304d6) (w 0x16f439886ed0e1a 0x6944da800b020a 0x14f408285dd123e 0x9666738104834b)) (q (w 0x1e7c135818504b9 0xfbc04a81d7128a 0x12dc2d185a102ee 0x60c41882fd143e) (w 0x1604005810510aa 0x1994264853d0b8e 0x1d1437c86cd0e96 0x69405986ef14a6))) (q (q (w 0x177412c8743115e 0x2820c2c00b020a 0x6162e68185141a 0x1e8412cc1431491) (w 0x2b1c504425d8306 0x9743cd844104ea 0x1d0c37f88af0f26 0x2834050877906e6)) (q (w 0x69405984c9030a 0x173400585c70a7a 0x202a0c2c55d020a 0x1f044dc8129184a) (w 0x25405180c70ec2 0x50c0eb80870882 0x1cea0d2c9eb10ae 0x9763c9841f1302))))) (q (q (q (q (w 0x13ec05081a50f46 0x15742e6800b141a 0x27ac42b85d7020a 0x22ca0d2c185106a) (w 0x177400585bd083e 0x215c41a8395020a 0x1e8a139c18513d6 0x167c2888273030e)) (q (w 0x61e2eb8185020a 0x28340d285c90141 0x304a0c3c5cd030e 0x1d842d18149180a) (w 0x199437883870936 0x128439e87370dc2 0x1e8c1358793083e 0x2cc288815d04b2))) (q (q (w 0x61c0c184f710ca 0x175c4f584bb10ae 0x614082800b0b7a 0x6145c48876830b) (w 0x1ea413a8806830f 0x2c08e81430292 0x17744e9800a834b 0x4140c28b890f8e)) (q (w 0x1d9c36f8c7e84e7 0x2a1c1f3802f1156 0x25418780a70142 0x1ea40eb8087018e) (w 0x2e243e381a504e6 0x614061830f0b9a 0x75a061c105030e 0x1ea20c3c0c30146)))) (q (q (q (w 0x4e40c38767093a 0x61406181050016 0x27ac42e40c39712 0x6140618b890273) (w 0x30c5c488928187 0x2a643e6418588f2 0x137a0c3c0c308f2 0x312c23a876d0882)) (q (w 0x3041ca818701fa 0x61406184790baa 0x30c0c18841030f 0x119a0d2c6e508f2) (w 0x1ebc139c26b083e 0x175442080c104b2 0x6944388511030e 0x41400587390dca))) (q (q (w 0x6960c280c308f2 0xf240bc81d91a05 0xc541ab859d0796 0x22ac1ca889b13aa) (w 0x1b8436f80c1115e 0x2b406281870baa 0x1ad42e5888b0b7a 0x60c42082fd0992)) (q (w 0x2c0828a5310e2 0x21f40c281a50de6 0x5e605984790186 0x142c6308d810035) (w 0x184c16f82fd0636 0xe542888689157e 0x12ec06088711082 0x175c2ea8ce5123e)))))) (q (q (q (q (q (w 0x4142de80ad018a 0x30c43e888b0016 0x1bcc35a818508f2 0x6040d287130df6) (w 0x1a3c21e401b82f2 0x22fc0638c6d0286 0x4142f8808b17fe 0x2844de83cd13d6)) (q (w 0x1d3a00dc5cd0036 0x176447640c398fe 0x1822082c3cd1902 0x25c20bccb6d161a) (w 0x22ea0c2c41f025a 0x232c51f89d9034e 0x1c3c38688af0dea 0x2f1c2b4841b082a))) (q (q (w 0x17742de85110926 0x131c29e85c7072a 0x131c26e8878830f 0x69e09f848a834b) (w 0x2ca13ec91f0165 0x2c3b2428d89ea 0xa5e1bb8804852b 0x13f20a0c1411855)) (q (w 0xa9418e42bf811e 0xb7e2e2842e858b 0x1bfa18cc2a506e1 0x5142f1431d8b8e) (w 0xcb62e4896c8657 0x153a1a9c21d1bc5 0x16d4191435d8a02 0x6e62db81b88647)))) (q (q (q (w 0x23021b5c50111d5 0x12411742d585aa 0x77e09b81de845f 0x3921abc5cb06ad) (w 0x17043fc40e583aa 0xdc61278a3886df 0x125a1bbc5930ee5 0x1724192437b89a6)) (q (w 0x3de09e80f6864b 0x982088c6470221 0x49c17142618b8e 0x7ae18081ea85c7) (w 0x15921bec4c50bf9 0x172c00f43818a2e 0xe862dd8702803f 0x2ca1d1c4f30165))) (q (q (w 0x81c0594205840a 0x82610480b2840f 0x2ca0b2c1650165 0x84405941fd83fa) (w 0x84e10980b28423 0x2ca1d3c4ed0165 0x13bc05943ab89d2 0xee01d80b2878b)) (q (w 0x2ca01fc03f0165 0xd405940418082 0xc601880b2806b 0x2ca0b4c1690165) (w 0x59c059417d82fa 0x5b60b680b282cf 0x2ca01cc0390165 0x65c05941918322))))) (q (q (q (q (w 0x2ce0cd80b2832f 0x13ea0bfc18102fd 0x171413f41818302 0x9fe10980b28337) (w 0x4a1e9c3ab0951 0x263c1bc43d59aee 0x10061d185d687df 0x192a203c2a10269)) (q (w 0x5f44f443a38746 0x2a414f82470592 0xf34223814a881f 0x84c168414b87c6) (w 0x10b60938aa2883b 0x35da00fc2fd003d 0xeac2c2443982ca 0x110600d8782887f))) (q (q (w 0x12f40ce8209111d 0x1bf413042098976 0xe3423942618e92 0x20f456e884e88a7) (w 0x149417884ac88bb 0x1da447989f685e3 0x1452d4461907a 0x342554007800e)) (q (w 0xd45f1400d86ca 0x5f402783d488cb 0xf56108819700ee 0x1e32235c9cd0ef5) (w 0x276423e448b80b2 0x22bc45582930522 0x1c8438f85dd14f6 0x20d4439825b10f6)))) (q (q (q (w 0x16e42ff82710f82 0x11f61f0855d0b82 0xc8c1b98059107d 0x11f623e84c50a7a) (w 0x125e0538d0f1831 0x306224cc165032d 0x202409244a1879a 0x21c02089c48953)) (q (w 0x6c42f44b1849a 0x16ac55586b8899b 0xa8416d892d02ee 0x17b4185892c89bf) (w 0x1332185c5a90b56 0x5fc12044cd849a 0x906266800a82ff 0x243426581831061))) (q (q (w 0x138e1da8070899b 0x2ffc71d81910b5d 0x18a20c8c2a10082 0x310c02a81a30ab2) (w 0x52418588db06c6 0x31c68d82ed002e 0x64415088dd0116 0x6c42f82bd0082)) (q (w 0x31e14685ae80ab 0x64623c8da710bd 0x37e21b1c18b0651 0x1c7c45786f506ee) (w 0x10f21bbc4c50e42 0x31c42e443d811e 0x24c48b873489cb 0x13a665883f289cf))))))))) (q (q (q (q (q (q (q (q (w 0x6ba275c00913ad 0xa6c110824702fa 0x1a1c00f44ed8dd2 0x13be34689250662) (w 0x22ac42c881f05fa 0x17142e7871f03d6 0xf8415e88610b6a 0x1392279c01b10be)) (q (w 0x13cc418804119ce 0x17142e7871f1196 0xf8415e88610b6a 0x2c126801b10be) (w 0x217c266801b10be 0x2f2266c8570036 0x18d435c44e58076 0x16d42e28855121a))) (q (q (w 0x217c1f082bd10c2 0x2a92279c8570036 0x60c41884cb0c6a 0xaf443085b50b8a) (w 0x215c00d885f07c2 0x12c402a44f389e6 0x12c04240558016 0x1040638054810b)) (q (w 0x12c64fd819680ab 0x15404a86a51061 0xaf443085b505b6 0x215c266886307c2) (w 0x13d600d885f0482 0xcf628b86d70679 0x20c227ac17709e9 0x6c42f83e100aa)))) (q (q (q (w 0x15612084cd10c6 0x13cc0e1853b07dd 0x674150813502fa 0x90431d84f50166) (w 0x20921f7c4cd10c6 0x13d42da85c50756 0x90442b80550996 0x6c42f82bd10c2)) (q (w 0xd41f744cd87c2 0x28921f7c241099a 0x303438f88ab0dea 0xf8415e88610b8a) (w 0x6c42f84cb09ea 0x15642b805505fa 0x15442e821307dd 0x15245ce40558482))) (q (q (w 0x57c24d42418b8e 0x284415ec5bd0a3a 0xfbe2de82690a3a 0xfea13bc37504ed) (w 0x9de13b83a91c8e 0xfda1bac21312a1 0x93401a819d051a 0xc645b381af0386)) (q (w 0x29c49685ab0442 0xc666d380a78016 0x6dc1a9825102f9 0x29c3bf831904f6) (w 0x5f41a940a7880e 0xcba0dbc27b036e 0x113c5a8427b8072 0x154c0be8ad28633))))) (q (q (q (q (w 0x26dc174856686a7 0xb160d482c48753 0x179c4f38e1b0299 0x292a266c203079a) (w 0x391463d4445888a 0xdfc2238cb489e7 0x111c1e68c790c4e 0x2d9c110817e89eb)) (q (w 0xe7a0bfc2d10426 0x10962468489084a 0x1bdc21284491ca5 0x1d41ad806c884b) (w 0x14ec649871903ea 0x7040e2819c86b7 0x5c60b888368383 0x2eca244c0551085))) (q (q (w 0x123631286270b52 0x27a227bc1771549 0xd4e150840706a6 0x1e3227dc63b0ede) (w 0x263c55b44fd8206 0x7d410281fd19fe 0xe3423a45038592 0x1f2c093878c871b)) (q (w 0x12961e284a48a0b 0x672285c2111b39 0x2d940b38527063e 0x1c4419f844f07a2) (w 0x18ec14682131846 0x221c296833e863f 0x18ec61182a70556 0x1c454d858a8557)))) (q (q (q (w 0x1940a883bb007e 0x84c61182ab063e 0xefa155c63b051a 0x1dc15c81cd06b2) (w 0x12243bf431f809e 0x1e2426e877a86b3 0xf4604389d0877f 0x68c1578dc71899)) (q (w 0x18a41a1823c8347 0x68e0d182470486 0x8f66648dc905b5 0x278a0d1c5ab0345) (w 0x18ec05342af8542 0xd0e0058780814f 0xfca26ec2651649 0xf346408695020a))) (q (q (w 0xc1470681ee820b 0x28fc6b543058782 0x14445c082bd05f6 0x23c14087810926) (w 0x106c20a841f0ede 0x14961ca80c50826 0xd6c4f4817d07f1 0x1d34281876f0062)) (q (w 0x11dc201811d0246 0xc2446f87710a4a 0xf8412282a1079a 0x22bc377888d0f1a) (w 0x1b9c38f86f50e42 0x173c39387130e52 0x17fc2dc87830b86 0x1dec3c4877f072a)))))) (q (q (q (q (q (w 0x10f4358430994ca 0x269431482dd07ae 0xccc1e682f706fe 0x12415c435b8672) (w 0x1d343b782110062 0x11dc201811d0246 0xd6c46f87710a4a 0xf343bf83950612)) (q (w 0x1dec1f082450542 0x1bbc446878d0f12 0x1c7c37a8721115e 0x1c4c39486e70d6e) (w 0x1e0c2e185cf0e4e 0xae62ff85b914ca 0xa8415c863d09e9 0x7f41508ab28573))) (q (q (w 0xae40fb4309840a 0x68c12142b9849e 0xd6e0b6847a8347 0x1d6215cc2b903ed) (w 0xf14059437f849e 0x1f741bb81770f02 0x170c135841f0b9e 0x93c2dc87830ede)) (q (w 0xbdc1848105101a 0x64415083cd07e6 0xc3c1c28a650072 0xae4404812507c6) (w 0xae43f18a6506fe 0x6460b6819c820b 0x24a215cc039078a 0x59c25388b9049e)))) (q (q (q (w 0x2d9425d8b050a4e 0x93c7004309820a 0x41418482e906ef 0x414182880c8613) (w 0x107c4a9430594ca 0x13ec2e789df04d6 0x16e43c185c30c76 0x29940828305049e)) (q (w 0x1032182c105014e 0x299418443d782a2 0xc160828431060a 0x13d2184c03100e1) (w 0xfe61f186390542 0x934082c105060a 0x18ec150848c860b 0x183c12882948807))) (q (q (w 0x1dea14ac305020a 0x308423b443d84a2 0xe5420f81230f02 0x1e243b787710ffe) (w 0x87421880ff0f6a 0x944182829514ca 0x1f8c532843d020a 0x38fa14ac305020a)) (q (w 0xa5614a810514ca 0x41614a816f0209 0x10dc31882030299 0x5361e685e70782) (w 0xcfa101c6310999 0x41422a844f029a 0xc161508496852b 0xc3c12782950f1a))))) (q (q (q (q (w 0xec5e0429583ee 0x29a21ec11d1792 0x126a053c105088e 0x1b8437788af0af6) (w 0x304423a85930b2a 0x11ee28883950b6a 0x47409482bb0e99 0xa043c0847b0ee2)) (q (w 0xcfc22c8913011e 0x1e240828455089e 0xa541508497077e 0x2af43b74281861e) (w 0x125c3b883bf0502 0xc3c08284590542 0xc143bf4281852a 0xc3c08284470502))) (q (q (w 0x244c0478b448503 0xa0612782808577 0x93c27d892917f1 0xfdc20680a7023a) (w 0xa5418782810426 0xf340468c6c814f 0x93405381f6811b 0xf340498c6c814f)) (q (w 0x29c22a844f067e 0x32043bd40a7820a 0x1041d642818f1a 0xfc41b14295851a) (w 0x20fa1b1ccbd1a36 0xcfc140814d197e 0x29c0828455089e 0xb940208362829b)))) (q (q (q (w 0xcfc22382bf060a 0x17c40828455089e 0xf140c5832e860b 0x28ec16a418b933e) (w 0x1a2424d84530456 0x1cec33c86f10dce 0x124c139873d0e6e 0x1e0c0c587810a22)) (q (w 0x1dbc01c826b083e 0x16e41a084470576 0x1dc43c283850be2 0xc143bd82e508b2) (w 0x113c19f80a7029a 0xc143ac810508aa 0xa541fb414d829a 0x41422a844f067e))) (q (q (w 0xfc25483d68317 0x62c3bd828d075a 0x1164223814d0426 0x41422a844f067e) (w 0x10f20a6c24d014e 0x12a43b7418b857e 0x62c3b8877b0246 0x113c22c814d049a)) (q (w 0x536053810508aa 0x53404687e30ef5 0x41422a844f067e 0x7dc127808d814e) (w 0x20c2046c08d04a2 0x41422380a7197e 0x111c0468da7011a 0x23441887e3020a))))))) (q (q (q (q (q (q (w 0x2360828447014e 0x1dc2053c64706e9 0x7f409481950152 0x142c164874d040a) (w 0x1e32082c11d01b6 0x536131828514d6 0x44a0c5c17d1591 0x50c164411381a6)) (q (w 0x152453e892683ef 0xa560ed81a08457 0xc163e28543124d 0xcfa197cc610041) (w 0x160c2d3855506aa 0x9e441e43418b16 0x69643c81a5097a 0x90a13cc3a70ba5))) (q (q (w 0xd5615181af0442 0xd8e3d180870f05 0xd021bac1810bad 0xfd21a0cbd50a46) (w 0x31cc14e86090cb2 0x9c5b0429d850a 0xa76321829c87af 0xe143b3813107ad)) (q (w 0xfc60c3878087af 0x36ec010c02104c1 0x59c018831e87eb 0x514108850b1aee) (w 0x16ac6e4862282cf 0x2d6a18fc243048e 0x17a41a0443d83fa 0x14a41098bd50756)))) (q (q (q (w 0x6cc19743418c8e 0x124c6dd82610f8a 0x12f446585c70a7a 0x14540e983f48367) (w 0x329436f86e70bca 0x11d464889ab090e 0x103a0e9c4bd0a7a 0x23e469e432f826e)) (q (w 0xc407b43f58716 0x3de09b8a910092 0x20f43b488f30c81 0x5f42be827e881f) (w 0x12401889e900ee 0x84c0a2832b1522 0xd4e31d835280ef 0xf560b6803107a9))) (q (q (w 0x111e51782051aed 0x249a227c0390339 0x1c4c17d8cf100f2 0x177c2f085190dea) (w 0x1b7c37285930b36 0x26244f889711456 0x20a4441883d072a 0x1f14010880288f7)) (q (w 0x8629e85c71a72 0xfec46b80e10235 0x2a414f8afb08ae 0x3946a380210f92) (w 0x1b9c37a88cb0e26 0x26245c686df0dca 0x4b4441883d072a 0x8643c853d0f56))))) (q (q (q (q (w 0xfcc14b803901d9 0x80c44b802111da 0x6942148e1b086e 0x1e2c447858d079a) (w 0x19b2010c71710be 0x1aa43e48453019e 0x1a241a782e114ba 0x1bc4373894d01ce)) (q (w 0x1cf439b873b0cf2 0x1a2c288889704e6 0x11ec187803310da 0x220c2c68879034a) (w 0x16f4040812d1052 0x1eac010889504d6 0x86447885f0f16 0x3961e6808f1269))) (q (q (w 0x2a410281fd06a9 0x394010411b865e 0x80e225864881cb 0x2d214bc4550575) (w 0xa5c0d180950452 0x1da44798b4905ba 0x1b8c28586730d66 0x11ec4c482630dd6)) (q (w 0xa840d285bd107a 0x49c43c8b9b112e 0x1634447811b0f92 0x16345cd88970952) (w 0x46c3e48127111e 0x89c57041a390f2 0x68c44a4227930e 0x217c3c5802101ca)))) (q (q (q (w 0x148c6558b6c8043 0x191c10983410756 0x91c0c582ca81cb 0x68e054829f0317) (w 0x12e4295827716d9 0x191c109818b1aee 0x180c30d4277879a 0x4400a8b4516da)) (q (w 0x84c564817d032e 0x8fc24c40158062 0xc400a82cb1aee 0x544323821304ee) (w 0x2de410986470346 0x5f46bb821a802b 0xeec01f827f041e 0x100a107c213051a))) (q (q (w 0x86e1ec889708b2 0x59410d828d089d 0x91c110817d035e 0x84c054829f15f6) (w 0xed403283088437 0x1b740e3824908aa 0x134038406589da 0x1361248157076a)) (q (w 0x15440f884e30d89 0x2d9431385ed038e 0x194018804d13be 0xa8416282ab02a2) (w 0x225c31d840d080e 0x84c10d87c9180e 0x217c00a8895025a 0x56010878b0f56)))))) (q (q (q (q (q (w 0x33c1a481210739 0xa4c07380e91a7a 0x201c3ec86791196 0x17742e3873d0e62) (w 0x732026c26b0f26 0x14ac077806582ca 0x2de41658d770972 0x1c610982850c8e)) (q (w 0x192077c0150042 0x91c0be819500a6 0x2bdc2e388788243 0x2d404a8121051e) (w 0x98c28786eb0ce6 0x17745bd88b308ea 0x46c3e481270426 0x225c3b488f3072e))) (q (q (w 0x192090c83d06a6 0x84c2858d77009e 0xff45ba8584809f 0x34f447b822b0a76) (w 0x21b445b88790b8e 0x99410988291106 0x22d42878b7b04d2 0xa342c685dd0b7a)) (q (w 0x1b7c465812105d2 0x22d4287804f0812 0x225c5bd82630bba 0x1f2409385bd06a6) (w 0x2dec114858d0236 0x1f2409385bd0b1a 0x13e1a988970236 0xbb419c830701ad)))) (q (q (q (w 0x2252032c1250072 0x8400a80ef009e 0x5656d885f0f16 0x1cc44658a0310f1) (w 0x163444b85dd0bee 0x2254135888f0b7a 0x1eac0a580150206 0xecc2474021802a)) (q (w 0x53c1e1858f1346 0x542198716809f 0x16cc29b40218042 0x3be1e282b9095a) (w 0x225a08dc16d1b11 0x13ac0ce412187f2 0x21e2092c3ab02da 0x11402388290482))) (q (q (w 0x232c328804f0ed2 0x33c06680e90e62 0x1cf433c811f01ce 0x16f413585dd0bee) (w 0x1e2c0408103112a 0x1eac22887c90b1a 0x11600a80211afa 0x72403981f112cd)) (q (w 0xb4414f8d77038e 0x19441de814f14e6 0x540228120808f 0x48c40340158042) (w 0x2f400881968043 0x84c0a4803b03ce 0x32fc1fb80148023 0xa8c1664015802a))))) (q (q (q (q (w 0x13e31d8490808b 0x264409b82050089 0x16f41358184808b 0x33631b827880e7) (w 0x16f42ee85111165 0x21f443d8865072a 0xc410b412190ee 0xfcc696849f01c2)) (q (w 0x1e82070c211079a 0x52e3d787a5030e 0x1d7c3b68763030d 0x115c489871682af) (w 0x52c0ab80e181c2 0x3843d6414b83c6 0x52a0abcbef0332 0x2fbc0ab85bd163e))) (q (q (w 0x61a0a5c39503c6 0x1f343df87c30f6e 0x4b4098814b0a0a 0x52e0f18bef024e) (w 0x21ba0abc0a90941 0x34b20c2c89903a6 0x66638b88db17ae 0x6141138b9b10e1)) (q (w 0xf841ca814b048a 0xf5a0a5c1e317de 0x142c04782750e0e 0x2dec57b8263051e) (w 0xf3423481570332 0x224c2e385d70976 0x2fbc0a588910b7a 0x1ea4070876682af)))) (q (q (q (w 0x49c09681310f8e 0x78c090814b02ae 0x38600a858d17de 0x1e243c783f10f19) (w 0x38406287850f06 0x38600a8bef03c6 0x38607084790029 0x22bc389851b0405)) (q (w 0x1b9413282690dde 0xe544c489870dc2 0x2192090c5110926 0x6620a5c4c709a6) (w 0x1284054895b011e 0xdd423c8bef08d2 0x52070c01501c2 0x78c419415797de))) (q (q (w 0x21040ab883f0d16 0x20ec00a88350b1a 0x92c00a847901c2 0x2f1a070c0e10ef6) (w 0x1fc29e85c70622 0x215c43188550a22 0x16f40f1814b13d6 0x55c23c813906c2)) (q (w 0x4e600a858d01c2 0x5409c89eb1061 0x55e125813981c2 0x3840ab816f0efd) (w 0x38600a801b0272 0x38209cc68b0f01 0xe120abc01504fa 0x92c2204185861e)))))))) (q (q (q (q (q (q (w 0x1e3450981388333 0x664125878f17de 0x542c6830f070a 0x5423c815701c2) (w 0x2bda070c0150036 0x4e60938b7b16e6 0x560708b890029 0x20f44278535112d)) (q (w 0x213a0abc01501c3 0x13dc39141998a12 0x72617e853d0dea 0x1da4479812b0169) (w 0x66600a81988257 0x1b6c1a8834b114d 0x1b4444e41cd8846 0xc040e582610b3a))) (q (q (w 0xb2402d8ac883cf 0x217c14f813d0fee 0xc0c016405b8206 0x1f2404c8c47016a) (w 0x20433481d300b6 0x20a40e686bd025a 0x79c24985bf1106 0x14f438685fb0ce2)) (q (w 0x1b7c64187690422 0x2254081885f0d36 0x3782016c015109e 0xa14366850b1bee) (w 0x105c38587ab0e8a 0x320c3b487e1005a 0xc3c154869b0dbe 0x40c42f803310da)))) (q (q (q (w 0x225c00a884f112a 0x1e2c43c81a515b6 0x10440bd84b2805b 0x1a0c10f87310dea) (w 0x12040d7417b8d7a 0xa7c4f482c9040a 0x79e2f880dc839b 0x7c61a58345114d)) (q (w 0x72e2ee83010395 0x27843a286f91669 0x14f42ee877902f6 0x72c24984bd0a22) (w 0xaa4441882902f7 0x7c400a884f0f16 0x14f428884bd0926 0x16920e5c5bd112e))) (q (q (w 0x1c2c2a68743044a 0x21b424981cb07fe 0x5442782a903ce 0x21e444b85dd0b7a) (w 0x2b6c4478157005a 0x1f24108805a805b 0x102423687690fc2 0x2b6c34d86df1b5e)) (q (w 0x40c0cc885f107a 0x21e40d2802d0f16 0x223c00a884f112a 0xcb40d0405b912e) (w 0x22ac4658df715be 0x213c1b9883c8333 0x37443641cb802a 0x72c2f8881900fe))))) (q (q (q (q (w 0x225c016805b10f2 0x14ec4d5402d911e 0x104c463850f1992 0xe5461d87ab025a) (w 0x16e41e810310be 0x22ac46c8dc30f91 0x26244b486df11e6 0xbf4096839500b6)) (q (w 0x21e40d287ab10be 0x225447d8c3b0206 0xb4307888f109e 0x16e3c58015107a) (w 0x131c20f812d08f5 0x9bc00141cb907a 0xccc02e81df00da 0xa8415f808f0092))) (q (q (w 0x72a001c287026e 0x103a02ec5bd04d6 0xafa036c7690262 0xb4143800308b6) (w 0x223c263885f00da 0x5441e884f05fa 0x10b43e440038f16 0x217c02e87ab0006)) (q (w 0x223c3c58015109e 0x36408b4003907a 0x2b2c23487c911ce 0x18f415086250bde) (w 0x303c57789c880bb 0x19c409580b5029e 0x17404c811f0f2a 0x213c17e87ab0102)))) (q (q (q (w 0x17bc565883d002a 0x18f4313853b0c4a 0x189c64980a50542 0x20f444784c70f16) (w 0x21e4001863d0542 0x123a02ec02d00b6 0x1ad4230814f181e 0x1f244d1845d0d9e)) (q (w 0x2b2c02e844d0892 0x16c3c580030c7a 0x131c00a884f05fa 0xb441e888f10f2) (w 0x84401f8d4a8007 0x1da4125894d027a 0x1cf41c4839b0cf2 0x9ac09682731456))) (q (q (w 0x22ca02dc5bd0102 0x1761cd81311866 0x1da2036cc331169 0x4b44d5839b0472) (w 0x794287836508be 0x1eac42f853b1926 0x69433786d91b32 0x279c6f888c70066)) (q (w 0x30ec081888d1992 0x223c44a88fb0bce 0x31b2052c2a10c1e 0x29e471d82b3011e) (w 0xa8456d81cd02fa 0x29420f87ab026e 0x1e2c01680030826 0xb8434440d9802a)))))) (q (q (q (q (q (w 0x1af437786a7022f 0x1bbc08b414f8dc2 0x84458741178dc2 0x11d43b48389028a) (w 0x1a9c56d81171906 0x2640938d9f0d7a 0x107c3d580d90f92 0x220c41484150836)) (q (w 0x374436830f109e 0x104c052888f0be2 0x1e2c016800310f2 0x112418f40d9802a) (w 0x4fc055848501bb 0x18f45658425073e 0x104c15080d910be 0x36600a802d0006))) (q (q (w 0x225405289e716d9 0x3ac4fc8912814b 0x1f2416480f713d2 0x4b409382110f56) (w 0x1740368769023a 0x5a02ec88f0542 0x23c01c805302ca 0x1f2402d87ab05da)) (q (w 0x17404a809909da 0x36442785cb15b6 0x21e405285110b7e 0x223c00a878b005a) (w 0x14e001803310da 0x16e06e863d0fd5 0x18f4212813f0156 0xc00a805310be)))) (q (q (q (w 0x1da2001c02d0542 0x20f44e583971b86 0x40c42f8015109e 0xb3c42f87ab025a) (w 0xc3c586470206 0x27a40be82ac805b 0x85409b8adb0592 0x2b7c3b4853b051e)) (q (w 0x1b7c3a48bbd173a 0x10d445586d10f56 0x265c3c580030356 0xbf401688950bba) (w 0x20f400a884f10f2 0x176228885e80a7 0x14e44b800300a6 0xbf4096841f0815))) (q (q (w 0x1e2c41e8015109e 0x268c1d881a680db 0x15fc3d540a593fa 0x1b14052885f00da) (w 0x14c31d89fd0562 0x21e417e802d112a 0x5441e8003109e 0x14e31d857e805b)) (q (w 0x1b610986470315 0x12da009c1370025 0x21b410480b10dfa 0xf4c00283970a76) (w 0x5942ba87690c46 0x1b1409e85ab05e6 0x221c2068d7509da 0x2dec44b863b13fa))))) (q (w 0x1eac135841f025a 0x1b444a85bd0026 0x91c553817702fa 0xa7c04a80030426) (w 0xbf44cb878b005a 0x20f400a884f10f2 0x16001805d15b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220456510701574),(1,1117024659184746549),(2,9150485867906787639349),(3,1044961022396891273),(5,1253428),(6,1031448573240705165),(7,115465624317563632901488743),(8,77380587593289197117644840),(9,855780697901883549),(10,14429388853),(13,2039961),(15,124832438029156795439194152),(16,38388006895676051561898013),(24,9731907624),(25,136354811420792),(26,10268778536),(28,13490004008),(29,84122371432488),(30,140202094755926),(31,110510650499112),(32,110511187370024),(34,1153024869371453480),(35,132506252083345),(38,95044101696332306989392309949884281272656528949878804),(39,1148550407943069849),(40,61146779990770191806619566153929130000),(41,140203907080349),(42,123155570753623),(43,47522050972915565068371924547673440273),(44,16979533911),(45,9445881515600766288022),(47,1148554809076859040),(48,6241689621),(49,113260906021007),(50,1085485721186443304),(53,130869171668525777130995720),(54,1139543209627795496),(55,1860056472475066390),(56,139104395436072),(57,37783433305404294717218841),(59,1085488467012624424),(60,7464813136390581461053062255345711),(62,15089733919008555704326),(63,14020097521898996146268),(65,594278926820349149864971608200),(66,95118360256657),(68,7221384605554346991262563148832790),(70,17114521721),(72,10537312308),(73,1220660),(80,117658012811350),(83,1139543207413227560),(87,1144053401694109768),(89,1044931881714384936),(92,107598678099293235598630948),(95,720663361822556296),(96,141303955308640),(97,106391228158810042308747292),(98,548888),(99,1085485171430457384),(102,140204444524584),(106,113945944480637461352546351),(107,8892312538760978399368),(109,12819038232),(111,21104030033899525819792409015706091549),(112,9372063014107798372472),(113,1148557008167469247),(114,9335169526511141060648),(118,114362699792520),(119,623994323798536166896672473128),(123,990879339733196840),(124,139104395599924),(127,1286196),(129,2072801),(130,532371042199197645394992701464),(131,66527970263092),(132,140204713058493),(134,487305287043602413890328299680920874065986),(136,9335178533710866284751),(137,470473738372440167657258533008),(138,123703179214920),(141,623994323909329218577613520936),(144,170159960915535338625214610408742555394080),(146,1085493418707517480),(149,5679688767733557450794167292837908),(154,140753663148220),(156,42538865883682103891220059916001861657),(160,86321931665553),(163,1004420375453565079),(165,125351909728329),(166,467988790796675840194789474328),(167,480499473571974009355332828949734700417090),(169,56826890406608876833274516420419928089),(170,1000370404307623117354906796076),(171,9372063014106858192949),(172,140203907088436),(176,16912449588),(177,8449626707038510940296),(178,11611185192),(179,594280438125197637783815069736),(180,11073388584),(181,21103644591356310488466181659103166495),(182,15369281576),(183,1843241),(184,13577884612119143186529),(185,1153025970695037073),(186,17047003262),(188,77380587624843534990278776),(189,95044101763244070989840180816795421133044393965846553),(190,11745419304),(191,1153054008510103712),(192,1080992018976014377),(193,15369576601),(194,16107774064),(195,21104030014092485154350856366438498357),(198,1153025968950190230),(199,117658012614742),(200,1044961019443609640),(201,6653432572926306143540192479879238),(202,11678351510),(203,792724804889280552),(204,68623971457936622744946200098485141529),(205,513182366088770383983095915480476465832006),(206,1044931881580167208),(207,138554573168781),(208,3910993502291873857566),(209,9445872494654327611432),(210,136347495833705),(212,1135011021691519029),(213,103372308125991633848950806),(214,905332389907071057),(215,12483674284),(216,314473646569695678180823875606),(217,39099774403439946965214399284357444064462909014047),(218,14020097521899533074492),(219,12684001320),(220,1032480380771010924905849700397),(221,138546787024920),(222,7159948112750666827519011227639817),(223,16980090932),(224,1067480666646577192),(228,8376949640861404175202535732863049),(232,8194979880610552248876701187375110),(233,2576145826152975343767179460149280),(235,10537345174),(236,14020088513050675093573),(240,1153060607593250976),(241,16711983144),(244,2576175538225075449395465035399212),(245,124826276911221665302241359),(246,1153018273375453327),(247,1148557009375445212),(249,1540287703248216071),(251,855787295105851545),(253,139104395952180),(254,11879702568),(255,12986944727637813354513),(258,11879686184),(259,97318390079528),(262,10537345160),(263,9445872508949656379432),(264,11879456808),(265,16174686248),(268,210017862017075),(270,1466420),(271,4237311749177297981555786200275051154778791982),(273,1117010913141358622),(279,995392285209403528),(280,12987070831176427577376),(281,141574580437472459415200922996715186028569),(282,67708074110159691688689817),(283,97867541938228),(285,103365100077108),(286,1148557009308205206),(288,7748194943147648886139772580872236),(297,16711024712),(299,58488181990136718437635641173608759325),(300,13490167961),(301,1693419988130267223),(302,38388006967742992791019549),(312,139102583201894),(313,14020088505352818434077),(314,1080973871396167761),(316,140754200338472),(317,1044949476249731112),(318,16711753768),(319,1085495064686297128),(320,7933023273189923946520),(321,53198639593173151017402460),(323,140202430685341),(324,1540295949585424403),(325,114852565098911131977089069),(326,132506789158952),(330,4095654600562530680862),(332,14430052509),(333,17114325164),(334,1139547610292125853),(340,139654620700759),(343,1153061704151802001),(346,12819243060),(350,107599010100150317097590829),(353,99136086636478846428848196),(354,9408974517200865165365),(362,3911115110478942634053),(363,63473212974270073147089584539260395550),(364,16711123040),(365,17114120342),(367,1693419987123494985),(369,2535593389368748322620184807596057),(371,70126147069782688925884552),(372,16175112393),(376,1085495068914720932),(381,108203214796074095909396553),(383,14648255090474969800735),(386,4259615217133325895051791729080396405128134687),(389,77078319289972422079643801),(396,631425590627325427786936713364),(398,4686036006804967432233),(399,9445881515599491219606),(400,14161658060),(401,572025880273862760),(402,38386973855493774584840214),(405,17181155473),(406,1720444885033213999),(407,968370687579496488),(408,15053020595190753755202),(410,41875550200191547358391129371195637864),(411,1585329197751697481),(413,1693419988264558693),(414,63144982739655388234294234751724757062),(415,14631420108),(417,125351036878872),(419,114860939934234694537453645),(427,15237519568823500070991),(428,123159664394264),(429,1031410636062523432),(430,38085258954455229361668140),(433,81920461602840),(436,136902686973977),(437,277332120254960645426268094510),(439,7646782895130054720405976321114141),(440,314474553374939051565414326297),(441,572019281995948105),(443,1026904286045216821),(444,1153061709118554284),(445,309519165702432890982991708228),(446,4686017994056396496983),(447,1080947481573662773),(448,812186593374793230410540695601),(450,16107044936),(451,12987016787981905403921),(454,1585329197751590944),(455,14362288247),(460,1860056470931357718),(463,123709689569481),(464,440751388853116100960460701748),(465,136905372737576),(466,1876020),(467,136904835899432),(468,1135039605571002473),(469,132506789388328),(470,1085495067304075400),(471,1080932088410931287),(476,1153061709319733421),(479,8855337958877063618584),(480,140204713058509),(482,128108474212392),(488,720662262310830103),(490,8449545622452935204904),(492,4686035998005518401565),(497,15101255881),(499,188022327394326),(502,1148557009375502556),(503,37783433336941040000999469),(506,38387896242242554662821920),(507,14430044313),(512,16712081448),(515,140754603090108),(517,3579082729298824790038),(518,140203907219616),(524,87971467567249),(526,1153054008509988904),(528,17114833069),(530,1153061707440529568),(531,140753662902324),(533,29319845596797891818766356),(535,1693419988264460361),(536,140203907596340),(538,4612235510911798059033),(540,12819144744),(542,140750106255400),(543,72846562344935913623519272),(544,16710942744),(545,2251609936497299083896645445173292),(546,9445818456959310553295),(547,1153026518706004008),(549,14020088505353087230043),(558,846825948168123464490605076505),(561,16711950460),(562,15100747816),(563,1711436585126035516),(565,7379409281793667956759),(572,2089209),(574,60452120723882431667167285),(575,193524851810384),(577,136903559970902),(579,34156213156237183216386080),(580,123159664861280),(581,684615321202122776),(586,1868003),(590,4686035998005518376977),(593,1117024659184681001),(594,8707894651363880632360),(599,33854018585804027585839148),(600,7748425235761827217448),(607,11945893927),(620,1135037413527748797),(622,14020088509750529450037),(623,108208306736975426899206245),(626,5903647236803349585960),(627,1761332),(628,64987511369152913225580680),(630,140199276494888),(631,309074531237208836918433651656904326404780666013630504),(633,77380587593332633128894628),(638,123705259687960),(639,4612208489316584390716),(643,140200350449824),(644,9150157083690895335497),(645,855787293830684712),(646,1010191111911895880212456988738),(655,35666890756857257301090326),(656,7139670653092861137392399686975494),(660,139104395952302),(665,7895909093815544946774),(666,9150665994297548660809),(668,1135037413527748780),(676,314470321470415540720478142508),(677,32040223973969267557703746),(678,4686036006804967432252),(684,131957436039342),(685,139654017433774),(691,1135017065582633065),(703,140753662894237),(715,4612231011163079073852),(727,127557711765640),(767,131954818097257),(768,7637744766371566289032),(789,17114833145),(793,17114800369),(799,114861087508177387602190381),(802,13023869747030877872166),(810,216058464190470),(815,224854557212678),(816,137454121795771),(817,15385147571205036466236),(818,3547445),(819,124826092412252981700476978),(821,3547409),(825,3547417),(828,3547421),(829,3383583),(836,13134644792563942072388),(844,58488567378209362339718681320772436000),(845,15237582624166152822871),(846,1153060608935755995),(847,12617924660),(850,4464634540025174368278),(851,3252549),(853,14942340130748496445506),(854,77078245304819051872379030),(856,16845930644),(858,3481929),(859,3514697),(861,15385134047211947704346),(862,14610298737421724516418),(863,15827855904980976943130),(864,139104395706528),(866,1117012568181407864),(868,34155954870289455863037974),(870,3449175),(872,3514711),(874,14020088513050473963580),(876,77380587633869427754893516),(883,3514721),(887,3416421),(888,3449189),(890,3383655),(892,3449191),(893,3481959),(896,1589875680345776150),(898,1022576859977026959049560178710),(900,37783285731457754636795936),(905,3481969),(906,4612208489316584226848),(907,1802455),(909,38388006967746292936515613),(918,12617809972),(919,11007107124),(922,11007066164),(927,17113989172),(928,9298185900393027739715),(939,1540148),(940,1080947481573662744),(954,37783285731457754636484630),(956,1720444885033402455),(969,14020097521897922011165),(986,14429708340),(994,1720444884563222559),(999,37783433336941040001228877),(1001,140748159852596),(1004,38388006990260990189674525),(1009,14430052404),(1010,13134545706772720951337),(1017,11678154804),(1024,15101288663),(1032,684628515542695960),(1052,1720444884563238971),(1082,1540298698364862486),(1091,1153061707037786271),(1094,17114833118),(1101,1540287703248683081),(1104,1720444885033467966),(1105,15237582618667453587518),(1109,3383639),(1110,12654934852911363571780),(1111,3416445),(1114,37783433390988083753353248),(1115,4612235513113774497824),(1117,14093884498193834369086),(1121,66498963579883554308522124),(1124,16980582632),(1125,3383679),(1127,38388006981251043833659452),(1131,119858781192347),(1132,1540278906014392345),(1133,1135030266232430748),(1134,10671562888),(1137,140204712886460),(1139,1116981226327769118),(1140,141303955308668),(1142,981902929958609095),(1143,9408555634605287456910),(1144,3579060206902842753046),(1145,9150485859658302169097),(1147,38387896309803697107075104),(1149,141295700902008),(1152,8596867351469420511256),(1154,35666890761363059643039776),(1155,120410952949910),(1157,8855446083207178076304),(1159,88520953937948),(1161,14832746653),(1164,1085491220020011167),(1171,262470492037476332793191841836),(1174,17114218646),(1175,12986944719391476154397),(1177,9445872497403912134830),(1180,140752723501216),(1185,5756068777312087449624),(1187,15237582619218283257929),(1188,309521584181288440345229762577),(1195,1585320400517324825),(1196,1585335794820964381),(1199,87971467567240),(1204,257520848017045989606123896840),(1205,31435650338658765257310216),(1208,309521886338924839761984585760),(1210,11990861078954968186946),(1213,9298059802902398902359),(1218,1715924790516776992),(1219,309519165702428384634585186336),(1221,37783433390982036103594016),(1224,140749300818077),(1225,1585329197751205905),(1227,16643973207),(1233,1117016417478754424),(1234,99136086640987943144570948),(1237,34156213174255431157678112),(1247,38386973855493775927328800),(1248,1153061709319880894),(1249,1855551772463177753),(1253,3579060207452397240342),(1257,4612235510911798075421),(1258,15237479035876024066086),(1260,14020088513050473570349),(1261,1585320401323008073),(1262,34155954870292205582041161),(1263,140754603163870),(1265,1153025970023899281),(1267,17114833103),(1268,12685000861),(1269,2040033),(1272,309520072839514945129158246432),(1274,1153061704957165713),(1278,140203907473567),(1280,11946737823),(1282,2150128559605231334346751075393563),(1285,8892267476372868399240),(1287,3121509),(1289,16711983305),(1290,14430027926),(1291,1148550407943086233),(1301,309520072655047512638869700640),(1302,314473344264683517546634403869),(1304,140753662902429),(1310,1148557009375166637),(1311,1711436585125765173),(1312,1148557009375322301),(1319,1135039055815188585),(1320,900805695502098460),(1321,107599010140683813456879657),(1333,4686036011203080978492),(1334,15200585535083281694728),(1337,140750106132625),(1338,131954817966121),(1341,572025880273813566),(1347,8855401035659521876039),(1353,15101141149),(1355,125909182669001),(1359,31435650370187261385113608),(1361,279805582297411222430007156761),(1362,886400735498763035596462563366),(1363,15235268758),(1366,16040476847),(1368,108203214782563847118823462),(1370,963874785003290776),(1373,7707630123941009637078583111696412),(1375,13208332683068834390054),(1380,16980091054),(1381,17114603739),(1382,16712081637),(1384,12987070831176628543513),(1389,136349642825769),(1390,12618036865012607475737),(1391,1720444885033214014),(1393,99135754568056224639950865),(1396,126035128867289459990429732),(1403,38388006990260992203014176),(1404,11946680470),(1410,125357748330601),(1413,9445881522749135356024),(1416,140204712902846),(1420,3137817),(1423,76170738873498934113280067),(1424,14020097521898996146236),(1425,1153061709319626942),(1433,14020088509750529368109),(1434,108203214755541699464142895),(1443,99135754491495030974652441),(1454,140750106263711),(1455,31435650392705809278074888),(1456,31435650338658765123092488),(1459,16174760113),(1462,1139547059999326328),(1463,38388006981253790800543773),(1466,9150670547930928717944),(1468,16980517024),(1469,38388006981253792948256800),(1470,77077913376036608451936413),(1472,111225787599528250737033264),(1474,17114833056),(1475,38387896309796549945704480),(1476,2040049),(1477,77380144848956865694474416),(1479,279807093712985204193264795680),(1484,7727890247903576009709022910128169),(1486,1720444885033468014),(1490,108203214755541699263078479),(1493,8818588620008420090052),(1500,37783433390988083752837145),(1501,16712081609),(1504,10738671752),(1505,13490192537),(1506,9445746389468392456351),(1514,9445872513900143747292),(1516,1153024871183392913),(1523,1148555360645005502),(1527,2072825),(1532,37783396443450690538569757),(1535,14094508185),(1539,4686035998005518393373),(1544,36574359997423613681147936),(1553,77380661380308926490812592),(1555,4686036011203013828681),(1556,886468435639809360009598935078),(1560,120960373268628),(1562,2535593389368158004291826824249366),(1564,42540427899121530436320076342999105568),(1565,17114833053),(1568,17114800360),(1569,8265145769249180598430),(1571,33249297426094277419122710),(1572,107598678076772488547999780),(1573,1585329197751197713),(1580,140754468946077),(1597,9335137996365948010660),(1598,309519165997544756919495245870),(1599,1585320400047562769),(1601,1585329197751148561),(1606,6936768493220676116621),(1608,38387896287281850679427104),(1617,7379206592873072615491),(1630,13490135190),(1631,14430052505),(1633,3800484190580187119638),(1634,279805884528888644087987830792),(1651,1720444885033427047),(1652,124809335308436),(1656,279808000370424893023302664236),(1657,193520556679200),(1662,32038674249289998237229062),(1665,32039854985043497655091206),(1674,13909417055807807037519),(1677,14765596825),(1680,12618144951404268347417),(1684,32040334654438657617354770),(1689,720662262310944904),(1690,38388006954236044213149769),(1696,1842020080779730967),(1700,1585335794820947993),(1711,881448370804924729788666912789),(1723,1564844),(1724,107603142224867673034735652),(1726,16175079581),(1732,623994323909329218578687361160),(1741,12618469227620205215766),(1743,34155954870289456265691158),(1744,141303955308646),(1750,37783322710517593846284320),(1765,77380144857966263972503728),(1774,1693423287000694837),(1780,131956697145449),(1783,139104395403409),(1785,8117414157133615939737),(1786,1720444885033492590),(1787,12618104421206980812825),(1792,1026904286045216792),(1795,9445872460014408704024),(1798,139103053660364),(1804,1008928926440464542),(1805,16980353230),(1806,1540295949854367766),(1813,16980336836),(1820,139104395452569),(1821,14161526950),(1823,1008889887535661097),(1825,7010564445374929100873),(1837,702645111599407137),(1839,12987210473002788159519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb60be803904fd 0xc9a02ec28d1592 0xc345ba86c505ca 0x2dec44b89fd110e) (w 0x98c02e8895083e 0xa3414f80150596 0xba443685bf0426 0xf6444a405d8f56)) (q (w 0x17431d8647112e 0x1400187ab025a 0xb4009405d8f16 0x84c146829f00ba) (w 0xb656d80050006 0x194448c8bc51345 0x14016885f11ce 0x742002c00301fa))) (q (q (w 0x147c43686ab0626 0x39449788f11396 0xb617e88831052 0x32c1a4838b1a05) (w 0x39c074846f019e 0xb444a826b083e 0x20a404080b5004a 0x49c04c80031106)) (q (w 0x213c00287c90f16 0x18418b4025802a 0x23cc1cb80b508de 0x21b2016c83d0ed2) (w 0x17d4287851d087e 0x14ec0f4838904d2 0x2e744e585dd0f8a 0x514206889708e2)))) (q (q (q (w 0x1eac03888950b7a 0xc4148213004a 0x1f243c581270132 0x5442782fd000a) (w 0x1b7c3a4802d15b6 0x19e445786b50df6 0x1b3c45586d10ce6 0xbf422e86d30d96)) (q (w 0x49c04c8879132e 0x213c00287c90f16 0x542012c015107a 0x191c0388b79041e) (w 0x22dc694402d912a 0x37dc14483e90b3a 0x49c04c888311b2 0x265c43c87c90f16))) (q (q (w 0x14234802d109e 0x94174886d002a 0x35243d5405d8006 0x11a4012802d0f16) (w 0xa2a030c003000a 0x1de43e2854904d2 0x101a038c5bd0bba 0x1c444b863b16fa)) (q (w 0x1d24030877519e6 0x22ac36888af0dbe 0xba4436805d0d96 0x1e2c09380991052) (w 0x21e4109828d0f92 0x94016884f132e 0x54001800508d2 0x22ac0d5402595b6))))) (q (q (q (q (w 0x1eac040812b0ce2 0x26443c8d7d008e 0x5442780050f92 0x84c012885f0f16) (w 0x1872016cadb0006 0x8c14780b51632 0x14e426c81c10596 0x17741748bab05ca)) (q (w 0x265c08188950132 0x14ec5c58015109e 0xb41db828d0b12 0x47c04082130ca2) (w 0x217c0018d7d0f56 0x1e2c00287c9004a 0x1b141af8326800b 0x225c5658c23061a))) (q (q (w 0xa341098b8b000a 0xb41db8651002a 0x2b6c001802510be 0x1628488968007) (w 0x5442786c910f1 0x12012c88f107a 0x5444a884f170a 0x9408e883d111e)) (q (w 0x7f41608932800b 0x38645884025858e 0x179c47186d9056e 0xe2417b80ec805b) (w 0x10444181d3188e 0x14f4019886d0926 0x11e0208bc1023a 0x22344f38c430059)))) (q (q (q (w 0x2f04023889711f6 0x10446e8879034a 0xc447884f08d2 0x5444a80050066) (w 0x28141e486ba805b 0x15c1498611124e 0x172433d88cb0f8a 0x144c389856f0dbe)) (q (w 0xd9c37086e50a2a 0x104c5b68473171e 0x1da41cd81f91a36 0x4740a181490f56) (w 0x20a446e8bc10f92 0xcc43684d51106 0x2254447884f006e 0x117a02bc003002a))) (q (q (w 0x22344f3869d0276 0x15c44b88fb170a 0xc0028033005a 0x1600a889508d2) (w 0xec0a481ed00e9 0x11d429487690712 0xc9436f841318fe 0x1eac09182130732)) (q (w 0x20f471c87c9014e 0x2dc71d84b0805b 0x2b24036817d0176 0xb414786c10596) (w 0x31a016c2130c8e 0x213c016805d8082 0x432016c0150006 0x1b3c4e586fb0722)))))) (q (q (q (q (q (w 0x6ac47882fd0a3e 0x1744278829107a 0x48c0168879132e 0x29c3e4886d0f56) (w 0x213c0018e3901ca 0x1c12016c55d002a 0x31fc4e586df05fa 0x1f2408e8769072e)) (q (w 0x20f471c8b791bde 0x213c2ae80031052 0x366c06b4061802a 0x2ffc17683c7079e) (w 0x44203ac5c91156 0xca4045830d0d62 0xb742878e2b16ea 0x1d437687e51892))) (q (q (w 0x21b40ae85bf109e 0x21e4001801505d2 0x18403ac003006e 0x225c084840680c3) (w 0x14323802d00c2 0x7f44f44005912a 0x25d2022c991008a 0x15c42b781930a7e)) (q (w 0x19c041876880c3 0x106c20f87ab00c2 0xc6c23680230826 0x22ac35a87130dbe) (w 0x1b2417e81ab0d9e 0x220c4148879034a 0xe5423484ff0006 0x54427888f107a)))) (q (q (q (w 0xd405e40678b7a 0x19e0338004814b 0x107c139839b1309 0x50c0a487ab0ed2) (w 0x14445e08003023a 0x29e001803310da 0x1444780670082 0x276c1b540b18006)) (q (w 0xf9c70e832d06da 0x232c03786e70356 0x1e4c398873b1156 0xaa441e8829083e) (w 0x2de00a884f112e 0x2dc3d58087017d 0x15741098a170177 0xc01a80030276))) (q (q (w 0xb440e3829a817f 0x1da40a489f51416 0x1b7c2378389072e 0x84c43c81ab1156) (w 0x2dc01a863b107a 0x1574001841f0246 0x32e00a80bf0f92 0x1b7c63f80770ed1)) (q (w 0x6ac43c40cf9156 0x1f2441e80cf01af 0x7dc0788600819f 0x233c094828f0ed2) (w 0x33c209891316f6 0x33e3e4884f0426 0xdaa027c213009d 0xbf4465806f065a))))) (q (q (q (q (w 0x23c44e586df0836 0x4a463f84ff12e2 0x33a037c5dd072e 0x225c03787690076) (w 0x1f2406587ab009e 0x213c414883d017e 0x15742de8003002a 0x32e6d68c34817f)) (q (w 0xa3402080150b5d 0x1405880bf0006 0x2fe0eb87aa8163 0x223c0338037014d) (w 0xa033c0050006 0x4bc06540a78176 0x8543d58769083e 0x29c31d8a170afe))) (q (q (w 0xc09d855d0b7a 0x22b2053c015109e 0xbf426781ab05ba 0xe241e7887907ba) (w 0x1241178a0b1186 0x1da40a18087042a 0x225c05b806f0f56 0x15742de80031052)) (q (w 0x213c05387c9107a 0x8541574049802a 0x1b7c63f87690177 0x20f400181ab1156) (w 0x33e43c863b002a 0x12605387c90092 0x1ad405d8ae30ed1 0xbf426781ab0d9e)))) (q (q (q (w 0x54427883d0006 0x133c4ea8a6c814f 0xe5c43c80d985fa 0x91c0a081770ed2) (w 0x1eac05180dd853e 0x8c2ae8003016e 0x20f400a884f0092 0x18ec0538878816f)) (q (w 0xbc3b440a7816e 0xc414889700de 0x54427883d0b7a 0x157405387c9019e) (w 0x9643d540498092 0x29e0a18a3080df 0x188c31285510469 0xa8400a817f0616))) (q (q (w 0x237205bc2c50006 0xf2435f4037806e 0x232c5d28241140a 0x1cec14982910dea) (w 0x1e4c3ec87cf0e62 0x124c1f7841f0042 0x20a4261806f0bba 0x1f24019886d1106)) (q (w 0x225c1548003006e 0x12443c8015109e 0xdc05380b68067 0x124019863b0006) (w 0x142f880b100ce 0x1084276400588d2 0x2f2019c895012a 0x14d441e40378116))))))) (q (q (q (q (q (q (w 0x544278033112e 0xa3c45188788093 0x1da463f806d0dbe 0x191c71c87c90022) (w 0x225401988970092 0x20f40018005012a 0x34ca008c015109e 0x198c3704033806a)) (q (w 0x1261ca846d13ba 0x4ec20f80330f55 0x12444740678006 0x19c2de8015109e) (w 0xec01b406790f2 0x225c3d5849d0ed2 0x19c1098a170026 0x4ec14f824702fa))) (q (q (w 0x20f40018005012a 0x50c01940378022 0xc024841f0f56 0x21e400a884f0b7a) (w 0xbfa019c83d111e 0x1b7c20d86bd1156 0x31fc27f8b7b07ea 0xec3b483970252)) (q (w 0x1eac0a18087017a 0x220c41485dd180e 0x265c00185bd012a 0x19e00a884f10f2) (w 0x67423784bb0c89 0x1da40e1841f072e 0x1eac08e803502ee 0xb6c27682af026a)))) (q (q (q (w 0x18ec027840d0542 0xc43c8067112e 0x84c00a884f012a 0x4401b87c90066) (w 0x460028095107a 0xce00180951979 0x4201bc1431a65 0xf92008c0050066)) (q (w 0x167428b865f0a1a 0x31fc042876880cf 0x55c4f3823c80db 0x2160028095112a) (w 0x21c05e800907b9 0x104c20f87ab0286 0x235a053c92d0b62 0x23bc08c84051226))) (q (q (w 0xbc004806307ba 0x4ec356808b017a 0x16c42d582a105b6 0x164c0334009925a) (w 0x22bc45585f708ce 0x13fc19b86e10dbe 0x220c414809d013e 0x18e41e888f072a)) (q (w 0x29c03180090f91 0x213c04285bd02ae 0x1404a8003002a 0xbf4267896a8013) (w 0xa41cb887900c7 0x2de46f7811d0ed2 0xe5c06c4067912a 0x2f401180dc810b))))) (q (q (q (q (w 0x2fa058c143010e 0x20f40048067083e 0xc00280950022 0x275205bc015109e) (w 0x5dc43c80bf899e 0x232c56f828f048e 0x177405b85f70e62 0xc44b80670b7a)) (q (w 0x54427883d012a 0x2de00280110012 0x1da443c80290109 0x18ec16d80bb02ee) (w 0x213c41e8009016e 0x1404a8003002a 0xcc00240098022 0x111c16640058012))) (q (q (w 0x14ac61c40098ca6 0x4741478d770a52 0x191c5bc82cb087a 0x1b2008c213112a) (w 0x2b7c3e487490dce 0x7dc147829f1aee 0x84c008826b0f56 0x14131800301c2)) (q (w 0x213c44b82a9107a 0x19c41e4011802a 0x20f405180b080cf 0x21610a8c8c80db) (w 0x2c6478816b0361 0x232c034810115bd 0x1bac36f80b10cd6 0xa41cb812918fe)))) (q (q (q (w 0x1b43e480850ed2 0x3d407d80c90086 0x104c20a841b010e 0x177441e88831052) (w 0x1b442740b18286 0x23c425781b080db 0x19ac0808068816f 0x23dc37580b715ee)) (q (w 0xe5c0948c7f00c6 0x10c04287690052 0x21c07a80fb0192 0x157441e806d0f92) (w 0x1eac05881430bba 0x19c132826904d6 0x225c154801102ae 0x213c001800504c6))) (q (q (w 0x44c5b34043802a 0x28c12382c9042a 0x2bda034c143053e 0x4a403188f7095e) (w 0x1b62ee8029072e 0x854042802f0c01 0x244c1b3806d0ed2 0x2c402180690f92)) (q (w 0x99413487ab0286 0x55c2ae806704d6 0xc44b82a90022 0x213c41e800504c6) (w 0x23ec5854011802a 0x183c0028263112a 0x104c6f9402f8022 0x9ac3d5814304c6)))))) (q (q (q (q (q (w 0x35a021c003000a 0x1b7c45583d1002a 0x34c01a8043066e 0xb240fe8205035e) (w 0x4441e8263054e 0xbc13587ab0286 0x1b22021c003000a 0x21e43b480950252)) (q (w 0xa8401a850b006e 0x98c00180430f92 0x9ac3d58011107a 0x213c4478005005e) (w 0x244c1ee4037802a 0x16c416e86ad010e 0x29c4968b5f0b56 0x223c1ca81430146))) (q (q (w 0x1aa021c2a1107a 0x121c375835d03ba 0x4a46258a9f00c6 0x183c01480430f92) (w 0x20f42708395109e 0x10643b44043911e 0xdc28381f50086 0x9940088263002a)) (q (w 0x9ac3d5814304d2 0xde0018005005e 0x50c01b863b1461 0x44017826b0f56) (w 0x11a008c0050006 0x544278879034a 0x223c00880030066 0xcc02b402f912e)))) (q (q (q (w 0xbe01788970022 0xbc31889e702f1 0x440028263112a 0xbc135806e805f) (w 0xbe00880050006 0xbc00880330059 0xcc03a402d912a 0xbc008802d112e)) (q (w 0x191c0bc89e7112a 0x440028263112a 0x2f0c008402d805e 0xb413587ab0286) (w 0x292002c003000a 0x4604380a30266 0xa6014839700c5 0x67400b82f509f1))) (q (q (w 0xec04581650096 0x15445b6402d840e 0x18b42f381ef0c42 0x125433081ae805f) (w 0xc842a983ed0772 0x179c59189c116da 0x2db2019c3c10c5a 0xa6c0718a3d1482)) (q (w 0x1092017c02f0066 0x67c25540338c7a 0x14232885e806f 0x1442f816f0006) (w 0x9ac20f89708007 0xdcc3cd40058b7a 0x10e3d487a30f5e 0x1d843b683730eb5))))) (q (q (q (q (w 0x20ba023c75d0ece 0x2134429879d04ba 0x15e55187cc8097 0x21f444980491081) (w 0x10c135841f07b2 0x19e2de80150096 0x2142034cbef0005 0x25ec448404b8096)) (q (w 0x19e00a804b00ce 0x3314438802b03c5 0xbf4263841f0242 0x20b444988411132) (w 0x10c033878f10fa 0x19e00180150096 0x1ae662859b0379 0x1e3a033c06900cd))) (q (q (w 0x396c3c4877b06e6 0x12c0218067025a 0x210a025c069002a 0x20c4431885706e6) (w 0x12e00a804b10ba 0x12e025801b0005 0x19e025862b0005 0x4b4568806b00e5)) (q (w 0x107c26382fd072a 0x31f4678807880d3 0x146437a871305f6 0x164c2cd85df0bc2) (w 0x28ac4f886df0dca 0x9ac20f8477000a 0xe54263812d0b7a 0x2074423877d10a2)))) (q (q (q (w 0x1600a884d0142 0x21941258da104f1 0x21ec135841f130e 0x124c119406b8f06) (w 0x334415886f00db 0x16f458f806880df 0x131c1ca80cd00de 0x311c04a831e80d3)) (q (w 0x277c5f3853b0706 0x1a2037ce430b56 0x107c02440698496 0x1263c685bd04d6) (w 0x1a6307806b00d2 0x1a409680491cb5 0x25a40de8ad08093 0x1f1a034c12d083e))) (q (q (w 0x1bf409e86d111b2 0xe2c108810d05a2 0x124c03482750722 0x209c30780cd10d6) (w 0x107c43b85cb120a 0x174c25d8637025a 0x21dc54386370542 0xc00a824b0f12)) (q (w 0x12c02488910f12 0x6c03380050006 0x1b43d040058006 0x131c1ca8799019a) (w 0x543ce824b0f46 0x15641bc40498006 0x6a422d820b04be 0x29cc02f82d102e6)))))))) (q (q (q (q (q (q (q (w 0x18dc15087910e9e 0x12408e81270262 0x1dba024c7a90006 0xc00280490036) (w 0x19d2002c0670096 0x26c04c80d10002 0x32c21585e1012e 0x2040968715086a)) (q (w 0x54417881b0ef6 0x6c20f826b0b7a 0xc002883f0f36 0x124c037400180ce) (w 0x16150863705fa 0x1442a824b0199 0x210c42e8857098e 0x12c00a83591062))) (q (q (w 0x1e12000c0010006 0x6c3c740498036 0x19e00d878c8097 0xa034c01b0f01) (w 0x232c007406b86d2 0x2fbc033400f8dea 0x4001806b00db 0x294c507827280d7)) (q (w 0x9f450980690a22 0xda418783850882 0x1ae03580010006 0x1e82037cbef0f59) (w 0x11e450987af063a 0x1ea413e806f0f46 0x1ae03580010006 0x4035836906b1)))) (q (q (q (w 0xa000c003002a 0xa000c00113d6 0x2843be406b88c6 0x1ce00d878880df) (w 0x2644ab87010595 0x1140f087c1004a 0x10ec61d864310fa 0x21ec2208395050a)) (q (w 0x962418857106a 0x324203ac3730905 0x4740a285db04ea 0x10ec32181e10c12) (w 0x1d4418883f050a 0x11408e805680eb 0x2104142843b03c2 0x218c44c804b11d2))) (q (q (w 0x11e4012848300ea 0x9f400a80030002 0x6042e940258006 0x1b4125802480af) (w 0x2644e540258006 0x2f643e3811d04ea 0x190c142804503c2 0x1b414e805680db)) (q (w 0x10ec3218c590bd6 0x1cc448830f05fa 0x9443b838510ba 0x5400184830002) (w 0x1a041e58654804b 0x1b7c455801f1136 0xbf44b584750032 0x9200cc395098e))))) (q (q (q (q (w 0x1c6c4401f80d6 0x1e047816d05ea 0x7c0c381e31089 0xc4238849103a) (w 0x176c10f4025802a 0x14fc2a088af17ce 0x31fc4d586e10a76 0x49c090841b082a)) (q (w 0x21143dd875d0a22 0x33415080450656 0xe5401288530c6e 0x2074000882f098e) (w 0x5400f88471092 0x54421827d0006 0xcb418240258006 0x1b7c45788cb13b2))) (q (q (w 0xb8c4ab87750dc2 0x17242de8099024e 0x105426e40578bba 0xcb445081a102a6) (w 0x22ac46589d903b2 0x2d8437086df115e 0x4c40138993153e 0x15c2ee85c90b7a)) (q (w 0xc41174027872a 0x22d2035c21101ee 0x1c5ce84130abe 0x1b7c25d814b1196) (w 0x11c0988993004e 0xe5402b87c100d6 0x208c4398857106a 0x16f42f88001002a)))) (q (q (q (w 0x177401285c90c1e 0x8c0594007803e 0x20cc0bb80b5074e 0xcc40bd84b300fa) (w 0x3874093838d0b42 0x2b423587b907d2 0x7cc37c8ca30b92 0x17743a188af068e)) (q (w 0x1d1436687490dce 0x14f43bc874b0ce6 0x8e2de8373106e 0x20cc2fa826302cd) (w 0x8c4ab84bd0ac6 0x1d6c108806b0f72 0x1d2445786e71906 0x16f41b987790e86))) (q (q (w 0x20c2011c53d0bba 0xc003802306e6 0x9f400f80250002 0x18fc1ae40078006) (w 0x1c4c51f857103aa 0x1b8437286ef115e 0xe5423a89ab11e2 0x20d42888099024e)) (q (w 0x9f443287c10976 0x368406680450ba6 0x27a2011c85710fa 0x18dc0224027854a) (w 0x1b2202bc8410f72 0x1ac02340198032 0xcaa022c0450c6e 0x1143e687510c6e)))))) (q (q (q (q (q (w 0x5400c81270262 0x9400380231946 0x660018001003e 0x11d46cf8775029d) (w 0x26409382e31066 0x210441b8057019a 0x328c2e585bd0032 0x7c01280070046)) (q (w 0xb4200cc0030002 0x84431b82d3004e 0xe5413a8841028a 0x1c00080030032) (w 0x20c200cc00304fa 0x9f442a84bb000a 0x218c06080cd0ba6 0x9400380230032))) (q (q (w 0x1e001801f0002 0x1f1c03883d510d5 0x51407b88af0e92 0xe2413a86cb0da2) (w 0x1c2441389cb07ce 0x350420d84130b96 0x1c242ee83f50662 0x209c43f883b0b96)) (q (w 0x12ec00240198836 0x18dc06685d310d6 0x9a414a402390ee 0x2e1c47b809904ca) (w 0x177400c840b1316 0x21fc2de80231126 0x6641d88770b96 0x4c43e3806b0ecd)))) (q (q (q (w 0x45438019024e 0x21340018877003e 0x614003885d002a 0x4dc02f4007800e) (w 0xe444b44019853e 0x92c00340238836 0x3340028068800f 0x963c183730f1e)) (q (w 0xf6c20983c713b9 0x124c1bd82dd07be 0x9404381e300d2 0x9622082fd098e) (w 0x94013c01b0ef5 0x7c03780010006 0x9f400a800706b2 0x24e400640258006))) (q (q (w 0xcfc17a808f01e6 0x116c08789e91226 0xa9c00c818d059a 0x1e3c31b8287026e) (w 0xa2006c78306e6 0x1e0c195874d0252 0x3400287808033 0x1e3c31b80190ee2)) (q (w 0x43bd878306e6 0x54003835900de 0x6c001802514ea 0xc7448040018006) (w 0xc3c23c804b0bae 0x7c001801b0882 0x1cc0008025000e 0xc4f58003000e))))) (q (q (q (q (w 0x1600d87708003 0xbbc0b682e701dd 0xfc04a83eb05ee 0xc2008000800f) (w 0x2f542d38c7a801b 0x96125800c803f 0x5cc4a180290e99 0x2b340348e430442)) (q (w 0x4326857f01b6 0x9403780030882 0xa6001801b002a 0xfe66181771569) (w 0x5dc05f86df0a41 0x25404f809d048e 0x31462c876f007e 0xb4408e8e430b56))) (q (q (w 0x643b7403f81b6 0x2d9c01f8067180e 0x2b340348e430442 0x124000864d01b6) (w 0x1400a806f0882 0xa400d8003004a 0x3401280030096 0x143198000800b)) (q (w 0xba43c040058006 0x2eec013400d8ef6 0x9400280010006 0xd641d18000800b) (w 0x5bc0018015004a 0x54012800506b2 0xe054800e8003 0x1e0c002c24f0001)))) (q (q (q (w 0x312c3e28050801f 0x232c3c280030ee2 0xdcc06a877d0a7a 0x1c9c3738713001e) (w 0xe542e0871f0e52 0x1e243bf878f1bba 0x41878005077e 0x21ea001c001049a)) (q (w 0x16e4352401584e2 0x105419b40198002 0xe0431f81548037 0x1842a586a7166a) (w 0x33f2012c6bd0d56 0x2ccc25a801d0312 0x15c42cd88750a82 0x145c19e84dd0ad2))) (q (q (w 0xb0c18d80250836 0x6c007835705fa 0x1bd435b86e70e26 0x1c9c37788af1156) (w 0x96c390871f0e52 0x1df41ca85c50916 0xefc3c487850efe 0xc0468005018a)) (q (w 0xe18780010b72 0x13f200ec10310a1 0x1df4046878f19ce 0x1c7c46587890006) (w 0x16e400785c30b9e 0x41878005077e 0x173c0e4871e804f 0xc3c1df85b90b86))))))) (q (q (q (q (q (q (w 0x1400787890916 0x16a014c0270002 0xc31e8019012a 0x1e3c013800f01b6) (w 0x214a001c0050052 0x2344234027807a 0x234431402990fa 0xeac279403d9086)) (q (w 0x11602c8860807f 0x1f143b781cf04ad 0xb2c3b882851592 0x1b9c06d81a31c0e) (w 0x1dfc38f87291196 0x1e3427e86471bba 0x170c2658785018a 0x1df4046878f001e))) (q (q (w 0xc00282130002 0x7a40a68104808f 0x29ec1498df50d32 0x1dbc19787710f8a) (w 0x1e3c3c280c50f26 0x140018213011a 0x1c7c4658721115e 0x16e42e787290dce)) (q (w 0x400785c30996 0xcfc2ad8dca8093 0x2004209850f088a 0x9ac0d48a6b036a) (w 0x35f4328876f0596 0x1c8445780490efe 0x170c26585b90b9e 0x4046878f001e)))) (q (q (q (w 0x36c2f880030426 0x143be8047000a 0x2b242aa8e0c808f 0xfc178801f0b06) (w 0x57c3c083ab0a46 0x191c109800502b6 0x1ec618401f8006 0xc4209822d032e)) (q (w 0x5440be84710432 0xb2c13182851592 0x36c0d1841d1c0e 0x232c37383cd003e) (w 0x1cac38f87290cca 0x13f43238ddd0efe 0x3c26585b90f1a 0x43be808d0f1e))) (q (q (w 0xc0028213008e 0xc624983ee803f 0x177401881250f01 0x132c0018213003e) (w 0x1df4046878f001e 0x7e02380050002 0x1e1406281eb09dd 0x1c7c455848b05fa)) (q (w 0x132c2dc801f04b6 0xc60028001001e 0x5dc311853b1549 0x25412182470b56) (w 0x1e3c31d80db0032 0x1bd42e180030062 0x16e400f825b0e3e 0x14000800f0996))))) (q (q (q (q (w 0xc541a684668007 0xa007c3910836 0x210a001c001049a 0x234422401f803a) (w 0x5f4059403190e2 0x4e14f80130072 0x210201fc3a9149d 0x1dea023c82f011a)) (q (w 0xc002804987c6 0xe41d688ec8097 0xa340548a15120e 0x1e2400180050ef6) (w 0x143c6af4051800a 0x38042c28493009a 0x1bc45ce853b0f06 0x1cc439b83891196))) (q (q (w 0x1e4c20f80210246 0x17043c280c50b72 0x1443b88213051a 0x2343c7804b0efe) (w 0x1dec174800d0002 0x8600287890006 0x1dec01080650edd 0x1df400287890006)) (q (w 0xc0244021800a 0x404680ae8093 0x1df4010878d0006 0x1243be4021800a) (w 0x23b42744049800a 0xa0438b8e2b1c36 0xbb43c1871b0f1a 0x1dfc0108039079a)))) (q (q (q (w 0x2343c7876f0092 0x143bd80010efa 0xa643bd40218006 0xc00280210efa) (w 0x162c28782728043 0x11fc5be83890ede 0xe4c2364049880e 0x1a2422582d50836)) (q (w 0x1bbc3c280030a22 0x1ca43738721115e 0x23c08d404b800a 0x15743ac40398072) (w 0x40028003022a 0x1124055831e809b 0x36c36a85db0c4a 0x18f4019813f0aba))) (q (q (w 0x8424583e1022a 0xc002877b0002 0x9ac549876e8067 0x8424580030ef6) (w 0x1e3a028c001000a 0x1c844578b210066 0x17142dc80510b9e 0x842458003022a)) (q (w 0x143bf804d0002 0x2a5c1cf827a8067 0xcc3c083c505d6 0x14001877b0efe) (w 0xba41bb80008067 0x13600280030ef6 0x105403880130ee1 0x1e4c53583470ede)))))) (q (q (q (q (q (w 0x1dec14680c50bba 0xc006848b0426 0x1c7c4658721115e 0x1342e787290dce) (w 0x401985c50b72 0x4e00287830042 0xa3431d80490819 0x1dec174848b0426)) (q (w 0x1c844578003000a 0x1342e787290dce 0x401985c50b72 0xf2412040498042) (w 0xd1c11282650cce 0x1243c785dd0026 0x1b9c3c18493057a 0x3437788af1196))) (q (q (w 0x173c390871f0e52 0x31400185b9009a 0xcc002848b0b8a 0x2006c0210002) (w 0x2a9a009c00d06fe 0x143c3a684a5000e 0x107c13983870b2e 0x22bc06d85f10ede)) (q (w 0x1ca437388ab0e42 0xc3bd82eb078a 0x1c7c1ab804b0f02 0x16e42e7848b0f06) (w 0x343c480330b8a 0x1401080010026 0xf142f88038800f 0xd5c025878105d6)))) (q (q (q (w 0x173c24587830e3e 0x1e2401985c50b72 0x840008013001a 0xe00180050ef6) (w 0xc3b7826b000d 0x1400080210916 0x257a001c001049a 0x30a002c003006a)) (q (w 0xc48781430292 0x3601a8002800f 0x2f02002c1430009 0x16ba009c003006a) (w 0x25243b040218082 0x20ca019c8350f46 0x70c614819d0756 0xb6c0ca84df02ee))) (q (q (w 0x173c38f86f51156 0xd410980010b72 0x18ec00182a1026a 0x645fc879a8073) (w 0x4740198039012a 0x18ec162840d13c6 0x400182a1009e 0x13943b640498426)) (q (w 0x1f343528c7f012a 0x42dc80870022 0x21f400184650912 0x9ac2cb889a8097) (w 0x1c7c45587af083e 0x210400085b90b9e 0x50c025404d90fa 0x1640248841009a))))) (q (q (q (q (w 0x173c39486e70912 0xc232838f0b72 0xd6c3d140498002 0x2243b0812310ca) (w 0x28c3e08c4b1822 0x42dc8003012a 0xb40a180328097 0x21dc02584ed017a)) (q (w 0x1c8437785cd106a 0x1ca4373871f1156 0x173c393871302e2 0xd404580010b72) (w 0x8bc041402d8006 0xcc4e9879a8067 0xfa43ad859d0422 0x643dc883b1896))) (q (q (w 0x1c7c45580950146 0x16e42e787290dce 0xc01a800108ca 0xbd40b1402d805a) (w 0x8140b2819d09f2 0xd401684ed154e 0x42e682a10116 0x243d7402d8006)) (q (w 0x3c08e827304c6 0x269401282310a2e 0xbf400d839506ae 0xb443e88411126) (w 0x1b9c389804902e2 0x1bbc45786f50d6e 0x1c8438f87290e4e 0x3142dc85cd0b9e)))) (q (q (q (w 0x122402c838f015a 0x26000800308ca 0x17fc10980350321 0x400484bb160a) (w 0xe419a40098006 0x2f40be813b0292 0x22c01a809505b6 0x226441f84650032)) (q (w 0x16e40048567002a 0xc0008059071e 0x11dc18681ac8013 0xbb468d841311b6) (w 0x11942448041041a 0x1b9c0018013023a 0xe3c2dc85cf0e52 0x3e000800900b2))) (q (q (w 0x2400784bb0041 0x10ec04140098006 0x661088032801f 0xbd400b8ce9006d) (w 0xaf434c401782da 0x2e042888b35147e 0x104c00b80310926 0x643ae812903fe)) (q (w 0x2b406280110f76 0xd404584651092 0x1bbc02383950aba 0x1c7c37a8721115e) (w 0x1c9c38987290dce 0x16e4001818f0b9e 0xa401384c5071e 0x5e2f880010012))))))))) (q (q (q (q (q (q (q (w 0x5c3ce841f066d 0x173c39486e7008e 0xe3c2dc8003031e 0x240148027098a) (w 0x47460840178002 0x11c00b8851170a 0x214c000838f0b72 0x240138003031e)) (q (w 0xc344858328802f 0x644f388da8033 0xbb468d80130292 0xd42ae8017041a) (w 0x244298465004e 0xbe40cd40098006 0x5e209841506d6 0x11f443b82130506))) (q (q (w 0x1c1b187a30022 0x22bc3738793068e 0xc8c390872903b6 0x3142dc8a7b0b9e) (w 0x42ee8003015a 0x13943b04007906a 0x4ec3d1849d0116 0x6600180a30022)) (q (w 0x1f04603800514a1 0x400180070032 0x16002879a800f 0x127404584e50eb5) (w 0x28c008813b0f36 0x301c00240198006 0x1c61380190f72 0xe12002c0030002)))) (q (q (q (w 0xf643d1837d018e 0x1041068013023a 0x11942448005061e 0x24000838f0b72) (w 0x17441f40058006 0xdf438f8891128e 0x1400a803f0b9e 0xe3c2dc800300b2)) (q (w 0x1da002c0090002 0x213410882830826 0x1eec63f8ce70eba 0x1e4c3ce81430022) (w 0x1ca445788cb0dce 0x132c2e787210e3e 0x41c785b9105e 0xc0c788470012))) (q (q (w 0x31c4264007800a 0x104106879d0e36 0x24001818f000e 0x2f2003c005108e) (w 0x28c09d808b001a 0x28b43ce400d8006 0x37bc01d800f109a 0x343dd8c7f0eba)) (q (w 0x7c2e787290dce 0x16e441784cb003a 0x21444238009071e 0xc0008007000a) (w 0x1bbc38981b2801b 0x1b8436f86e50dce 0xe6c68d841308e6 0x23740a487bb0eba))))) (q (q (q (q (w 0x211408e801f015e 0xc3c0c180410026 0x211c0038851001a 0x2430780051092) (w 0x1600085b90006 0xfdc0028cbf0005 0x412680050006 0xe92001c00b0003)) (q (w 0x24400b40058002 0x1de41a3876f1576 0x177453d80df065a 0x1c8445785b50f0a) (w 0x1ca4373871f1196 0x232c16b40078002 0x164436f80991316 0x1c240118d490816))) (q (q (w 0xbf42ee89bf07ea 0x1df2004c41f025a 0x8da005c0010016 0x411d400d8002) (w 0x460008092801f 0x6fa009c0010439 0x439640158002 0x660008734802f)) (q (w 0x109a00dc0010e7d 0x43ab401d8002 0x860008222803f 0x562011c0010861) (w 0x434f40258002 0xb600082b48053 0x2042018c0010fc5 0x43f940338002)))) (q (q (q (w 0xde00083a0806b 0x6ea01cc0010e5d 0x40b0403b8002 0x1060008106807f) (w 0x7ea023c00101f1 0x406f40498002 0x13600080fe8097 0x1f4a027c0010f69)) (q (w 0x40b440518002 0x16e00081b680af 0xd0a02ec00109cd 0xf442f40018002) (w 0x5a01ec77f00aa 0x3202ac26302b6 0x3a02fc01100ae 0x4c02f400f80ae))) (q (q (w 0x3e008800e80af 0xa4019826316dd 0x1dc43b781230022 0x16dc009804f009a) (w 0x15c00182510002 0xc02b8e3f000a 0x13e1b7833a8067 0x211402084d706e1)) (q (w 0x13c002800b1092 0x2124422881d0b82 0x54007404f800a 0x1e74027885100bf) (w 0x210c0058251009a 0x98c01440338066 0x1343d5841f16f6 0x16ec0108013024e)))))) (q (q (q (q (q (w 0x213c42f886d112a 0x1400180330f16 0x8400a801e8043 0x54410a8138803f) (w 0x171c42285bb0f76 0x2134326801d108e 0x1df4026879d083e 0x120c42185cd0142)) (q (w 0x86002801f00ba 0xa41cb826312e1 0x107c01080510eba 0x74026811d0f3a) (w 0x177442682530c9a 0x4c42284830b76 0x1402e8843003e 0x134299807e8043))) (q (q (w 0x84288853d1732 0x211442185bb0b8e 0x15c02e8483108e 0x1e2a00fc005003e) (w 0xebc44740218916 0xa3c04c83248067 0x47420982cb0f92 0x2de4024804716ba)) (q (w 0xfc00a80590c8e 0x7c00180210066 0x95413684428043 0x22dc57b88f70816) (w 0x4b420f851f0196 0xce2dd85dd0b92 0x309c26b8007085d 0x3143c580010082)))) (q (q (q (w 0x1e00280030b92 0x1c023c25100ad 0xa52024c01f0042 0x2bdc04c825504da) (w 0x107c0198b7b11ee 0x16ec02687ab025a 0x124414888310da 0x172401085dd000e)) (q (w 0x390a003c005003e 0x1104000801301b6 0x8600282530006 0xce200805f1121) (w 0x2e2444881811191 0x14129830f0066 0x10e400b4033800e 0x21dc009805b1c86))) (q (q (w 0x14129840110d6 0x13400487a08093 0x17244108865099e 0x161a027c0050056) (w 0x35dc1c48017038a 0x18c29d802d056e 0x4c26d8d351c86 0x5e326801d023a)) (q (w 0xdac13682670331 0x23dc5bd86df03b6 0x1e8c20f8d4915ee 0x2a7c00b882310e6) (w 0x74026811d116e 0xac2ee85c90c9a 0x12402785bb09b6 0x1ea200bc2530042))))) (q (q (q (q (w 0x209c43b804d0012 0xac02784db002e 0x8412985c90092 0x1e00f80070066) (w 0xb5c0dc85a11a41 0x112c41c8347124e 0x1b9c0ed85011642 0xc8c45788ab1196)) (q (w 0x1c7c3948d1514f6 0x1d0419d84d10e42 0x16ec2ee85f10b92 0x20ca004c0050a22) (w 0x14432827d06e6 0xfc00a8028802f 0x1343b740158026 0x43c284d10096))) (q (q (w 0x1400180c50f16 0x13402587a08043 0x2084433886d1bd2 0x2ee43d54029800a) (w 0x16ec2888009009a 0x157400f80210052 0x2600a85dd000e 0xc742a68263001d)) (q (w 0x3e00280010882 0x2ee4026827d0085 0x183c00b85bb0a22 0x5e00785dd0aba) (w 0x132434d89c30f41 0x860028865009a 0xc745dc804d0f45 0x5c01085bb0a22)))) (q (q (q (w 0x542ee8009001e 0x217a003c007003e 0x1c00f804505b2 0xd64023885e8013) (w 0x3e003801f07c2 0x2afc3de81771401 0x215445586f515ba 0x7c1f0800706b2)) (q (w 0x1ef200bc0050026 0xd6404a809915f2 0x161a010c01307c2 0x804556815b1af2) (w 0x2d403d80350032 0x1bb45a383890042 0xac00b86710d5e 0x4c00e8401023a))) (q (q (w 0x215c24982fd0982 0x217400782530c9a 0x16ec00f83e106b2 0x1400388550012) (w 0x2ac425f88ba801f 0x7c2e486f51196 0x215c25e853d0012 0x1c009800f10aa)) (q (w 0x15405c4017800a 0x5c39886ed1642 0x16ec007851110ae 0x1400388550012) (w 0x1c0b78056800f 0x260018770800f 0x1e2a007c0030edd 0x13400740178006))))))) (q (q (q (q (w 0x1d3409e80088033 0x9420f89491cbe 0x7e0018789001e 0x1c3c781750071) (w 0xa6319883a8043 0xae00180410f15 0x13c4001c0030f11 0x8401585d70052)) (q (w 0x11c5dd88968053 0x1c44988410052 0x42c01880aa8057 0xe1400d8023004a) (w 0x960158029015a 0x9402082531079 0x4c008800c804b 0xba006c00702ea))) (q (q (w 0x256400740298c56 0x14c00f400f809a 0x1ca4373800f0012 0x1642e282df0076) (w 0x1734046803d004e 0x9400084db001a 0x260028057000e 0x340048633002d)) (q (w 0x8c00883188013 0x3e01483cd009a 0x8c31d81470039 0x2b4023800f0036) (w 0x128a004c00d0012 0xc05681811882 0x9418780091126 0x5bc0028057000e)))) (q (q (w 0x1324432400380ae 0x26002805709aa 0x107c574805508cd 0x16401d85110032) (w 0xf42e78721115e 0x42db80030012 0x84046800b0b8a 0x5bc0038005002e)) (q (w 0x602b825100ae 0x4420f803710f1 0x217c436804d0f56 0xc00a80130002) (w 0x11e402b816f000a 0x1a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h47 h64 h66 h91 h96 h106 h108 h115 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4033,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u96 Z1217 96),(R u37 Z2296 37),Z3200⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,(R u96 Z1540 96),Z2476,Z3500⟩,⟨Z741,Z1782,(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨Z989,(R u101 Z1997 101),Z2906,Z3932⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2349,(R Z3258 u123 123)⟩,⟨(R Z533 u27 27),(R u96 (R u91 Z1586 91) 96),Z2579,Z3609⟩,⟨Z779,Z1851,Z2777,Z3859⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2043,(R u57 Z2926 57),Z3953⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2411,Z3302⟩,⟨(R (R Z614 u92 92) u108 108),(R u96 Z1646 96),Z2650,Z3668⟩,⟨Z814,Z1905,Z2813,Z3881⟩,⟨(R u85 Z1106 85),Z2059,(R u57 Z3000 57),(R Z3974 u115 115)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4139,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1496,Z2431,Z3328⟩,⟨Z681,(R (R Z1734 u2 2) u42 42),Z2666,Z3759⟩,⟨(R Z904 u2 2),(R u101 Z1939 101),Z2862,(R Z3911 u115 115)⟩,⟨(R u85 Z1157 85),Z2170,(R u57 Z3112 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4041,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1221,(R u101 Z2311 101),(R Z3207 u122 122)⟩,⟨⟨(R u66 Z499 66),Z4159,(R u66 Z499 66),(R u66 Z499 66)⟩,Z1545,(R Z2484 u108 108),Z3515⟩,⟨Z754,(R (R (R Z1814 u67 67) u97 97) u115 115),(R u101 (R u85 Z2742 85) 101),Z3824⟩,⟨Z995,Z2011,Z2910,Z3936⟩⟩,⟨⟨⟨Z160,Z4097,Z160,Z160⟩,(R u28 Z1300 28),(R u106 Z2361 106),(R Z3263 u123 123)⟩,⟨(R u91 Z557 91),(R u91 Z1592 91),(R Z2591 u122 122),Z3632⟩,⟨Z786,(R Z1866 u108 108),Z2793,Z3863⟩,⟨(R u85 Z1066 85),Z2047,(R u121 Z2940 121),Z3957⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4127,(R u66 Z284 66),(R u66 Z284 66)⟩,(R (R u91 Z1393 91) u123 123),Z2416,(R u96 Z3306 96)⟩,⟨Z618,(R u96 (R Z1653 u92 92) 96),Z2654,Z3716⟩,⟨(R u96 Z820 96),(R u37 Z1909 37),Z2824,Z3885⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),(R u57 Z3011 57),Z3978⟩⟩,⟨⟨⟨Z375,Z4143,Z375,Z375⟩,Z1518,Z2435,Z3353⟩,⟨Z697,(R u66 Z1751 66),Z2686,Z3763⟩,⟨(R u66 Z923 66),(R u37 Z1959 37),(R Z2880 u64 64),Z3915⟩,⟨(R u85 Z1167 85),(R (R Z2193 u44 44) u47 47),(R u121 Z3137 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4045,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u96 Z1225 96),Z2325,Z3226⟩,⟨⟨(R u106 Z504 106),Z4163,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1569,Z2488,Z3524⟩,⟨Z768,Z1819,Z2764,Z3828⟩,⟨Z1019,Z2022,(R u57 Z2917 57),Z3940⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4105,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1331,(R u106 Z2367 106),(R u96 Z3294 96)⟩,⟨(R u28 Z573 28),(R u91 Z1598 91),Z2615,Z3653⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),Z2797,Z3873⟩,⟨Z1076,Z2051,(R u121 Z2944 121),Z3961⟩⟩,⟨⟨⟨Z288,Z4131,Z288,Z288⟩,(R u28 Z1414 28),Z2421,(R u96 Z3310 96)⟩,⟨(R Z644 u5 5),(R u96 (R Z1657 u92 92) 96),Z2658,Z3722⟩,⟨Z825,(R u37 Z1913 37),Z2840,Z3897⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z402,Z4147,Z402,Z402⟩,(R u96 Z1527 96),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3432⟩,⟨Z717,(R u106 Z1755 106),Z2690,Z3778⟩,⟨Z927,(R u37 Z1974 37),(R Z2885 u64 64),Z3919⟩,⟨(R u85 Z1171 85),Z2214,Z3158,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4049,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1235,Z2339,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,(R u96 Z1582 96),Z2562,Z3570⟩,⟨Z775,(R Z1842 u44 44),Z2768,Z3833⟩,⟨(R Z1037 u92 92),Z2030,(R u57 Z2922 57),Z3947⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4109,(R u66 Z183 66),(R u66 Z183 66)⟩,(R Z1339 u122 122),(R u106 Z2373 106),Z3298⟩,⟨Z593,(R u96 Z1636 96),Z2620,Z3661⟩,⟨Z808,(R u101 Z1895 101),Z2804,Z3877⟩,⟨(R u21 Z1081 21),Z2055,(R u57 Z2950 57),Z3969⟩⟩,⟨⟨⟨Z309,Z4135,Z309,Z309⟩,(R u21 Z1467 21),Z2427,Z3322⟩,⟨(R (R Z669 u69 69) u73 73),(R u37 (R u1 Z1677 1) 37),Z2662,Z3739⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R Z2855 u115 115),Z3904⟩,⟨(R u21 Z1142 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122),Z3999⟩⟩,⟨⟨⟨Z429,(R Z4151 u115 115),Z429,Z429⟩,Z1536,Z2463,Z3458⟩,⟨Z722,Z1770,(R Z2694 u115 115),Z3787⟩,⟨Z946,(R u101 Z1987 101),Z2899,Z3926⟩,⟨Z1201,(R (R Z2221 u108 108) u123 123),(R Z3182 u64 64),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4036,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1218,(R Z2299 u47 47),Z3204⟩,⟨⟨(R u66 Z496 66),Z4156,(R u66 Z496 66),(R u66 Z496 66)⟩,(R u96 Z1541 96),Z2477,Z3501⟩,⟨(R Z747 u47 47),Z1785,(R u37 (R u21 Z2719 21) 37),Z3820⟩,⟨Z990,(R u101 Z1998 101),Z2907,(R Z3933 u115 115)⟩⟩,⟨⟨⟨Z141,(R Z4089 u115 115),Z141,Z141⟩,Z1288,(R Z2354 u42 42),(R Z3259 u123 123)⟩,⟨(R u91 Z544 91),(R u96 Z1587 96),Z2586,Z3611⟩,⟨Z781,Z1854,Z2790,Z3860⟩,⟨(R u85 Z1060 85),Z2044,(R u57 Z2927 57),(R Z3954 u115 115)⟩⟩,⟨⟨⟨Z247,Z4124,Z247,Z247⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2412,(R u96 Z3303 96)⟩,⟨(R (R Z615 u92 92) u108 108),(R u96 Z1647 96),Z2651,Z3670⟩,⟨(R u96 Z815 96),(R u37 Z1906 37),Z2814,Z3882⟩,⟨(R u85 Z1107 85),Z2060,(R u57 Z3001 57),Z3975⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4140,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1500,Z2432,Z3331⟩,⟨Z687,(R (R Z1737 u2 2) u42 42),Z2667,Z3760⟩,⟨Z920,(R u101 Z1940 101),Z2871,Z3912⟩,⟨(R u85 Z1158 85),Z2185,(R u57 Z3117 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4042,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u96 Z1222 96),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨⟨(R u106 (R u66 Z500 66) 106),Z4160,(R u106 (R u66 Z500 66) 106),(R u106 (R u66 Z500 66) 106)⟩,Z1546,Z2485,Z3517⟩,⟨Z757,(R (R (R Z1815 u67 67) u97 97) u115 115),(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨(R u28 Z1000 28),Z2016,Z2911,Z3937⟩⟩,⟨⟨⟨Z161,Z4099,Z161,Z161⟩,(R u28 Z1302 28),(R u106 Z2362 106),Z3291⟩,⟨(R (R Z560 u67 67) u73 73),Z1595,(R Z2592 u122 122),Z3635⟩,⟨Z788,Z1867,Z2794,Z3864⟩,⟨(R u85 Z1068 85),Z2048,(R u121 Z2941 121),Z3958⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4128,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u28 Z1408 28),Z2417,Z3307⟩,⟨Z619,(R u96 (R Z1654 u92 92) 96),Z2655,Z3718⟩,⟨Z821,(R u37 Z1910 37),Z2829,Z3886⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R u57 Z3013 57),Z3979⟩⟩,⟨⟨⟨Z378,Z4144,Z378,Z378⟩,Z1519,Z2450,Z3399⟩,⟨Z707,(R u106 Z1752 106),Z2687,Z3764⟩,⟨Z924,(R u37 Z1961 37),(R Z2881 u64 64),Z3916⟩,⟨(R u85 Z1168 85),(R Z2194 u44 44),(R u121 Z3138 121),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4046,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u96 Z1226 96),Z2329,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u106 (R u66 Z505 66) 106),Z4164,(R u106 (R u66 Z505 66) 106),(R u106 (R u66 Z505 66) 106)⟩,Z1573,(R u57 Z2490 57),Z3525⟩,⟨Z771,Z1837,Z2765,Z3829⟩,⟨Z1021,Z2025,(R u57 Z2919 57),Z3941⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4106,(R u66 Z180 66),(R u66 Z180 66)⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2368 106),Z3295⟩,⟨(R u28 Z582 28),Z1599,Z2616,Z3654⟩,⟨Z804,(R u101 Z1889 101),Z2798,Z3874⟩,⟨(R u21 Z1077 21),Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3963⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4132,(R u66 Z290 66),(R u66 Z290 66)⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2424,Z3311⟩,⟨Z647,(R u96 (R Z1658 u92 92) 96),Z2659,Z3724⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1915 37),Z2841,Z3898⟩,⟨(R u21 Z1131 21),(R u106 Z2150 106),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3989⟩⟩,⟨⟨⟨Z403,(R Z4148 u115 115),Z403,Z403⟩,(R u96 Z1529 96),(R (R Z2459 u47 47) u64 64),Z3439⟩,⟨Z719,(R u106 (R u66 Z1756 66) 106),Z2691,Z3780⟩,⟨(R u66 Z928 66),(R Z1983 u47 47),Z2888,Z3920⟩,⟨Z1180,(R (R Z2217 u108 108) u123 123),(R Z3179 u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1245 57),Z2343,(R (R Z3236 u47 47) u64 64)⟩,⟨Z521,(R u96 Z1583 96),Z2563,Z3587⟩,⟨Z776,(R Z1843 u44 44),Z2770,Z3835⟩,⟨(R Z1040 u92 92),Z2031,(R u57 Z2923 57),Z3949⟩⟩,⟨⟨⟨Z184,Z4110,Z184,Z184⟩,(R (R Z1340 u92 92) u122 122),(R u106 Z2374 106),(R u96 Z3299 96)⟩,⟨Z596,(R u96 Z1640 96),Z2647,Z3663⟩,⟨(R u96 Z809 96),(R u101 Z1896 101),Z2806,Z3878⟩,⟨(R u21 Z1085 21),Z2056,(R u57 Z2951 57),Z3971⟩⟩,⟨⟨⟨Z334,Z4136,Z334,Z334⟩,(R u85 Z1475 85),Z2428,Z3323⟩,⟨(R (R Z670 u69 69) u73 73),(R u37 (R u1 Z1678 1) 37),Z2663,Z3746⟩,⟨Z883,(R u101 Z1935 101),(R Z2858 u115 115),Z3906⟩,⟨(R u21 Z1144 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3105,Z4001⟩⟩,⟨⟨⟨Z459,(R Z4152 u115 115),Z459,Z459⟩,(R u96 Z1537 96),Z2464,Z3460⟩,⟨Z723,Z1771,(R Z2696 u115 115),Z3789⟩,⟨(R Z957 u27 27),(R u101 Z1988 101),Z2901,Z3928⟩,⟨(R Z1203 u32 32),(R Z2222 u123 123),(R Z3184 u64 64),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4038,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u96 Z1219 96),(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,(R u96 Z1542 96),(R Z2482 u108 108),Z3505⟩,⟨(R Z749 u47 47),Z1787,(R u37 (R u21 Z2720 21) 37),Z3821⟩,⟨(R u28 Z991 28),(R u101 Z1999 101),Z2908,Z3934⟩⟩,⟨⟨⟨Z150,Z4092,Z150,Z150⟩,(R u28 Z1289 28),(R u106 Z2356 106),(R Z3260 u123 123)⟩,⟨Z545,(R u96 Z1588 96),(R Z2588 u122 122),Z3613⟩,⟨Z782,Z1860,Z2791,Z3861⟩,⟨(R u85 Z1062 85),Z2045,(R u57 Z2929 57),Z3955⟩⟩,⟨⟨⟨Z261,Z4125,Z261,Z261⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2413,Z3304⟩,⟨(R (R Z616 u92 92) u108 108),(R u96 Z1648 96),Z2652,Z3680⟩,⟨(R u96 Z817 96),(R u37 Z1907 37),Z2815,Z3883⟩,⟨(R u85 Z1109 85),Z2061,(R u57 Z3002 57),Z3976⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z4141 u115 115),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1507,Z2433,Z3339⟩,⟨Z693,(R u106 Z1749 106),Z2684,Z3761⟩,⟨(R u66 Z921 66),(R u101 Z1941 101),Z2872,Z3913⟩,⟨(R u85 Z1159 85),(R (R Z2191 u44 44) u47 47),(R u57 Z3118 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z4043 u115 115),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u96 Z1223 96),(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨⟨(R u106 Z501 106),Z4161,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1551,(R Z2486 u108 108),Z3519⟩,⟨Z762,(R (R (R Z1817 u67 67) u97 97) u115 115),(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨Z1012,Z2019,(R u57 Z2914 57),Z3938⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4101,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1313,Z2365,Z3292⟩,⟨Z565,(R u91 Z1596 91),(R Z2593 u122 122),Z3644⟩,⟨Z790,(R Z1868 u108 108),Z2795,Z3866⟩,⟨(R u85 Z1073 85),Z2049,(R u121 Z2942 121),Z3959⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4129,(R u66 Z286 66),(R u66 Z286 66)⟩,(R u28 Z1409 28),Z2418,(R u96 Z3308 96)⟩,⟨Z621,(R u96 (R Z1655 u92 92) 96),Z2656,Z3719⟩,⟨(R u96 Z822 96),(R u37 Z1911 37),Z2830,Z3895⟩,⟨Z1128,(R u121 (R u106 Z2093 106) 121),Z3052,Z3980⟩⟩,⟨⟨⟨Z400,Z4145,Z400,Z400⟩,Z1520,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3410⟩,⟨Z710,(R u106 (R u66 Z1753 66) 106),Z2688,Z3775⟩,⟨(R u66 Z925 66),(R u37 Z1970 37),(R Z2883 u64 64),Z3917⟩,⟨(R u85 Z1169 85),(R (R Z2195 u44 44) u47 47),(R u121 Z3143 121),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4047,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u96 Z1228 96),Z2332,(R Z3233 u64 64)⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R (R Z1574 u27 27) u32 32),(R (R (R Z2537 u81 81) u97 97) u115 115),Z3545⟩,⟨Z773,(R Z1839 u44 44),Z2766,Z3830⟩,⟨Z1031,Z2028,(R u57 Z2920 57),Z3943⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z4107 u115 115),(R u66 Z181 66),(R u66 Z181 66)⟩,(R (R Z1337 u92 92) u122 122),Z2369,Z3296⟩,⟨(R Z587 u44 44),(R u96 Z1634 96),Z2618,Z3656⟩,⟨Z805,(R u101 Z1891 101),Z2802,Z3875⟩,⟨(R u21 Z1078 21),Z2053,(R u57 Z2947 57),Z3964⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4133,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1449 21),Z2425,Z3319⟩,⟨Z648,(R u37 (R u1 Z1666 1) 37),Z2660,Z3735⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2842,Z3900⟩,⟨(R u21 Z1133 21),(R u106 Z2161 106),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3993⟩⟩,⟨⟨⟨Z404,(R Z4149 u115 115),Z404,Z404⟩,(R u96 Z1530 96),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3446⟩,⟨Z720,(R u106 (R u66 Z1758 66) 106),Z2692,Z3784⟩,⟨(R u66 Z929 66),(R u101 Z1985 101),Z2889,Z3922⟩,⟨Z1182,(R (R Z2219 u108 108) u123 123),(R Z3180 u64 64),(R Z4027 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2344,(R Z3237 u47 47)⟩,⟨Z525,(R u96 (R u91 Z1584 91) 96),Z2565,Z3598⟩,⟨Z777,(R Z1844 u44 44),Z2771,Z3854⟩,⟨(R Z1041 u92 92),Z2034,(R u57 Z2924 57),Z3951⟩⟩,⟨⟨⟨Z185,Z4111,Z185,Z185⟩,(R u91 Z1381 91),Z2379,(R u96 Z3300 96)⟩,⟨(R Z612 u92 92),(R u96 Z1641 96),Z2648,Z3665⟩,⟨(R u96 Z811 96),(R u101 Z1901 101),Z2811,Z3879⟩,⟨(R u85 Z1103 85),Z2057,(R u57 Z2953 57),Z3972⟩⟩,⟨⟨⟨Z335,Z4137,Z335,Z335⟩,(R u85 Z1481 85),Z2429,Z3325⟩,⟨Z671,Z1712,Z2664,Z3756⟩,⟨Z898,(R u101 Z1936 101),Z2859,Z3908⟩,⟨(R u21 Z1145 21),(R (R u106 Z2168 106) u122 122),(R u57 Z3106 57),(R Z4003 u115 115)⟩⟩,⟨⟨⟨Z462,(R Z4153 u115 115),Z462,Z462⟩,(R u96 Z1538 96),Z2465,Z3467⟩,⟨Z724,Z1773,(R Z2697 u115 115),Z3791⟩,⟨(R u91 Z967 91),(R u101 Z1995 101),Z2902,Z3930⟩,⟨(R u96 Z1213 96),Z2276,Z3187,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4040,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1220,(R u101 Z2307 101),(R Z3206 u122 122)⟩,⟨⟨(R u106 Z498 106),Z4158,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1544,(R Z2483 u108 108),Z3506⟩,⟨Z751,Z1796,(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨(R u28 Z994 28),(R u101 Z2000 101),Z2909,Z3935⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,(R u28 Z1299 28),Z2358,(R Z3262 u123 123)⟩,⟨(R u91 Z548 91),(R u96 Z1589 96),(R Z2589 u122 122),Z3620⟩,⟨Z784,(R Z1865 u108 108),Z2792,Z3862⟩,⟨(R u85 Z1064 85),Z2046,(R u121 Z2939 121),Z3956⟩⟩,⟨⟨⟨Z262,(R Z4126 u115 115),Z262,Z262⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2414,(R u96 Z3305 96)⟩,⟨(R (R Z617 u92 92) u108 108),(R u96 Z1652 96),Z2653,Z3689⟩,⟨(R u96 Z819 96),(R u37 Z1908 37),Z2823,Z3884⟩,⟨(R u85 Z1110 85),Z2064,(R u57 Z3010 57),Z3977⟩⟩,⟨⟨⟨Z370,Z4142,Z370,Z370⟩,Z1510,Z2434,Z3341⟩,⟨Z694,Z1750,Z2685,Z3762⟩,⟨Z922,Z1958,Z2875,Z3914⟩,⟨(R u85 Z1166 85),(R (R Z2192 u44 44) u47 47),(R u121 Z3132 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4044,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1224,(R u101 Z2320 101),Z3211⟩,⟨⟨(R u106 (R u66 Z503 66) 106),Z4162,(R u106 (R u66 Z503 66) 106),(R u106 (R u66 Z503 66) 106)⟩,Z1553,(R Z2487 u108 108),Z3521⟩,⟨Z763,Z1818,Z2753,Z3827⟩,⟨Z1016,Z2020,(R u57 Z2915 57),Z3939⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4104,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1319,(R u106 Z2366 106),Z3293⟩,⟨Z570,(R u91 Z1597 91),Z2600,Z3652⟩,⟨Z792,(R Z1870 u108 108),Z2796,Z3868⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2050,(R u121 Z2943 121),Z3960⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,(R u28 Z1410 28),Z2420,(R u96 Z3309 96)⟩,⟨Z622,(R u96 Z1656 96),Z2657,Z3721⟩,⟨(R u96 Z823 96),(R u37 Z1912 37),Z2832,Z3896⟩,⟨Z1129,(R u121 (R u106 Z2096 106) 121),(R (R Z3073 u44 44) u64 64),Z3981⟩⟩,⟨⟨⟨Z401,Z4146,Z401,Z401⟩,(R Z1521 u32 32),(R (R Z2457 u44 44) u47 47),Z3430⟩,⟨Z712,(R u66 Z1754 66),Z2689,Z3776⟩,⟨(R u66 Z926 66),(R u37 Z1971 37),(R Z2884 u64 64),Z3918⟩,⟨(R u85 Z1170 85),(R Z2196 u47 47),(R u121 Z3144 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4048,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1231,Z2333,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z516,Z4166,Z516,Z516⟩,(R u96 (R u91 Z1580 91) 96),Z2541,Z3564⟩,⟨Z774,(R Z1840 u44 44),Z2767,Z3831⟩,⟨(R Z1036 u92 92),Z2029,(R u57 Z2921 57),Z3944⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4108,(R u66 Z182 66),(R u66 Z182 66)⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2372 106),(R u96 Z3297 96)⟩,⟨Z592,(R u96 Z1635 96),Z2619,Z3658⟩,⟨(R u96 Z806 96),(R u101 Z1892 101),Z2803,Z3876⟩,⟨(R u21 Z1080 21),Z2054,(R u57 Z2948 57),Z3967⟩⟩,⟨⟨⟨Z308,(R Z4134 u115 115),Z308,Z308⟩,(R u21 Z1462 21),Z2426,Z3321⟩,⟨(R (R Z666 u69 69) u73 73),(R u37 (R u1 Z1672 1) 37),Z2661,Z3737⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z2852,Z3901⟩,⟨(R u21 Z1140 21),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨Z405,(R Z4150 u115 115),Z405,Z405⟩,Z1533,(R (R Z2461 u44 44) u64 64),Z3452⟩,⟨Z721,Z1765,Z2693,Z3786⟩,⟨Z936,(R u101 Z1986 101),Z2892,Z3923⟩,⟨Z1189,(R (R Z2220 u108 108) u123 123),(R Z3181 u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4085,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1268 121),Z2345,Z3247⟩,⟨Z530,(R u96 (R u91 Z1585 91) 96),Z2567,Z3608⟩,⟨Z778,Z1848,Z2773,Z3858⟩,⟨(R u21 Z1045 21),Z2042,(R u57 Z2925 57),Z3952⟩⟩,⟨⟨⟨Z186,Z4112,Z186,Z186⟩,(R u91 Z1384 91),Z2409,Z3301⟩,⟨(R Z613 u108 108),(R u96 Z1642 96),Z2649,Z3666⟩,⟨(R u96 Z813 96),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2812,Z3880⟩,⟨(R u85 Z1104 85),Z2058,(R u57 Z2955 57),Z3973⟩⟩,⟨⟨⟨Z346,Z4138,Z346,Z346⟩,(R u85 Z1482 85),Z2430,Z3327⟩,⟨Z674,Z1724,Z2665,Z3758⟩,⟨Z901,(R u101 Z1937 101),Z2860,Z3910⟩,⟨(R u85 Z1156 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3111 57),Z4006⟩⟩,⟨⟨⟨Z465,Z4154,Z465,Z465⟩,(R u96 Z1539 96),Z2475,Z3491⟩,⟨Z730,Z1774,(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u101 Z1996 101),Z2903,Z3931⟩,⟨(R u96 Z1216 96),(R u37 Z2281 37),Z3199,Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
