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
private def s2570297 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1482805) (lf 123710025162959) (lf 3522833)) (node (lf 99516339658901) (lf 17114325179) (lf 66528037642313) (lf 3514795)) (node (lf 88521357615255) (lf 1044945627757707400) (lf 17114718415) (lf 10201096216)) (node (lf 792726454291169416) (lf 114912724066449) (lf 16980598971) (lf 123157382692916))) (node (node (lf 22541666230281) (lf 12752044182) (lf 9371954918371161129118) (lf 3162411)) (node (lf 118208171548823) (lf 12819243169) (lf 132506789388457) (lf 3482023)) (node (lf 53328528777233) (lf 5167947789) (lf 8892402629997261095088) (lf 109961632350236)) (node (lf 4094042157) (lf 14832787653) (lf 1139548160517701820) (lf 17046683715))) (node (node (lf 42333143965709) (lf 9224227824150620029082) (lf 1153045214564843680) (lf 3211583)) (node (lf 87971199107220) (lf 1613893) (lf 1941613) (lf 3441021)) (node (lf 15100813465) (lf 7449731143) (lf 111830139851395718072385586) (lf 125354929586206)) (node (lf 12819243183) (lf 118211594469526) (lf 1148555359906676926) (lf 139652339056726))) (node (node (lf 82209907356971112272592904) (lf 12685058221) (lf 16040927431) (lf 3391821)) (node (lf 33537319477275) (lf 118211393167559) (lf 139104127590573) (lf 98965710602256)) (node (lf 12148121765) (lf 62127843434569) (lf 8523800663) (lf 17046683683)) (node (lf 11879702697) (lf 68725718491165) (lf 17249018081) (lf 16644923512)))) (node (node (node (lf 1613961) (lf 93091568025196665124454420) (lf 123710025097375) (lf 3375385)) (node (lf 12147957909) (lf 12819226783) (lf 16175145189) (lf 3424613)) (node (lf 8191210140627843104918) (lf 1695949) (lf 9372026984762365821102) (lf 125354526933016)) (node (lf 1044931881915957384) (lf 123709085524113) (lf 68726792364093) (lf 131953475846196))) (node (node (lf 10268844169) (lf 8120606745) (lf 193520556802128) (lf 3309867)) (node (lf 1253401) (lf 17248526513) (lf 136905372803241) (lf 3375481)) (node (lf 10805829789) (lf 14832771277) (lf 974965) (lf 10469859356)) (node (lf 11879686285) (lf 14094467220) (lf 1720444884832141422) (lf 13422649416))) (node (node (lf 112710479126669) (lf 68723570860061) (lf 1876069) (lf 3227973)) (node (lf 1269787) (lf 125907840344261) (lf 68727060930637) (lf 3359103)) (node (lf 319523) (lf 14027448519) (lf 1859795) (lf 138549069316126)) (node (lf 11745419407) (lf 12765696388745191374874) (lf 17249067261) (lf 131956428636256))) (node (node (lf 7674566190327676371080) (lf 16980091053) (lf 130857454813382) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 117661570236615) (lf 9298226494919463764140) (lf 123154966773776)) (node (lf 1368103) (lf 62128917192781) (lf 17181909224) (lf 117659019165736)) (node (lf 11879686313) (lf 139103053766813) (lf 3187075) (lf 136355548954736)))) (node (node (node (lf 1351829) (lf 103366241173652) (lf 140202699612319) (lf 3440925)) (node (lf 1237015) (lf 140200551866527) (lf 16712081641) (lf 3244399)) (node (lf 18144022470681) (lf 1925327) (lf 13577312605488510992432) (lf 136349643374616)) (node (lf 1532077) (lf 8855378520966094717072) (lf 14020088513050138345532) (lf 13422362691))) (node (node (lf 13490135177) (lf 1531963) (lf 193520556703776) (lf 3326257)) (node (lf 2214797333) (lf 140750240579744) (lf 893035) (lf 3473785)) (node (lf 10805829777) (lf 15906480325) (lf 974947) (lf 138548935098396)) (node (lf 15906218125) (lf 1540295949585891398) (lf 1720444884563640382) (lf 138551887888456))) (node (node (lf 25840603766799) (lf 68723570745373) (lf 107598678076773038304034852) (lf 3408201)) (node (lf 50029725442067) (lf 15369576645) (lf 68726792429613) (lf 3473791)) (node (lf 55528357437477) (lf 14966972615) (lf 8389599349) (lf 13422362659)) (node (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 17249067233) (lf 15772450916))) (node (node (lf 1543675923) (lf 139100905906333) (lf 130857051930790) (lf 3440987)) (node (lf 8117288054694580748428) (lf 12101532530700077023300) (lf 13503521126143666798638) (lf 136349106503696)) (node (lf 1384615) (lf 62128917192721) (lf 2056315) (lf 15771959336)) (node (lf 11879653521) (lf 139103322218701) (lf 3260675) (lf 139654620758136)))) (node (node (node (lf 2617368583) (lf 12819161239) (lf 140202699514015) (lf 3309863)) (node (lf 47830836371475) (lf 140200551768223) (lf 16712016041) (lf 3375473)) (node (lf 53328528793625) (lf 5436448837) (lf 141303419363537) (lf 10469269532)) (node (lf 1925307) (lf 5839151123) (lf 139104127525053) (lf 1925187))) (node (node (lf 110512261177481) (lf 12685107379) (lf 141302345474257) (lf 3211577)) (node (lf 84122774184073) (lf 565315) (lf 1941739) (lf 3219847)) (node (lf 10805813393) (lf 15906480269) (lf 1007699) (lf 98966650126366)) (node (lf 3154436111) (lf 1540295949585793046) (lf 1153061709118554334) (lf 15772336214))) (node (node (lf 113810124972175) (lf 12685107357) (lf 1062977070778040484) (lf 3195211)) (node (lf 119857371906203) (lf 47834058006599) (lf 139104396091597) (lf 85771570872336)) (node (lf 125905692598437) (lf 14966972559) (lf 8389566517) (lf 1925155)) (node (lf 62125695672361) (lf 68725718605853) (lf 141304224686305) (lf 139653278580836))) (node (node (lf 29139004497941) (lf 69823216607263) (lf 62129454227497) (lf 3408225)) (node (lf 34636831121431) (lf 114912455614601) (lf 16175194287) (lf 86871619387416)) (node (lf 3288670217) (lf 132506252353743) (lf 8523833435) (lf 139649252048936)) (node (lf 1466419) (lf 9298167940976811278492) (lf 3416479) (lf 1466419))))) (node (node (node (node (lf 1155209) (lf 3557187621) (lf 140202833862871) (lf 3178773)) (node (lf 10537345173) (lf 1564847) (lf 66528037642281) (lf 3539297)) (node (lf 122606352326807) (lf 1044949476249747592) (lf 17114718383) (lf 109961363914776)) (node (lf 1044931881915957412) (lf 132506252353741) (lf 17114816731) (lf 125356405981236))) (node (node (lf 40133852274697) (lf 104465551376534) (lf 9371954918370892693662) (lf 3195179)) (node (lf 14429659287) (lf 17248542897) (lf 136904835899593) (lf 3359091)) (node (lf 53328528744465) (lf 7315628109) (lf 9445818464107209818288) (lf 117658213859356)) (node (lf 7315365933) (lf 14832672917) (lf 1153060608667254972) (lf 117661166649416))) (node (node (lf 10537279629) (lf 1548349) (lf 1153045214430625952) (lf 3309887)) (node (lf 84122707067016) (lf 55530505183301) (lf 68727060930661) (lf 3473789)) (node (lf 15100813457) (lf 5302181903) (lf 2056419) (lf 15771877406)) (node (lf 11879702671) (lf 122060220711062) (lf 141304359002361) (lf 125359358771296))) (node (node (lf 82209907429036952849072136) (lf 12685058205) (lf 16040927399) (lf 3359055)) (node (lf 15944730714125) (lf 13893181639) (lf 130307497500845) (lf 9664225296)) (node (lf 125906229502117) (lf 62128917192783) (lf 2039929) (lf 98967321215016)) (node (lf 132503030849705) (lf 15101305051) (lf 17248952545) (lf 16912449643)))) (node (node (node (lf 1220749) (lf 103915996995749) (lf 140202833862815) (lf 3408153)) (node (lf 1286293) (lf 17114325167) (lf 16712016101) (lf 3457381)) (node (lf 8191210140627843104910) (lf 1794253) (lf 1974385) (lf 10201423896)) (node (lf 1044931881915941000) (lf 132505178546321) (lf 14020088513050675347548) (lf 136351522422836))) (node (node (lf 11342585993) (lf 8120508441) (lf 1585320401323032608) (lf 3326251)) (node (lf 1677910037) (lf 17248526497) (lf 132506789159081) (lf 3408249)) (node (lf 88521357598865) (lf 15906513101) (lf 1007733) (lf 15771861020)) (node (lf 15906250925) (lf 120960373522580) (lf 14093884496544902529086) (lf 15772221512))) (node (node (lf 11611119757) (lf 33538661785629) (lf 107598678076773038304280644) (lf 3227975)) (node (lf 17044376608787) (lf 13758963909) (lf 68727060930605) (lf 3383707)) (node (lf 417827) (lf 14966989007) (lf 1859763) (lf 139648580960286)) (node (lf 16040452263) (lf 14967087323) (lf 17249067257) (lf 136354475212896))) (node (node (lf 7674638256168252850316) (lf 16980091037) (lf 130857454813350) (lf 3490135)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 1957999) (lf 125353990062096)) (node (lf 1324083581831888902) (lf 62128917192777) (lf 2097401) (lf 123156577386536)) (node (lf 132503030833321) (lf 15101305037) (lf 3195139) (lf 138554572243056)))) (node (node (node (lf 1613973) (lf 99517749035156) (lf 140202699579599) (lf 3522845)) (node (lf 47830433718291) (lf 12819226783) (lf 16175145161) (lf 3285391)) (node (lf 18144022470673) (lf 1925339) (lf 13577312605488242360368) (lf 138548666662936)) (node (lf 1925293) (lf 8855446076609906966672) (lf 114852565098911132447113276) (lf 14362001475))) (node (node (lf 13490266249) (lf 4228358203) (lf 1585320401323032608) (lf 3391797)) (node (lf 1677893641) (lf 1153025970829394080) (lf 909419) (lf 3506553)) (node (lf 15100813471) (lf 13758931085) (lf 974931) (lf 139648446742556)) (node (lf 8707709976289488437388) (lf 1540278906820018198) (lf 14093884496544902529086) (lf 139651399532616))) (node (node (lf 43432789811215) (lf 11658617006051033448476) (lf 130307766132933) (lf 3424585)) (node (lf 102815008792731) (lf 1679557) (lf 139104396091621) (lf 3506559)) (node (lf 55528894308389) (lf 16040714439) (lf 8121131109) (lf 14362001443)) (node (lf 1450033) (lf 1810525) (lf 141304224751857) (lf 131956697071716))) (node (node (lf 1220629) (lf 9298010295745849426076) (lf 1908841) (lf 3490139)) (node (lf 8117414157133615939732) (lf 12101532526851584983048) (lf 13503584176538449985582) (lf 138548129792016)) (node (lf 1433767) (lf 123709085573321) (lf 8523849851) (lf 131952670539816)) (node (lf 16174686377) (lf 16980353229) (lf 3293443) (lf 139654889193596)))) (node (node (node (lf 4764852231) (lf 12752142502) (lf 9371954918371161194702) (lf 3375401)) (node (lf 47830836371463) (lf 12819341489) (lf 15638012073) (lf 3408241)) (node (lf 53328528793617) (lf 6241787981) (lf 141303419314385) (lf 92369446043676)) (node (lf 128655344124076) (lf 1761491) (lf 1153060609606910172) (lf 16107044931))) (node (node (lf 110512261243017) (lf 12685107355) (lf 123709890896033) (lf 3326265)) (node (lf 88520954929289) (lf 581699) (lf 1958123) (lf 3375485)) (node (lf 15100813469) (lf 1695823) (lf 1007667) (lf 10603749406)) (node (lf 7449600047) (lf 122609976533143) (lf 1153061709118554302) (lf 131955757547606))) (node (node (lf 113260302041231) (lf 16980091067) (lf 1044961022799544484) (lf 3244363)) (node (lf 119859250954395) (lf 47833655336967) (lf 139104396091565) (lf 86871082516496)) (node (lf 12148088997) (lf 16040714383) (lf 7852564533) (lf 16107044899)) (node (lf 62125695672337) (lf 68725987057741) (lf 17249050865) (lf 16107044971))) (node (node (lf 1243008891927830546) (lf 1432179320012783646) (lf 66527500738633) (lf 3440993)) (node (lf 34636696838159) (lf 1044949476249747652) (lf 140203907735759) (lf 10200834072)) (node (lf 89464347790445215167578120) (lf 123709085573265) (lf 8523833403) (lf 12080144436)) (node (lf 1482931) (lf 123710025195735) (lf 3547567) (lf 1482931))))) (node (node (node (node (lf 1220745) (lf 4094074917) (lf 123710025162911) (lf 3277077)) (node (lf 12147957909) (lf 1564831) (lf 62129453998121) (lf 3375461)) (node (lf 105014032031895) (lf 1044949476249731208) (lf 16040714415) (lf 117657945423896)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 17114816699) (lf 12080472116))) (node (node (lf 40134926016521) (lf 3557105689) (lf 9371950412022486253726) (lf 3244331)) (node (lf 14429708439) (lf 17248542881) (lf 136904835899561) (lf 3391859)) (node (lf 88521357631641) (lf 100344827939109294114897932) (lf 9445818464106941382832) (lf 123155772080156)) (node (lf 11879686309) (lf 14765670596) (lf 2089087) (lf 123158724870216))) (node (node (lf 11611021453) (lf 33539064504349) (lf 1859683) (lf 3350935)) (node (lf 87971199107208) (lf 1459221259950268482) (lf 62129722662989) (lf 3506557)) (node (lf 8264866511433774596240) (lf 7449731087) (lf 2056403) (lf 131951999451166)) (node (lf 16040468655) (lf 999917328870719638) (lf 141304359002353) (lf 15033262176))) (node (node (lf 114909770817673) (lf 16980091061) (lf 15637995687) (lf 3359063)) (node (lf 51129505521685) (lf 14430052551) (lf 8855504637150434525356) (lf 109960827043856)) (node (lf 15369347237) (lf 53331750395977) (lf 1693419988264583272) (lf 11274838056)) (node (lf 11879702673) (lf 16980353243) (lf 9482770506747171700960) (lf 16913358972)))) (node (node (node (lf 1351821) (lf 103915996881045) (lf 140202699612375) (lf 3473689)) (node (lf 12147990677) (lf 17114325151) (lf 15638241481) (lf 3539301)) (node (lf 8191210140627843072142) (lf 1925325) (lf 62129856946257) (lf 15771828248)) (node (lf 10994736881380318609442) (lf 132506252353681) (lf 14020088513050675347516) (lf 138550545711156))) (node (node (lf 13490069641) (lf 171527303921688) (lf 193520556802080) (lf 3178801)) (node (lf 2214797335) (lf 104466222547104) (lf 9150666052578913616040) (lf 3424633)) (node (lf 10805829785) (lf 14027432077) (lf 958547) (lf 131951865233436)) (node (lf 15906218149) (lf 14765555860) (lf 1720444884832141374) (lf 131954818023496))) (node (node (lf 112711552966797) (lf 68723570810925) (lf 107598678076773038304280612) (lf 3342663)) (node (lf 32437673631771) (lf 15369576645) (lf 62129722466349) (lf 3408255)) (node (lf 811043) (lf 16040730831) (lf 1728691) (lf 11274616867)) (node (lf 12819226767) (lf 16846135515) (lf 141304358904033) (lf 138553498501216))) (node (node (lf 7674638256168252850312) (lf 139100905971885) (lf 127558517047462) (lf 3359067)) (node (lf 85837127663781805736230924) (lf 40136939708425) (lf 69826572574799) (lf 15771762704)) (node (lf 11745435815) (lf 53331750363153) (lf 2040040) (lf 125355600674856)) (node (lf 11879686289) (lf 16980386013) (lf 3227907) (lf 139654083887216)))) (node (node (node (lf 1613989) (lf 846776247694688404) (lf 122609976598687) (lf 3359007)) (node (lf 47830836387863) (lf 17114325167) (lf 16175145129) (lf 3309935)) (node (lf 53328528793629) (lf 128657491869900) (lf 13577312604388730732592) (lf 139648178307096)) (node (lf 1532079) (lf 1728595) (lf 14020088509751603462204) (lf 15033172035))) (node (node (lf 92919001391241) (lf 4228341787) (lf 123710025212113) (lf 3473717)) (node (lf 10330320810210796666888) (lf 140750240481440) (lf 876643) (lf 3539321)) (node (lf 88521223381137) (lf 15906611405) (lf 974899) (lf 10603487262)) (node (lf 4228259887) (lf 1540295949585891350) (lf 141304358756543) (lf 123159664394326))) (node (node (lf 9961593105864873598982) (lf 11658900734477227884572) (lf 130307497435301) (lf 3457353)) (node (lf 120407194837147) (lf 1876165) (lf 132507057823949) (lf 3539327)) (node (lf 99517413531813) (lf 13893165199) (lf 8121131061) (lf 15033172003)) (node (lf 62125695688745) (lf 68725987057755) (lf 141304224751841) (lf 136354743648356))) (node (node (lf 15944596496403) (lf 1564735) (lf 66528037642341) (lf 3318163)) (node (lf 8117414157133615890572) (lf 12101532530700077023240) (lf 17114734831) (lf 139647641436176)) (node (lf 1384489) (lf 132505178595529) (lf 8389615707) (lf 136350717116456)) (node (lf 16174686353) (lf 14832738461) (lf 3326211) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 12752142486) (lf 8265145767599913156766) (lf 3424553)) (node (lf 10256524826167014998022) (lf 12819341473) (lf 136905372803301) (lf 3441009)) (node (lf 18143888220177) (lf 6241755205) (lf 9445818464107210014928) (lf 98966515908636)) (node (lf 1417261) (lf 1794259) (lf 1153060609606910140) (lf 16643981379))) (node (node (lf 1155085) (lf 16845873339) (lf 1153045214564942032) (lf 3178813)) (node (lf 720660063086346376) (lf 680003) (lf 1925347) (lf 3391869)) (node (lf 10805780625) (lf 7449747535) (lf 811091) (lf 109961766567966)) (node (lf 7449468943) (lf 122060220809414) (lf 1153061709118423230) (lf 136353804124246))) (node (node (lf 113261375783055) (lf 139100906021045) (lf 1062975421309026468) (lf 3293515)) (node (lf 119859250970779) (lf 47834057990151) (lf 132507057627309) (lf 9663963152)) (node (lf 125906229469349) (lf 1712209) (lf 8523817079) (lf 16643981347)) (node (lf 62125695639569) (lf 53332555702301) (lf 17249050849) (lf 16108052592))) (node (node (lf 1243022086335799314) (lf 1564859) (lf 66527500738601) (lf 3473761)) (node (lf 10551816850933027127318) (lf 936859236700815496) (lf 140203907735727) (lf 92369177608216)) (node (lf 97318121824421) (lf 123709085556937) (lf 17114833147) (lf 109963242962996)) (node (lf 12550840499) (lf 140202833862875) (lf 3383707) (lf 12550840499))))) (node (node (node (node (lf 1351817) (lf 3557072917) (lf 140202833862863) (lf 3211543)) (node (lf 1253525) (lf 2089151) (lf 66527500509225) (lf 3391845)) (node (lf 7010483411371519295630) (lf 12175328519692063703106) (lf 140203773255855) (lf 123155503644696)) (node (lf 1044928033423917192) (lf 132506252353737) (lf 2072701) (lf 15772057652))) (node (node (lf 40134926082057) (lf 8120606761) (lf 1843297) (lf 3260715)) (node (lf 117658348617879) (lf 12685025441) (lf 128108474212521) (lf 3252619)) (node (lf 88521357631633) (lf 14027432133) (lf 9445818463007429755056) (lf 125354795368476)) (node (lf 12685025453) (lf 14765670548) (lf 69827243663423) (lf 125357748158536))) (node (node (lf 95118293082253) (lf 68723570860085) (lf 1876195) (lf 3547567)) (node (lf 87971199090824) (lf 13758963909) (lf 62129722662957) (lf 3539325)) (node (lf 303139) (lf 12322920481182758518798) (lf 2056371) (lf 136350046027806)) (node (lf 12819226791) (lf 6241869907) (lf 141304359002337) (lf 15772418144))) (node (node (lf 6493974569610265067656) (lf 12684992669) (lf 16040648871) (lf 3408215)) (node (lf 51131384602653) (lf 14430101703) (lf 9298240007368015970476) (lf 117657408552976)) (node (lf 15369412773) (lf 62127843418185) (lf 17181909224) (lf 109962437656616)) (node (lf 16174686383) (lf 14832853149) (lf 3162371) (lf 17047576702)))) (node (node (node (lf 1613965) (lf 103366241173668) (lf 122610245099679) (lf 3522841)) (node (lf 1482901) (lf 17114325179) (lf 15638241449) (lf 3211631)) (node (lf 1318945) (lf 1794255) (lf 13577312605488510992464) (lf 131951596797976)) (node (lf 1433773) (lf 8855446076609906966728) (lf 14020088513050675216444) (lf 139650057355316))) (node (node (lf 11342651529) (lf 171531867422760) (lf 1585320401323032608) (lf 3211569)) (node (lf 1677910025) (lf 140750240579760) (lf 1925227) (lf 3449251)) (node (lf 123705863954585) (lf 14832738501) (lf 1007735) (lf 136349911810076)) (node (lf 15906349229) (lf 1761367) (lf 1720444884832075838) (lf 136352864600136))) (node (node (lf 17043571204103) (lf 68723570810909) (lf 107598678058756990325784612) (lf 3375433)) (node (lf 50029859676187) (lf 1646789) (lf 68726792429645) (lf 3441023)) (node (lf 1351717) (lf 14027448463) (lf 137454121795762) (lf 12080021539)) (node (lf 16040583343) (lf 14967070875) (lf 17249067249) (lf 139653010145376))) (node (node (lf 7674638256168252833928) (lf 139100905971869) (lf 130857454583974) (lf 3391835)) (node (lf 121506840682645) (lf 57729796874311) (lf 69826572574767) (lf 131951059927056)) (node (lf 11745435815) (lf 62127843385361) (lf 17181909224) (lf 11275165736)) (node (lf 16174686381) (lf 15101304989) (lf 3252619) (lf 138555109113976)))) (node (node (node (lf 882795696851353736) (lf 103366241058964) (lf 140202699579551) (lf 3522847)) (node (lf 47830433718279) (lf 17114325151) (lf 16712016073) (lf 3342703)) (node (lf 18144022437905) (lf 1679437) (lf 132507192107185) (lf 86871887822876)) (node (lf 1925295) (lf 6107619411) (lf 141304224653533) (lf 15301640259))) (node (node (lf 110511187435657) (lf 12819341499) (lf 141302345490653) (lf 3522869)) (node (lf 88520954929301) (lf 140750106263712) (lf 1007723) (lf 3187075)) (node (lf 10805813401) (lf 14832738445) (lf 1007715) (lf 92369580261406)) (node (lf 7449485359) (lf 12618104419007622332438) (lf 140203773386943) (lf 125358687682646))) (node (node (lf 96217938927759) (lf 12685107381) (lf 1062977070778040516) (lf 3490121)) (node (lf 102265185861787) (lf 1630279) (lf 132507057823917) (lf 83572547584016)) (node (lf 11611218085) (lf 16040845519) (lf 8389566565) (lf 15301640227)) (node (lf 62125695688721) (lf 53332555816989) (lf 17249050873) (lf 138553766936676))) (node (node (lf 29139004465171) (lf 69823216705567) (lf 62129454227529) (lf 3375457)) (node (lf 1302559) (lf 12101532530700077006856) (lf 16175194319) (lf 85772107743256)) (node (lf 3288670245) (lf 114912858284177) (lf 8389615675) (lf 138549740404776)) (node (lf 8855234388183685070992) (lf 16980353181) (lf 3350935) (lf 8855234388183685070992)))) (node (node (node (lf 1122313) (lf 11946737814) (lf 9371954918371161194654) (lf 3522857)) (node (lf 10671562903) (lf 17248542909) (lf 132506789388489) (lf 3457393)) (node (lf 53328528777241) (lf 7315497029) (lf 9445818464107210014896) (lf 10469531676)) (node (lf 3288703013) (lf 14698602707) (lf 1153060609606779068) (lf 16912449603))) (node (node (lf 24740957921293) (lf 12819325083) (lf 1153045214564941984) (lf 3277117)) (node (lf 720660063086346376) (lf 811075) (lf 2056427) (lf 3416479)) (node (lf 123705863905425) (lf 5436465167) (lf 811059) (lf 117658348077086)) (node (lf 11879702695) (lf 122060220809366) (lf 1153061708313116862) (lf 138552827412566))) (node (node (lf 113261375897743) (lf 139100906021021) (lf 1062977070777794724) (lf 3342667)) (node (lf 1286173) (lf 12027628456416746422278) (lf 139104127590605) (lf 92368640737296)) (node (lf 15369314469) (lf 53331750412361) (lf 8121147479) (lf 16912449571)) (node (lf 11215841098488869093392) (lf 68725987057693) (lf 17249018097) (lf 16643981419))) (node (node (lf 10537345173) (lf 12819325087) (lf 57731139051561) (lf 3490145)) (node (lf 10551816850933027094542) (lf 8560226109437932765320) (lf 132507191861423) (lf 98966247473176)) (node (lf 128104984289447) (lf 132505178579145) (lf 16980599003) (lf 117659824472116)) (node (lf 1532083) (lf 123710025195679) (lf 3293455) (lf 1532083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16b23fac1fb0439 0xa2c0cd47f78ae6 0x14e42d642818502 0x174422147f98a66) (w 0x1a1e35f86868ff7 0xece1dc85330765 0xef21dcc2630421 0x1b2c33247fd8826)) (q (w 0xecc400c64f0fff 0x201635f86bc9007 0x20262c588078cf2 0x152c235480b885a) (w 0x203e2a285b8901b 0x20461d28013074d 0x8ec06e4813873a 0xe9a11dc0f101ea))) (q (q (w 0x205e2cd88158a8a 0xefa40cc57d0b35 0x1b2c364481b8142 0x16b440fc6bb103b) (w 0x20862b985610b1e 0x23c411c2cf0751 0x209e402869a904b 0x36a414c50f0b16)) (q (w 0x2541d9482b83fe 0x1e3c2e18818905b 0x1e0a417c78b0f1a 0x20c63c4878d09a6) (w 0x20ce2eb85e10f99 0x9fe13f82890335 0x1aa2144c12d0189 0x167a41ac6c90d96)))) (q (q (q (w 0xe9a41bc57d0b92 0x4cc3a348398112 0x175c3f9483b8f96 0x1ae432c483d8b96) (w 0x21061468106907f 0x20da421c57d0b3d 0x1b2c33b484584ca 0x1502424c6c9108f)) (q (w 0x15b22fec5fd0d46 0x17243f846a3892e 0x16ea41ec83d0fde 0x15f4143884b89ea) (w 0x213e14b8220909b 0x1992428c2970439 0x211e1d88665908e 0x19fa429c17108d9))) (q (q (w 0xb941e0467f8d02 0x215e29c85a890ab 0x4b442048598762 0x216e16383a49083) (w 0x210a42ec57d0b39 0x181c04e48438b8e 0x181e0928106813b 0x66a42fc0890e39)) (q (w 0xe1c221486183d2 0x2196365869890c7 0x1972433c0890f1d 0xc1c434c6290cea) (w 0xd1442c486b831a 0x7cc15743458686 0x21b613a821c90b3 0xad2437c2650b3d))))) (q (q (q (q (w 0x18aa438c12d051a 0xe9a315c18d0bee 0xa1c10e48738736 0x21de137859e90eb) (w 0x66a43cc5610fe1 0x105c40d487b8b02 0x217e041885e9037 0x84243ec3f7074d)) (q (w 0x6940cd487f83f6 0x18ce35f86329103 0x220e38784750e11 0x1e02442c16d0441) (w 0x5043da48878282 0x222e35786ac9113 0x87a446c5790b59 0x18a40c6488f8a9a))) (q (q (w 0x1b2643286c88c53 0xad2432c32f0629 0x1fe41da489183e6 0x4dc04080c69127) (w 0x225e0d6851e912b 0x226625581f30311 0x15b244dc6af0d81 0xf7c2c7489d88ca)) (q (w 0x2286090842e913f 0xea2451c3d30b1d 0xe6c1df48a585aa 0x207e40f858c914f) (w 0x106a454c07f018d 0xb3422d441b879e 0xc1c41f868e9157 0x1abc334483f89e2)))) (q (q (q (w 0x22b635786528cd3 0x10c417a88af8cf6 0x22ce2be85b89163 0x22d613b82790319) (w 0x17b245bc0250dad 0x22e600086250d4e 0x115c22d81ad09cd 0x6ac0d6818a9177)) (q (w 0x9b40cd48bd89ce 0x2024214425d84ba 0x17e435e858e9013 0x1af6403858e8bf3) (w 0xb5445d48bf8866 0x230e29b844c9183 0xec2462c1fb0425 0x137c22b48c78ac2))) (q (q (w 0x97c138819a9193 0x9c60a9844e84bf 0x17d2465c8490b59 0x7fc2a745f58bee) (w 0x233633f84288bef 0x16b2335c6810cd5 0x66a467c2750ae2 0xdac21848d183fe)) (q (w 0x201e403843291a7 0x10b246ac27d0561 0xdac21948d7908e 0xd2426e831491b3) (w 0x10b226ec5250a3e 0x6ac28e48db8d7a 0x199421648dd8a4a 0x147446e84e891bf)))))) (q (q (q (q (q (w 0x23862c2819a91bb 0x183a32bc6810cad 0x99c13f460f8bf6 0x238e09482b7056a) (w 0x2472c3710861 0x13a22f6c5ef0bda 0x17be28f85250656 0x872473c0d30211)) (q (w 0x83a474c17311a2 0x7ec3c348eb83f6 0x187e2fd861e91db 0x1e22477c16f0335) (w 0x23c63c184c30bbe 0x1db42ef84c30ee5 0xdac24282f491e7 0x18da47bc02711eb))) (q (q (w 0x7c403745fb8bf6 0x22e645c818c8c6f 0xbc20b1c16311d5 0x18940c648f986d6) (w 0x23ee0b887668c4b 0x1f4a47ec5370895 0x196c18348ff88fe 0x240612b819a8cb7)) (q (w 0x19f434fc6a10d3d 0x104406a83d09207 0x1a1c32849058b06 0x241e00882108ca3) (w 0x183432ac6a10ca9 0xdac1b886e48c1b 0x242e02180f49213 0x16b2486c4e108b1)))) (q (q (q (w 0x179c000453b8a76 0xa1415645e78bd2 0x243e08f842c8bd3 0xeca488c2870b75) (w 0x12fc47049138122 0x237e46f88c691c3 0x116a48ac57d0b75 0x5410a491785aa)) (q (w 0x24661d383ad0a9a 0x246e1d986650861 0xe3a48ec02900d1 0xcb60368067065a) (w 0x236a48fc5df0fd9 0x24862ac824f022a 0x1632491c4c30b15 0x10a2492c4cb049a))) (q (q (w 0x14bc423492786ca 0x10c48e4847885a 0x1760e4805c9253 0x2402495c03b018d) (w 0x1b24288490184c2 0x24b627781d50b52 0x147a497c39b0751 0x17a498c5250656)) (q (w 0x241c47549338392 0x24d60fd8901120f 0x83a49bc5e10ad5 0x6ac2ce8547034a) (w 0x24ee1b782f49273 0x23c10980150751 0x24fe0fd8906927b 0x250606680cf10d5))))) (q (q (q (q (w 0x1b262d486c90a25 0xfc18388691169 0x58447548698082 0x9f414189010336) (w 0x1e2c0fd81618436 0x8ac11289370fc2 0x250e281819a916b 0xac40e281a703ed)) (q (w 0x226c3444945856a 0x252600a892e928f 0x5ea4a5c4010779 0x2524109494d8c3e) (w 0xfec1de494983f6 0x23c4a4494f873e 0xf024a8c78b1293 0x100c2de49538736))) (q (q (w 0x25443de4955850e 0x25461158225126e 0x8943c581c71269 0x29a49ac22b0fc2) (w 0x255e1d780a90266 0x10de21b80150759 0x24f4085839d01b5 0x255c15a8437014e)) (q (w 0x240412b81bf0392 0x23c109821104c6 0x1f841d780a9043a 0x8943c5893503f6) (w 0x36e4a888b50456 0x8601380210dc9 0x72612c82670335 0x2d2205c40b0b79)))) (q (q (q (w 0x24dc06d44378c1e 0xbd430680b481b7 0x15be2f0856e8c1b 0x7ec45ac1670425) (w 0x24f61a98508926b 0x11aa4a8c08f1169 0x1abc34e4957888e 0x31c00382128d3b)) (q (w 0xa0c0e44959810a 0x23524adc2b5056e 0x7bc0f3819b0392 0xdf422148d592b6) (w 0x33c1e4495d87e2 0x1a26357868892bf 0x9fa364c5730d91 0x258615882b703de))) (q (q (w 0x258e1bc84010881 0x25024b2c0311151 0x14445c496780a2 0x3fc06680cb009e) (w 0x1632027c11301fa 0xb5c23840518986 0x86a066c4eb0197 0xa1c2dd846388c6)) (q (w 0x11444a385929173 0x1a2e350868a92d3 0x1a8606280050181 0x31c4b5c0090751) (w 0x25be00483ac92db 0x8424b8c48b0ad9 0x1a7432949738112 0x941b782f70a2a))))))) (q (q (q (q (q (q (w 0x1a760df82b48ca7 0xac415b81ed04fd 0x25de02b81d092eb 0x66a4bcc5470421) (w 0xadc13e828303de 0x5cc10d497b8562 0x163c44d86ac92fb 0x15442b986ad8aca)) (q (w 0x25fe3ff86a89137 0x25f24c0c55d1135 0x24044c1c28303f6 0x89c37f870d130b) (w 0x20d42b249878e22 0x15944bf83b4906b 0x262e13e819a9313 0x1fda4c6c2870435))) (q (q (w 0x1bfa41ac55d106a 0x1c444c38227127e 0x140038216930f 0x25562e88954931f) (w 0x261a4c8c0d301e5 0x25ca06dc93701b6 0x5044ac498783f6 0x134c2ce499383f6)) (q (w 0x265e24487d4932b 0x7f4440c1c11101 0x266615b8211042e 0x15924cdc1fb12b1) (w 0x2241d4497f92fe 0x162c4138514933b 0x2686004845a933f 0x26724d1c36f05ed)))) (q (q (q (w 0xcac22149a58736 0x17d62fa8000934f 0x3a4076803f1281 0x15cc4cf403f8226) (w 0x26a620183c281d3 0xac24d5c1ab08b9 0x79c48049ad84ea 0xa0c34e821a935f)) (q (w 0x120c23e87d28d3b 0xad414189009363 0x77437a49b3856e 0x15c08649b58fda) (w 0xa3c11e884a936f 0x72e0e5821a847b 0x7ec3fa81c7043d 0x26ee20183be9373))) (q (q (w 0x8824dec2750435 0x4410749bf837e 0x1b5c0ee870e9383 0x271614387f49387) (w 0x16ea06dc99301b5 0x774372499391c2 0xfb41d349c78f5a 0x86c2a680871393)) (q (w 0x66c14182b5037e 0x221c2ee826904b6 0x36c1138787084e 0x79c11e819a837f) (w 0xf4c44d423d834e 0x21c0638009075a 0x1c182489b8abe 0xe1c22388ab059a))))) (q (q (q (q (w 0x11f43be87890f06 0x272e23984870906 0x7dc1d4854d0d39 0x21c06380290012) (w 0xa1c15a81a7047a 0x90c3c3889b0f1e 0x174444d878e939b 0x221c0ba89cb139a)) (q (w 0x6fc3c68243084e 0x66a0dfc22701b6 0x1a8244dc26904b6 0x6fc3bf89cb8146) (w 0x36c1138427110e 0x20d62a88834837f 0x241d683ed0f1a 0x1e3c2418087018e))) (q (q (w 0x25ec13a82870f12 0x1e1c21388870562 0x6fe0df80db044e 0x1e0c4e6c44708b9) (w 0xf4c07484c10986 0x1b841d6836f03ba 0xc401480090efa 0x154404380c7000e)) (q (w 0x1e343c4878f0906 0x6fc2ee85e30ba2 0x36c1138427110e 0x63c0ca8272837f) (w 0x226c0e28914939f 0x274e2a385ba93a3 0xa1c15a869d038a 0x9f40d7819a93ab)))) (q (q (q (w 0x276615a852313af 0x13040a989970a39 0x1aec30d859302f6 0x111c234451d8ab2) (w 0x257a46ec8dd0c37 0x25040758869072e 0x1344267804f04f2 0x1abc36086110b26)) (q (w 0x1854336817b0c3a 0x14743ea86cb02a6 0x5a446e84730912 0xa6c13981ff0436) (w 0xd5c4ec81d3034e 0x1f7c1bc844106a2 0x15643ae879d0fc2 0x1cbc089878b049e))) (q (q (w 0x273c3f785730676 0x27343ea40eb81b6 0xdbc07484c10986 0x25ea28ec48503ba) (w 0x1fa42f187e101d6 0x1e2c3f785590a3a 0x8f40fb40eb81b6 0x275415882b5034e)) (q (w 0x3ac3f885d1050e 0xfbc1f583e3062a 0x1bc41d683d307da 0xc401480090f5e) (w 0x21c063801f000e 0x5d4048809f0e8e 0x3ae0df81410fc2 0x8f614189bf0569)))))) (q (q (q (q (q (w 0x3ae0a080eb0d41 0x1ef228ec2850441 0x6fc0a080eb1396 0x6fe323861681d7) (w 0x229a2c9c81f0fed 0x24dc07546118146 0x114e229859a81d7 0x185e37f822b0f15)) (q (w 0x187611382250e21 0x3ac49b86178c2e 0x157c43c40db81b6 0x16f427e88e081d7) (w 0x27c42846af8b7e 0x26bc4bd481f83f6 0xa442de48519366 0x1672148c8e10336))) (q (q (w 0x8444cc85470972 0x1422434c2650562 0x12e427245098976 0x139e25c84e689cb) (w 0x24f2274c4b909d1 0x2041dc48798976 0x5260a4816a8103 0xb7a0b5c2b90589)) (q (w 0x12cc27942c58576 0xee625984f085bf 0x24e2278c1351251 0x15843fb44f384da) (w 0x13760c984dc91bb 0x25d245ec4b91179 0xf7c49049298262 0x24e62ab89689243)))) (q (q (q (w 0x2742329c1dd0ca5 0x17cc000493d8552 0x17ae2f580008be7 0x632000c5f10001) (w 0x188c0c645f18c42 0x636313818c8c43 0xc1a311c659060d 0x197c18346278cba)) (q (w 0xc963308324860f 0xf221a3c663068d 0x19bc1e446598cda 0x197e33983c88cbb) (w 0x15021e4c6710791 0x1b2c30a45418d4a 0xd1e36583468c2b 0xc9232cc6cb0cb1))) (q (q (w 0x1afc32e43258d7e 0x150635f85408cbb 0x184a32fc6810cbd 0x191c30046138c8e) (w 0x17c635b85f08c03 0x18822f5c6b90bd5 0x1ae431146218d72 0x191e35386488c47)) (q (w 0x2324c6a70c95 0x1a4c0c640018d26 0x17fe33a85fe831b 0x189a2f9c6750be5) (w 0x191431846278cea 0x18ee322863a8c63 0xd12322c8e90441 0x121432943458ac2))))) (q (q (q (q (w 0x194e14d893c8c97 0x1142330c4c108b9 0xb34182466382a6 0x19be3f083148cdb) (w 0x142338c6870899 0x6bc2cf40518aae 0x1514339c4e5035f 0x205c1d383ad0662)) (q (w 0xa0410e467587da 0x125427a851e8d03 0xe6416d85ec8d27 0x84a352c3b50766) (w 0x1ade0fd86a782b6 0x1ae63c484750f05 0x1afe3d9847b0fb1 0x1b2e23a84810f4d))) (q (q (w 0x1e0a339c6730b35 0x19ca40bc5530aaa 0x1e0a198c3a50662 0x2202474c77d08f6) (w 0x6240c3821b051e 0x5c427a8495101a 0x3f44b380fe927b 0x2382029c0ff00a6)) (q (w 0x16ec23584d702de 0x128422384f50d26 0x257e0b8846a82df 0x194c4b3c28b0569) (w 0x7b44c546539136 0x25a615b82b103ca 0x7944bac2830569 0xeaa4c5c9691136)))) (q (q (q (w 0x194c15849978582 0x26660fe89c08ca7 0xac427981c10336 0x162a279c869056e) (w 0x1a1c402844d0a6e 0xdac17b48698aae 0x167c0d5887a935f 0x15f42de487b8b46)) (q (w 0x13ce13284f29367 0x241e2cf8547120d 0x26660fe89990421 0x26fe0f681e50335) (w 0x27061b18369060d 0x27363f089bf0de1 0x10b24e7c999137d 0xa1410e49d19092))) (q (q (w 0x7ec4ecc0a513ab 0x27762c0859e93b7 0xe9a000c0010c09 0xb843fe4605811a) (w 0xcd41f2866e93bf 0x27862be885d0b3e 0x1ba42dc3f310b5 0x26ca4f1c043005a)) (q (w 0x9dc2d649e58b92 0x534226875693cf 0x6fc07e49e9828e 0x15cc02849eb8daa) (w 0x94e31e825293db 0xc1231ec2870b81 0x6dc2d549ef859e 0x172442e41b5836a)))))))) (q (q (q (q (q (q (q (w 0x27c617283bc8b57 0x26ca149c29312ed 0x2944534977852e 0x12d625a844c93e7) (w 0xa1c15782610d5d 0x18c418349f58b9e 0x6000807c8c63 0x149203ec26510fd)) (q (w 0x99447549f789ea 0x1e7c2ed879a93f3 0x8542a3859e93f7 0x12dc25985a8842b) (w 0x27f61cd83aa896f 0xcf6218833d0b51 0x163225ac4b10969 0x18124ffc4d10342))) (q (q (w 0x23f42c646058736 0x28061af82f491fb 0xbda501c0710001 0x195c3594a0586da) (w 0x282613a85ac940f 0xee2505c14f08a1 0xcbc1fc46918d22 0x136c42e4a0d8752)) (q (w 0x1a5c1dc426d84da 0x284614085ba941f 0x284e27c817308d5 0xa1c4fa81ef0d5d) (w 0x1ee418a46af8b9e 0x285614182ae93eb 0x10c4457c8af05ed 0x278e09389e2942f)))) (q (q (q (w 0x16be2d8852f0b5d 0x7bc0f382811325 0x15141d245b18b9e 0x98c046887e9327) (w 0x286e1f9866e9433 0x16a24f8c39b13e1 0x27443fb4a1d89d6 0x97426d859c93a3)) (q (w 0x15cc46d4a1f8336 0xe9c43283a89443 0x1e8420b873a90cb 0x23fe24288fe8e77) (w 0x1702511c4c30a29 0xd241c74a2586a6 0x7bc0f3819a944f 0x9b6136828083df))) (q (q (w 0x15aa514c1ef055d 0x15c42dd4a2b8bbe 0x22bc2144a2d91b6 0x28be343844a915f) (w 0x28c628a8903085d 0xc12412c39b1049 0x15d42c542cb8596 0x28d633f842c9467)) (q (w 0x212621688490b51 0x206251bc5730b51 0x16ea26cc4d907e6 0x97251cc4fd0532) (w 0x13f451649b99372 0x28b615782431202 0x28124ccc9991451 0x181438d4a058046))))) (q (q (q (q (w 0xb0c267844a8c0b 0xbc43c844cf8aae 0x1aa514c2bb0572 0x86a035c06d0006) (w 0x13042ca4a3b82da 0x14cc29c86ac947b 0x1ab644585648a67 0x10b446d867b0a5e)) (q (w 0x11a444e846a947f 0xd441dd82e89483 0x290e33f86b28777 0x10c2522c2cd0751) (w 0x29260918a4786da 0xc4525c087018d 0x293e2ea856a949b 0x31a528c00b00d1))) (q (q (w 0x1442529c031010a 0x293252ac4eb08e6 0xfb41d64a578282 0x296e269859a94b3) (w 0xa1411e889b0561 0xa1c3294a5d813e 0x272c40984248ca7 0xfb4221843f0696)) (q (w 0x226c0f7897494bf 0x297a530c97b04b6 0x5042ee8a5d0ca6 0x15ac3ba4a5f8ee2) (w 0x29961e9882094c7 0x292a4cdc99b0ec5 0x135c1404a678282 0x29ae28f82b514d3)))) (q (q (q (w 0x1dc4536c4f50b61 0x29c614382b494df 0x1db453784f514d5 0x1dd4240847b0ee6) (w 0x1d9c3b884730ade 0x15be2e8814114ae 0x1172535c1411395 0x1db42238281034a)) (q (w 0x13ac26084c30b7e 0xbdc28985150582 0x17443b8844106ba 0x21c1d64a7383a6) (w 0x29de17b82c114eb 0x10d600f835d086a 0x10d43fd83eb0629 0x1dc453983fd080e))) (q (q (w 0x1ac432b869f003e 0x1da42af85650d66 0x29c4537877314d6 0x295c3b385d10ade) (w 0x1ddc2a88a670282 0x934312443594be 0x1a9413c82771302 0x1cdc1d688dd07a6)) (q (w 0x24405c809f0012 0x1ffc3b787650e9a 0x15742b286a9103a 0x245a05cc6a10aa2) (w 0x11ec3b68447000e 0x1da44cd80b908e6 0x297c3bb8a570ece 0x10d43bc8a670282)))))) (q (q (q (q (q (w 0x24dc0a089cb0eea 0x10d62e5856a8173 0x1ffc1da83950751 0x46c1e9842b0cee) (w 0x1d9c36f83ad06da 0xa400487370abe 0x272c04f87690062 0x24406380b90ed6)) (q (w 0x1de22b7c0870182 0x1ffc1da8561086a 0xe541e984290cee 0x1b7c1d483ad06da) (w 0xc401480090ece 0x24406389cb0ed2 0x21c2b787750182 0x22fa2b7c0b90ed6))) (q (q (w 0x15642b9824f06e2 0x1c6c36f87770ee6 0x4f42eb85df0ef2 0x266e0878435026e) (w 0x266c38d83df0eed 0xefa4cdc1370bae 0x14e41da49cb8146 0x10b433283b494bf)) (q (w 0x1dac4cd856a94d7 0x30a4cdc56f0172 0x29be1d480090146 0x175c2b54a718736) (w 0xe9a53cc77714e7 0x29f61e98a7b810e 0x24843bc884d0eed 0x222c2b2852f0aba)))) (q (q (q (w 0x29f42aa842d0cf6 0x4dc38d8473109b 0x29fe0968737021e 0xa1c1e084611229) (w 0x1da43bc87770146 0x14bc2af855d1242 0x10c433d888b0aca 0x11cc53f877306e2)) (q (w 0x4dc38d813d0dbe 0x4b439b810f0aaa 0x1ddc14e859e94ff 0x2441e983df043a) (w 0x2a0633f83b5085a 0x159435486b30ffe 0xe541cd87690abe 0x11cc53f85450a9a))) (q (q (w 0x43c2aa81370e36 0xf7c1278a3e94ff 0x290c2184a838aaa 0x15741b88a858aca) (w 0x17242ed87790ee6 0x15542398a830eee 0x26262af8988950f 0x1c6c0878a8714fd)) (q (w 0x29fe09e86df026e 0x87414e82a50b3d 0xed4216809107a6 0x1acc3bb87ff0cfe) (w 0x43c2b28a830d52 0x2a02543c55f0aaa 0x1dca540c10f0cd6 0x136c544c76d08ea))))) (q (q (q (q (w 0x23743bb859d09c2 0x9f4143819b0ef2 0x223c13a829d038e 0x15342a28771043a) (w 0xb3c1b687669517 0xf4c33b83ad0862 0x2dc1da8a6b0ffe 0x2a2a546c10f0122)) (q (w 0x8741528a810da6 0x4dc38d8a87151a 0x15342a2813d0dbe 0xe6c3b4855f072a) (w 0xabc28b85aa9503 0x145e48a84fd1136 0x1d9c411c0871045 0x236c2b8884a950f))) (q (q (w 0x145c3bb83df049e 0x2482545c5550ee2 0x21c1d44a8d8ae6 0x2a4616a8456951f) (w 0x11ec3b6844709a6 0x1ddc42688230ece 0x2a045458779151a 0x4b439b810f14fe)) (q (w 0x1d9a426c1370e36 0x882545c8230902 0x28c1e0891508ce 0x157c2ae87690ef2) (w 0x2a2c54185650eee 0x43c218867b1116 0x21343b983710aaa 0x4f436f81370e36)))) (q (q (q (w 0x17e436644679502 0xf7c12787f70ae6 0x1dcc26d8526909b 0x3b2549c35d06e2) (w 0x21ac10282070642 0x13bc276844b089a 0x13843b9876d08ea 0x15ec2ce84c109b6)) (q (w 0x16b444685710a6e 0x184c343881d0b5e 0x10bc34186790cee 0x6743b787650e9a) (w 0x15542ae884d0eee 0x21343bb8a9314fa 0xa1c0cd87790aba 0xa74150828304fa))) (q (q (w 0x29fc3b8846704ea 0x1c6c09e86df1502 0x266c3ba8555026e 0x2e43b5856f021e) (w 0xdc45458a848643 0x176c3bc87730aba 0x4f436f810f0b92 0x43c5458a8288cf)) (q (w 0x173c546877894fb 0x119c3bb8a7d0ee6 0x1c6c39b8a810642 0x1dd42aa8137025a) (w 0x2e43b5856f1336 0x119e2e486528643 0x15922b7c5c91229 0x176c530499b8902))))))) (q (q (q (q (q (q (w 0x12041b58a8494fb 0x2a0601480c694ff 0x263a542c3710a29 0x2a0244ac89504c6) (w 0x14bc2b2498f8256 0x19ec402888b0b16 0x90c51e4a8b8cf2 0x59c2a5821708b2)) (q (w 0x29aa51ec085116a 0x2a561ca8a9387a6 0x2a5e19082650ec5 0x85c2a680151339) (w 0x1d8c0448a970422 0x261c3b14a978642 0x541094a998642 0x20e641c83ad0a9a))) (q (q (w 0x84454dc2ab12b1 0x85a54ec0890a9a 0x2400a80c70556 0x1d8c0448a9d133a) (w 0x14e453542178642 0x225438d42ab91b6 0x201451e4895822a 0x11cc23d86790eda)) (q (w 0x90c2a88a3f085a 0xe6c40d8737112a 0x1ddc10b856b0eea 0x1dac1908763152e) (w 0x207c3b14a3d8172 0xb5c2344a9d8642 0x1ffc1d884f5088e 0x19dc29c87730eda)))) (q (q (q (w 0x236c53f847308f6 0x1cdc44a8a3f085a 0x28f43b4855f153a 0x1dd454b87770aa2) (w 0xc843b182170ad6 0x28f612180b90ed6 0x22562b9889511b5 0x263c36f836d0851)) (q (w 0x1b1433f88950e6e 0x28f43bc85730b1e 0x1ddc2a880890486 0x85c2b58775152e) (w 0x2e43b583210ec6 0x2241e98838912b 0x2a6241cc3210ec6 0x22565438839112a))) (q (q (w 0x30c087809114d5 0x1da42af800712b2 0x15341ca839b0426 0x15ac3ba8839112a) (w 0xc843b18089042e 0x139a109c0b90ed6 0x173c43842178672 0x20e640385948643)) (q (w 0x21aa44ac1ab0b41 0x16b41a084ef0af6 0x1ffc40e83b10b5e 0x1594521842892b3) (w 0x159251ec55f131f 0x111c22c4a878d52 0x1fc01480bc952f 0xf4c1ef86049533))))) (q (q (q (q (w 0x72e0e781ca8c0b 0x298a54ec2cf0759 0x84c37e87630452 0x6ac4df81f694c7) (w 0x1dc42b782af038a 0x8a450c8762953f 0x2632550c2130dfa 0x274e0b9850313a6)) (q (w 0x2a8e55084350ee9 0x15a2552c3df0e36 0x1dc44cc4aa78b96 0x11d45454999850e) (w 0x16ea554c4c30aae 0x2aa43ba856914aa 0x15c414382af03a6 0x26643b984c30b16))) (q (q (w 0x1a7c33c88050aae 0x1c6c08f842d0cfa 0x2a9410986fd1546 0x1dd455487729333) (w 0x28b252ac5cb0b9e 0xa2c261877303ce 0x266412189010b2a 0x19e440285570ee2)) (q (w 0x1c6c08f842d14aa 0x2a9410986fd1546 0x47c2168a5514c6 0x1bf45528aa30e36) (w 0x26fc47149998426 0x2a8438d4a2d84b2 0x7ec4a84a5587be 0x8a4550c76314c7)))) (q (q (q (w 0x10d43ba82130dfa 0x20da4ccc9990eda 0x362551c26b07ee 0x40c12080ef0796) (w 0x16ac4d98517153e 0x27140fd865300fa 0x1d8c1328845050e 0x15f421a87750452)) (q (w 0x1dc44cc87770b92 0x10b2077c2130dfa 0xf4c2b881039196 0x24fc3b145178b3a) (w 0x1dd410986fd0452 0x295408f88da9197 0x1ddc38d85730aa2 0x232c121826504c6))) (q (q (w 0x1bf43ba82290ec6 0x232e07787790426 0x266624584471481 0x271604a80230169) (w 0x202c2b5897111e5 0x3bc3bc88cb0ae6 0x2a7e515877294ab 0x1db4552c4eb1331)) (q (w 0x295429485571092 0x232c07787790ae6 0x295624585688a53 0x14a6465852914f1) (w 0xf1c22583230cb5 0x1a9416c852d0a7a 0x1d8a191c561076a 0x1443028451040a)))))) (q (q (q (q (q (w 0x1ddc2b985570986 0x3bc3bc856b0bae 0xc8c3b483c79196 0x20143ff88ad05e2) (w 0x19dc33d80af0d0e 0xdac2188a170cf2 0x1bf43b787650e9a 0x14a407787790426)) (q (w 0x2be4658473153e 0x232a191c265120d 0x25c2fa46058ad6 0x196c18386a50126) (w 0x29e60d582ae8127 0x13b416c8345068d 0x24c1a2c81d0ffe 0x1da433b85610ffe))) (q (q (w 0xf541b5839b0862 0x177c3bb8773074a 0xb0418e86050bae 0x1dbc3b2874d015e) (w 0x3bc3bc82130dfa 0x15b429483d31196 0x25c43b640af9196 0x1d9a057c8cb015e)) (q (w 0x2be46580af0d46 0x13b4277863103bd 0x14428785150342 0x1b3436888050d3e) (w 0x8243b1431d8ae6 0xab42fd853f04c6 0x67c13f86c7089a 0x77c0ce89ff0342)))) (q (q (q (w 0x1a2c34f851503a6 0xab20cfc5570ee2 0x93413f8763139e 0xd1e1218771033a) (w 0xd1c4358247045d 0x18e40cf86c300a2 0x13b427786230c5e 0x1db42b986df0e9a)) (q (w 0xe920cfc7650ede 0x20141cd83c70582 0x158434d87690d0e 0xc740cf85a90a1e) (w 0x20241e983d507b6 0x1a8c3b3836b08ee 0x1d943b688f30aae 0x48c08785630ede))) (q (q (w 0x1c6c08c87370162 0x84c37e80af023e 0x1ddc2b985df0ee6 0x3bc3bc88cb0bae) (w 0x67e1cd83a481df 0x3be465897101dd 0x3bc117ca2d1251 0x48c36f811f0e36)) (q (w 0x1bf405781190e6e 0xab2057c7710426 0x2612077c131137e 0xb341d2431d8ee2) (w 0xf1e01189a2868f 0x24fa294c9370ee9 0x193c17a431d863a 0x18be1c385268c0b))))) (q (q (q (q (w 0x14a2318c1431315 0x1bf418e87630452 0x2be057876b0426 0x16fa109c7ff076d) (w 0x46c472431d89fa 0x18e608a8a6a8a53 0x23e236fc08b1539 0x1c6e15c82bb0902)) (q (w 0x140439bc2e308d1 0x13d42dc4769888e 0x206e1cd881a8edf 0x16fa179ca0705e5) (w 0x4b406c48cb880e 0x9ac2d140d9826e 0x23e609680c091e7 0x11c24c2c03b0185))) (q (q (w 0xb541d5498b8a02 0x13ec20c85be939f 0x281e1fb85a093ff 0x15f4516c2690b39) (w 0xae41384a9d89c2 0xd441e04271857e 0xd405e42bf877e 0xea2555c12b153f)) (q (w 0xe9a197c3a7065e 0x36c3b24a0d941a 0x2abe1cd83bc955b 0x115a2b3c4970acd) (w 0xe6c42d4ab1859a 0x2ad609188e49567 0xe6c55bc08310f9 0x195c35985649573)))) (q (q (q (w 0x10b255dc71b0902 0x2afe1e98abd821e 0x168a560c1190859 0x50421f49a7934e) (w 0x7cc2934ac38bba 0x2b1e16683ac958b 0x2b260c181c70569 0x139a565c7990629)) (q (w 0x111c22d44e78362 0xaec1798564959b 0x100456542b98572 0xd342df42f387f6) (w 0x15142cd4acf8696 0x2b46193832b074a 0x1092569c2e508dd 0xca4568412f825e))) (q (q (w 0x20064008a2895ab 0x149256bc4990ad9 0x13fc28f4ad986ea 0xc0e171830295b7) (w 0x30a0cfc2cd033d 0x2b7e0188add810e 0xd444a94ae18146 0x22024a9c0a30c22)) (q (w 0x62410f822103fe 0x121c3b28171030e 0xf2c1d24ae38f32 0x254c565839f077e) (w 0x45439d49538146 0x1e7c1278a831302 0xf4c1f583f30f2a 0xefc3bd83a50e3e))))))))) (q (q (q (q (q (q (q (q (w 0xe6c4d283a90106 0x2b8c4a9871f8146 0x1e442b6879d0146 0xa7410e473b95c2) (w 0x115c2a1854b132a 0x1e6c4fd8a7d09a6 0x1d924a9c79f0f32 0x1dec11389fb805e)) (q (w 0x2b8e05187f51597 0x15742d6852b0571 0x2b8c13a82870f42 0x1c6c240864f103a) (w 0x5643b2471b803e 0x135c41a845f090e 0x9f4143819b0f42 0x2b8e3cc82750506))) (q (q (w 0x8742a5800708b5 0x1c6c3cd895315c6 0x121c4fd471b8146 0x1c7c17983be92a7) (w 0x1e544a980a30736 0x2b843c8873b0e36 0xfe2179c56d0f3a 0x1f41d68457066a)) (q (w 0x26740448549073a 0x20656581fb0102 0xd741b683050f21 0x43c09e86e30862) (w 0x1ffc33b80811496 0xaf415d87950762 0x20617987930abe 0x57c179c171030d)))) (q (q (q (w 0x2e604080db0172 0x2e4040802f1559 0x2042b6879c8103 0x26a4232888e8103) (w 0x4fc37140b99376 0xe6c54743bf818a 0x22d4113877a8e37 0x1d940438a450a9a)) (q (w 0x25c43ce8081094e 0x1cee01780c28e3f 0x4fc514836f0dc5 0x2aec35987950cae) (w 0x1dec06285550aca 0x1e4439d8089005e 0x941df8794818b 0xefe15c8abb003e))) (q (q (w 0x7ec04489b90421 0x15442aa879f0ef6 0x1e640628765077e 0x3163c8879d08e6) (w 0x159435487ff0761 0x314244879a877f 0x1e7438f855f0102 0x31638d879312e2)) (q (w 0x1dec371c0871269 0x1ffc35485650aaa 0x157c0628091076e 0xaf415d871b0f26) (w 0x25c43ce808108e6 0xdac40083b08103 0x1e842b084970f22 0xaec2b68473086a))))) (q (q (q (q (w 0x11d41df40c5857a 0x3143ce855f0aa6 0x2043cb82bd0576 0x5c401d8898818b) (w 0x11ec23e87910eca 0xec43ff86a90aca 0x157c3cd82bd0576 0x174c2b443bf8aa6)) (q (w 0xefc515879c8ba7 0x2043cb80c50f36 0x3144978792818b 0xa1c11040c5810e) (w 0x1e5238fc171077f 0xc1239dc0c5126e 0x1e443b283870076 0x11d423d847d0f36))) (q (q (w 0x3143ca80810f2e 0x2ab23cdc73b0f3a 0x1e7e06287950076 0x200606281410f29) (w 0x872447c01f1495 0x28c14389bb0a9a 0x157c2ae87930f42 0x1cec3ce80c50f2a)) (q (w 0x1e7c15c87909133 0x504525801f1132 0x154c06287950f36 0x2043cb873b0f3a) (w 0x200444782b88f37 0x1e5c39d879d0aa6 0x2063cd84730102 0x3143ca879f14cd)))) (q (q (q (w 0xae404087908573 0x1e8405180b88103 0x2042af855d0f26 0x1e7406287950f36) (w 0x171c40c40818e76 0x5c410f40b987da 0x2400980c2818b 0x45454142b98102)) (q (w 0x127624e856c8b8f 0x217239dc08900f9 0x25fc1db479594f2 0xaec2af855308f6) (w 0x28c3c98091057a 0xb3c3c882d50f2e 0x1e721dbc0810572 0xeca3cdc3b715ae))) (q (q (w 0x1d9413886850ffe 0x1dec239855b0f36 0xedc3ce88c50ada 0x5404382d50f2e) (w 0xae404880a30f26 0x174a040c0810576 0x16d421042718922 0x126c01981868573)) (q (w 0x16d601682fc876f 0x83a2e9c1c50a11 0x21820fec15d03fa 0x5422b476583c2) (w 0x1e5e22388528f27 0x24523cdc70d0629 0x275c2cd479f8502 0x1f7418a47a18b3e)))))) (q (q (q (q (q (w 0x88404f805a9003 0x140c0405b80ba 0x93c44f485d8022 0x46c21848618ae6) (w 0x28c1e1488f86da 0x138e271845c9133 0x16723cbc48f0f2d 0x1a7244fc54304d6)) (q (w 0x21445a469d8a8e 0x1d640b98900916b 0x7ec3ac8161127e 0x24d61418a3a82c3) (w 0x130c4f489470b15 0x23c35349478eae 0x226620188988d4f 0x1a9a35bc0850d6d))) (q (q (w 0xa0c4be495383f6 0x255e0b9895692ff 0xac24cec8570769 0xe6c52249a9825a) (w 0x275e27a89149373 0x27ee2d083d30851 0x251a514c1550305 0x31a4a3c7570aae)) (q (w 0x130c4f44a79805e 0x13d42f74a8f8eae 0x95c0fe4aad8b9e 0x824127871883fb) (w 0x51c0a580730106 0x51e0b0874f0ab2 0x51c40288a3074d 0x18cc0b0874f0ab2)))) (q (q (q (w 0x1d3c2ac8541072a 0x95e0a5814d02c2 0x11ac451c35305d1 0x2b2e00480c69577) (w 0x93c38c813712d9 0xe54319814704ae 0x5843a785590a82 0x1d6a12bc14b029a)) (q (w 0x12a43ab89e90986 0x1d3c2ac8473094a 0x8943a6856d02c2 0x129634381610e9e) (w 0x5843a78559151d 0x150616683aa8953 0x1d6a547cabb10a5 0x2aee24a848f0952))) (q (q (w 0x1d3c25282290eb9 0x95e12b86fb02c2 0x5be0b78a690d25 0x2441d38a930ea9) (w 0x24ac061810f0282 0x1d3c11486fb0076 0x2b62252c53902c2 0x57c45544fb89f6)) (q (w 0x27da549c75714d3 0xdfc18a49f788e6 0x7cc2e784fb13ee 0xdfe1ce84730eb2) (w 0xdfc3ad84751525 0x1bea1bfc4730a92 0xdfc25281470452 0x15cc3b081610e9e))))) (q (q (q (q (w 0x12962b6875c86ff 0x28421bfc47306fe 0x111c22b84d70b9e 0x1d5c3ad84f5059a) (w 0x2a9c3ae847d0906 0x15c43ac837f0e9a 0xdfe23985730ec2 0x1d5c53685cf02dd)) (q (w 0x120423d874d0eb6 0x1d442528759090e 0x15cc3b0847306fe 0x15cc21a876082df) (w 0x13ee0ab818a86ff 0x5b43b2819b005e 0x1d6410e822103fe 0x5c40c449f7850e))) (q (q (w 0x85c00b4a11805e 0x12a416a815f08be 0x28440f981e90eb6 0x1d3437d8147005e) (w 0x5843a782270452 0x1d74343816f0b0e 0x5e319825706fe 0x1d3c1138abb0e99)) (q (w 0x1d74343816f02c2 0x5c319825706fe 0xa1c46e8760802f 0x2a3438c416f84ea) (w 0x4b409b87550e6a 0x85e0b0874f0282 0x7240b6802f0311 0x89c3a684730eb2)))) (q (q (q (w 0x5843a782290df6 0x51c55586dc84af 0x1cd42fd8121013e 0xf7c54686c711b6) (w 0x1d5412b871910c2 0xad415685e30486 0x1bec2ac8573042e 0x89c3a681f30452)) (q (w 0x24f210bc1610e9e 0x173c4fb82b50176 0x7cc0b782170ec2 0x89c114874d0df6) (w 0x5843a7875908e6 0x15920b7c0170d9a 0x1aac0b0874f0ab2 0xc120b7c16f002e))) (q (q (w 0xec45d84570656 0x1d443ab82cd088e 0x1d64239848108ea 0x21c49542178eb6) (w 0x1bec10b856484af 0x5bc11382290e9a 0x5843a785590b0e 0xe9a00bc0170d56)) (q (w 0x251c2fe83d3072a 0x172c0a387610ae6 0x12a434686850bf6 0x52c2b5856d0916) (w 0x5843a78559029a 0x1d6a0a5c0170eba 0x5c3ae814b1456 0x53600b84a48297))))))) (q (q (q (q (q (q (w 0x1d3c24c82250e99 0x52c37d814d02c2 0x1d3a00bc0170eba 0x5320a5c161044a) (w 0x86a00bc01708e6 0x7c40c4414d83fe 0xce40d884e482df 0x85e2a283aa8363)) (q (w 0xdfe00b8a730ebd 0x226a252c13d0569 0xd2c22145fd89fa 0x15fc1a386728c67) (w 0xd2c1c88425073a 0x110c3298a6115a2 0x5043188ac314ba 0x27a2329c3ed0eb2))) (q (q (w 0x1d3c2aa875708ea 0x111c534468d82c2 0x11ac1a982e9091e 0x1e5c2238171091e) (w 0x1d74113874d075e 0xd4e0b0874f06fe 0x226a329c5dd0ca5 0x172414385ab13a6)) (q (w 0x3344ce46dd8eb2 0x86c048854b0766 0x14344fd47198442 0x16b42d7889b0ae2) (w 0x1d8438c82750506 0x1a3426081710dba 0x1a1c3ff881d0cfe 0x159435586a90d66)))) (q (q (q (w 0x1d641a9875708ea 0x1d54113874d0aaa 0x1d3c11486fb0ca6 0xebc00b875f02c2) (w 0x284200bc37f0eba 0x1d6c1a9c1f3092a 0x8a43a686fb002e 0x1d3c1bf875d044e)) (q (w 0x6ac272401782c2 0x157c21a875c86ff 0x5e00b85610ec2 0x1d32329c3d31021) (w 0x12a20a5c14b15ae 0x1d6c31a868b0916 0x29ba254c4731456 0x29cc3af84a9028e))) (q (q (w 0x1bec00b87530736 0x1d3a0a3c56d0296 0x51c3ae81610452 0xfc61f889a68297) (w 0xafa254c2270e99 0xbc56e46358146 0x1d4c0a586fb0146 0x51c3ae84a9002e)) (q (w 0x1c0200bc1610e9e 0xce427340818102 0x52e2e48a9c828f 0x204a0b0c5c513ad) (w 0x156c331433987ca 0x139e2ac88608953 0x14ca331c5511515 0x173c13645338a5a))))) (q (q (q (q (w 0x1a2e0f08ac884db 0x23f2318c5dd0c61 0x15844ce468d8aae 0x1bee2a88a3e8dbb) (w 0x108a380c55f0e31 0x28da20fc41f061e 0xa544e944238ac2 0x1c662ac884c852b)) (q (w 0x1bc21a2c3610689 0x27e239ac7750072 0x25e443b474d82aa 0x1d3e1fb808d04de) (w 0x8601088b70e05 0x20e20d8c1b101e9 0x265a3a8c36b0986 0x1ffc1d882f1072a))) (q (q (w 0x1d4e35986570d52 0x1d56115873b0e11 0x19e23abc7d10629 0x1d6626188d910d2) (w 0x10ca3adc47d0ef1 0x112a3aec5651486 0x14f429682c3098a 0x1d861b6875c8ebf)) (q (w 0x1eb2409c11514fd 0x1b2e36587d308f6 0x17023a8c5570ea1 0x230c02848398a06) (w 0x1b6c0908716909b 0x45408d86d890c3 0x12ec4a1486190c2 0x26fc372487788e2)))) (q (q (q (w 0x22de1b583710f56 0x230e1b8836d0f59 0x10fa47ec6ed0629 0x170c45946338c66) (w 0x102e146840a9257 0x21aa49ec1711319 0x113c226831f098e 0xb944a7431f802e)) (q (w 0x16d616785b49287 0x1b724a3c5790b51 0x2541da494f812a 0x193632682c492f3) (w 0xe161c2837b0629 0x10b24cec5490755 0x13a18dc4310636 0x5c4a0404f802e))) (q (q (w 0xfe00b803e9283 0x17aa2f3c0170bcd 0x5c2fa45eb802e 0x17b600b85ec8beb) (w 0x18a22f9c0170be5 0x5c0294629802e 0x18ae00b862a80a7 0x17c2312c0170c49)) (q (w 0x5c31045f1802e 0x63600b818c8c43 0x21aa352c0170d49 0x5c000486b802e) (w 0x269e00b8a028003 0x24a4acc01712b1 0x14d429d4017802e 0x14d61e584208127)))))) (q (q (q (q (q (w 0x11aa29dc5f30c51 0x17ce2238171091e 0x14860d681a50a41 0xc524e9c36b0a25) (w 0x17d418349d78f8e 0xf2c1ab879a93d3 0xcd42e4856f1366 0x27de13285ab108a)) (q (w 0x1ab633d852d0d59 0x15ba4fbc28713ed 0xcc0c445fd8bfa 0x1c0c149f98936) (w 0x185c05749fb8312 0x152c24d846a8c2f 0x2846477846e9407 0xa44df804500cd))) (q (q (w 0x290e0b2845e947f 0x1aa440e84ed0b51 0x2762f5809c94bb 0xee2530c5611119) (w 0x5b446841b7836e 0x29d2468c2210d02 0x1417e4a69859e 0x2a2e16783ad14df)) (q (w 0x11c2549c2a30ad5 0x7cc3b84a9d82e2 0x11d423e8aa78fba 0x12e425f859c9577) (w 0x121c2408aa69593 0x12e42468ab0954f 0x7d43ee4ab1897a 0x20d43f34ad18dda)))) (q (q (q (w 0x2a4c3f08275050e 0xa8c14d8ac90fca 0x2aec54887d08537 0x12f425c829b08e6) (w 0x1dc214dca930fc2 0x12ec4af4a91844e 0x1224235495f897a 0x8ac4c3870c9527)) (q (w 0xb12564c7710fc2 0x87a162c65b0c92 0xbc52546498146 0x1e1c132859c95b3) (w 0x12fc2a885550fca 0x172c2dd44b98972 0x2b96548878695c7 0x19b24a6c0251299))) (q (q (w 0x2f2336c4a70076 0xe6c2a74ae78106 0x153e0fd84bd097e 0x15aa476c8ed0435) (w 0x8943c3893f0552 0x12ec52084990ee2 0x124c0fb4ae9897a 0x17d43264aeb8936)) (q (w 0x22dc1b68ad08c9b 0x162a45bc7ab0332 0xb5c4894ad18ae6 0x2bb623889138446) (w 0x1dc40b8822911d9 0x1e6c57487e10456 0xa6c1898311061a 0x154c55d856491db))))) (q (q (q (q (w 0x130c45b85149577 0x175c2f087e513ae 0xc4c188830d03a6 0x254c56445e18ad6) (w 0x155425c87870552 0x1eaa25cc5630aca 0x12e45538ab19562 0x12e62af8abb0fa2)) (q (w 0x1cac0418acb0759 0x15cc40483d307be 0xc4c3ab85570986 0x1f92553c311061a) (w 0x275c45b8aa714e6 0x7dc3b8813d01b6 0x12643f384970fba 0x2b8c52084910916))) (q (q (w 0x64c25c87e1116f 0xc340cb84bb097e 0xa6c25e83130622 0x64c45b44b991da) (w 0x12f40cb84bb097e 0xc4418988ed0536 0x5c454848b7861a 0x28c3fa87870442)) (q (w 0xc4418989f511da 0x22dc3f0829b061a 0x257c54844b98972 0x12f425d8a410fc2) (w 0x125c2f08756916f 0xc4c188830d0916 0x11cc25c86b10d3e 0x1d5e11387e08bc3)))) (q (q (q (w 0x178624885e10fb9 0x27d645b87710eae 0x88423880a305d1 0x22dc4fa849b02fe) (w 0xa6c25e83110976 0x223c4eb417f91da 0x12b40fa88fd01b6 0xc4c188830d0f56)) (q (w 0x22d425c86b30cfe 0x1dc43fa809f0e86 0x7ec10d81710bc2 0xa6c476817f0f0e) (w 0xdc09e80c6861b 0x65c0c9830d15d6 0x5fc3c388ed010a 0x11a416b83b2810b))) (q (q (w 0x24405187b9010a 0xa6c25e84bb0fea 0x12e435487ff11da 0x2ba042c17f0f0e) (w 0x4f4525417f81b6 0xa6e1cd8810832f 0x12ec54e430d87da 0x7ec10d44b9897a)) (q (w 0x27c051841c897b 0x8822f0c3130622 0x18ac34b48b58146 0x22de2b9858c8d2f) (w 0x5a466c36b1199 0x1aec476c7ff068a 0x23f62b08799095e 0x2a9c1ef81370e55)))))))) (q (q (q (q (q (q (q (w 0x130c2ab84491012 0x27d62b987ab06d6 0x23da548c08d1231 0x21ac1a282d90c9e) (w 0x2a443c3824d048e 0x1cac47e80510486 0xf4c1ea83df07b6 0x12bc2b0892d1012)) (q (w 0x155c2b684730f32 0x12be2b9836b0986 0x1caa3ccc4350fcd 0x27d43e3472b87be) (w 0x1e6424b849902fe 0x1f442b585d70fca 0x15b424887dd0916 0x153e2a787b891ef))) (q (q (w 0x1c3411284af0f0e 0x15ac2eb87e511ee 0x1eac3ee87c70f32 0x12443b8817f0fa2) (w 0x15b424c848b092e 0x4b405086a0895f 0x1f761b584288f33 0x1946225865105e1)) (q (w 0x3a247bc0830181 0x12fc48848fd87a6 0x8ac3f049118976 0x26024fac771095e) (w 0x1f8412182630e56 0x91c2c6472b895e 0x27d4386458d8aee 0x2a46277862493eb)))) (q (q (q (w 0x257c25c849b05d1 0x172448844b98622 0x1f4655887d09223 0xad254ec3df121d) (w 0x12fc31e4aa7850a 0x1a9c4fa44bb8976 0x1c34114878703f6 0x22425fc4af0fc2)) (q (w 0x1a9e56c817e8c7b 0x1c363e384bf0282 0x6223e3c73b097d 0x1cac43f49f58936) (w 0x1c343e387e50c7a 0x12e43b8463d8fce 0x1f8431e8787044e 0x1d5a25cc3af095e))) (q (q (w 0xbc573463d895e 0x9cc31e87710e57 0x207c0968787055a 0xa1c488841d0bc2) (w 0xc440cc81930976 0x109c25f80850626 0x21625c870d075e 0x1ee2f3860300f5)) (q (w 0x2a7a0c9c0850a9d 0x2b920ccc6ed027a 0x9ce25787e10326 0x6663a1888f0331) (w 0x882188c087097d 0xa140cc431382e2 0xc444c287ab0626 0x1acc33f84bf0e1a))))) (q (q (q (q (w 0x1c7c3f3419984e6 0x159425787e10aba 0x15540cc84af0fc2 0x12bc3f081930f0e) (w 0x1ee425f80a304e6 0x68c28a4085810a 0x66609b88f68327 0x1f8423e84870fa1)) (q (w 0x1dc2139c085095e 0x214239827312be 0x9ce28787da810b 0x18fa188c07d0fad) (w 0xc1a0c6c255031a 0x27dc38a425585b2 0x1452183c6ff0e26 0x233c15843139386))) (q (q (w 0x282410e44af8b3e 0x130450544b98ae2 0x279a10ac5a3042a 0xa1415844bb8af6) (w 0x153e03e86fe897f 0x15ee2bd82330b59 0x178624484f50c35 0x18922f3c2871229)) (q (w 0x1f32301c1d903aa 0x186e3e78781108a 0x18f63f9807d0f1d 0xd6e086835b0b81) (w 0x1f3a31fc28713c9 0x2a4a376c5c90bba 0x16f2386c44709ea 0x17643c4471f850e)))) (q (q (q (w 0x15f438f47438f02 0x150c22b47578f1e 0x1e3c2e487568ee3 0x111c24484568eaf) (w 0x1e0c41887890f0f 0xa0604282808f57 0x9fa0cdc0850335 0x214460427f810a)) (q (w 0x191604286448f73 0x17ba3e3c08511c5 0x21412f45ef810a 0x1f4604288ba84bf) (w 0x7223f0c0851201 0x2144ad41c9810a 0x1f9e04289608fcb 0x220240fc08510a1))) (q (q (w 0x2144bd4831810a 0x2206042892890a3 0x97244dc0851135 0x214148425d810a) (w 0x1a0604286808523 0x13ca18ac0850629 0x2144b444f3810a 0x21ee042887a9177)) (q (w 0x16c2460c085137d 0x21450f45b1810a 0x21960428864919f 0x9b20f7c08503dd) (w 0x214536426d810a 0x23de0428a7c91c7 0x2352233c08508cd 0x21407748d5810a)))))) (q (q (q (q (q (w 0x8be042822e81df 0x1e82318c0850c61 0x2143cf47a1810a 0x1d9604287648f3f) (w 0x2ab21c2c0850709 0x2145084901810a 0x24a60428a3e9223 0x17f2477c08511dd)) (q (w 0x21446845fd810a 0x1ccc131887e810b 0x4dc0a0872491a3 0x257e04f89d492b7) (w 0x4dc399496183f6 0x94e2f8825292d3 0x2a9a4bdc1fb1279 0x98c39949bf83e6))) (q (q (w 0x27960b687e093ab 0xac415b81e90501 0x56426b845893cf 0x1d9415649f78942) (w 0x96c3b24a0b84fe 0x4b443889e71423 0xad2438c5c90e72 0x96c50fc2810eca)) (q (w 0x28fe2e489e704d2 0xadc158827d0ec9 0x226c3b2897494db 0xc724baca6d04b6) (w 0x404053431d8532 0x2140cd81ff0482 0x29f62478acc8203 0x20e2549c4e10b39)))) (q (q (q (w 0x130c22848398532 0x9641338a1e953f 0x1e5a4f3c5d113ce 0x7ac0cd4a1f85ae) (w 0x5744754aad83c6 0x4ec1358a6c9563 0x2a9e5088aa69577 0xabc0f081e90201)) (q (w 0xd5c20e4101850e 0x212564c9b3122a 0xcac17f40858502 0x2b2e13e819a85ff) (w 0x2b36062854b10a5 0x153c3894ad98936 0x2b960b8821a8a9f 0x86a505c0d31415))) (q (q (w 0x282c0794ae78a96 0x29b2505c2ad03d2 0x1f43984ae9954e 0x2aee2ee8aba95d7) (w 0x2ba62ee813315d1 0x26a415b81e904fd 0x2b2e1418aca9353 0x2bbe3cb88790be5)) (q (w 0x2352578cae90e25 0x239c0cd4af38bc6 0x13bc28848e784fe 0x2bc657887068a23) (w 0x1dc2566c4951599 0x1dc652d84a109a6 0x72252dc35d0861 0x29b653687e503c2))))) (q (q (q (q (w 0x144a57ac87908d5 0x73c43c49039206 0x2b640628a030442 0x4545104a0382e2) (w 0x68e0d182529443 0x24d43f042538376 0x2b6613a88dc926b 0x7ec49a4af78436)) (q (w 0x15a624c8568926b 0x2432552caa50b51 0x13e4235490d82b2 0xe361c6844295f3) (w 0x148a204c4090cdd 0x1cd43d74afb89fe 0xd1416c860495fb 0x2bfe270819a8c0b))) (q (q (w 0x10f2580c1390559 0xc2c1958443025e 0x4be339859b0612 0x19963ee8665118d) (w 0x29aa0dac1b50a21 0x14dc18f45118232 0x29ae135871c863f 0x2032536c13b14d9)) (q (w 0x5c40628acd1146 0x2c0e28082e8959b 0x129c0af82d108bd 0x27a616d89e888bf) (w 0x86a582c52f11b5 0x3ca583c171101a 0xbca082ca0b020a 0xdc421942f3891e)))) (q (q (q (w 0xa8c0a64a0b8246 0x4ec4f34b098eca 0x4dc0e482b693cf 0x2c360a782089617) (w 0x1bc43a381f10bd1 0x17a608781230232 0xa6628182991229 0x26a60968aa71351)) (q (w 0x7cc26d8acb055d 0x25d42be8100954f 0x2c3e01c818a8203 0x2c461a286990a1d) (w 0x21ea589c25f0b3d 0x944d141c18382 0x2c5606786589347 0x16f40a5c14b0501))) (q (q (w 0x23d601288f48b7b 0x15f42dd83571365 0x89611280ae962f 0x22ec15a825b1181) (w 0x66a098c2850262 0x26f40494b198a0a 0x13dc29249bd83f2 0x12fe09684be9637)) (q (w 0xc7a58ec0910769 0x16bc2d684ef09da 0x11dc3f4431f8976 0x7841574b1f8faa) (w 0x2c8e11380ae9643 0x2b324d8c9b11511 0x5c40c4803b0176 0x2c963b281889513))))))) (q (q (q (q (q (q (w 0x15ba3adc75b0fb1 0x11d43e1456f8a06 0x140c2354b278f92 0x2cae23e87089653) (w 0x2cb63c1847d0ec5 0x2cbe3c484830ec5 0x24343b288ef0305 0x2cc622381fd02ba)) (q (w 0x2c92599c0911405 0x5a40bd4b3591de 0x2cde156822103a6 0x2ce6096809f0479) (w 0xfe0768041007d 0x11b2020c1c512ad 0x2b2c10d41c595ea 0x255e0fd81710e9a))) (q (q (w 0x226c13482810add 0x2bd63a68aca8adf 0x86a59dc16d13f5 0x8de5568239046e) (w 0x2ca60cd88ef1651 0x2c6a464c2c91191 0x136c0cd4b1b86ea 0x160450985a3167b)) (q (w 0x1eba59fc59f0a86 0x19ba5a0c4910926 0x3cc07a80d5009a 0x35627b8736809b) (w 0x168227ec4fd0f3d 0x2fa1f4c57f07d2 0x122454b40bf813e 0x1e7e13f86448e6f)))) (q (q (q (w 0x25dc20884191001 0x2a5e2c08afe9003 0x2bfe27589990f05 0x19ca5a1c13512c9) (w 0x2a5c2d14b458656 0x166a54bc25f0b3e 0x1fc4854b45968a 0xf3e1e780dc9217)) (q (w 0x1d7a4a3c561128d 0x1744205475f88ee 0x2d1e2ae8a368817 0x352568c55115a1) (w 0xe5c4bc40d58926 0x266e2a8899a92f3 0xec204ec0810139 0x161c3d54b498abe))) (q (q (w 0x193615d864c8f57 0x248a492c5591249 0x155c54f4b4b8aa6 0x2bce09d8af2953f) (w 0x268a491c5571245 0xaec16249a3890a 0x2a9e2ed8aa6858b 0x12e2598c48f1661)) (q (w 0x15542b244b98a8e 0xd861b08604969b 0x2b32080c5c90201 0x11dc3ac4605892a) (w 0x41609481048eb3 0x2562029c11300a5 0xfdc48c49598ac2 0x24a2046c26f011a))))) (q (q (q (q (w 0x15745a6426f827a 0x144604a85109233 0x2cf2494c135018d 0x2b362cf85a30b02) (w 0x1f6259ec2710f11 0xada251c7b30946 0x10221bfc59d06fe 0x228c3cb43ff87fe)) (q (w 0x26dc47344098be6 0x1a5c16f48a384fe 0x150c168845c85bf 0x2b2c41884e10b3a) (w 0xb4615b82b104fa 0x290234bc9bd1619 0x20c6223848b0a02 0x872473cb2b0df9))) (q (q (w 0x1e4c39b49b78a96 0x13745944737888e 0x9d42d74793955a 0x11bc2a584eb0446) (w 0xed416b809108da 0x88e3ff881d118e 0x97612e89dd0335 0x2ca24dec5430b3d)) (q (w 0xa0410d854b03fe 0x73c57749dd82e2 0x2c362bf8672955b 0xb34455801114b1) (w 0x10c2594c447091a 0xa1c58b49039206 0x9ac09086f69657 0xa1409882b10dae)))) (q (q (q (w 0x9ac45d4b4d821e 0x45408d86f70dae 0x2d360878b4d0df2 0x52402a85ff0c31) (w 0x5ec00c81b90686 0x844e1806311ea 0x121437c81310dae 0x665a6870f06d6)) (q (w 0x20da010c3f711e5 0x13e429240558ade 0x52600883ac8263 0x4c20dcc2d5122e) (w 0x124c59f889b054e 0x17741f6838710c6 0x25741ff843e8263 0x1f2c2ee883b0e8e))) (q (q (w 0xacc0f2887a8687 0x45c1c486f087ff 0x17741f683430886 0x185a1a1c10f0f96) (w 0x6bc40c438994e6 0x5cc0cd41af8afa 0xf941f9879a8bff 0x17143e746199656)) (q (w 0x22c07a479b8bb2 0x123445548638086 0xd2c03648f3888e 0xada036c059021a) (w 0x286a0e0c2b10382 0x13ac36e48f587ca 0x19dc23787ff103a 0x270e48d843105ae)))))) (q (q (q (q (q (w 0x15142bf885b0cdd 0x286e0b88a8e90b7 0x15a2547c54d1021 0x540c045698bae) (w 0x1d9442e83a90012 0xa1410d854d03fe 0x2a9c293485d82e2 0x1cd40b7452783e6)) (q (w 0xdac1b887af0de2 0x270c1ae85270fd2 0x5d41d781010fe2 0x2cea0b7c56902e2) (w 0x25d40b7889b054e 0x2bf20b7c5690f96 0x270c0c4836b06e2 0x176c41e8b090fd2))) (q (q (w 0x5c40ba858702de 0x5a0b7c5690f96 0x113c262853112f2 0x7c40c0814f08a2) (w 0x7c01182ed0de2 0x183c34387ff016a 0x1a0c33c867705b2 0xdac2ad84311236)) (q (w 0x123c3f487af0faa 0x5bc23984950936 0x21743a380950232 0x1e743ef81710f96) (w 0x226a227c5690f16 0xfb459f81f31676 0x72c43c44518bba 0x26f42a3846b10a6)))) (q (q (q (w 0x27ea39ac1710b3e 0x5c42288735054e 0x17744ba83ed00aa 0xed43af801690f3) (w 0x182434387ff12f2 0x8c05a83610c16 0x123c3f487af0faa 0x21e423984950936)) (q (w 0x25408887f101d6 0x1cbc3a380550de2 0x2aec57483ed0c62 0x15a43ef879d089e) (w 0x57c48b444f8712 0x2034489460b888e 0x16a413a84eb08de 0x1ffc11185390ff2))) (q (q (w 0x2ab42f94223903a 0xe5c2bc83c888df 0x91412586288793 0xe5c3af865a848b) (w 0xd14125c3b50d4a 0xa14380475f8ffe 0x46451f87390f1e 0x271243cca7f021e)) (q (w 0x25d439c86e1021e 0x244e2ee8ae90c62 0x1df448988790f01 0x1ffc40e82290f12) (w 0x159435a86a90c1e 0x125424d848f102e 0x21e60b8855f08e6 0x27ea080c56f0201))))) (q (q (q (q (w 0x5c435c891383e6 0x26f440b8564937b 0x1e3c11186a90c16 0x5c443c81010452) (w 0x113c2af8389075e 0x2a3c14e821a889f 0x17741f6873512ea 0x2b9c23841318262)) (q (w 0x1fe416b84eb04ea 0x20741da83b30dba 0x102438447358ffe 0x1cd4354891908f6) (w 0x157c0b886ff05d6 0x21e61d781010e2a 0x4c624d81710261 0x26f624d860b1105))) (q (q (w 0x24644de81f313f1 0x1c0c24d82230d52 0x157c0b886ff10f2 0x21e61d781010e2a) (w 0x1fe427580cb1691 0x1aa43ff881d0b5e 0x181438784810aca 0x152c3b289f90e06)) (q (w 0x88410f827504fa 0x40438a88790122 0x1bfc1d7855f0aaa 0x32e1c4844f02e2) (w 0x113c0658ad70e21 0xfdc58940cb8712 0x15c450e8aec8203 0x28242b085430a8e)))) (q (q (q (w 0x15c42b087ff103a 0x13ac42b8b488713 0x15843cb85f305ae 0x15840b88222889f) (w 0xb5c4ce88528c0b 0x1e5e17b82f50582 0xbdc17a82c313d1 0x1a941a0869090a7)) (q (w 0x1a462b083b30dba 0x215e135800f01e9 0xfdc2cf854510f9 0x1cc114872f04d6) (w 0x1eba4dec0cb00f2 0x1cd424d867711a6 0x17a43a3809502de 0x1f2c2b0885d02e2))) (q (q (w 0x1cbc3f4826b044a 0x26f42ee85db0452 0x205a0b7c0cb00f2 0xdbc2b28797091e) (w 0x18c43be86e10902 0x27d2098c3ed0262 0x1b843be81f10072 0x1e0421888e506d6)) (q (w 0x193c33b86a90262 0x1cc05580b30e6a 0x2c40b885610b4a 0x1e243c580cb0c2e) (w 0x215c10b403982de 0x9ac2ee813b0b3e 0x125448940b187ee 0x6ec3fc40b382e2)))))))))) (q (q (q (w 0x158434886dd076a 0x2ce05986168263 0x5be2b480398072 0x17562ea8a550ce9) (w 0x1e9a0b7c16f0449 0x17a647f87ad08f2 0x1a4615d82bd118d 0x1e5e4b7849713dd)) (q (w 0x4c242bc5611125 0x1752098c7ff103a 0xe6400045d584e2 0x158448d83b505b6) (w 0x10c433b87ff0ef6 0x25c4d3400186d6 0xc52000c77b0002 0xe741638a41069a))) (q (q (w 0xeb424b87970a92 0x25e1fb877d10fa 0x43c2eb826b0381 0x1c741fb80970002) (w 0x603985d50f02 0x15843af8aff0db9 0x20743ff877b0f0a 0x19e433b86870156)) (q (w 0x408f836b0862 0x603985d50f02 0x404bc6a30ef9 0x5bc0658039167a) (w 0x15f414c81008003 0x73 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9334863232801367056409),(11,56826890406608876833274516420419928089),(12,245465779780342972361036212696690492882236722569789464),(16,140754468831389),(28,1153061709319233693),(31,3166850113202627106908418604445470220431294481),(32,127558718202031),(38,41210530509533317509903960959219826808),(39,5801031609882269859949141830058001),(40,14020088513050473963580),(41,47522050972915565068371924547673440273),(42,17114833116),(45,927845987111796879),(46,113260906021007),(53,936845490254913678),(54,512564606734553706001419346056),(61,2435096331714776154118),(62,16980025492),(64,548888),(66,140199276650646),(70,16980025501),(73,210015244238899),(75,136901277843508),(78,135121184504299526),(87,1376296),(88,139103321694356),(89,136355616555160),(92,140204713017569),(95,720663361822556296),(98,11946762390),(101,1139509671972495380),(102,124255954919495),(106,132506319446217),(108,119857573224601),(109,1843241),(116,2576175539736601708340870654853168),(117,139654620700759),(119,855787295776956561),(129,38387896309796549945704480),(130,66497856815772078137598100),(151,42540448223629862054801941758622744729),(152,124826276852656176435314710),(163,138554573168781),(164,14765555877),(165,140204712960191),(166,12752216230),(176,140204713058494),(177,125906699329709),(181,178127595208773),(191,1843368),(198,37480611392548597035008028),(201,111225344837124888237309997),(203,10268844168),(204,10537345174),(205,12483674284),(207,125908847091913),(209,32947139568993738032529436),(215,1153061709319733421),(216,594282856124500891624589729940),(218,7748791630851748451635522859499567),(219,1648379043718479921),(220,127558718603484),(223,3547423),(224,1153060607593250976),(226,9372026980913537990822),(228,12685000861),(229,16040476847),(247,16174760113),(254,125906632220841),(265,15237542077474378661910),(266,484604630923275869447128457227154668429380),(267,138003474841748),(273,15238055531265628487767),(274,11274723353),(279,140748159950993),(283,1085471425924767910),(285,66498963579883554308522124),(286,140749233717398),(290,14905446626656480772125),(293,484618917385840316845448538649183665012758),(297,274855635860932423614562992156),(298,1010191111911895880212456988738),(299,110512261300377),(302,9445872497403442348204),(303,139100905914525),(310,1148557009375191221),(311,837764648715559054),(312,16980582641),(313,111230030337156604477898832),(319,12819202207),(320,17114325164),(324,87421443293320),(328,9445881505701738938527),(329,8781442908838572581009),(330,17181958319),(332,1153061709319364767),(333,1802455),(341,2535593389368158004291826824249366),(348,77681749056007523851034782),(351,118211594543254),(354,32039854985043498058178566),(357,1044949476518207624),(360,9445872502352586965152),(367,38085258972469627871150124),(377,125905424121992),(383,71637415024765417651994760),(385,1044949476652425352),(387,684616420914790424),(390,16980386007),(392,1026920230775914596),(393,61149355960788303996189208930916048920),(394,14631420108),(397,193520556679200),(398,9445881516150320652447),(399,285878856063415881603858892392999180862822199664607263),(400,1148550407943086233),(401,140754468700341),(402,126034501605920164077404172),(406,4868332964281059952614886513688712),(407,14094540948),(408,633901773896658357116427010258),(412,2072795),(414,945892580172179116144766607392),(417,76473708580975357479624729),(418,15237582624165011775561),(419,125908847050953),(425,16174620825),(429,631424986090556572836222460054),(432,38387564205347329960124424),(447,633901773896658352167013810336),(450,123709689569425),(452,1860124645954412631),(454,9445818456959310102673),(473,188022327394326),(475,110512261349540),(476,1648379043718479918),(477,122608969900183),(479,17114120342),(483,99136086640974748669124625),(484,15495837029652341907482),(487,122608030040219),(500,1139540462795194525),(504,9445872500153832145056),(511,77380587498733948458238097),(516,125908444315817),(517,140204511600799),(525,9371954918370892693659),(527,1144037465621446814),(529,1720444885033402455),(538,2089209),(539,15975024496765919461384),(551,115465034377560735441952855),(552,1139543212446982313),(553,77380587633865579531305157),(559,129757741654185),(561,131407277441202),(563,17114833056),(567,1144046262116933801),(590,16712081637),(593,9372067513853228646472),(594,1153025970023899281),(596,107598382910851808959569961),(599,945863570601529262869998198902),(602,13134604256868827963428),(603,210015244697707),(604,1720513056432185462),(605,1720444884563222559),(606,12752167078),(607,140750106124441),(615,107599010100150317097787465),(620,1153061709319905485),(622,633898146676441616215547707565),(625,8449626711987856973988),(626,1080994217999302828),(627,14020097521897922011165),(628,1135037413527748780),(632,936835044424687758),(633,140754468380832),(637,1044931882184417416),(638,9445881522748665487532),(644,1144046262788145326),(648,35666890761360860283920409),(651,42540427899121530436320076342999105568),(654,11141374102),(656,8892402627796626940069),(659,77380587593332631719608489),(660,1585329197751197713),(665,4612231011163079073852),(666,9371954918371362455710),(669,32038969451239472898392070),(672,1031445275041407124),(679,684628515542695960),(691,17181909193),(692,16980582569),(695,17114833085),(701,1720444884563238971),(710,14020088509751603191861),(713,314474553411886589506170110012),(725,140204713017532),(727,210015244632126),(728,140203907727537),(730,114362699792529),(734,9445881522749269909726),(739,37783396443450690538561565),(745,1144046262788145329),(746,139104932864148),(752,140203907653830),(755,140754603188462),(756,1080989268317118505),(757,216058464190470),(758,218257487446022),(759,633901471333153050184327233708),(760,1751958533056086060),(761,15973785769),(762,224854557212678),(763,137454121795771),(764,15385147574505182036028),(765,3547445),(766,1148557009375183037),(767,12483657895),(768,3547409),(769,14610330271413866733609),(770,1860114200795275351),(771,57429843203460139597349006),(773,15571132585),(774,2109568691251538281200733216997384),(775,3547417),(776,14899929241),(777,3547421),(778,3383583),(779,136351522816152),(780,9445881522747323121688),(781,8265132206217455468596),(782,136349642825769),(783,3547433),(784,1769972931565568044),(785,14499618272979467206722),(786,1783483730447679532),(787,14942340130748496445506),(788,1819512527466643500),(789,1842030525603495980),(791,77380144848956865694474416),(792,16980385937),(793,1153045214430617760),(794,118211594543257),(795,7674606730970861240456),(796,292183169117068167445876023318),(797,3350841),(798,1143995677669294132),(799,17114833118),(802,12752093334),(803,3252549),(804,118209446723737),(805,4169450589554852831249),(806,351320358118375430),(808,2353026940507877404997256078737476),(809,1720413),(810,3481929),(811,3514697),(812,15237560094622271291418),(813,14610298737421724516418),(814,15385134047211947704346),(815,15827855904980976943130),(816,1031448572636463213),(817,13023964332520066842716),(818,314470925711973432398193434694),(820,3449175),(821,3514711),(822,1031438677367398553),(823,1117012568181407864),(824,126034796825896133218549796),(825,77380587633869427754893516),(826,9445872508401713160340),(831,3514721),(832,140199679328406),(835,3416421),(836,3449189),(837,9445777897071450554528),(838,940942028867007175288410374204),(840,188025011888195),(841,9445881516151260184745),(843,7748643089835647407769551131549716),(846,140754334113952),(847,3481969),(848,10738671766),(849,2040009),(850,119998505701170952607907862),(851,15100805273),(854,1589837196834963539),(855,140203907596469),(859,12148088985),(860,8855464075059792781364),(862,13023964333070359429180),(863,9371972920119112179817),(868,314474553264290115619553673264),(869,1080989268317249641),(878,14094852773213029195798),(879,14765596829),(881,15369412761),(886,141304223744096),(893,37783396443450693156044832),(896,115465034201918700707061847),(902,140203907653798),(908,38388006990260990189674525),(909,14430011545),(911,140754603163870),(917,761196308493181078),(922,15237758272249141059606),(923,132506990739685),(925,16980025497),(929,9482765963555997745204),(934,139100369035433),(935,140754468380829),(936,309519165702428384634585186336),(937,7647013158928574542913939639443526),(938,9335079421525996896297),(939,1139532763596046388),(940,309519165702428384634584989728),(941,9371972902526926135401),(942,299617157098853710880593018912),(943,562205623375360978066938133245937297408022),(944,2454463750953809599533817541165073),(946,12483698857),(948,1148545463697924297),(951,1153061709118578910),(952,77380587593330983257538729),(963,132506990715076),(969,42540468476325277691007478992463151273),(970,9445881522745243041965),(972,14429708441),(973,1157564208629399648),(975,11544027286),(976,9445872513898734149806),(981,9334935305787561246772),(988,9298240004618901536972),(995,140749300818077),(1000,76171182117838041390874820),(1006,1585329197751697481),(1008,12685058222),(1010,140749300826269),(1011,1153054008375771295),(1018,12752167062),(1019,1720444885033467966),(1020,210015244410942),(1021,1148541614803255456),(1022,1148536116574019782),(1023,3383639),(1024,77380661434356519864098928),(1025,180875501813782),(1026,3416445),(1027,1715924790516776992),(1028,37783433390988083753353296),(1029,37783433390988083753353248),(1030,130857454428326),(1031,1153061708313116883),(1032,1802450),(1033,299617157098894243275963883549),(1034,16846127252),(1035,125356406153333),(1036,1153061709319864540),(1037,140202162249881),(1038,3383679),(1039,140753663074464),(1040,38388006981251043833659452),(1041,14094508185),(1042,14430052533),(1043,3121521),(1044,2535603292889062664220725840937040),(1045,119858781192347),(1046,1540278906014392345),(1047,71334740735372763992096820),(1048,140204444524751),(1049,141303955292256),(1050,572025880273813566),(1051,140204712886460),(1052,1148555358832550047),(1053,1116981226327769118),(1054,141295700902008),(1055,277332120402534598015944507438),(1056,9408555634605287456910),(1057,1148557008301686972),(1058,140204712886453),(1059,37178048035879146752622624),(1060,38387896309803697107075104),(1061,1153061709118578878),(1062,63145550647122476797166260155119534116),(1063,140198873915542),(1064,140753663131808),(1065,3657466509564609364549745593785633180185935880),(1066,118211594494102),(1067,14094852773211485487126),(1068,1153054008510218409),(1069,9335183041156771029112),(1070,1384607),(1071,84122639171612),(1072,711654512695975969),(1073,990895282853224593),(1074,119860861976724),(1075,1143998427991883828),(1076,126035128867289459990429732),(1077,262470492037476332793191841836),(1078,11946606655),(1079,1153060609606779061),(1080,77078355863674758847954974),(1081,14765711508),(1082,17114218646),(1083,9408857399971791863974),(1084,626452067775969187995299545110),(1085,9445872497403912134830),(1086,139102315061396),(1087,12617949332),(1088,140750106124433),(1089,8855464059666629992472),(1090,104465350074518),(1091,810736453881167924),(1092,963858841211764822),(1093,3449209),(1094,1720444884563484734),(1095,1585320400047562769),(1096,1153054008510062752),(1098,9335178522162772713645),(1099,77380144857964061660651685),(1100,1148541614467629209),(1101,16980091054),(1102,16711737511),(1103,1153060608667312285),(1104,12986944727638283100177),(1105,67101729389236637372956817),(1106,15369650324),(1107,14899929238),(1108,87971467567240),(1109,1044961022799585444),(1110,3449161),(1111,31435650392705809278074888),(1112,31435650338658765257310216),(1113,1153061709319880926),(1114,118210252030105),(1115,14020097521899197530172),(1116,1153061709118513330),(1117,140750106132625),(1118,76171182140357687318487176),(1119,309521886338924839761984585760),(1120,12483698833),(1121,1080973868241920017),(1122,12148048020),(1124,9335097462319832735945),(1125,9445881514501254799550),(1126,1932106369059225673),(1127,77380587633869974691815598),(1128,1144013821087563804),(1130,140753662902429),(1131,35666890761360860284239904),(1132,12987016787981905764384),(1133,37783433390982036103594016),(1134,1720444885033214014),(1135,38386973855493775927328800),(1136,140204578291884),(1137,17114734769),(1138,1585329197751205905),(1139,8412471985919958523928),(1140,8412616116501197168692),(1141,12617949348),(1142,562167574041427566900607830958160661200921),(1143,102266125492391),(1144,77682671415708311308050484),(1145,15369576612),(1146,1139547059999326328),(1147,16980517024),(1148,87421443293332),(1149,109962370547752),(1150,4482726996960209666830567738048560),(1152,77078319244940828348907692),(1153,34156213156237183216386080),(1154,9408830389920510238877),(1155,1153060607593250997),(1156,900799097895395409),(1157,8117414157133615931537),(1158,9335097462319832473769),(1159,1585320401322614809),(1160,8781695123063431332009),(1161,132506721788070),(1162,1153061709319880894),(1163,127558718603428),(1164,1693423287000694837),(1165,3579060207452397240342),(1166,7674566194725924225164),(1167,1157564758922084464),(1168,4612235510911798075421),(1169,14020088513050473963612),(1170,14020088513050473570349),(1171,1585320401323008073),(1172,707149264069992584),(1173,1148557009912447198),(1174,314473646569925403548160745513),(1175,14430011540),(1176,9445818464106941358256),(1177,113260906135695),(1178,12685058217),(1179,2040033),(1180,2535603290470878943056945564057636),(1181,99136086640974748803276808),(1182,17114218665),(1183,1540277),(1184,2150128559605231334346751075393563),(1185,123709756727497),(1186,77380107968956423587758224),(1187,1720444884026613847),(1188,1761461),(1189,1013428127752904902),(1190,1072087508785890128507431059473),(1191,115465033918161135172050969),(1192,15369412786),(1193,1482921),(1194,140204511600855),(1195,16980025513),(1196,562167573939998182885985502073618254250028),(1197,88520954478620),(1198,9445872500153832251552),(1199,11946680473),(1200,12148007065),(1201,9445818456958974943392),(1202,110511657296025),(1203,1153061704151982240),(1204,1144002826306830364),(1205,14094073993),(1206,115459459588244),(1207,14765162633),(1208,2040037),(1209,103366241173657),(1210,140754468282528),(1211,1153061709319749791),(1212,12618104421206980812825),(1213,17114243241),(1214,12752142511),(1215,1458351),(1216,4686036011203080978492),(1217,1482927),(1218,905316444102901908),(1219,12617949337),(1220,4464634540574930255894),(1221,1148542163686572198),(1222,17114218662),(1223,36574359997418665878978640),(1224,66497856896837421320347796),(1225,16846127300),(1226,9445872513900143747260),(1227,120960373129285),(1228,16712057061),(1229,13872514559911377379401),(1230,124809335308436),(1231,2535603292889062655211326757535792),(1232,1044961022799282313),(1233,12101573059248096878609),(1234,118210654806169),(1236,1153060604170461337),(1237,8449626707038779580580),(1238,140750106132543),(1239,99136086640987943144554504),(1240,1080989266169765993),(1241,1153061709319749822),(1242,9372026932528314458153),(1243,15235268758),(1244,125908511432852),(1245,1148541614467727510),(1247,1153054007100702879),(1248,123314603042287727034376258),(1249,574454353335840346384149774358),(1251,8855337954475728314409),(1252,139103322128532),(1253,122060220809369),(1254,1116994974048518160),(1255,125908847050900),(1256,38388006990260992203014176),(1257,111225344864159682557190192),(1258,1144018221348667420),(1259,1008926177124515936),(1260,14429864095),(1261,14429888671),(1262,140203303207081),(1263,1148536116574019785),(1264,77380661434360918045065336),(1265,7674750854955969781905),(1266,103915996913831),(1267,140202833420445),(1269,14130485201232680140822),(1270,14020097521898996146236),(1271,127557309112456),(1272,14899929289),(1273,14899929247),(1275,1085493419445690537),(1277,127555161366694),(1278,120960709066900),(1279,9445881516149314142367),(1280,99135754568059523376398344),(1281,1144046260237705366),(1282,99135754568056224505602065),(1283,1139548160517439645),(1285,12987016787981905371153),(1286,9298167939327006572692),(1287,1837530228068040750),(1288,139100905939113),(1289,132506722255023),(1290,140750106263727),(1291,31435650338658765123092488),(1292,1482909),(1293,1044959372726829225),(1295,15369314375),(1296,314474553190431071832119697437),(1297,111225787599528250737033264),(1298,9408965499558397796542),(1299,8855446076609772716231),(1300,8560104498502420471974),(1301,2040049),(1302,1153060609606910125),(1303,126034796825896133218549828),(1304,279807093712985204193264795680),(1305,14020088509751603462235),(1306,235851754471456),(1307,1720444885033468014),(1308,9445881521099398045855),(1309,104465551450281),(1310,36574286156395326886043728),(1311,140204712468640),(1313,1062977070777794733),(1314,125908175888532),(1315,1585320400047570961),(1316,1585320400047513617),(1317,10738671752),(1318,13490192537),(1319,16980582625),(1320,7674566192526900969608),(1321,110513066606745),(1323,15101141145),(1324,139103322013844),(1325,193528073035808),(1326,13909417055807807037519),(1327,1540298700445376534),(1328,1720444882751512638),(1329,1876149),(1330,66797837569716715063328828),(1331,15100747912),(1332,14765596825),(1333,1139514621653581852),(1334,140752589234333),(1335,936859236700815509),(1336,14429659284),(1337,2072825),(1338,14765555865),(1339,99140034464899947490254856),(1340,92919471218836),(1341,14765670553),(1342,125907236102308),(1343,36574359997423613681147936),(1344,87971199090833),(1345,37783396443450690538569757),(1346,111225344855152483302244369),(1347,1855549574849921128),(1348,72846340884898697631244441),(1349,120960239345862),(1350,4686035998005518393373),(1352,119688342123810798424244268),(1353,9445872513899338105005),(1354,66800936591185455515697174),(1355,9445872502353861918877),(1356,720662262310944913),(1357,1157529020231205017),(1358,1585335794820947993),(1359,107599010140684363212816420),(1360,125905356095528),(1361,17114833053),(1362,14094433994523917893750),(1364,13023964332520402362460),(1365,6235715653377287422097),(1367,14899929286),(1368,125906699329705),(1369,139102650998985),(1370,1585329197751148561),(1371,139102315061401),(1372,139102650605721),(1374,193524851810396),(1375,193528878866529),(1376,1585320401322631193),(1377,1139534415682830489),(1378,9445818463007429755049),(1379,125908846977172),(1380,633902378470176560832933511326),(1381,1564844),(1382,9445872508950931800238),(1383,1153061706366836926),(1384,14020097521899533074524),(1385,1071984269093052582),(1386,140754468610253),(1387,2039977),(1388,1720480069539831895),(1389,77380144848956864486310063),(1390,10268885128),(1391,13490135190),(1392,14430052505),(1393,1148555360645005502),(1394,12752142505),(1396,139103321792671),(1397,815237304394154012),(1399,1144046262116794537),(1400,6235715652825786351640),(1401,16175079581),(1402,139101040189609),(1403,14094114204315758338135),(1404,1085495068713148582),(1405,77380144848943670346776751),(1408,855787295105851537),(1409,1148549310981931207),(1410,37783322710517593846284320),(1411,130857454518441),(1412,141299123822758),(1413,1153018273308319897),(1414,77380587588826833874542796),(1415,8560194570494699405457),(1416,2576145827362085644327847054663753),(1418,124826092295145646419337245),(1419,1153061709319626942),(1420,131405532577964),(1421,9445818460806728720560),(1422,1540314093608165458),(1423,9150666049822886010953),(1424,1153025970829385897),(1425,11275280437),(1426,1044937379474096264),(1427,8855464099249048592480),(1428,139103590686921),(1429,140754603188431),(1430,8412526037911579992116),(1431,8855247895680609230900),(1432,139103590326441),(1433,1144046260237705239),(1434,1044937379675447432),(1435,6004063716721240045581127777550344),(1436,140749233709209),(1437,127555161415849),(1438,1139547607002906676),(1439,9445872508951737368764),(1440,132506788495432),(1441,110511455936657),(1442,77380587633869427754893521),(1443,1720444885033492590),(1445,114852565098913881561800796),(1446,9445872460014408704024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570297,get4 s2570297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae00082290fe1 0x2a8c03c82290e5d 0x892055c0cb0156 0x24aa055c0ab0ad2) (w 0x1072080c5010832 0x1520b7c3090616 0x2c5c208831507e6 0x43c7829712ee)) (q (w 0x43c785c90156 0xfcc18a42978156 0x1e842088419058f 0x17140b0876f1472) (w 0xfb402a45698afa 0x1e5e05580010f1e 0x4449c0550f1d 0x1da435c48c78156))) (q (q (w 0x29fc2b2877d08e6 0xc5433d852d1116 0xf941f98ac10a22 0x1e3c3c488c707a6) (w 0x4643c5855f0002 0xa5c39c87970f02 0x11ec32647698156 0x20b42b287830036)) (q (w 0x1ffc44585e101fe 0xe6419d8351037e 0x1a0c33b867b0a5a 0xf945608511083a) (w 0x1dbc13a88c707a6 0x4643b485c502c2 0x1ce404a87970f02 0xebc3c5855f052e)))) (q (q (q (w 0x4055878f0afa 0x1e0c23b850e852f 0xc5433e84df0d3e 0x245420884eb0862) (w 0x6bc3d084c10522 0x1e3c2be8587105e 0xf94163429186d6 0x1c7408f8291058f)) (q (w 0x15a414c80390f12 0x159c3be85630202 0xc9201cc78f0b86 0x214c32d82ed098a) (w 0x1e0c07180cf08ee 0x9d441885ed01fa 0x1c74564831500ea 0xf4c1fb83e507e6))) (q (q (w 0x19ec0df88ad00aa 0xb6c16c86830cf2 0xebc1b5891b0862 0x159c3be877b0f0a) (w 0x46404a878f0b86 0x1e0400080390e72 0x32c03982970baa 0x2ac14b8b3d0156)) (q (w 0xe657886168003 0xe2071c3970769 0x1ea01cc0010b0e 0x1334548407b8102) (w 0x180c1b385150a26 0x26c35240fd8cb6 0xe2433941018bda 0xc5c37e8171089e))))) (q (q (q (q (w 0x1c2c040865b01fa 0xd1440e87ff0902 0x67432242918e1e 0x13bc04882750c4a) (w 0x15e44a383b50b5a 0x1dc0808291072e 0x12ec2ee80b10dee 0x1ac43ff881d0d3e)) (q (w 0x1cc24085650d52 0x158438580810196 0x1c3c1f686ff0aaa 0x177433a40b18002) (w 0x2c43818ac70523 0x41f680cb00e6 0x2c8c24a84508163 0x1bfc38a86f90162))) (q (q (w 0x1c4438380390002 0x1c403d40398002 0xe9c16d83951312 0x1f741e980e50ea6) (w 0x29fc48c86b30cfe 0x1584039848106d6 0x1812038c7110aaa 0x2ccc43c407b8936)) (q (w 0x1c438187110c2e 0x1bfc38a80390e1e 0x244a01cc0010196 0x2cc01c407182e2) (w 0x130409c83128073 0xfdc1358021095e 0xf5c58a40218e1e 0x3f4058c3970af2)))) (q (q (q (w 0x12ec37b80770202 0x22b434f80190042 0x18043ff881d068a 0x19dc33d867d0c3e) (w 0x175c5a684310d06 0x81c56b86fd090a 0x158438586ff0102 0x1c1c1b582eb0e2a)) (q (w 0x32c03980390baa 0x1c0a00cc0010e1e 0x401c80190d46 0x15200cc03904e2) (w 0x400c85c90c32 0x16bc06683b08043 0x8842a582750ff2 0x17740974039843e))) (q (q (w 0x314110854708de 0x25d203bc17107da 0xa42059c0b70bba 0x27242a6821b08de) (w 0x5fc0b880770166 0xe2059c021075e 0x159435487ff103a 0x1f3c50187a50902)) (q (w 0x2c9a062c1710f92 0x1aa42b284730c16 0x5c406280910e6a 0x1f2c3e785551646) (w 0x2a1a059c0eb0166 0xb542408735102e 0x21c5348a590efa 0x5fc0b880770122)))))) (q (q (q (q (q (w 0x1e043c5878907da 0x841d780b30f1e 0x17740e0407781d6 0x3161c183148167) (w 0xfb422186330672 0x8dc54440cb8bb2 0x12540b880cb167e 0x32a066c5d907da)) (q (w 0x1dc01080cb8282 0x81e3158a0e825f 0x8de24a81f31511 0x23da138cacb0c89) (w 0xa4624a81f31512 0xebc09787cb1646 0x5fa097c0770042 0x1dc0978781019a))) (q (q (w 0x268a066c021075e 0x29cc066412f8582 0xa5e1438160819b 0xad415b81c71135) (w 0x16641538afa838f 0x36412042999136 0x9061f2867281b3 0x18fc143816f1592)) (q (w 0x2cac4f0416f8afa 0xe92176c56f054f 0x1c3a189c3e5073a 0x13f444d43178452) (w 0x35c1e8432584d2 0x185a06bc57f073a 0x151440843838402 0x23da1c4c3f70b3e)))) (q (q (q (w 0x35c33743d1825a 0x244449885990692 0x35e24a851f0a4a 0x152c02d835508e1) (w 0x23dc10d81d1027a 0x35c1c18acb02e6 0x9a421383af083e 0x13e412d81ef04d6)) (q (w 0x21741c1405b9136 0x134c244873681af 0x16c1e880d6883f 0x514032818880b7) (w 0x109c0b889750a4e 0xada032c49503e6 0xe240f98065046e 0x17aa032c05b075e))) (q (q (w 0xb6c347804f0132 0x5ec2d982f5036e 0x187c0df881d115a 0x19dc33d816902a6) (w 0x10ac23887d50d06 0xd242398489004a 0x148c28f87af06ba 0x15c419d84f701aa)) (q (w 0x16741e988f50a86 0x2b2c0ce84db0b46 0x1f7c08a82af04ea 0x362027c50b0f3a) (w 0x21ec2c081ff07ca 0x13c0f381ef0542 0xe0c47b813d0de2 0xe2439780650eea))))) (q (q (q (q (w 0x16c3f880eb0e8e 0x16e2a6821a809f 0x19624a88ef13f5 0x1b4083841b0219) (w 0xa1c564405780ae 0xebc192883707ca 0x104418e406d884e 0x9a412d83150336)) (q (w 0xc5206bc28d13fe 0x27fc06b883707ca 0x200206bc28d09b2 0x35c3c4884507e6) (w 0x3660aa820e81af 0x55637880230f5d 0x17f203ec08f00f9 0xc520bdc2690502))) (q (q (w 0xb543b841b789be 0xc9600883aa863b 0x2c5c4eb438988ba 0x1364422826d07ca) (w 0x1046115870684db 0x151413289970429 0x7cc032421590de 0x2b32032c195031e)) (q (w 0x196032841b9136 0x21640e8834f0531 0x7cc4ba816d1596 0xf944eb84ff031e) (w 0xebc11b41d187e6 0x74444d81f3056e 0xf941f989d683a3 0x226a14cc31d046f)))) (q (q (q (w 0x232a15bc1f315b6 0x29c442428b8516 0x106c0c78ae91596 0x8a453d87068857) (w 0x206426f89d7073a 0x1f3c2c382370c36 0x113e59587ce846f 0xc52228c1410ff5)) (q (w 0x137c1f68ac307fa 0x21c33a40b98172 0x13360a0863288df 0x2d12145c5070515) (w 0x15f41f684510172 0x2ba405380848173 0x2e41d783ed035e 0x5742a3820e810b))) (q (q (w 0x226a05cc26510de 0x6be1f688430516 0xc4a107c3730879 0x1e02145c57f08a6) (w 0x35c036426d84da 0x1b62858b2304da 0x13ca06bc13d11ed 0x22410a826d957e)) (q (w 0x856047821488a3 0x223c37080d70031 0x19fc22844538e72 0x2b0408a86f688a3) (w 0x1df227bc3d3085a 0x13dc10a44fd80fa 0x1d3c228822b0df2 0x1aac34384fd08a6))))))) (q (q (q (q (q (q (w 0x11f42b286b30cfe 0x1b45918553015e 0xf4400c44518abe 0x10b408784f288a7) (w 0x114c136821489e7 0x1acc33f86ab0d0e 0x154c057847d0aca 0x1b6228855f00da)) (q (w 0x1e0410ac73b0821 0x1b6591806d0ed6 0x1b43c187550ed9 0x43c47b406d9646) (w 0x114e1e98a6888a3 0xc8c30b44f7885a 0x114421683d309ee 0x11f42b286b30cfe))) (q (q (w 0x157c2b18553015e 0x1d543c1406d80da 0x1b6036876d1646 0x2c8c383873b0f01) (w 0x1b4191c76b0456 0x11462498b1a80db 0x157c21686ad11ad 0x1b620f806c89fb)) (q (w 0x226c14085070b7d 0x2304252441f84d2 0x19fc39c85290dc2 0x226c3598acb1672) (w 0x1e242b2825b04d2 0x26c42b188170c2e 0x1b42af82651646 0xffe09e83fe89ff)))) (q (q (q (w 0x20dc59189070f1d 0x43c2be837e8a0f 0x1bd4440874a86ff 0x1fb43998371022a) (w 0x19fc216842906fe 0x157c40b85650d66 0x141c1f983f707a6 0x224188437f9362)) (q (w 0x15941158553060e 0x19fc13645238402 0x141c1bf85230d66 0x2bc4d8855f0b0e) (w 0x641ff86e084db 0x1694591878911ca 0x16b413a86b30cfe 0x205c2b286a9103a))) (q (q (w 0x167c2b8855f1362 0x6408784ae8033 0x205c2b286a9103a 0x9b448389b10abe) (w 0x1e2200cc06d09fe 0x112c0a9831912b2 0xc6640e87f9089a 0xc643e9836912b1)) (q (w 0x167426084e5033a 0x22343fc85710a6e 0x12dc3ff86910b5a 0x10a408789ad103a) (w 0x1acc343867f085a 0x205c2b286ab0d52 0x22438443198abe 0x159411585530622))))) (q (q (q (q (w 0x1acc33f84f286d3 0xf4c1f9831906d2 0x26c42af85870032 0x1b427f826d015e) (w 0xaec15e83b08033 0xaee1328a6a84db 0x2cac18a82d50625 0x18f215ec81909be)) (q (w 0xc1c15e831990ce 0x2bc2c38b230456 0x107c18a42bd8032 0xc541ab85e686ff) (w 0x8ac183831906fe 0xaf41f283f31646 0x2b2215ec587015e 0xc1c0a582b1025a))) (q (q (w 0xf941d785870456 0x2bc591857d0b3e 0xc1a15ec019057a 0x161c591822b0632) (w 0x129215ec2bd015e 0x5cc380437f83ca 0x19dc1ffc7ff103a 0x226c1bf86e111ca)) (q (w 0x2c8c30b87891596 0x107e13282690ac6 0x1b82225c09f0a39 0x2b2c090889b06fe) (w 0x107c59186170576 0xaf42b1826904ca 0xe5458e441f80da 0x1e2439d870e894b)))) (q (q (q (w 0x12e45498644895f 0xed42d6809104ea 0x14b433b87ff103a 0xdac53f84310a56) (w 0x130422b44df8abe 0x1a7c28a8447091a 0x23941b881dd0cfa 0xb34168813d0dc2)) (q (w 0x12bc24184df0efa 0x153a168c73b0456 0xb4426fc617011e 0x161c59180af0456) (w 0xaf400c806d0ac6 0xfdc4304019883e 0x43c0e088bb097e 0x7064c9859e80db))) (q (q (w 0x2bc115806d1699 0x66191841f0032 0xa7e14f83ff1135 0x6c45038545156d) (w 0x9ac1fb8083026e 0x1a9404c8100857b 0x8740ff80ee8203 0x1ce4142829f05a3)) (q (w 0x24439d829f8dc2 0x1a1c21380190ebe 0x48405480810d56 0x157c40e84b7022a) (w 0x17242c383190d52 0x281a191c4270032 0xaf439341b18362 0x172415e873287ff)))))) (q (q (q (q (q (w 0x6c61fb81b0883f 0x13962d481bb0771 0xec41da801d0589 0x13ce2468304803b) (w 0x3f2168c28505a1 0x117227fc4bb0202 0xe544e745078a92 0x109c2ed80188a47)) (q (w 0x29fc19185648a9f 0xaf440b87830e3a 0x153c591855f095e 0x29fa2b3c0af0456) (w 0xc4457583230aa6 0x161c2b3808906d2 0x2bc1158b23095e 0xc462a7855f057a))) (q (q (w 0x1ce414fc09f053d 0x19fc27b8121022a 0x1c742b286a90d66 0x161c18c88170efa) (w 0x157c2e482bd1646 0xc442a784270032 0x1f430b43118e76 0x1172188c5630622)) (q (w 0x191427082d502ca 0xed42d6809104ea 0x14b433b87ff103a 0x157c53f84310a56) (w 0x153c591878906d6 0x9a41684323888e 0x1ce41b4c09f0f3e 0x159e09081150dc2)))) (q (q (q (w 0x1ce4021811b0dc1 0xc05e4569813e 0x217c1fb80f50ad2 0x43c2b382bb0e3a) (w 0x642e483190646 0xe2c38b23084e 0xb5c223848d08d1 0x14b42d483b109d6)) (q (w 0x207444585650a56 0x157c33b867b0ffe 0x13dc0878a4c8577 0xc64001877d0576) (w 0x2c8c18885870b92 0x137c39d84270032 0x2bc11585630b0e 0x120c25740039646))) (q (q (w 0x2bc115854f0006 0x4543a540039646 0xf5c4e042bb8e66 0xab2188c431085a) (w 0x43c4ba43199136 0x120e04f82888647 0x7c401a80570631 0xc6604f828500af)) (q (w 0x45409087450dde 0x12be08784270e5a 0x147203dc07b0e79 0x1ec26fc09f02e2) (w 0x1adc3c7407b822a 0x1476534873c89ef 0x30a296ca690f59 0x153e01d83a7094a))))) (q (q (q (q (w 0x1b9439e809f1555 0xb64125454f8a9e 0x159e2ed8ac48497 0x20c13581050e55) (w 0x15a62ed8322820b 0x12be0878467095d 0x1ce427b829f0645 0xa7e001895310e2)) (q (w 0x13de0238acb0559 0x159e25084d30acd 0x14740828a690e41 0x1c841ae866c820b) (w 0x14761e983f70852 0xe0418983770629 0x1c8436c82cd0cda 0x24429183b48703))) (q (q (w 0xd409e8087017a 0x19b42b388c30dca 0x21c2a7452386ba 0x1cf418c86e48a9f) (w 0xf4c214835d0cda 0x45409084670a9e 0xc660878427075e 0x2b1c07a80430dc9)) (q (w 0x46c1c0808304d6 0x43c18c851d020a 0xc664a98816820b 0x196a148c3af0521) (w 0x20414887db0202 0xf5c1af87ff0152 0xc18c85650d52 0xaf439643818abe)))) (q (q (q (w 0x15a28ec0030522 0x4f4142809f0b92 0xa4437787451352 0xe041b68427075e) (w 0x10c4216831b0a3a 0x159453f86b30cfe 0x15e001855f0632 0xa464a982bd0e39)) (q (w 0xe0602b85690005 0x3e40a78a61063d 0x107c0b887350302 0x1b64191803503e2) (w 0x20415e87290e5a 0x46c08a881d0152 0x15c08a838107fe 0x159435486ab0d0e))) (q (q (w 0x3e62af80030632 0x7c40b886970301 0xa7c36d874b006a 0x17ec087846709be) (w 0x1594354881d0d6a 0x3e42af80030632 0x15c07380e50242 0xebc06f84af0fba)) (q (w 0x1594359867f00ae 0xe042af80030632 0xaf426f871680af 0xc07c838100ae) (w 0x396247860a80af 0x1df202bc0570006 0x129440840f992a6 0x106c0b682830442)))))))) (q (q (q (q (q (q (q (w 0x9d4380429f8bb6 0x1ecc00e88fb0ff2 0x1c8409e83d7147e 0x5d42af87a90dca) (w 0xdc4534881d0ffe 0xa7c15e852d06c6 0x1aa43ff80570006 0x10b41e984310636)) (q (w 0x15542b286b30cfe 0xc44148401d8abe 0x254c14f87850a5a 0x10b41e980a90102) (w 0x1aa435987ff0cfe 0x15c2af83190aca 0xc0ba822d0c76 0x114c27e422d8152))) (q (q (w 0xb34253830105ae 0xc07c803b045a 0x148c00e822d80ae 0x19fc218842d07a6) (w 0x159435486b30ffe 0xc2af822d0aaa 0x1ec390401d80ae 0x15a451f82bd0f66)) (q (w 0x43c12b407b821e 0x1ec33f8104845b 0x159435486b30ffe 0x7411680f90aaa) (w 0x76001855f00ae 0x15e25884b304e5 0x159203dc5c91351 0x7401040f98aa6)))) (q (q (q (w 0x744a98002803b 0x1fb424087b2803b 0x8b62398912820b 0x95e001801d02e2) (w 0x536592827d0299 0x5c423988830076 0x255c00042738d96 0xc13980018152)) (q (w 0x11cc3058257003a 0x1e02001c003003a 0x854001876b044e 0x5fc00ec0030ed6) (w 0x95e1ce8904842b 0x192139c8670e29 0x19600185db03a2 0x153444d829d1475))) (q (q (w 0xa462ee846e83a3 0x4c40881d10381 0xfb418e41c192ea 0xa6415b85aa83a3) (w 0x134c25081d10f9e 0x113c11b42998f36 0x21211bc0030dda 0x284415a4085835e)) (q (w 0x21438a81410166 0x1bb414c823707da 0x52c3e741af8006 0x1a2c22a859a846f) (w 0x226c2bf828b0626 0x133456180b3084a 0x21438a8ae90282 0x1bb40d7823707da))))) (q (q (q (q (w 0x2160018299075e 0x2e20d7c5db03a1 0x1ec0b741d18bba 0x1941d787cf0dda) (w 0x1da03dc003003a 0x1944a9807b0b4a 0x7400185630e0e 0xeca000c01d0002)) (q (w 0x5fc00040658496 0x84065829080ef 0x603b89570002 0x21203bc1710979) (w 0x8406680a90b4a 0x7400180011662 0x96c01a8b348007 0x110c0598ad50722))) (q (q (w 0xfb42ee8141099a 0x243400181af0042 0x8540008447091e 0x741f681d0803b) (w 0xe0008003042a 0x2ca453485970031 0x111c16684570042 0xc000848d0c16)) (q (w 0x400188f302ce 0xe1e98a348003 0x13a00cc5f10c59 0x843c583d105da) (w 0x8200ec07d0002 0x2c427f404f80fa 0x1ffc40e83450d3e 0x1d1c21886770cfa)))) (q (q (q (w 0x1f7c3ce84bf00da 0x1b6000836b08fe 0x2441bf88611385 0x9c456581731672) (w 0x3ac03682691136 0xaf439782ed0fe2 0x12b43ba87d5009e 0x1f2c00e87e906d6)) (q (w 0x20f200ec0010f5e 0x1fd2027c0010b0e 0x5c0488a6104ea 0x1a1c3ff881d0ebe) (w 0x10c416186790cee 0x9c08f8a1706c2 0x234397873b0e22 0x1f7c3ce804f0ac2))) (q (q (w 0xdac3ba87d508fe 0x5e00087cb0fd2 0x33c06882db0139 0x15e41eb865911be) (w 0x13fc3a3404f872e 0x43c096804f00db 0x158405487df0f3a 0x13e1a2881d0ffe)) (q (w 0xab459b80251399 0xa14446806c80f7 0x644027807b04ea 0x226c3af809104e2) (w 0xd14111869f02e6 0x187c34387ff103a 0x1a0c33c86770cfa 0x158423f87df0f3a)))))) (q (q (q (q (q (w 0x1d1c1b486f0809f 0x13c21881150242 0x1f2c15e872f06d6 0x1e2c0a980210fd2) (w 0x5c41e80010faa 0x1ebc3ba8587095a 0x742ed801d0002 0x76446831e802f)) (q (w 0x4ac027c0871501 0x15ac2eb801680db 0x1ee5278017802e 0x66a00bc17f002d) (w 0x1614509846909ba 0x238c2dd85430b06 0x1f614385cf09ea 0x15e3ed836b00ad))) (q (q (w 0x2162b684990449 0xc52046c349155d 0x5f4157409d87c6 0x2ce0b889fa8163) (w 0x29ba066c3d30535 0x93c46d40cf8696 0x4ae24289d281a3 0x5fa0b7c5e3137d)) (q (w 0x9a42d1417d93f6 0x8a43de41af89b6 0xff438f41d18e0a 0xfb42ee842a842b) (w 0x177405c80208447 0x19d205cc17f07da 0x17740bf82230382 0x2e605c83af07da)))) (q (q (q (w 0x83a0e0c2e10779 0x2e40e8420f8802 0x2e605c877f149e 0x1d3457a8b2104b9) (w 0x5fc2ee80b904ca 0x70205cc30d07da 0x17fc23841c18802 0x18cc18a41d1888e)) (q (w 0xce42ee895d07da 0x1092111c0b90282 0x226c59c823d0146 0x18cc221839107e2) (w 0x119c19c85dd087e 0x18c406582230282 0x11c2065c3ed0172 0x1652111c3bd0a92))) (q (q (w 0x95a11bc5910a56 0xb9c234424b87ce 0x16dc28442578a02 0x1b8401b877c84b7) (w 0x9760908a82806f 0x66c47082391171 0xa5415a82b1034e 0x72407a4239850e)) (q (w 0xa2e1ef80e884cb 0xed435283970cb5 0x19dc26487ff068a 0x15cc2b087dd1012) (w 0x724158429186d6 0x21aa14cc13b052b 0x4cc0b7429f899e 0x104c20683148267))))) (q (q (q (q (w 0xade000877e82df 0x77a15ec121148d 0xf5451940198032 0xb6e330858a83bf) (w 0x228a186c40513e5 0x296c17e4311814a 0x7ec3f082108633 0x86c05888ea8423)) (q (w 0x26aa058c1fb126a 0x6d443541a5834a 0xf6412482510637 0x5c4256424987c2) (w 0x11a2128c47108d2 0x150c2c185850f26 0x17343b784f5092a 0x29741248050863b))) (q (q (w 0x2014261857315a2 0x1a7c354881d0d56 0x287c35f42498d62 0x235c0488b23130a) (w 0x2a0c49085390c72 0xf7c2b180eb0e96 0x159218fc10f025a 0x2a6c2b5432388fa)) (q (w 0xd8e3c789870416 0x98c3ac83df0e65 0x98e3f8891f107a 0x98a0adc15b0f1d) (w 0x72c1084263829e 0x82c13187d91332 0x15ac10686a30f66 0x36c3e741cb8fe2)))) (q (q (q (w 0x27520e5c7790396 0x24dc3e7420b823e 0x1c543f881cb0416 0x1e3c1b1815b127e) (w 0x540a441cb8fe2 0x1bc1a780668293 0x722106c1390417 0x89438a41e583ca)) (q (w 0x1a0c4a684a284c7 0x28c40b4842f0986 0x1fb44da821b06e2 0x1bd423985df054a) (w 0x43c09e856d0ad6 0xea406383d30a9a 0x21c00380150292 0x29cc3f989370f9e))) (q (q (w 0x1fc41318779029e 0x5a456b87f082d3 0x98e1af891a82d3 0xe6c00a80110751) (w 0x5a60b481ca86c7 0xfd41f3820d0629 0xfd41f383148397 0xdfe173894a86d3)) (q (w 0x5241c0c3eb0139 0x8ac4d2871487b3 0xfc4591878e87e3 0xfc60b48779002a) (w 0x4b421083cb0291 0x28c15f83d90d42 0x56a0a4c39b0c22 0xfc40a487150452))))))) (q (q (q (q (q (q (w 0x56c3bc414982d2 0x56e0b4822b0452 0xfc62a883df0ec1 0x4453c831f12d1) (w 0x1e3c3e780010fe6 0x4453c43fd92a6 0x1f040b483fd0282 0xff60ad87150292)) (q (w 0x1c521f8c12107e1 0x9ca1ffc15b0182 0x1de40ad8169044e 0x14cc31c427387fa) (w 0x1d2c121875b07be 0x27c43f86e311a2 0xffc0488b230f1e 0xff40ad87150abe))) (q (q (w 0x1f040b480010fe6 0xffe3e782730292 0x222c19181670fb1 0xc7c216878f0cf6) (w 0x43c09b873307be 0x157c3e7827307fe 0x1f0400087f30aa2 0x56c38a81690292)) (q (w 0xff40bf83fd0ef2 0x56e0f981828293 0x15aa0b3c03109e5 0x20420b4c4271066) (w 0xfe2139c39f07c6 0xc5218fc309061e 0xca418a439f85c2 0xe9a1fec3cb0696)))) (q (q (q (w 0xffe1e983df10be 0x10d440485730f1d 0x130c2ab836b07fe 0x29a400b43ff8a92) (w 0x2abc3bf44058efe 0x10864a285ba883f 0xe32212c3eb0629 0x172c407413f827e)) (q (w 0x11841dd86650f1e 0x1dfc1ca83d305ae 0x24dc3c084970efa 0x2b8a1c6c4910f12) (w 0xed2215c4710432 0x20a434c852f0ffe 0x1e3c21584eb0a1e 0x155c261838d0522))) (q (q (w 0xe542a4807b0f1a 0x24bc1d4877f0a8a 0x2b5c04887850ef6 0xdac245878308e6) (w 0x125c3be84910f12 0xf4c49b87810ada 0x1a6c29b8a2e871b 0x130c2ab850f1052)) (q (w 0x8641ff84708857 0x21941e683cb0b82 0x155c148878f0742 0x13ac3bd87850122) (w 0x2b5c03d878d0856 0xdac1e9838d0582 0x24dc3c084970efa 0x122c3c184910f12))))) (q (q (q (q (w 0xc7a1d0c56d08e6 0x1b8400483a11252 0x1e343b184c30c96 0xb0456b877f00f6) (w 0x24dc24b877d071a 0x122c3c184910f12 0x13c418f43a18ada 0xe841748a2706aa)) (q (w 0x1e34261864b0dc2 0x1d8c49b877f00f6 0x1e24245878315ae 0x15b424b877d0922) (w 0x28c1c682d30582 0x242c121868c80f7 0x1c743438805026a 0xa441da83df0cce))) (q (q (w 0x155c3c2877b0ac2 0x14c410942918986 0xb5c17886510c9e 0x1404571821908e2) (w 0x192c37082910f1e 0x1e3418a85570986 0xe743bf82c105a6 0x10142a283950a92)) (q (w 0x1ec1d38873075a 0x1e0c3c4877d06d6 0x11cc2458491092e 0x1e0456b87630ada) (w 0x1e3203dc091126e 0x29439c421394e6 0xde40624291914e 0x10fc22183fb018b)))) (q (q (q (w 0xd544b1842486ab 0xc521aac35507c6 0x1e0a107c3ed041e 0x201440e8923154a) (w 0x15cc3ee86790cee 0x19da1bcc5610426 0x15843c2877b11da 0x84c1bc83d507b6)) (q (w 0xe8656b878a871b 0xa4e0e481730525 0x9ec11888c101de 0x15cc21185ad09d6) (w 0x192077c2850ac2 0x1b3436786870cd2 0x1e0c478892d01de 0x12142b987850ef6))) (q (q (w 0xde41ef871d0ac2 0x1ce410985df0f12 0xb04260838881df 0xed44d7850f072a) (w 0x1b4433488ad0d3e 0x2a9422384eb0d9e 0x2b432080ef1332 0x10c431186e10232)) (q (w 0x9c1c683611492 0x15cc3c2877b0dfe 0x15841b58763090a 0xde41ea83db07a6) (w 0x1e3c2b585df0f12 0x84c49b8781086a 0x4dc03d80c0804f 0xf7c38e802710be)))))) (q (q (q (q (q (w 0x24dc3c0821306f2 0x177c3c484350f1e 0x194c40440278ad6 0x1e0c478855700f7) (w 0x9c3bf839b12e2 0x84c21a878f0ae6 0x15ac2ef878906d6 0x1e2c1d089370f02)) (q (w 0x10a2013c78b012e 0x2b3c22040978d7a 0x4dc4b38b0a8183 0x8c6160892e81df) (w 0x4a43f381e70391 0x76428a43798f8e 0x79445d41d9890a 0x14bc2fc41e58fca))) (q (q (w 0xe3626a87868713 0x1df4243860b0ec5 0xff417d43a188e6 0xb340cf89f105ca) (w 0x2cb21d0c4730742 0x11cc1d086b900e2 0x29f4115876280e3 0xea404380110dfe)) (q (w 0x11721d0c39b05aa 0xf4c19243ed8022 0x116c3c684c115a2 0x111c22487ab0f0e) (w 0x1e02192c4890a16 0xfc437043ff81b6 0x1df4240878887e3 0x109616a871a880b)))) (q (q (q (w 0x10ae01184370d69 0x10de1fe808d056d 0x47c3ae855d0ead 0x10de21b82c68887) (w 0x23a4227c2e90bc1 0x250c18a4453871e 0xdcc202445586e6 0xca41f18315018a)) (q (w 0xc541a685f2880b 0x1df424387630652 0x181433b446191d2 0xc3c229878f0852) (w 0x1df4243876308c2 0x11cc19483d306ba 0x1c43bf84050f02 0xb3422387d088a7))) (q (q (w 0x1e3a230c4730d72 0x19dc239860500fa 0xe2c37081210866 0x1c74229832908c2) (w 0x10dc1ae83d307ce 0x1c43bf84050f02 0x1f4192878e88df 0x20142378b2d059a)) (q (w 0x1b8409084330cf2 0xf4c1ae84610716 0x1e0421b84730652 0x1c741ce8453080a) (w 0xdd4230432587ce 0xca42298325062a 0x263c3c04325886e 0xd7418a8373080b))))) (q (q (q (q (w 0x1e342a8832907a6 0x1dfc2af8325086e 0x1012229c3fd13e2 0x1dfc2af845307c6) (w 0xff41e9835d13e2 0x10dc3c683250aa2 0xff45138aae880b 0x272229c4050652)) (q (w 0x114c1bfc39b06fe 0x123c30b44538652 0x11a43c782490f06 0x1e143bd8549101e) (w 0x15443c485650ac6 0x244142810c88c3 0x1cc23083a888df 0xf1c160846f016a))) (q (q (w 0xd3c370811d0046 0xc541c2834d0692 0x10ec1f783e30e3a 0x183c19483fd0872) (w 0x159435986570d6a 0xc94229877f0abe 0x10dc3c685510f12 0xe16202877d0dfe)) (q (w 0x19fc1c287dd0f01 0x1dfc2af85650d66 0xc942a883d308a6 0x1df421b878d0f12) (w 0xe843c14385880a 0x10cc3bf8aa90873 0xd743c08119147a 0x1e24192855107a6)))) (q (q (q (w 0x1ce437f84370f1a 0x5c430b443b870a 0x1e0a111c5630446 0x25e42f9807510a6) (w 0x183c3ff8657016a 0x1aa4359817f0e3a 0x2542b283ef0d6a 0x45c111877f0abe)) (q (w 0xd241bd86e10046 0x1e143bd833b069a 0xc942a883fd06ba 0x1df437f84370f1a) (w 0x10ec1c28739080a 0x1d6194843b013a 0xa7a04ec3290139 0x15d42bb81d703b6))) (q (q (w 0x130c5a585150a6e 0x1a7c35588050d0e 0x17cc3c141178d62 0xd743c2877b022e) (w 0xdec370834d0676 0x1e3c44c877e822f 0x45c2b2855d0abe 0xf4c04e834902fe)) (q (w 0x1e343c483250aa2 0x1d4202877d086e 0x2762af841e80eb 0x1e043be83d30fb9) (w 0x2742b286b30cfe 0xca42028075144e 0x15443c4832507fa 0x31203ac4370f1a))))))))) (q (q (q (q (q (q (q (q (w 0x1dba04ec07507c6 0x272c37f40c58b9e 0xe6c1f3871d023e 0x45c0468314822f) (w 0xf4c1ae855d0eba 0xc942a8832907fa 0x10dc3c6809d0f02 0x2361fe808c822f)) (q (w 0x23418a83cd0189 0xca41fe81170f1e 0x28f43bf407580ea 0x15441e9835d00ea) (w 0x1e3404e8781064a 0x203c3fe4075886e 0x27626b8786811b 0x19e203ac075004d))) (q (q (w 0xdc445041178712 0x103c20a831483af 0x1e2c03882b683b7 0x67a111c5870426) (w 0x84c3c582b700ea 0x1574449429f8b0e 0xc962c382130f16 0x16f20a5c14b162d)) (q (w 0xb34537434d8b92 0x1e2c15b82e11372 0xa7e14f85870426 0x1e2c15b82c7033d) (w 0xa7e14f85870426 0x84c3c5839b056d 0x2acc15b437b8b0e 0xe162c382130f16)))) (q (q (q (w 0xe2605081db0785 0x19fc21683d31515 0xd2c07c83c38d66 0xa7c3c18223077a) (w 0x15741cf80cb0f02 0xadc18a89df0f1e 0x161c109878b06f6 0x1ce411786e0879b)) (q (w 0x47c08c81230e3a 0x8be1e680cb0f02 0x1ce408a8ab90e39 0xf3411786ff0712) (w 0x84c3c582b7073e 0x8be06587810b0e 0xa7c117857f0481 0x1e2c15b8ab30a16))) (q (q (w 0xc62117c5870426 0xb437f8119059e 0x14a437083c10146 0x3e4359867f05ca) (w 0xa7c3c18223056e 0x84c3c5855d06f6 0x8bc2e4878f0b0e 0x204207cc0cb0f02)) (q (w 0x76c4f8422f858e 0xadc07c87391566 0x3e62c382130f16 0xadc1cd80130749) (w 0x21cc2c382130f16 0x161c109878b056e 0xadc17081db858e 0x9062c382130f16))))) (q (q (q (q (w 0x1d0c19c8385041d 0x1e2c15b878101f2 0xada107c5870426 0x161c109878b077a) (w 0xf0c2b243198482 0xa7c40b82230232 0x3e43c483750482 0x1e3c2ae84150e72)) (q (w 0x76c15b83190826 0x83c2c382130f16 0x3e431a86fe81f3 0x161c109878b056e) (w 0x1e2c15b839b03b6 0x16b207cc5870426 0xd0417841db89ca 0x1362107c35f0b52))) (q (q (w 0x49c18842138b8a 0x9061af84288447 0x20742c58253168d 0x1aac3548233100a) (w 0x15cc2b288351302 0x9d458342538aba 0x20745a387f709d6 0x10fa14fc55d0cee)) (q (w 0x106a178c44100ea 0x8b435c43118bb6 0x57c019818a845b 0xdee043896a8633) (w 0xdea1c2c08712dd 0x4dc06343898736 0x4f41f888868787 0x100c2e882f0879b)))) (q (q (q (w 0xff60fa806e87e3 0xe2456e4405827a 0xce418a43898146 0x103e2ae88128673) (w 0x205a20ac563004d 0x1c41cd8565114a 0x3c55e83fc8837 0xb0450286e10012)) (q (w 0x107e167877c87fb 0x15cc49183fd0f11 0x243c38e43fd8f06 0x107c1fe878d07ee) (w 0x1c41e9807505aa 0x19fc32b86ab100a 0x1bfc3c0841b0d66 0x10543c5855d0712))) (q (q (w 0x94a1fec39b074e 0xff41d4441b823e 0xe6c1d3837f0736 0x1aca1bfc39b065e) (w 0x154408f8565146a 0xfd43c0878d0e3a 0x1bfc1e983eb07e6 0x1e2c2ae80710712)) (q (w 0x106c21643fd882a 0x15442b286b30cfe 0x15ec13d441b8aba 0x15cc2d68a370376) (w 0x1c7220fc6270c86 0xff414d44378116 0x10ee0a1863687fb 0x205a21fc3df0835)))))) (q (q (q (q (q (w 0x19ec44585650742 0x4c1d283d31582 0x15741cd80a50e72 0x10543c5807106fe) (w 0xce2009c3890dfe 0x10fc3c68013057e 0xff4038839b0f0a 0xe2437f84150f16)) (q (w 0xc52009c37f086e 0x229a19cc3fb0802 0x10ac37043a18122 0x1df42a8843b0aca) (w 0x1e3400580050692 0x185c05c83bd0382 0x1bfc1cd81110742 0xe24039878b00e2))) (q (q (w 0x1e2c2ae83150522 0x1e0419c837f082a 0x1e0413983fd0026 0x2e1bf84370026) (w 0x22da009c1c90559 0x99c11140b98aa2 0x2c3c7841701ea 0xfc43c742238116)) (q (w 0x88c39c42738016 0x43c13987810232 0x1c7402183890dfe 0x1e0409186e1023e) (w 0xe2437f810f04e6 0x6dc40b8a7e8447 0xa044d98b17081a 0x166c0bd82690f12)))) (q (q (q (w 0x20dc2e4877d064a 0xf7c3c680f90afa 0x88c013800b0f1e 0xe420bdc71d07a6) (w 0x185c1d6831d064e 0x1df4011860d00e6 0xd2416b85630dfe 0x1152011c6e106ba)) (q (w 0x10f40a1802306fa 0x174455782f10122 0xe241cd89bb0806 0x9c038800b0f1e) (w 0x22c1d340238446 0x27f2148c39b04e7 0x12411d42f185aa 0x1e04148817a8093))) (q (q (w 0x342011c3d30046 0x3462b983df0ab2 0x5ee2e085470435 0x77a148c47b0ac9) (w 0xd4451241df8aae 0x8ac387431d85d2 0x1f840b143258fd2 0xa1c15641639596)) (q (w 0x276166809c864f 0x68a0b3c2cd02cd 0x6ec51b41a38466 0xfac337423391ba) (w 0x34c085433987c6 0xdfe2e48b2a8217 0x9ba0e7c1cf04b5 0x4d4485425b8322))))) (q (q (q (q (w 0x36613080d884df 0x163210ac5830429 0xa0c0b142618ab2 0xc8e2a9832282c7) (w 0x68a046c4130119 0x12cc10341a38962 0xb4604f82d0840f 0x1a92131c2d904c5)) (q (w 0x176c293439184da 0x40613681008743 0xfa124c4750491 0x158439a403f8226) (w 0x19613680648227 0x107a07ec48501f9 0x12d400e426d896e 0x1a40e1805e803b))) (q (q (w 0x1d9451441c380de 0x5c403b827d1596 0x8b6116817e874f 0x2b921f8c4ed146d) (w 0xb241c643fb9596 0xff6531877c871b 0xff61fe84871541 0x2d1a200c5731245)) (q (w 0x267422d441f8682 0x66a215c15f05aa 0x10de2a581ff13ee 0x2c3a12fc25f140d) (w 0xfbc36f443b83e2 0xe741f18346887b 0x7f43b28182868f 0xcc27d415d82ba)))) (q (q (q (w 0x108434e81f683fb 0xa1c15a82b1034e 0xb2417f8456834f 0xbfe16b898a8593) (w 0x532210c2690f29 0x4b4350414d82e2 0xc8c3b1443f813e 0x10b408a82528883)) (q (w 0x2604070825288a7 0x222c1ea83c9085a 0x1dfa070c6b30cfe 0x230403542538712) (w 0xa3418a80590216 0xfd41f386e1082e 0x88c091873900ea 0xe2437f810f0232))) (q (q (w 0x1a4a035c00b0f1e 0x1e242e7861703e6 0x158c3318aa90982 0x1ac38e4223804e) (w 0x1ae1c486ff023e 0x1ae03580230859 0xe2403582230871 0x1e3c01380710046)) (q (w 0x5bc221406b8016 0x1543c483f306d6 0x9c0388023052e 0x2a8c38e83890dfe) (w 0x3e43be800b0f1e 0x166a011c06b0f1a 0x52c20682c7036e 0x1724038c57d069a))))))) (q (q (q (q (q (q (w 0x8a07cc00b0f1e 0x1ac3c680f9102e 0x2ad43704023804e 0x1ac0f8861680d7) (w 0x9c359867f0ac6 0xb5c12840278dfe 0x5e422682f5088a 0x143c28a84eb02ee)) (q (w 0x1ac434386570d3e 0x157c22086ab0d66 0x1df41b580230efe 0x154c23c850b0892) (w 0x1e2c0ba817f0f02 0x1c72035c4c3082a 0x21a437083df1686 0x1ac261817703ba))) (q (q (w 0x157c22086ab0c2e 0x5fc3c080230efe 0x11e40ba84150f16 0x1b8401b819681f3) (w 0x1ac434f80f9150a 0x8c3bf855f0882 0x5fc3c0861708f2 0x130c20a878b02ea)) (q (w 0xada01bc06b05d6 0x1e2c01b878d0046 0x5d40bf8781082a 0x8e0118780806f) (w 0x2802005c00b0efd 0xb4c1d6406b85b2 0x52e01982ca81f3 0x22aa0b7c005125d)))) (q (q (q (w 0xb644584177800e 0x55c1db419786be 0x76c28680b8836f 0x15cc2ae842304da) (w 0x286a05cc3db07aa 0x2b940a6854b0066 0xebc2b2861708e6 0x1e2c010878d0aa2)) (q (w 0x1b0405c41db882a 0x10c419e86270d2a 0x1acc445881d0cfe 0x1dec3c281db0d52) (w 0x10543c585730aba 0x843c683db07aa 0x5c405382208173 0x9d405c80f70c2e))) (q (q (w 0x88e0548415075e 0xcfc00d82ef0589 0x6e04a80ff105a 0x6c39c82850171) (w 0x6fc334867f0862 0x20d436a86cf0da6 0xf541ed82230b5a 0x843c685730aba)) (q (w 0x1e1420a878b0152 0x11cc14f86168037 0x1e1400d841b085a 0x1e2c05480210f1a) (w 0xa140ed401b882a 0x2b440d1858e8173 0xaca07fc5730aa2 0x142c01385e50526))))) (q (q (q (q (w 0x13ac1428427082a 0x1e34354881d0846 0xeca013c78f0042 0x9c41f841f015a) (w 0x237407f83d507b6 0x1ffc40e84230466 0x2e435586a9100a 0x464370871d0e72)) (q (w 0x6c0878123023e 0x1e342ae877b0f0a 0x10543c580a90042 0x2be421b401b8f1e) (w 0x8b40ac844707f6 0x15442ae856502b6 0x5c424a84150f16 0x253c0998738804f))) (q (q (w 0x5c424a880d09d6 0x9c354881d0ffe 0x2bdc05480210f1a 0x5c401386a9103a) (w 0x1e2405480210f1a 0xab2013c78102fe 0x4ec5368b0915b2 0x14412482430e3a)) (q (w 0x1dec3c284090f06 0x1e2c2b983af0aba 0x1aac402878f082a 0x1e040b886a9103a) (w 0x1e342ae899b05d6 0x6c01380a90042 0x5fc20a878b0f1e 0xf62056c01b0f02)))) (q (q (q (w 0xb3424687d10612 0xdc3c1844711e6 0x1c7205cc50b0ec6 0x1ae42b28249087a) (w 0x1df405c80e50f06 0x1e04013850b015a 0x843c685510036 0x1e3c2ae877b0f0a)) (q (w 0x2c05484150f16 0xe2415b400b8f1e 0x135c3ee87888037 0x1df41d5845d07a6) (w 0x2b7c04382d502ca 0x237413a821d0a9a 0x1e343c783ff0efe 0x2c37f8389056e))) (q (q (w 0x9e22384150f16 0x1e2c597809d07f9 0x19fc013409d882a 0x159435486b3103a) (w 0x1e3c0ba855d013a 0xe2415b878d0aa2 0x10543c5800b0dfe 0x26042bd8206804f)) (q (w 0x83a04ec55d0482 0xf6c1d5883f0582 0x21c3be809d07a6 0x108c119854d15be) (w 0x207432b867f043a 0x20d435486b304ea 0x2cb401b832301c2 0x9c40ce80270f06)))))) (q (q (q (q (q (w 0x5d42ae877b0f0a 0x15cc2a883ff0efe 0x1e2c1c482b70f1a 0x2c37f878f082a) (w 0x108c16e8206804f 0x207431285ed0766 0x9dc13c83990ffe 0xc8c41a89890d52)) (q (w 0x1e143c18b2d006e 0x15440ba855d0ef6 0x114a04ec4150f16 0xe5433f83ab07a6) (w 0x1e142b289890d66 0x10543c585510aba 0x59c03a8ac68153 0x1dfc16a80a907fa))) (q (q (w 0x1e2c1c482b70f1a 0x19c203ac087082a 0x13440a886ab0a7a 0x2cb404e83231312) (w 0x27c39c80750f06 0x5d42ae80270122 0x15443c783ff0efe 0x1bfc1c482b70f1a)) (q (w 0x9e20a878b0016 0x20741298ad90e01 0x15442b286a90ffe 0x5c400586ff0aba) (w 0x1e2c3c780270ec6 0x6c3c64075882a 0x1bfc20a878b00ea 0xbc0a6401b8016)))) (q (q (q (w 0x2c37f801b08e6 0xefc005c0270ec6 0x24521401b82e2 0x5640c182f30356) (w 0x9e0b8848f13ba 0xf4c1c08a0b0f01 0xb5c12883ab0a02 0x2c32b867f05ea)) (q (w 0xdbc20a878b11d2 0x8a03ac77d0f12 0x15942af877f12aa 0x23a440b80750d66) (w 0x151c20a878b004e 0x2c49e854d0a96 0x1b840f48183092a 0xac00480050dfe))) (q (q (w 0x8e0b8801f005e 0x8c0b881e90301 0xeec2e0402382ae 0x7fc0cd88770a06) (w 0xa0457285470a96 0x6c0b8800b0046 0x126c0db89dc8037 0x6e0b8800b0036)) (q (w 0x8e407783cd0e39 0x1e343bf855f0016 0x185c20a878b056e 0x1f42d884930efa) (w 0xdc3c484f50b9e 0x6c3b1800b08fa 0x852011c4150f16 0x138c18a40278ba2))))) (q (q (q (q (w 0x23842fb403785aa 0x6c30b40758336 0xcd43e8409d882a 0xadc1668a7508ae) (w 0x123403e84150f16 0x8c3c184470016 0x148422c40a9813a 0xc741a488e109ae)) (q (w 0x12242f0844f02e6 0x1ee2056c4470e1a 0x111c23482e90612 0x2e620a878b056e) (w 0x2e4232835102f5 0x2a40118783015a 0x2e605482e90016 0x238401bc165006d))) (q (q (w 0x24443a40e18b06 0x1d40ff83951312 0x1e342a8803703a2 0x11c40b9877f056e) (w 0x1e2c05483fd0172 0x1e0c22384150036 0xeaa01bc00b0046 0x170401b839d0796)) (q (w 0x2c04382d501c2 0x2e42388173013a 0xde0118783088e 0x1b8408a84f10e39) (w 0x1ce43c0888f14fe 0x10641a58359080e 0xb6a070c4150f16 0x23841d5816507a6)))) (q (q (q (w 0x3842e085450ae2 0x1aac402855105aa 0x1e2c4cd86b30cfe 0x5cc01b8087082a) (w 0x2b43c480b908e2 0xadc3c6855f0016 0x1dfc3be809d088e 0x1e0c20a878b0152)) (q (w 0xcd40dc40378046 0xc5423182d508ae 0x1e0c223854d073a 0x2c01b85010046) (w 0x27404382d50752 0x185a011c0230f06 0x8c00d84150712 0x69a005c00b050e))) (q (q (w 0x6e2e889e703ca 0x5fa011c4cb03b1 0x1f8400540379122 0x260c0478210813b) (w 0x7b413f810a8153 0x43d140ad9182 0xb3c18040b98f5e 0x3962af856481c3)) (q (w 0x1eb207cc3eb01f1 0x1c3a07fc6a31456 0x15cc2c9410b844a 0x1fd414e89728267) (w 0x54600581fb0146 0x15943b98473074d 0x10b433d888b0646 0x157c00087eb07be)))))))) (q (q (q (q (q (q (w 0x1f4c2a981510f76 0x1cb4005810f0fd2 0x298c0054151826e 0x2c371815082b3) (w 0x56e192877282a3 0x2ac425389e502b9 0x254c005415d82b6 0x3fc0a8815b02cb)) (q (w 0x2c8c3f441518f92 0x5320adc15101fe 0x43f5825d08e6 0x2b8401d87c90f76) (w 0x4f409b86ef0e5a 0x5440ad83170fd2 0x5463d680ff0fd2 0x56e07f82290fd1))) (q (q (w 0x1eb40ad8a4d0e1d 0xe9c4d8415b82a2 0x2a743f541a388e6 0x20943dd41a78002) (w 0x2864396870f034e 0x1fb44bd8772834f 0x1fa42b2855d064a 0x1acc33f81a6836f)) (q (w 0x1f4c2a981a3036e 0x1eb407f87e902ba 0x5440ad800b14a6 0x1a820a8c7c90f5a) (w 0x8a4005415b813e 0x4241ac810682bb 0x5fc1148164820f 0x54452b870f0213)))) (q (q (q (w 0x54607f87e90f5a 0xc640a581fd09d1 0x5fc0f984ab0c5e 0x54406583870bc6) (w 0x68e357800a8297 0x2c20d3c2290e05 0x5740fd80d91596 0x2c638185e302fe)) (q (w 0x2c40a840d98282 0x24435040b18296 0x6fc09f86e500a6 0x208436a83d307c2) (w 0x67439e87b30fee 0x9d45658285050e 0x1ec42a887a90f22 0x2bcc390855f0196))) (q (q (w 0xdc2f188510486 0x178c3d180d90162 0x1c0a01bc14b02a2 0x178c1aa81410212) (w 0xde0a58151006e 0x2c8a058cb230015 0x288206cc15106a6 0x1c8439e824307be)) (q (w 0x7ec50c896112e6 0xdc3d280d90016 0x54447b87b10aa2 0x3660a885cf0f66) (w 0x2c2084c23900f9 0x5441a980d9103e 0x21c53880b88163 0x2e454687b08173))))) (q (q (q (q (w 0x4dc390812d0e7a 0x1ec4239825c8173 0x1ecc143816100fa 0x1b9409b87210172) (w 0xa744be40b9827a 0x3660fd89730fc2 0x2c406c80b90015 0xdc3d2815101fe)) (q (w 0x2e650c800a8163 0x40c1ef87210452 0x1cf408c82750ae6 0xa1c3d9855d050a) (w 0x15c4467800a81b3 0x168c1e981030452 0x1ec42ed84db04d2 0x1ecc08c855d01b2))) (q (q (w 0xa1414382830e7a 0x36613a827d1596 0x79c0f781c91321 0x2c40d340ff8252) (w 0x8ac03b8766827f 0x1c0c06c813f0016 0xdc0a887a50162 0x2c613c886a80ef)) (q (w 0x283206cc0a90015 0x2c8c06c40b7816e 0x11b444f8144827f 0x5340b8803b05f2) (w 0x12ac4ba83a10716 0xdc56584db027e 0xa140a885db00ee 0x4fa01bc2831136)))) (q (q (q (w 0x5442ed803710b2 0x51600087b4806f 0x79c09f84ab1675 0x54403b80371136) (w 0x1884320827a806f 0x4fe112800a80ef 0x202a0a5c1690f99 0x24b4435414d908e)) (q (w 0x1404173808c82a3 0x6e09d801a811b 0x4fa0aec6a3002d 0xe120b0cad70152) (w 0x244063837b152a 0x2a343968199026e 0x21c21a87ed0ac2 0x5a63e4895f0e8a))) (q (q (w 0x1bbc0bfc0831501 0x43c08a811b0e5a 0x1f244af874502d2 0x5743f580a90016) (w 0x2b5c49b81610e1e 0x20c4b6416192e2 0x1bba0b4c54d026e 0x3443a2812100da)) (q (w 0x1fb40b4872d151a 0x1fac112870f086a 0x2c3e4816102ba 0x25c456b89370152) (w 0x2c1c4810a80db 0x1b43dd8ad70152 0xdac2b9807a80db 0x10d41cd87670ef2)))))) (q (q (q (w 0x1ddc26185570d46 0xf0203dca730eda 0x42e110854d113a 0x1b456b897100f5) (w 0x8841e582b880f7 0xf0415f889d1022 0x24dc1cd856b114e 0xa1c21040f781ee)) (q (w 0x58604788c482bb 0x1bdc54f808b0461 0x10bc36081150d12 0x19e421a87150802) (w 0x584005815310d2 0x204438183d306d6 0x130c351839b06c6 0x1c4a0b0c70908f2))) (w 0x3dc051816114e6 0x1ee03d806d12e2 0x2944ec82850215 0x1ee1c4807b0df2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,235860076011552),(5,1474612),(9,855780697901891741),(11,1139536063473451095),(12,32038674262801896899411984),(13,140203840512157),(14,4259926916113732481060309520964786975955779615),(16,139100301754455),(17,111225787599515054718165033),(19,17114603739),(27,139096342003784),(28,115465034093823513557123159),(31,386578382959305066761281567924922548912145),(32,127558718202031),(36,544759511306622051278887485585),(38,41210530509533317509903960959219826808),(39,10738671761),(40,14020088513050473963580),(41,47522050972915565068371924547673440273),(42,17114833116),(43,13577884560991651110985),(45,14161526950),(46,113260906021007),(50,7221384605554346991262563148832790),(53,99135754568063921825587208),(54,16712073328),(56,1153061709319807191),(58,1148542163887702188),(59,3910993502291873857566),(61,1121528263039787032),(62,17114734824),(64,548888),(66,16710541337),(70,140754602877135),(73,210015244238899),(75,37783433390982036103757884),(78,12685000756),(84,181),(85,9334863232798682423321),(86,67101913856677374468432014),(87,1376296),(88,21103644591356310488466181659103166495),(89,15570698409),(91,623989487689456338363210735767),(92,1286196),(95,720663361822556296),(96,77380661308245834894655648),(98,140204511731934),(101,2072801),(102,1761373),(103,8228180212511533465749),(104,4686035998005518401565),(106,132506319446217),(107,139104395403409),(108,52),(109,1843241),(112,127556839325832),(113,1540295949854367766),(114,1693419988130267223),(116,2576175539736601708340870654853168),(117,139654620700759),(119,1153061704151834777),(124,15101173908),(126,539068416266718458408634578121970246172713),(127,8892321532763476041876),(128,14648255090474969800735),(129,38387896309796549945704480),(130,9372026963314640625769),(131,7637807818416556556438),(132,140754603090080),(137,1860077914092658710),(139,13023964331421091987516),(149,111225344864155832655675433),(151,12101951383607364100113),(152,124826276852656176435314710),(153,38388006990271438637219900),(159,12080971801),(162,1139533865389334624),(163,138554573168781),(164,17047003262),(165,138555176222816),(166,2535588435190149223541470355046432),(168,95043827731687071777910871228569113738090138260832297),(170,9150485859658302169097),(172,1876020),(173,10738720921),(174,140754603188397),(177,15369494709),(178,1384500),(179,125908041670809),(181,178127595208773),(183,14430011529),(187,1044961022799585417),(189,1148548761762906278),(190,127558449758374),(191,87971467567249),(198,37480611392548597035008028),(201,111225344837124888237309997),(203,31435650370187261385113608),(204,10537345174),(205,12483674284),(207,125908847091913),(209,140203907596340),(210,1031448572636569773),(215,1153060609002799277),(216,626473226597592412882832957588),(218,7748791630851748451635522859499567),(220,127558718603484),(224,1013428127752904905),(225,62871743399181896949792904),(226,9372026980913537990822),(227,1153060604640288928),(228,12685000861),(229,8154253600435433734280),(231,1080995317175402687),(235,12987016787981905403921),(236,111225344855139287552073769),(239,14020088505353087230043),(242,140748227059857),(247,16174760113),(254,1044945626281124009),(259,4132570614954423861292),(261,7637744768020833730696),(262,7637744766371566289032),(265,140204713058509),(267,138003474841748),(274,11274723353),(279,16980263118),(281,14093884498194169782319),(283,1711436585126035516),(285,66498963579883554308522124),(286,140749233717398),(288,1585320401323024457),(290,14905446626656480772125),(293,140202430685341),(296,74962256325244460224544966),(298,1010191111911895880212456988738),(299,1148545463496663247),(301,95118024646798),(303,1139548160517324957),(304,1711436585125765173),(305,3579060206902842753046),(306,8117351106738832703628),(311,990895282651865233),(312,1409174),(313,14765670557),(319,12819202207),(320,17114325164),(324,87421443293320),(325,21104030021522241194728415153336221725),(328,13872496543863466139721),(330,1153025969889738909),(331,17114833137),(332,1153045212417081501),(333,1802455),(339,9445881522749135356024),(341,2535593389368158004291826824249366),(349,9371657643955940237345),(350,1585320400047546385),(351,118211594543254),(355,16980353230),(356,70126147164360480325681288),(360,103364764573841),(367,38085258972469627871150124),(374,1153061709319962744),(376,125908847091860),(383,1148542163686309959),(385,1044949476652425352),(387,684616420914790424),(390,15101255839),(392,139104395952302),(393,16980336836),(394,14631420108),(397,2341928568337607267378997527106624151769555512739267821612),(398,9408965495159881523390),(399,1135030266232430748),(400,1148550407943086233),(401,1693419988264460329),(403,140200350449824),(406,4868332964281059952614886513688712),(407,14094540948),(408,633901773896658357116427010258),(412,1117016417478754424),(417,76473708580975357479624729),(418,15237582624165011775561),(419,125909182669001),(426,1153054010859249824),(429,631424986090556572836222460054),(432,38387564205347329960124424),(436,14832746653),(444,140753662894237),(445,14094114953),(447,17114833103),(449,136350717378613),(450,14765203593),(452,1761433),(454,132506520756425),(456,14648255090474969800726),(463,981902929958609095),(473,188022327394326),(476,1648379043718479918),(477,122608969900183),(479,17114120342),(481,86321931649160),(483,99136086640974748669124625),(487,122608030040219),(488,139104395452569),(500,1139540462795194525),(502,1062975421309026453),(504,14093884498194169995343),(512,14020097521898996146268),(514,8892267476372868399240),(517,140204511600799),(519,314473344264683517546634403869),(520,1008889887535661097),(530,15369691289),(533,1044961022396670100),(538,2089209),(541,1044945625811288209),(542,15101141149),(543,1302681),(549,11141374105),(551,9408924971010511978696),(552,1153054009651175600),(559,129757741654185),(563,17114833056),(577,10671562888),(590,16712081637),(594,1540347081171845207),(596,107598382910851808959569961),(602,13134604256868827963428),(604,1720513056432185462),(605,1720444884563222559),(607,140750106124441),(627,14020097521897922011165),(635,6936768493220676116621),(643,1062975420302393508),(648,35666890761360860283920409),(651,42540427899121530436320076342999105568),(660,1585329197751197713),(666,9371954918371362455710),(669,32038969451239472898392070),(672,1031445275041407124),(701,1720444884563238971),(730,114362699792529),(739,37783396443450690538561565),(745,1144046262788145329),(752,140203907653830),(756,1080989268317118505),(759,633901471333153050184327233708),(762,224854557212678),(765,3547445),(768,3547409),(771,57429843203460139597349006),(775,3547417),(776,14899929241),(777,3547421),(778,3383583),(782,136349642825769),(784,1769972931565568044),(786,1783483730447679532),(787,14942340130748496445506),(788,1819512527466643500),(799,17114833118),(803,3252549),(804,118209446723737),(809,1720413),(810,3481929),(812,15237560094622271291418),(813,14610298737421724516418),(814,15385134047211947704346),(815,15827855904980976943130),(821,3514711),(823,1117012568181407864),(831,3514721),(832,140199679328406),(835,3416421),(836,3449189),(847,3481969),(848,10738671766),(849,2040009),(851,15100805273),(868,314474553264290115619553673264),(869,1080989268317249641),(878,14094852773213029195798),(879,14765596829),(893,37783396443450693156044832),(896,115465034201918700707061847),(908,38388006990260990189674525),(936,309519165702428384634585186336),(940,309519165702428384634584989728),(946,12483698857),(972,14429708441),(975,11544027286),(1000,76171182117838041390874820),(1006,1585329197751697481),(1010,140749300826269),(1019,1720444885033467966),(1023,3383639),(1025,180875501813782),(1026,3416445),(1027,1715924790516776992),(1028,37783433390988083753353296),(1029,37783433390988083753353248),(1030,130857454428326),(1032,1802450),(1034,16846127252),(1037,140202162249881),(1038,3383679),(1041,14094508185),(1042,14430052533),(1043,3121521),(1045,119858781192347),(1050,572025880273813566),(1052,1148555358832550047),(1053,1116981226327769118),(1054,141295700902008),(1055,277332120402534598015944507438),(1056,9408555634605287456910),(1060,38387896309803697107075104),(1061,1153061709118578878),(1062,63145550647122476797166260155119534116),(1063,140198873915542),(1066,118211594494102),(1067,14094852773211485487126),(1069,9335183041156771029112),(1072,711654512695975969),(1073,990895282853224593),(1076,126035128867289459990429732),(1077,262470492037476332793191841836),(1078,11946606655),(1082,17114218646),(1083,9408857399971791863974),(1086,139102315061396),(1092,963858841211764822),(1093,3449209),(1095,1585320400047562769),(1098,9335178522162772713645),(1099,77380144857964061660651685),(1101,16980091054),(1108,87971467567240),(1110,3449161),(1111,31435650392705809278074888),(1113,1153061709319880926),(1114,118210252030105),(1118,76171182140357687318487176),(1119,309521886338924839761984585760),(1124,9335097462319832735945),(1126,1932106369059225673),(1130,140753662902429),(1132,12987016787981905764384),(1134,1720444885033214014),(1137,17114734769),(1139,8412471985919958523928),(1145,15369576612),(1146,1139547059999326328),(1147,16980517024),(1148,87421443293332),(1150,4482726996960209666830567738048560),(1152,77078319244940828348907692),(1153,34156213156237183216386080),(1156,900799097895395409),(1163,127558718603428),(1164,1693423287000694837),(1165,3579060207452397240342),(1166,7674566194725924225164),(1169,14020088513050473963612),(1170,14020088513050473570349),(1171,1585320401323008073),(1174,314473646569925403548160745513),(1176,9445818464106941358256),(1177,113260906135695),(1179,2040033),(1180,2535603290470878943056945564057636),(1181,99136086640974748803276808),(1184,2150128559605231334346751075393563),(1188,1761461),(1192,15369412786),(1194,140204511600855),(1197,88520954478620),(1199,11946680473),(1202,110511657296025),(1208,2040037),(1212,12618104421206980812825),(1215,1458351),(1219,12617949337),(1222,17114218662),(1226,9445872513900143747260),(1229,13872514559911377379401),(1231,2535603292889062655211326757535792),(1232,1044961022799282313),(1242,9372026932528314458153),(1243,15235268758),(1244,125908511432852),(1251,8855337954475728314409),(1254,1116994974048518160),(1256,38388006990260992203014176),(1261,14429888671),(1265,7674750854955969781905),(1269,14130485201232680140822),(1270,14020097521898996146236),(1271,127557309112456),(1275,1085493419445690537),(1290,140750106263727),(1291,31435650338658765123092488),(1297,111225787599528250737033264),(1301,2040049),(1302,1153060609606910125),(1304,279807093712985204193264795680),(1307,1720444885033468014),(1314,125908175888532),(1317,10738671752),(1318,13490192537),(1320,7674566192526900969608),(1327,1540298700445376534),(1330,66797837569716715063328828),(1331,15100747912),(1332,14765596825),(1337,2072825),(1339,99140034464899947490254856),(1343,36574359997423613681147936),(1344,87971199090833),(1350,4686035998005518393373),(1354,66800936591185455515697174),(1355,9445872502353861918877),(1356,720662262310944913),(1359,107599010140684363212816420),(1364,13023964332520402362460),(1369,139102650998985),(1370,1585329197751148561),(1381,1564844),(1385,1071984269093052582),(1387,2039977),(1390,10268885128),(1391,13490135190),(1392,14430052505),(1399,1144046262116794537),(1408,855787295105851537),(1409,1148549310981931207),(1410,37783322710517593846284320),(1414,77380587588826833874542796),(1416,2576145827362085644327847054663753),(1420,131405532577964),(1423,9150666049822886010953),(1427,8855464099249048592480),(1436,140749233709209),(1440,132506788495432),(1446,9445872460014408704024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570297 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec56b8949027d 0x24244e388fc80f7 0x4dc0638029070a 0x24cc09e891c81ef) (w 0xca419b86e512be 0xe7402d831f07f2 0xea41d681d70a9a 0x21a413a82c10cf2)) (q (w 0x93c1ef87191272 0x156c0a980f70e42 0x10d43d985730986 0x15840438a730f62) (w 0x1e8c38184350f66 0x2a0207bc5e90f4e 0x2c42085c083026a 0xf6c1ea862709da))) (q (q (w 0x15cc49688090c52 0x189209fc36b0ac2 0x12ec00e82790202 0x19dc34387ff103a) (w 0x1d2200ec5610cf2 0x2a520b0c713087e 0x1bcc1c2837b0236 0x1a8454080c70122)) (q (w 0x7620b4c561010e 0x19f400e869f098e 0x20f40b4810f0862 0x1f8c38981610ad6) (w 0xdac04085e90ac6 0x25c456b801700da 0x5e4035886a803b 0xf6c011851503aa)))) (q (q (q (w 0x1a7c25a81df04c2 0x1a1c4028869115a 0xdac33c867b0cfa 0x586261855b02a6) (w 0x5a61b5865514ed 0x4fc399810b1369 0x5e40b486c304c2 0x156c02b80230a2a)) (q (w 0x10a41ef83d30986 0x1cca02bc36b02c2 0xeb44928083027e 0x113413082c10a6e) (w 0x1a1c40284b5153e 0xf4c1ef80570d36 0x156c0a9836b0852 0x17a421a81610986))) (q (q (w 0x54c2ad801d0102 0x24dc036807b01ee 0x99202bc08512e2 0x15341d6897f001e) (w 0x43c37b88110116 0x10a421883d307be 0x740b0805706d6 0x54c07b80810bd2)) (q (w 0x1b403d80850ab6 0x23f200ec971126e 0x130c373838503ba 0x21c3df8a81018e) (w 0x1c142ad836b14e6 0x130c14540578f82 0x20453987be8103 0x4dc373872303ba))))) (q (q (q (q (w 0x10d43e08057027a 0x17a42ad801d0e0a 0x1ec04280f706d6 0x760368971126e) (w 0xea202bc12101a1 0x66404187ff094a 0x10c450b86770582 0x56c3a040818ac2)) (q (w 0x1c9c09b80810236 0x1c241b5802500ae 0x1bac09e804e80af 0x13e3db870900ae) (w 0x1f5c02784350fb1 0x3dc00e87b7002e 0x2b5c4b885e9010a 0x1a8c03d806d126e))) (q (q (w 0x7606c8ad7015e 0x155c34388051099 0xf4c1c2404f8986 0x31c0ee836f133e) (w 0x256c08580830dd2 0x15cc3d2876b0e4a 0x15e2b585cb0f9e 0x9d410e809100c9)) (q (w 0x1cc1d4854d11ba 0x1134160853f0412 0x1b042fd8689153e 0x27b433386cd0d8e) (w 0x158402b824f009e 0x52c26185cb0f9e 0xe242b587b5002e 0x1dac0a984790f8a)))) (q (q (q (w 0x1f0c054800b0ab6 0x2b5c03686a30f4a 0x5e00e893712e2 0x2c00b82250e0d) (w 0x24dc00e8ad70152 0x225c2f740179456 0x13e0dd8206803b 0x15e1ea8575012d)) (q (w 0x2a036c03113dd 0xdcc18a407b8112 0x104c459408186fa 0x200c03540858a02) (w 0xb1c02a406b85b2 0x226102805080ab 0x25e093809f1531 0x2a054c30b1619))) (q (q (w 0xf9405440c7930e 0x34605088f88153 0xea207bc41906b5 0x124c569410b8a8a) (w 0x4fe1ab81ce824f 0x6ba07cc08701f1 0x23c005414b8bb6 0x56e0fd800a811f)) (q (w 0x2a0b0c9db0015 0x8040554169904a 0x8610080208157 0x2a0b1c1630015) (w 0x8f414a400b92a2 0xa1c2e880c082f3 0x222435340c1880e 0x180403141a78f6a)))))) (q (q (q (q (q (w 0x51e0a3850680c7 0x6be1ef880709cd 0xf8c1cd81c10629 0xa420dbc29b07d6) (w 0x10342dc41bb8aa6 0x17240ae41bf8b06 0xc2c1c781c282bb 0x25c021823b061e)) (q (w 0xfe203fc13500fe 0x59c0408a690652 0x20c1e14097873a 0x25e01880970383) (w 0xc0446483490629 0xb3404b848d0a92 0x208c1ce81670062 0x160028a44812f))) (q (q (w 0xca41ba8315073a 0x127c166830105f6 0xe740088a4482cf 0x59c1c682e3062a) (w 0x15240dc416791e6 0x127c1668167074a 0x70e21e87ca82cf 0xe942a4848d0371)) (q (w 0x340a341b9859a 0xb45288069148a 0x2041a1810f059a 0xce402c8167068e) (w 0x47437887cb0372 0x70c39781110e8e 0x16d2006c0970e22 0x1644f180ad06a2)))) (q (q (q (w 0xda436f402d86ee 0x48c378810f005a 0x47c39781190e8e 0x3604b8711001a) (w 0xb63ff881d0db9 0x562002c5490009 0x5dc04b84a70706 0x129c1c14005800a)) (q (w 0xd1c040830500b3 0x1404b82cd0f96 0x57c21d406982b2 0xb3418283290726) (w 0x109c18f800502ce 0x37c1c184a700d2 0x117a040c159012e 0x59c1c184a7117a))) (q (q (w 0xfd40ac8005012e 0x532040c0810e5e 0x1fbc2ac880b0a72 0x10ac1c140ad85ae) (w 0x2b41ef872f0116 0x1f4422b82c90982 0x341668447091a 0x5643f78167000a)) (q (w 0x1a4040819f0f7a 0x164180400d812e 0xb340cf88f505c2 0x340ac8005012e) (w 0x1405587bc800b 0x25c388800d02b2 0x9ac09c8862800b 0x103c381400d87ee))))) (q (q (q (q (w 0x151438885410aaa 0x168c2d0870f0bae 0x1c0a02cc89b0622 0x420787051372) (w 0x29cc38840698aaa 0x32c38380690103 0x15c42ae810280d3 0x176c24e89950e22)) (q (w 0x1641e980690e1e 0x32c383889b022a 0x37415280f280b3 0x1bdc1fb83e9152e) (w 0x1c5413e827500b2 0x226c14286f9050e 0x2b2c27081630506 0xfb2034c08b00b3))) (q (q (w 0x16742d185430746 0x33c1de409789c2 0x67c18982c7073e 0x1c0c1cd8ab3059a) (w 0x1554000840f0e0a 0x175c2ed87110e1e 0x16403486f7012e 0xa1c38a8acb02c6)) (q (w 0xa0c44d82850df2 0xbf202cc0cb0e0e 0xef41a582cf02de 0x1bdc2078703073e) (w 0xfdc1f983e5058e 0x4382839b0e1e 0x154c00087050536 0x175c2ed871100d3)))) (q (q (q (w 0xa1c38a80cb0e0e 0x16438482850df2 0x1acc001814a812f 0x15742a9829100d2) (w 0x32c3838a730e22 0x142c03440038e12 0x32c3838715006e 0x1c545a680030102)) (q (w 0x25c38480cb0e0e 0x1be4565828700b2 0x11cc0594003850a 0x9d413e8765106a) (w 0xa1c38a80030e26 0xdc19180ae806f 0x15743fb86cf1116 0xa1c38a82750e22))) (q (q (w 0x15ac38480030e26 0x11cc0fe88e6806f 0x1c0c38985570aca 0x1c542b087110376) (w 0x1b3c44580170e12 0x166389871511ba 0x1c4c384847b1069 0x49c28c82fa80d3)) (q (w 0xb942f282190926 0x1c0c0db8855059e 0xe6c00b871100d2 0xdc15180590e0a) (w 0xa1c38a8acb04ea 0x121c41a40378006 0x59c4fb8703015e 0x16600b8711088e))))))) (q (q (q (q (q (q (w 0x5c02c8aef0705 0x9d401b81630e2a 0x1c4c1438acb0506 0x2c0c23640038006) (w 0x174303403788d6 0x16b202cc125020e 0x594057406993d6 0x25e0c580ae8103)) (q (w 0x56c063897f0139 0x1bc1a7805e813b 0x4f40c781ed04b6 0xcc42cd405f8052) (w 0x2b609b89648157 0x139c1ef88cd0d89 0x93c1ef82368167 0x33e0c380ae818f))) (q (q (w 0x113c47183490a49 0x12242e785e109ea 0x95c2a180c4824b 0x216c2cf40c58826) (w 0x136c516412791ea 0x5360008722828f 0xc1a0acc4ab015d 0x4d454c4163813a)) (q (w 0x59609c81e4826b 0xb7a0b3c5610465 0x5c12841778966 0x62e259883e830f) (w 0x2ba0cfc0430395 0x7ac05741b983d2 0x55e0ab80ae8377 0x2ba0e1c1e1015d)))) (q (q (q (w 0x7cc05741cb83e2 0x74624780ae839f 0x2ba0ebc495015d 0x78c05741d98936) (w 0xd601a80ae83b7 0x2ba01dc03b015d 0xac057402f805e 0x5b60b680ae8057)) (q (w 0x2ba0b8c171015d 0xcc057415f82be 0x60e0c180ae8067 0x2ba0c0c181015d) (w 0x61405741898312 0x5d60ba81f6815f 0x11b20c2c1cf0311 0x5c411041df82e2))) (q (q (w 0xab40b681c883c3 0x78e05282850442 0x33c10d81571595 0x79e0b8884e83cb) (w 0x6ee0dd81db0335 0x113423981710311 0x130c2ac853f0406 0x7a60b8898c83b7)) (q (w 0x24ea0f5c2e903bd 0x7b63d786f102aa 0x1c4a0f8c02f14cd 0x24401c41f38002) (w 0x20743ff81710226 0x157407286a90073 0x7ee0af818283ef 0x6020fec0a30331))))) (q (q (q (q (w 0xbc56e420182ae 0x2dc43a42038146 0x2de2a285470b06 0x744223815f122d) (w 0x76417280e0840f 0x2c9c0b8818481c3 0x6163e1847308fa 0x70c0cd81ff03c9)) (q (w 0x7640b881890372 0x6240ff81ba83cb 0x240b7420f8c92 0x8840b6819a82df) (w 0x5b6340828103fe 0x11cc0c2815f019d 0x5143e6855103ee 0x5c41d780170f96))) (q (q (w 0x89c04e4145805e 0x51600b87cb028a 0x6160b881d70311 0x802022c04500bd) (w 0x153403a81b9005e 0x17e0f481710a96 0x21dc23581d90639 0x65428185470a96)) (q (w 0x17c0f48171031e 0x1f2c113805f850e 0x5143e783af002e 0x53c0c0409d813a) (w 0x6262a3884a828b 0x63e14380a310ea 0xc5202ac08500a9 0x9c0a080c101f2)))) (q (q (q (w 0x102c4aa80a6804f 0x5c40f482210a8e 0x25a013c287004e 0x64a042c1ab035a) (w 0x32c38940a78342 0x3e60e58b008183 0x4ec15a81c30531 0x6cc195838e8327)) (q (w 0x1be023806f0416 0xa3c01781bb0309 0x75c0b8880d0436 0x5c401b419589ea) (w 0xc520d0c1e90a96 0x13d42e781bf018a 0x7a42a38954818b 0x1c3c24087028367))) (q (q (w 0x75c49880c48377 0x3160e785cf09ea 0xa1c0b888b500bd 0x111c0e88036837f) (w 0x4e4196403782e2 0x1562e4805483b3 0x6e40ab816f0301 0x5ec2a5850300ea)) (q (w 0x5c41cd828703d2 0x58a0b7c22700eb 0x5bc03a85a50456 0x7de115870282c7) (w 0x4543848aa90865 0x1be4005836b07be 0x2e40b0870f0dee 0x58c308815b0346)))))) (q (q (q (q (q (w 0x7dc03a822b02de 0x5bc03a81690c22 0x1d430884108017 0x36c03a400b8016) (w 0x1c4055400b8016 0x15f410983f30b92 0x104c20683150736 0x6fc38940718016)) (q (w 0x782038c22900e2 0x1c404040758146 0x218401a8a4a80e3 0x22422640ab821e) (w 0x14c433c8687100a 0x154453f84310a5e 0x1b5a044c4c306d6 0x1be4087811b0092))) (q (q (w 0x22c17887090112 0x103418a841706d2 0x6ec387800b0826 0xbac038828700ea) (w 0x1242e386f68093 0xa1c03a86f90376 0x1c4175800b082e 0x1240df87068093)) (q (w 0x314114800b0806 0xe6c03d832e8093 0x89c024808080e3 0xe6c047832e8093) (w 0x124209840d062a 0xcc07040498016 0x89c02481bf0e06 0x1c40b4870280eb)))) (q (q (q (w 0x104c206831500ea 0x8a4005c0490016 0x2e005822b0102 0x75c0b8802f041d) (w 0x1c605286f88093 0xab203ac0d300b1 0x151c44a407b826e 0x7540954081855a)) (q (w 0xfc4435408989de 0x28c038408f8976 0x66c0ff821c80e3 0x268405740b984fe) (w 0x111c0e2804102be 0x2852020c17103a2 0xcc0f240af8386 0x31609481e28067))) (q (q (w 0x5c40c280070305 0x9641e780f0800f 0x22c09c88630086 0xb0410b85c081c3) (w 0x174c0fd40f189d6 0x5c40ef846b05ce 0x2b2a095c1d1088e 0xd5209cc7e50372)) (q (w 0x4fc0c3415b8bc6 0xf1410f82210a96 0x7b405a82d70122 0x1ebc58f87e902aa) (w 0x7fc58c8470827f 0x55c565821b0a96 0x4fc0e5802b0302 0x1a0c33d860f115a))))) (q (q (q (q (w 0x10401987af11b2 0x15416382e702e2 0x47c3f480cd0736 0x1c4439787cb00f2) (w 0x1d443d740418536 0x93c10387d50066 0x1cbc08f80410fde 0x1fa43e58711019a)) (q (w 0xe6c045887c8083 0x6e40e180b880ab 0x102052c0c5014a 0x130c405405580aa) (w 0x1fc409585730faa 0x8143ac40b98fd2 0x1f5401987af0ea2 0x268406740c5819a))) (q (q (w 0x152c06281d102be 0x1fa406680b903d2 0x1d1c0b881190ab2 0x10402a87ef014a) (w 0x1a020c7cb0e22 0x104003c1d7039e 0x23419c40418c3a 0xe6c09585d11022)) (q (w 0x13b401f40558082 0xfe1b7850f09de 0x82c10489330289 0x72c01581db00ce) (w 0x1f7c01f86f10286 0x1a243d785590f3a 0xf4361869f0d82 0xc343a3811101da)))) (q (q (q (w 0x184c38880790bf6 0x1fa426182370d8e 0x10406587ef049e 0x6cc3f8403f819a) (w 0x1543ea8b1f007e 0xfe020872f0f5e 0xfc02083ef0535 0xfe02081b70c3a)) (q (w 0x73c0eb817102f9 0xfe30e8041007e 0xe6c05182bf045d 0xbc1444041807e) (w 0x201c06340558142 0x2ac10387d50986 0x1cbc01f80cd00aa 0x1f2c3f787af06d6))) (q (q (w 0xfa02ac0410fd2 0x4540d740678f32 0x2340338746811b 0x1f2c3d7836b0fde) (w 0x109401f40678e5e 0x21a433c842e8143 0x2843ea81530986 0x33440d8747022a)) (q (w 0x1fbc1b5872f007e 0x1fc43d784850f96 0x1fa4020805500ce 0xfa020c03f15c2) (w 0x10602080db03e2 0x71c05e80110301 0x460e7813d006a 0x24a02ac8f50295)))))))) (q (q (q (q (q (q (q (w 0xe12033c1f910da 0x1cc06880c30a6a 0x17ec40e80670412 0x1fc427386c70d76) (w 0x28c1cd82bf0f96 0x19e127803f0c22 0x1fbc03385cf031d 0x1f542ad815300aa)) (q (w 0x1cbc1cd8425057e 0x28c13880410092 0x5040ad4049807e 0x7f4020803f0092) (w 0x173c077403f807e 0x72c01581808083 0xfe00b803e8057 0x12609d81390325))) (q (q (w 0xe437886771569 0x17941ef872f02ca 0x1fa421380210fde 0xfc3de80eb0fe2) (w 0xe430440558e22 0x1cbc0aa8079016a 0x20ec09d8143012a 0xfc3de80eb021e)) (q (w 0x7aa033c7f10f96 0x5c40e2846b0a0a 0x602039c44703a2 0x3c00480f50552) (w 0x12404583ab002a 0x47405a40158e5e 0x53c01586f102aa 0x1b1c30785fb0412)))) (q (q (q (w 0x1fa403c824f13da 0x7e404880150ab2 0xa1410d805b0442 0x7b200ac0cb0fde) (w 0x13ac07c818705ae 0x1b4c46e8a3704ea 0x113422280650cd6 0x90c12782050e5e)) (q (w 0x1aec327868500a2 0x543a380950072 0xfc3de80eb0fbe 0x1fc42b985590e22) (w 0x1f5426187af163e 0x5c406587ef0fd2 0x1543e58067040e 0x54200ac71107a6))) (q (q (w 0xae2b983d507b6 0x1fba00ac61d0029 0x8601f87bd0042 0x5630e80330029) (w 0x1aec07580db0071 0x1b1433f87dd0f96 0x842b985590b1e 0x1ebc3f480150fe2)) (q (w 0x1ca024c03f0f7a 0x1563ea80518c3a 0x1a7c18d4067807e 0x1aec361881d068a) (w 0x19c23b84c31246 0x1ef407587df0f3a 0x1fc42b987e9002a 0x934123803f0f5e))))) (q (q (q (q (w 0x142033c0210092 0x12a400c4051807e 0xb0c07481b5078e 0x1a7c02887d5163e) (w 0x1b0c40e88ad0d12 0xd9c2c586bb0d82 0x3ac3ef80670992 0x1fa42ac80150f7a)) (q (w 0xfc3d787f10ae6 0x12412682470e22 0x187401940198042 0x1e7a00cc0190093) (w 0x2443a38077033a 0x25e446e8167046a 0x1ffc40e865901c6 0xe5c2b987df0d76))) (q (q (w 0x152028c03f0f7a 0x3ac38880510802 0x1fc401087e9002a 0x12401f87bd0032) (w 0x7a42a68272802b 0xf4c1ef872f0c3a 0x18740134019802a 0x8400c80518f96)) (q (w 0x48c50b4019802a 0xe9437881550582 0x6842a6847301f2 0x15614387af03d2) (w 0x140407a83330cdd 0x205441c85c10392 0x4a4125828d075a 0x1ffc344806480cf)))) (q (q (q (w 0x79a032c6bb0d82 0xed43a380910c3a 0x163c29785390a22 0x19e433b88050ffe) (w 0xfc3de836b0852 0x156400a87e90e22 0x14600a87af00a2 0x3e41b482ff03d9)) (q (w 0x68402a854b08e6 0xdac143817103d2 0x22b430e87e90f5e 0x1f2c1b584290cf6) (w 0xfc3d780150fd2 0x93c39782430e22 0x93c397801b00a2 0xda00ac01500a2))) (q (q (w 0x54010401b8c3a 0x1a00ac0490032 0x4a00ac0150c3a 0x20344bf40138252) (w 0x660e484f902e6 0x10c4010c0390ced 0x1fa41b587f101d6 0x6fc3d7803f0f7a)) (q (w 0x4bc0d24037802a 0x26dc15686f1030e 0x27c09682d104e2 0x3f2024c7af0fd2) (w 0x1243a384bb0722 0x13ac0b982751136 0xb408980e310ae 0x1f7c3ce87f101d6)))))) (q (q (q (q (q (w 0x1ffc3d787e90fde 0x17241764049903a 0x19f4456869f0092 0x10c416b86770cf6) (w 0x5413180371236 0xdac01f87bd0fde 0x1cba01bc7e90f5e 0x6ac4e6825f0242)) (q (w 0x6441348547055a 0x8841388173043a 0x1fbc00a809f050a 0x9ba028c037021e) (w 0x1cbc378826b07ee 0x1443a381150236 0xde3f78015006e 0x54028c03b03c9))) (q (q (w 0x197203bc03700ab 0x169c4358941072e 0x207425d805304f2 0x144c33b85610c2a) (w 0x19f426384c50d3e 0x10bc518833b0cf2 0x77453483d311ea 0x4f439786f106e2)) (q (w 0x292c3a3810f026e 0x11e43ef879d0906 0x1ef401880050faa 0x5401f87ef0fd2) (w 0x2a4096841c80a7 0x20f4233863f06fe 0x1403b80530fe2 0x1fbc2138015006e)))) (q (q (q (w 0xa5c3f84037807e 0x1e6098867680ef 0x35c3a386f1111e 0x543ce87af07a2) (w 0x22e01f87bd0a16 0x29a447a83750605 0xc4049c2eb1682 0xdc03b80150116)) (q (w 0x1944f640378fde 0x15843ef82070faa 0x1fa43d7803f0f7a 0x1ffc52f858e80cb) (w 0x1f7433c8677100a 0x1fc40df801480ef 0x201a032c03700ca 0x1bc41ef80c706e2))) (q (q (w 0x43c09b813d0e5e 0x1f542618a4b002a 0xec045c015000a 0x5401b87e900ca) (w 0xd04493818a80cb 0x19fc1d980e302ce 0x1b143ff881d005a 0x1e741ef84e70d76)) (q (w 0x1ef43f880eb0f5e 0x20c05f4095807e 0x28e04a872f0143 0x4b428581cf0642) (w 0x29600a802f002a 0x13d4092801d012d 0xbc2e781cf03ae 0x142c2c38015012a))))) (q (q (q (q (w 0x73c0c2401d807e 0x1060e78040812f 0x207401681670315 0x22fc131867707b6) (w 0xdb408d888f00ae 0xd404b40a98ae6 0x1043f880a90de2 0x2943a3801d0e5e)) (q (w 0xfc3de879d0f5e 0x762858559002a 0x1cbc046835d13dd 0x1fc40ac80150076) (w 0xec24187470382 0xaaa020c015003a 0x21428f4097960a 0x173c0e784f51202))) (q (q (w 0x540ac803b000a 0x161c032801d0082 0x209c0114005806e 0x2ce40e4401d924a) (w 0x20740474023897e 0x1b2429484ef0cee 0x5943a381d30de2 0xf6c09b80230fca)) (q (w 0x1dc02b801d0e5e 0x3ac2f285730166 0x543ef879d0fe2 0xfc3de85590b0e) (w 0x1ebc242836b084e 0x4b4050401d8fd2 0x20c0334023802a 0xbdc160810a8077)))) (q (q (q (w 0x15c42c786c1115a 0xf4c1b485010b82 0x12141b580830076 0x7c14687e90f5e) (w 0x1dc08b8428803f 0x156400f403b86d6 0x13200fc01d002a 0x106404f827104ce)) (q (w 0x1cbc0418023003e 0x4b401d83d307be 0xfc3de8559002a 0x1400e87e90f5e) (w 0x3c4481401f806e 0x940ee811b142e 0xdac143807f0de2 0x1cbc00a8083090a))) (q (q (w 0x109c01d83d307be 0x1ef42ac87e90f5e 0x7600e8747007e 0x1a7c3238a2302d5) (w 0x1ac50b867d0cb6 0x940ee811b0a52 0x1e7400e80e10de2 0xdac02b84850fbe)) (q (w 0xf7c39783db07a6 0x1fa43d787470076 0xe1401f87bd0ab2 0x1ebc00f803b07a6) (w 0x1401b8559002a 0x1601f87bd0fd2 0x22a00ec1990e5d 0x543f480050062))))))) (q (q (q (q (q (q (w 0x28c00a4005806e 0xf7c0908096803f 0xde40fa872f0de2 0x156400f85cf0642) (w 0x1ef400a812d0a16 0x146c00c401f807e 0x10c0cf840501ea 0x4dc04188d503ea)) (q (w 0x254054872f0de2 0x156400a879d0fe2 0x7c3a387af0a16 0x25a00cc03f0f7a) (w 0x3bc39783df022a 0x5400c85cf11c6 0x1ef400f87470ab2 0x5cc0094019807e))) (q (q (w 0x16406981ef0027 0x27c1428221026a 0x142c00a80950e5e 0x7c4718320803f) (w 0x299407a401f802a 0x2a401486f08047 0x156400a879d0fe2 0xee01f87bd0f5e)) (q (w 0x4242dd80ef016d 0x173c27a88e3050e 0x5400f87470076 0x64213850b0b0e) (w 0x7e056872e8033 0x1b2018c0310905 0xc43a3808d06ba 0x1fc45a0801f002a)))) (q (q (q (w 0xc600a801905d6 0xbac0188b4100f9 0x1601b80050032 0x1fbc048815d02d9) (w 0x1cbc0d6806e8033 0x4542d0802f0de2 0x151c1e9810f0236 0x6e43ee84310e8e)) (q (w 0x19dc142821f04d2 0xe40b881e104e2 0x1ebc04887e906d6 0x3ac3f887ef084e) (w 0xfc3de80150032 0x1bc4010888e8063 0x176c1e887470022 0x643f880eb0062))) (q (q (w 0x5400280910fde 0x4601f87bd0f5e 0x9d43ea84c30265 0x78403987f101d6) (w 0x1ef400a87e9037e 0x61200cc559007e 0x64010c1cf005e 0x5400280910022)) (q (w 0x540488ade8023 0x4600280110033 0x13242fa82550761 0x20410e40318a72) (w 0x9c4134812d050a 0x223c02286f0806f 0x1d1c3d780150077 0x12ec044853a8083))))) (q (q (q (q (w 0x19dc33e881d0d3e 0x1d1c04c809b0082 0x543ef879d006e 0x1fc4138819d01d6) (w 0x1ebc3f4803f0f7a 0x20ac08340378122 0x1060968285043a 0x26404d84bb0a75)) (q (w 0x1a7c04480410e8e 0x1f7433b867d103a 0xf4c47a83e507ee 0x3ac138819d006e) (w 0x2443ef879d0fe2 0xfc3d787e90f7a 0x5741384043802a 0x1404887ef0086))) (q (q (w 0x6a401140118022 0x5e413387e504ea 0x1cbc13881370106 0x543f885e50166) (w 0x1fa401f87bd084e 0x8e2ac85870f5e 0x20c05e80090755 0xf4c1ef872f026e)) (q (w 0x20aa021c8750a9a 0x210408683cb06d2 0xa4004805d0756 0x4b407b8087017a) (w 0x15342a38287077e 0x14bc018400990ea 0x20143ff858f046e 0x15c3ee86790cee)))) (q (q (q (w 0x1f7c3ce80990136 0xc63d787e906d6 0x10c01880090e8d 0x1ef400885590046) (w 0x140488015007e 0x12e40a382708013 0x1bc44478677103a 0x176c1e880d70e8e)) (q (w 0x463f880eb0fde 0xa1407f80130441 0xf7c00e40138106 0x2443d780090022) (w 0xfc3de8015000a 0x67411a8620803b 0x9c41cb865f0d1e 0x9041b2818b0772))) (q (q (w 0x237451b81670852 0x1aec362881d0cfe 0x15642b9801d0b1e 0x1e743f880eb0022) (w 0x1ebc04880150fbe 0x24285803f0f7a 0xa1c0c4401d800a 0x2400e85cf10ea)) (q (w 0x12004c0050122 0xaa002c0090032 0xd1433b40098b12 0xf741eb84310c4e) (w 0x761b580e7048a 0x81c00782170361 0xc3c0ec402381ea 0x8fc0cd80dd039a)))))) (q (q (q (q (q (w 0xd40e580f9008e 0x8e04180228057 0xc62f281390561 0x43c073872f0046) (w 0x19dc3ee843107a6 0x90c3f4836b0072 0x1fc407584270f5e 0x136c28b40238f7a)) (q (w 0x43c13a8acb0622 0x176c47b82af015e 0xea01ac1cf0fde 0x23743a386d30cfe) (w 0x1ec13a82851596 0x73c01a824f0e5e 0x1412180150046 0x1ef43f880eb0f5e))) (q (q (w 0x13bc0164023807e 0x10c43978677003a 0x1f7c3ce810f026e 0xfc3de8005002a) (w 0x19da01ac7af06d6 0x7421884ef005a 0x5d200ec36b01ce 0xeac156854d12fe)) (q (w 0x9bc025800f1596 0x74397808301ea 0x1e741e98037006a 0x1412180150fbe) (w 0x1ebc3f887e90046 0x3e01f87bd0fde 0x1ffc1d982d70091 0x1040808746803b)))) (q (q (q (w 0x24401b88f507ca 0x18940c680df003a 0x1a7c2bd8089014e 0x1ffc40e8345115a) (w 0x1f7433b867b0cfa 0x543ef87ef001e 0x12141b580eb000a 0xfc3de87e90046)) (q (w 0x40a007c7af0fe2 0x46c13a83610012 0x1bc43a382b1004a 0x1cbc0b284bf026e) (w 0x93c123824d0bca 0x121400785870ae6 0x543ef879d0fd2 0x109c3d780050486))) (q (q (w 0xfc3de87f101d6 0x1e415e40098046 0x24409b86f10e5e 0x1fbc00888f701ae) (w 0x142c3f887af0f3a 0x4604f8012801f 0x1a2009c1f509ed 0x237200ec2630162)) (q (w 0x180440e806101f6 0x223c3418677003a 0x1bc4012836d0236 0xf400887470026) (w 0x20c07980f50192 0x1e741e983d507b6 0x4dc2b987af0fbe 0x98c0278068803b))))) (q (q (q (q (w 0x180407d8060805b 0x2124341802d13a2 0x941b6811b111e 0x32401e80130de2) (w 0x1d1c04180f301ea 0x15cc28587af0022 0x93c397801d026e 0x240078247049a)) (q (w 0x90c3f880eb0046 0xfc3de8015000a 0x7d403a81ee8023 0xa1404f8221055a) (w 0x13c4e8402d826e 0xd62b9811b1092 0x7d400980290419 0xda419d80350de2))) (q (q (w 0x74008802d0e8e 0x91c126872f026e 0x24285800f049e 0x543f880eb0046) (w 0xfc3de80050486 0x1fbc41e82a68013 0x242d280050486 0x2402f8014801f)) (q (w 0xda41d54011807e 0x153416080f70106 0x10c43a88af0a8e 0x1fa41b58137013e) (w 0x18a009c2870f5e 0x240c3418177037a 0x1d1c08d8529032e 0x1ef42d280250026)))) (q (q (q (w 0x1fa43d7848506d6 0x4c0bf86f08027 0xfc008832703a6 0x93412380090486) (w 0x3c127872f026e 0x2352008c015000a 0x1cbc09b80110b9e 0x54004800f049e)) (q (w 0x3e02a8009800a 0x1fc4004801900a5 0xdfc093400f801e 0x90c3f7800f0b92) (w 0x7a007c009000a 0x1400a800f049e 0x2ec4db400f8012 0x114404980d50542))) (q (q (w 0x14121812711ee 0x1fbc00785db0012 0x2934004400f802a 0x3c127872f026e) (w 0x1f2a002c015000a 0x36c00a800503e2 0x1600b80050f96 0x12004c12b00e5)) (q (w 0x342f2400f8452 0x103c36b86f702ca 0x1c0438280710a52 0x15542b1800303c2) (w 0x20743ff87070e1e 0x2464359867f0d52 0x1438a82eb0376 0x14113800f02e2))))))))) (q (q (q (q (w 0x460a68730801b 0x13ac0c383bb02f5 0x1c242a584c30a1e 0xc0b881e903c2) (w 0x1c3c1b585630036 0x1ac434f81f30e0e 0x34005870501ca 0x1417581bb0aaa)) (q (w 0x2e0028227001e 0x16c38486530801 0x1c3c00181710012 0xbac40285a50182) (w 0x3042ae899b0d56 0x3c38780050016 0xc01387148007 0x14113800f0016))) (q (q (w 0xe0028227000e 0x3c00180330e05 0x69c001c005044e 0xc01788a8800f) (w 0x3610180028017 0x7c404e4007800e 0x33a003c0070006 0x5c40ca8149005e)) (q (w 0xc2007c1d70006 0x158c09b800f00be 0x1c1d78003084e 0x1cca009c0050002) (w 0xebc02f401580be 0x17943f240178006 0x4c0e481c3002e 0x109c2b18137001e)))) (q (q (q (w 0x140008003000e 0x41415d86fa8027 0x3c02f81710896 0x4c00a83df049e) (w 0x1400383af0006 0x1fca007c00300a2 0xebc000800f00be 0x1f02000c003000a)) (q (w 0xc00081bf001a 0x3601080028003 0x2435486cb0ac9 0x16942aa800d0072) (w 0x14400080050aba 0x4dc00540098006 0x112c39f8a8d0e46 0x24000800702e2))) (q (q (w 0x2e00182030006 0x1b9c07a802b01e5 0x46c04183f704d6 0x103c53f8011021e) (w 0x112c39f800d0f76 0x15543d187bf02e2 0x42ae8007084e 0x2c0018009000a)) (w 0xc02880030406 0x6c8005044e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570297 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1288,Z2413,Z3399⟩,⟨Z497,(R u96 Z1583 96),Z2664,Z3763⟩,⟨Z751,(R Z1868 u108 108),(R u115 Z2849 115),Z3926⟩,⟨(R Z1036 u92 92),Z2050,(R u121 Z3138 121),Z4041⟩⟩,⟨⟨Z158,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2432,Z3517⟩,⟨Z545,(R u96 Z1640 96),Z2686,Z3830⟩,⟨Z792,(R u37 Z1912 37),Z2908,Z3949⟩,⟨(R u21 Z1078 21),(R u106 Z2148 106),(R Z3209 u122 122),Z4101⟩⟩,⟨⟨Z262,Z1496,(R Z2486 u108 108),Z3608⟩,⟨(R (R Z614 u92 92) u108 108),Z1712,Z2753,Z3876⟩,⟨(R u96 Z822 96),(R u37 Z1970 37),(R u57 Z2929 57),Z3973⟩,⟨(R u85 Z1157 85),(R (R Z2220 u108 108) u123 123),(R Z3263 u123 123),Z4132⟩⟩,⟨⟨Z375,(R u96 Z1537 96),(R u115 Z2626 115),Z3672⟩,⟨Z674,Z1796,Z2797,Z3901⟩,⟨(R u66 Z926 66),Z2017,(R u57 Z3011 57),Z4015⟩,⟨(R u96 Z1213 96),Z2349,(R u96 Z3309 96),Z4157⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1313,Z2417,Z3432⟩,⟨(R u106 Z501 106),(R u96 Z1587 96),(R u115 Z2674 115),Z3778⟩,⟨Z773,(R u101 Z1889 101),Z2856,Z3932⟩,⟨(R Z1040 u92 92),Z2055,Z3178,Z4046⟩⟩,⟨⟨(R u66 Z178 66),(R u28 Z1410 28),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3524⟩,⟨Z565,(R u96 Z1647 96),Z2691,Z3858⟩,⟨(R u96 Z806 96),(R u101 Z1933 101),(R u57 Z2914 57),Z3955⟩,⟨(R u85 Z1105 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3232 u47 47) u64 64),Z4108⟩⟩,⟨⟨Z288,Z1510,Z2541,Z3635⟩,⟨Z618,Z1750,Z2767,Z3880⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),(R u121 Z2942 121),Z3979⟩,⟨(R u85 Z1167 85),(R Z2299 u47 47),(R u96 Z3294 96),Z4137⟩⟩,⟨⟨Z401,(R u96 Z1541 96),(R (R u115 Z2641 115) u123 123),Z3719⟩,⟨Z694,(R (R Z1813 u67 67) u97 97),Z2804,Z3909⟩,⟨Z936,Z2025,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4024⟩,⟨(R u96 Z1219 96),Z2365,Z3318,Z4162⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z1337 u92 92) u122 122),Z2424,Z3454⟩,⟨Z512,Z1595,(R u115 Z2678 115),Z3821⟩,⟨Z778,(R u101 Z1896 101),(R Z2881 u64 64),Z3937⟩,⟨(R u85 Z1062 85),Z2060,(R Z3182 u64 64),Z4079⟩⟩,⟨⟨(R u66 Z182 66),Z1447,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3551⟩,⟨(R u28 Z577 28),(R u96 (R Z1655 u92 92) 96),(R u37 (R u21 Z2710 21) 37),Z3862⟩,⟨(R u96 Z811 96),(R u101 Z1937 101),(R u57 Z2920 57),Z3959⟩,⟨(R u85 Z1112 85),(R (R Z2191 u44 44) u47 47),(R (R Z3236 u47 47) u64 64),Z4112⟩⟩,⟨⟨Z308,Z1520,Z2567,Z3653⟩,⟨Z625,(R u66 Z1754 66),Z2771,Z3884⟩,⟨Z896,(R u101 Z1995 101),(R u57 Z2947 57),Z3993⟩,⟨Z1180,Z2325,(R u96 Z3300 96),Z4143⟩⟩,⟨⟨(R u1 Z408 1),Z1546,(R (R u115 Z2646 115) u123 123),Z3737⟩,⟨Z719,(R Z1839 u44 44),(R Z2829 u51 51),Z3915⟩,⟨(R u115 (R u91 Z971 91) 115),Z2031,Z3105,Z4029⟩,⟨(R u96 Z1225 96),Z2369,Z3323,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z1384 91),Z2428,Z3505⟩,⟨Z525,Z1599,(R u115 Z2682 115),Z3826⟩,⟨Z784,(R u37 Z1906 37),Z2893,Z3941⟩,⟨(R u85 Z1073 85),(R u57 Z2080 57),Z3204,Z4092⟩⟩,⟨⟨Z186,(R u85 Z1478 85),Z2475,Z3582⟩,⟨Z593,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨(R u96 Z817 96),(R u101 Z1941 101),(R u57 Z2924 57),Z3964⟩,⟨(R u21 Z1141 21),(R (R Z2195 u44 44) u47 47),(R Z3258 u123 123),Z4128⟩⟩,⟨⟨Z335,(R u96 Z1529 96),(R Z2589 u122 122),Z3663⟩,⟨(R (R Z666 u69 69) u73 73),Z1770,Z2793,Z3896⟩,⟨Z922,(R u101 Z1999 101),(R u57 Z2953 57),Z4006⟩,⟨Z1195,Z2339,Z3304,Z4147⟩⟩,⟨⟨Z471,Z1573,Z2660,Z3759⟩,⟨Z730,Z1851,(R u115 Z2839 115),Z3919⟩,⟨(R u28 Z1006 28),Z2045,(R u57 Z3117 57),Z4033⟩,⟨Z1235,Z2379,Z3331,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u28 Z1290 28),Z2414,Z3412⟩,⟨(R u106 Z498 106),(R u96 (R u91 Z1584 91) 96),Z2665,Z3764⟩,⟨Z757,(R Z1869 u108 108),(R u115 Z2850 115),Z3928⟩,⟨(R Z1037 u92 92),Z2051,(R u121 Z3143 121),Z4042⟩⟩,⟨⟨Z159,(R (R u91 Z1393 91) u123 123),Z2433,Z3519⟩,⟨(R u91 Z548 91),(R u96 Z1641 96),Z2687,Z3833⟩,⟨Z795,(R u37 Z1913 37),Z2909,Z3951⟩,⟨(R u21 Z1085 21),(R u106 Z2161 106),(R Z3210 u122 122),Z4104⟩⟩,⟨⟨(R u66 Z284 66),Z1500,(R Z2487 u108 108),Z3611⟩,⟨(R (R Z615 u92 92) u108 108),Z1724,Z2764,Z3877⟩,⟨(R u96 Z823 96),(R u37 Z1971 37),(R u121 Z2939 121),Z3976⟩,⟨(R u85 Z1158 85),(R (R Z2221 u108 108) u123 123),Z3291,Z4133⟩⟩,⟨⟨Z378,(R u96 Z1538 96),(R u115 Z2627 115),Z3680⟩,⟨Z676,(R u115 Z1797 115),Z2798,Z3904⟩,⟨Z927,Z2019,Z3052,Z4017⟩,⟨Z1215,(R u106 Z2356 106),(R u96 Z3310 96),Z4158⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1319,Z2418,Z3433⟩,⟨(R u106 (R u66 Z503 66) 106),(R u96 Z1588 96),(R u115 Z2675 115),Z3780⟩,⟨Z774,(R u101 Z1891 101),Z2859,Z3934⟩,⟨(R Z1041 u92 92),Z2056,(R Z3179 u64 64),Z4047⟩⟩,⟨⟨(R u66 Z179 66),(R u28 Z1414 28),(R (R Z2457 u44 44) u47 47),Z3525⟩,⟨(R u28 Z568 28),(R u96 Z1648 96),Z2692,Z3859⟩,⟨Z808,(R u101 Z1934 101),(R u57 Z2915 57),Z3956⟩,⟨(R u85 Z1106 85),(R (R u106 Z2168 106) u122 122),(R Z3233 u64 64),Z4109⟩⟩,⟨⟨(R u66 Z290 66),Z1517,Z2562,Z3645⟩,⟨Z619,(R u66 Z1751 66),Z2768,Z3881⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1986 101),(R u121 Z2943 121),Z3980⟩,⟨(R u85 Z1168 85),(R u101 Z2304 101),(R u96 Z3297 96),Z4138⟩⟩,⟨⟨Z403,(R u96 Z1542 96),(R (R u115 Z2642 115) u123 123),Z3722⟩,⟨Z695,Z1818,Z2806,Z3910⟩,⟨(R (R Z962 u27 27) u51 51),Z2028,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4025⟩,⟨Z1221,(R u106 Z2366 106),Z3319,Z4163⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z1338 u92 92) u122 122),Z2425,Z3458⟩,⟨Z516,(R u91 Z1596 91),(R u115 Z2679 115),Z3823⟩,⟨Z779,(R u101 Z1901 101),(R Z2884 u64 64),Z3938⟩,⟨(R u85 Z1064 85),Z2061,Z3183,Z4083⟩⟩,⟨⟨(R u66 Z183 66),(R u21 Z1449 21),(R (R Z2461 u44 44) u64 64),Z3564⟩,⟨(R u28 Z579 28),(R u96 Z1656 96),(R u37 (R u21 Z2716 21) 37),Z3863⟩,⟨(R u96 Z813 96),(R u101 Z1938 101),(R u57 Z2921 57),Z3960⟩,⟨Z1128,(R (R Z2192 u44 44) u47 47),(R Z3237 u47 47),Z4113⟩⟩,⟨⟨Z309,(R Z1521 u32 32),Z2579,Z3654⟩,⟨Z647,(R u106 (R u66 Z1756 66) 106),Z2790,Z3885⟩,⟨Z898,(R u101 Z1996 101),(R u57 Z2948 57),Z3997⟩,⟨Z1182,Z2329,Z3301,Z4144⟩⟩,⟨⟨Z459,Z1551,Z2647,Z3739⟩,⟨Z720,(R Z1842 u44 44),(R Z2832 u51 51),Z3916⟩,⟨(R u115 (R u91 Z980 91) 115),Z2042,(R u57 Z3106 57),Z4030⟩,⟨(R u96 Z1226 96),(R u106 Z2372 106),Z3325,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2429,Z3508⟩,⟨Z530,(R u96 Z1634 96),(R u115 Z2683 115),Z3827⟩,⟨Z786,(R u37 Z1907 37),Z2902,Z3943⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 (R u106 Z2093 106) 121),(R Z3205 u122 122),Z4095⟩⟩,⟨⟨Z187,(R u85 Z1481 85),Z2476,Z3587⟩,⟨Z596,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨(R u96 Z819 96),Z1958,(R u57 Z2925 57),Z3967⟩,⟨(R u21 Z1144 21),Z2214,(R Z3259 u123 123),Z4129⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u96 Z1530 96),(R Z2591 u122 122),Z3665⟩,⟨(R (R Z669 u69 69) u73 73),Z1774,Z2794,Z3897⟩,⟨(R u66 Z923 66),(R u101 Z2000 101),(R u57 Z2955 57),Z4009⟩,⟨Z1198,Z2343,(R u96 Z3305 96),Z4154⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R (R Z1574 u27 27) u32 32),Z2661,Z3760⟩,⟨Z741,(R Z1865 u108 108),Z2840,Z3920⟩,⟨Z1012,Z2046,(R u57 Z3118 57),Z4036⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2409,Z3339,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u28 Z1299 28),Z2415,Z3417⟩,⟨(R u66 Z499 66),(R u96 (R u91 Z1585 91) 96),Z2666,Z3775⟩,⟨Z762,(R Z1870 u108 108),(R u115 Z2851 115),Z3930⟩,⟨Z1038,Z2052,(R u121 Z3144 121),Z4044⟩⟩,⟨⟨Z160,(R u28 Z1408 28),Z2434,Z3521⟩,⟨(R u91 Z557 91),(R u96 Z1642 96),Z2688,Z3835⟩,⟨Z804,Z1931,Z2910,Z3952⟩,⟨(R u85 Z1103 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3211,Z4105⟩⟩,⟨⟨(R u66 Z285 66),Z1506,Z2488,Z3613⟩,⟨(R (R Z616 u92 92) u108 108),(R (R Z1737 u2 2) u42 42),Z2765,Z3878⟩,⟨Z825,(R u37 Z1974 37),(R u121 Z2940 121),Z3977⟩,⟨(R u85 Z1159 85),(R Z2222 u123 123),Z3292,Z4135⟩⟩,⟨⟨Z397,(R u96 Z1539 96),(R u115 Z2630 115),Z3716⟩,⟨Z684,(R u115 Z1799 115),Z2802,Z3906⟩,⟨(R u66 Z928 66),Z2022,(R (R Z3073 u44 44) u64 64),Z4020⟩,⟨(R u96 Z1216 96),(R u106 Z2361 106),Z3311,Z4159⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1331,Z2420,Z3436⟩,⟨(R u106 Z504 106),(R u96 Z1589 96),(R u115 Z2676 115),Z3783⟩,⟨Z775,(R u101 Z1892 101),Z2862,Z3935⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2057,(R Z3180 u64 64),Z4048⟩⟩,⟨⟨(R u66 Z180 66),(R (R u28 (R Z1415 u27 27) 28) u32 32),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3545⟩,⟨(R u28 Z571 28),(R u96 (R Z1653 u92 92) 96),Z2699,Z3860⟩,⟨(R u96 Z809 96),(R u101 Z1935 101),(R u57 Z2917 57),Z3957⟩,⟨(R u85 Z1109 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3234 u47 47) u64 64),Z4110⟩⟩,⟨⟨Z293,Z1518,Z2563,Z3651⟩,⟨Z621,(R u106 Z1752 106),Z2769,Z3882⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1987 101),(R u121 Z2944 121),Z3981⟩,⟨(R u85 Z1169 85),(R u101 Z2310 101),Z3298,Z4139⟩⟩,⟨⟨Z404,Z1544,(R (R u115 Z2644 115) u123 123),Z3733⟩,⟨Z697,Z1822,Z2814,Z3913⟩,⟨(R u91 Z967 91),Z2029,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4026⟩,⟨(R u96 Z1222 96),(R u106 Z2367 106),Z3321,Z4164⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z1339 u122 122),Z2426,Z3460⟩,⟨Z519,(R u91 Z1597 91),(R u115 Z2680 115),Z3824⟩,⟨Z781,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2885 u64 64),Z3939⟩,⟨(R u85 Z1066 85),Z2064,(R Z3184 u64 64),Z4085⟩⟩,⟨⟨Z184,(R u21 Z1461 21),Z2463,Z3568⟩,⟨(R Z587 u44 44),(R u96 (R Z1657 u92 92) 96),(R u37 (R u21 Z2719 21) 37),Z3864⟩,⟨Z814,(R u101 Z1939 101),(R u57 Z2922 57),Z3961⟩,⟨(R u21 Z1131 21),(R (R Z2193 u44 44) u47 47),Z3247,Z4124⟩⟩,⟨⟨(R Z326 u5 5),(R Z1524 u32 32),Z2586,Z3656⟩,⟨Z648,(R u106 (R u66 Z1758 66) 106),Z2791,Z3886⟩,⟨Z920,(R u101 Z1997 101),(R u57 Z2950 57),Z3999⟩,⟨Z1189,Z2332,Z3302,Z4145⟩⟩,⟨⟨Z460,Z1553,Z2658,Z3756⟩,⟨Z723,(R Z1843 u44 44),(R u115 Z2837 115),Z3917⟩,⟨Z989,Z2043,(R u57 Z3111 57),Z4031⟩,⟨(R u96 Z1228 96),(R u106 Z2373 106),Z3327,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u91 Z1390 91) u92 92) u123 123),Z2430,Z3510⟩,⟨(R Z533 u27 27),(R u96 Z1635 96),Z2684,Z3828⟩,⟨Z788,(R u37 Z1910 37),Z2906,Z3944⟩,⟨Z1076,(R u121 (R u106 Z2096 106) 121),(R Z3206 u122 122),Z4097⟩⟩,⟨⟨Z247,(R u85 Z1482 85),(R Z2482 u108 108),Z3598⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨(R u96 Z820 96),(R u37 Z1961 37),(R u57 Z2926 57),Z3969⟩,⟨(R u21 Z1145 21),(R (R Z2217 u108 108) u123 123),(R Z3260 u123 123),Z4130⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1533,(R Z2592 u122 122),Z3668⟩,⟨(R (R Z670 u69 69) u73 73),Z1783,Z2795,Z3898⟩,⟨Z924,Z2011,(R u57 Z3000 57),Z4011⟩,⟨Z1201,Z2344,(R u96 Z3306 96),Z4155⟩⟩,⟨⟨(R (R Z484 u2 2) u42 42),(R u96 (R u91 Z1580 91) 96),Z2662,Z3761⟩,⟨(R Z747 u47 47),(R Z1866 u108 108),Z2841,Z3922⟩,⟨Z1016,Z2048,(R u121 Z3132 121),Z4038⟩,⟨(R u121 Z1268 121),Z2411,Z3341,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u28 Z1302 28),Z2416,Z3424⟩,⟨(R u106 (R u66 Z500 66) 106),(R u96 (R u91 Z1586 91) 96),Z2667,Z3776⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),Z2852,Z3931⟩,⟨(R Z1039 u92 92),Z2054,Z3158,Z4045⟩⟩,⟨⟨Z161,(R u28 Z1409 28),Z2435,Z3522⟩,⟨(R (R Z560 u67 67) u73 73),(R u96 Z1646 96),Z2689,Z3854⟩,⟨Z805,(R u101 Z1932 101),Z2911,Z3953⟩,⟨(R u85 Z1104 85),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3226,Z4106⟩⟩,⟨⟨Z287,Z1507,(R u121 (R u115 Z2516 115) 121),Z3620⟩,⟨(R (R Z617 u92 92) u108 108),(R u106 Z1749 106),Z2766,Z3879⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1983 u47 47),(R u121 Z2941 121),Z3978⟩,⟨(R u85 Z1166 85),(R u37 Z2281 37),Z3293,Z4136⟩⟩,⟨⟨Z400,(R u96 Z1540 96),(R u115 Z2639 115),Z3718⟩,⟨Z687,(R u115 Z1808 115),Z2803,Z3908⟩,⟨(R u66 Z929 66),Z2023,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4022⟩,⟨(R u96 Z1217 96),(R u106 Z2362 106),Z3317,Z4161⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z1336 u92 92) u122 122),Z2421,Z3439⟩,⟨(R u106 (R u66 Z505 66) 106),(R u91 Z1592 91),(R u115 Z2677 115),Z3820⟩,⟨Z777,(R u101 Z1895 101),(R Z2880 u64 64),Z3936⟩,⟨(R u85 Z1060 85),Z2058,(R Z3181 u64 64),Z4049⟩⟩,⟨⟨(R u66 Z181 66),(R (R u28 (R Z1416 u27 27) 28) u32 32),(R (R Z2459 u47 47) u64 64),Z3546⟩,⟨(R u28 Z573 28),(R u96 (R Z1654 u92 92) 96),Z2700,Z3861⟩,⟨Z810,(R u101 Z1936 101),(R u57 Z2919 57),Z3958⟩,⟨(R u85 Z1111 85),Z2170,(R (R Z3235 u47 47) u64 64),Z4111⟩⟩,⟨⟨Z305,Z1519,Z2565,Z3652⟩,⟨Z622,(R u106 (R u66 Z1753 66) 106),Z2770,Z3883⟩,⟨Z883,(R u101 Z1988 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩,⟨(R u85 Z1170 85),(R u101 Z2317 101),(R u96 Z3299 96),Z4140⟩⟩,⟨⟨Z405,Z1545,(R (R u115 Z2645 115) u123 123),Z3735⟩,⟨Z710,Z1824,Z2815,Z3914⟩,⟨(R u115 Z969 115),Z2030,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4028⟩,⟨(R u96 Z1223 96),(R u106 Z2368 106),Z3322,Z4165⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R (R Z1340 u92 92) u122 122),Z2427,Z3467⟩,⟨Z521,(R u91 Z1598 91),(R u115 Z2681 115),Z3825⟩,⟨Z782,Z1905,Z2889,Z3940⟩,⟨(R u85 Z1068 85),(R u57 Z2076 57),Z3198,Z4087⟩⟩,⟨⟨Z185,(R u85 Z1475 85),Z2464,Z3570⟩,⟨Z592,(R u96 (R Z1658 u92 92) 96),(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨(R u96 Z815 96),(R u101 Z1940 101),(R u57 Z2923 57),Z3963⟩,⟨(R u21 Z1133 21),(R Z2194 u44 44),Z3257,Z4125⟩⟩,⟨⟨Z334,(R u96 Z1527 96),(R Z2588 u122 122),Z3658⟩,⟨(R (R Z665 u69 69) u73 73),Z1765,Z2792,Z3895⟩,⟨(R u66 Z921 66),(R u101 Z1998 101),(R u57 Z2951 57),Z4001⟩,⟨Z1192,Z2333,(R u96 Z3303 96),Z4146⟩⟩,⟨⟨Z465,Z1569,Z2659,Z3758⟩,⟨Z724,(R Z1844 u44 44),(R u115 Z2838 115),Z3918⟩,⟨(R u28 Z1000 28),Z2044,(R u57 Z3112 57),Z4032⟩,⟨Z1231,(R u106 Z2374 106),Z3328,Z1231⟩⟩⟩,⟨⟨⟨Z141,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2431,Z3515⟩,⟨(R u91 Z544 91),(R u96 Z1636 96),Z2685,Z3829⟩,⟨Z790,(R u37 Z1911 37),Z2907,Z3947⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),(R Z3207 u122 122),Z4099⟩⟩,⟨⟨Z261,(R u85 Z1487 85),(R Z2484 u108 108),Z3602⟩,⟨(R Z613 u108 108),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨Z821,(R u37 Z1962 37),(R u57 Z2927 57),Z3971⟩,⟨(R u85 Z1156 85),(R (R Z2219 u108 108) u123 123),(R Z3262 u123 123),Z4131⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1536,(R Z2593 u122 122),Z3670⟩,⟨Z671,(R Z1788 u51 51),Z2796,Z3900⟩,⟨(R u66 Z925 66),Z2016,(R u57 Z3002 57),Z4013⟩,⟨(R Z1203 u32 32),Z2345,(R u96 Z3308 96),Z4156⟩⟩,⟨⟨(R u66 Z496 66),(R u96 Z1582 96),Z2663,Z3762⟩,⟨(R Z749 u47 47),Z1867,Z2842,Z3923⟩,⟨Z1022,Z2049,(R u121 Z3137 121),Z4040⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2412,Z3388,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
