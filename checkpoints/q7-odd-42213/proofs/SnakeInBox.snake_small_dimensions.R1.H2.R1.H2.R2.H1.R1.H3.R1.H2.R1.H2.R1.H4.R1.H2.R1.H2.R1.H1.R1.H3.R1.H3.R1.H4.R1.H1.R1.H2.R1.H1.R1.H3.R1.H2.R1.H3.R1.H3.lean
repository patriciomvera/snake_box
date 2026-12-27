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
private def s2743052 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 12752044182) (lf 1062975421309026468) (lf 3359063)) (node (lf 47830433718279) (lf 581699) (lf 2056427) (lf 131951059927056)) (node (lf 15100813465) (lf 15906611405) (lf 1007733) (lf 98967321215016)) (node (lf 15906349229) (lf 14430027926) (lf 140204511707326) (lf 131956697071716))) (node (node (lf 40133852209159) (lf 68723570810925) (lf 62129454243941) (lf 3506533)) (node (lf 87971199090824) (lf 56630151028807) (lf 139104127590605) (lf 15771828248)) (node (lf 125906229469349) (lf 53331750395977) (lf 1728691) (lf 123157382692916)) (node (lf 16040452263) (lf 14832853149) (lf 141303956250849) (lf 17047576702))) (node (node (lf 42333143965709) (lf 69823216705567) (lf 66528037642281) (lf 3391859)) (node (lf 4228112411) (lf 12101532530700077023240) (lf 132507192058063) (lf 15771861020)) (node (lf 26940786663433) (lf 114912724066449) (lf 17181909224) (lf 16643981379)) (node (lf 132503030833321) (lf 6510207007) (lf 3522845) (lf 132503030833321))) (node (node (lf 1220629) (lf 17114325151) (lf 136904835899593) (lf 3506557)) (node (lf 53328528777241) (lf 128657491869900) (lf 13577312605488510992464) (lf 131951999451166)) (node (lf 1925293) (lf 1761491) (lf 14020088513050675216444) (lf 15772336214)) (node (lf 4094074917) (lf 140752589652176) (lf 3350935) (lf 4094074917)))) (node (node (node (lf 1613961) (lf 8120606745) (lf 108203214782563847118798886) (lf 3318163)) (node (lf 14429708439) (lf 55530505183301) (lf 68727060930637) (lf 85772107743256)) (node (lf 319523) (lf 663631) (lf 974931) (lf 123156577386536)) (node (lf 3288719399) (lf 14832853147) (lf 141304358969585) (lf 15772467302))) (node (node (lf 10268844169) (lf 12685107357) (lf 66528037642343) (lf 3457383)) (node (lf 120407194837147) (lf 98530627489893313900199942) (lf 9298240007368015970476) (lf 139648178307096)) (node (lf 15369347237) (lf 62128917192777) (lf 8121131061) (lf 15772057652)) (node (lf 1450033) (lf 139103322218701) (lf 9482770506747171700960) (lf 138555109113976))) (node (node (lf 918828892453732493) (lf 12819325087) (lf 136904835916005) (lf 3424633)) (node (lf 855771900802187414) (lf 936859236700815496) (lf 132507191861423) (lf 139648446742556)) (node (lf 92919941079177) (lf 132506252353737) (lf 17181909224) (lf 123158724870216)) (node (lf 16174686377) (lf 8523571231) (lf 3309863) (lf 16174686377))) (node (node (lf 99516339658901) (lf 17248542909) (lf 136905372803241) (lf 3408255)) (node (lf 88521357631633) (lf 7315529805) (lf 132507192107217) (lf 11274616867)) (node (lf 1417261) (lf 14765670596) (lf 139104127525053) (lf 139652339056726)) (node (lf 103915996995749) (lf 1153045214430625952) (lf 3342661) (lf 103915996995749)))) (node (node (node (lf 1351829) (lf 12819341499) (lf 131407277777095) (lf 3473761)) (node (lf 10330320810210796666888) (lf 125907840344261) (lf 68726792233005) (lf 98966247473176)) (node (lf 55528894308389) (lf 16040730831) (lf 811091) (lf 15771959336)) (node (lf 7449468967) (lf 68725718605853) (lf 17249067249) (lf 139653412798566))) (node (node (lf 13490135177) (lf 12685058205) (lf 66527500754985) (lf 3244399)) (node (lf 85837127663781805736280084) (lf 127008023109831) (lf 62129856897103) (lf 98966515908636)) (node (lf 10846892702916925472774) (lf 123709085573321) (lf 8523817079) (lf 139650057355316)) (node (lf 11215841098488869093392) (lf 9298167940976811278492) (lf 3326211) (lf 11215841098488869093392))) (node (node (lf 113261375897743) (lf 2089151) (lf 132506789404873) (lf 3539321)) (node (lf 1318945) (lf 1044949476249731208) (lf 140203773255855) (lf 10603749406)) (node (lf 792726454291169416) (lf 8265082710607389065360) (lf 8389615675) (lf 131954818023496)) (node (lf 1466419) (lf 1843297) (lf 3309867) (lf 1466419))) (node (node (lf 12147957909) (lf 17248526497) (lf 8855486620552901755048) (lf 98965710602256)) (node (lf 10805829777) (lf 7315628109) (lf 141303419347153) (lf 15033172003)) (node (lf 4094009381) (lf 14765555860) (lf 1139548160517701820) (lf 15772418144)) (node (lf 99517749035156) (lf 1876069) (lf 3424585) (lf 99517749035156)))) (node (node (node (lf 2617319431) (lf 9224227824150620029082) (lf 1071984270166999206) (lf 3375461)) (node (lf 720660063086346376) (lf 15369576645) (lf 132507057823917) (lf 123155503644696)) (node (lf 99517413531813) (lf 16040714383) (lf 2056403) (lf 139649252048936)) (node (lf 11879702671) (lf 12839366271999406604316) (lf 17249050873) (lf 16644923512))) (node (node (lf 110512261177481) (lf 16980091037) (lf 66527500738633) (lf 3441009)) (node (lf 8117414157133615939732) (lf 1646665) (lf 69826438291535) (lf 123155772080156)) (node (lf 15503581351) (lf 123709085573265) (lf 8523800663) (lf 15301640259)) (node (lf 11879702673) (lf 6510272591) (lf 3178765) (lf 11879702673))) (node (node (lf 7674638247921714299016) (lf 17114325179) (lf 128108608430249) (lf 3391869)) (node (lf 18144022437905) (lf 1925325) (lf 1974385) (lf 125354929586206)) (node (lf 1044931881915957384) (lf 8855446076609772716176) (lf 17114816699) (lf 123159664394326)) (node (lf 12550840499) (lf 1585320401323032608) (lf 3473717) (lf 12550840499))) (node (node (lf 1482901) (lf 1153025970829394080) (lf 876643) (lf 123154966773776)) (node (lf 10805813393) (lf 14027432077) (lf 8892402629997261095088) (lf 16107044899)) (node (lf 15906250925) (lf 118211661586583) (lf 140754603163886) (lf 139653010145376)) (node (lf 12819161239) (lf 107598678076773038304034852) (lf 3195211) (lf 12819161239))))) (node (node (node (node (lf 1155209) (lf 104465551376534) (lf 1062977070777794724) (lf 3408215)) (node (lf 10671562903) (lf 680003) (lf 1941613) (lf 136349106503696)) (node (lf 15100813457) (lf 14832738445) (lf 958547) (lf 11274838056)) (node (lf 15906218125) (lf 118211594469526) (lf 141304359002361) (lf 136354743648356))) (node (node (lf 40133852274697) (lf 68723570810909) (lf 66527500755045) (lf 3539301)) (node (lf 32437673631771) (lf 56630687899719) (lf 139104127590573) (lf 131951596797976)) (node (lf 15369314469) (lf 62127843418185) (lf 137454121795762) (lf 125356405981236)) (node (lf 16040583343) (lf 15101305037) (lf 17249018097) (lf 136355548954736))) (node (node (lf 1207006484530069517) (lf 69823216607263) (lf 62129453998121) (lf 3252619)) (node (lf 88521357615255) (lf 12101532530700077006856) (lf 132507192058031) (lf 131951865233436)) (node (lf 3288670245) (lf 132506252353741) (lf 17181909224) (lf 16912449603)) (node (lf 11879686289) (lf 8523620383) (lf 3227941) (lf 11879686289))) (node (node (lf 15944596496403) (lf 140200551768223) (lf 136904835899561) (lf 3539325)) (node (lf 53328528777233) (lf 1679437) (lf 13577312605488510992432) (lf 136350046027806)) (node (lf 1532079) (lf 1794259) (lf 14020088513050138345532) (lf 131955757547606)) (node (lf 4094074901) (lf 123709823778976) (lf 3547567) (lf 4094074901)))) (node (node (node (lf 1220749) (lf 8120508441) (lf 108203214755541699262988326) (lf 3375457)) (node (lf 117658348617879) (lf 1459208065542299714) (lf 68727060930605) (lf 86871619387416)) (node (lf 417827) (lf 647239) (lf 1007715) (lf 125355600674856)) (node (lf 4228259887) (lf 1126020867820241050) (lf 141304358969569) (lf 131956831289446))) (node (node (lf 11342585993) (lf 16980091067) (lf 62129454243913) (lf 3506535)) (node (lf 119859250954395) (lf 118211393167559) (lf 9298226494919463764140) (lf 86871887822876)) (node (lf 15369412773) (lf 53331750363153) (lf 8389566565) (lf 131953475846196)) (node (lf 62125695688721) (lf 16980353229) (lf 3227907) (lf 139654620758136))) (node (node (lf 96217938927759) (lf 17114325179) (lf 128108608659657) (lf 3449251)) (node (lf 855771900802187406) (lf 8560226109437932765320) (lf 140203773452495) (lf 10603487262)) (node (lf 128104447402149) (lf 132505178546321) (lf 2056315) (lf 125357748158536)) (node (lf 132503030800529) (lf 8523538511) (lf 3162411) (lf 132503030800529))) (node (node (lf 10537345173) (lf 17248542897) (lf 132506789159081) (lf 3473791)) (node (lf 10805829789) (lf 6241755205) (lf 132507192107185) (lf 12080021539)) (node (lf 3288703013) (lf 14765670548) (lf 1153060609606910172) (lf 125359358771296)) (node (lf 103915996881045) (lf 1859683) (lf 3227975) (lf 103915996881045)))) (node (node (node (lf 1613973) (lf 12685107379) (lf 131407277777063) (lf 3490145)) (node (lf 88520954929301) (lf 13758963909) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 55528894341157) (lf 14027448463) (lf 811059) (lf 131952670539816)) (node (lf 7449600047) (lf 68725987057741) (lf 17249067233) (lf 16107044971))) (node (node (lf 13490266249) (lf 16980091061) (lf 66528037642341) (lf 3309935)) (node (lf 85837127663781805736230924) (lf 117661570236615) (lf 62129856897071) (lf 10469531676)) (node (lf 11745435815) (lf 132505178595529) (lf 8121147495) (lf 13422362691)) (node (lf 11879702697) (lf 6510305367) (lf 3350935) (lf 11879702697))) (node (node (lf 97316511015053) (lf 12819226783) (lf 132506789404841) (lf 3187075)) (node (lf 18144022470681) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 109961766567966)) (node (lf 1044931881915957412) (lf 8855378520966094717072) (lf 17114833147) (lf 136352864600136)) (node (lf 3959857203) (lf 6510321745) (lf 3178801) (lf 3959857203))) (node (node (lf 12147990677) (lf 104466222547104) (lf 9150666052578913616040) (lf 9664225296)) (node (lf 15100813471) (lf 14027432133) (lf 132507057660081) (lf 15301640227)) (node (lf 7315365933) (lf 1761367) (lf 1153060608667254972) (lf 131956428636256)) (node (lf 103366241058964) (lf 107598678076773038304280644) (lf 3457353) (lf 103366241058964)))) (node (node (node (lf 2617434119) (lf 1548349) (lf 1044962122311188646) (lf 3391845)) (node (lf 87971199107220) (lf 1679557) (lf 139104396091597) (lf 125354526933016)) (node (lf 11611218085) (lf 1712209) (lf 2056371) (lf 12080144436)) (node (lf 16040468655) (lf 15101305051) (lf 141304224686305) (lf 16912449643))) (node (node (lf 110512261243017) (lf 139100905971885) (lf 66527500738601) (lf 3457393)) (node (lf 8117414157133615939724) (lf 44535120453701) (lf 69826438291503) (lf 125354795368476)) (node (lf 126455515512999) (lf 132505178595473) (lf 7986798679) (lf 15435874371)) (node (lf 16174686383) (lf 8523620439) (lf 3375385) (lf 16174686383))) (node (node (lf 7674638256168252850316) (lf 140200551866527) (lf 136905372803301) (lf 3416479)) (node (lf 53328528793625) (lf 1794255) (lf 62129856946257) (lf 126454441230366)) (node (lf 1044931881915941000) (lf 1728595) (lf 2072701) (lf 125358687682646)) (node (lf 1532083) (lf 141302345474257) (lf 3522869) (lf 1532083))) (node (node (lf 1237015) (lf 140750240481440) (lf 1941739) (lf 125353990062096)) (node (lf 15100813469) (lf 14832738501) (lf 9445818464107209818288) (lf 16643981347)) (node (lf 12684992677) (lf 14430126278) (lf 1153061709118554302) (lf 126459138850916)) (node (lf 12752142502) (lf 1062977070778040516) (lf 3244363) (lf 12752142502))))) (node (node (node (node (lf 1220745) (lf 3557105689) (lf 1892455) (lf 3473751)) (node (lf 118208171548823) (lf 811075) (lf 68727060930661) (lf 138548129792016)) (node (lf 8264866511433774596240) (lf 15906480269) (lf 1007735) (lf 109962437656616)) (node (lf 8707709976289488437388) (lf 761947) (lf 141304359002353) (lf 139653278580836))) (node (node (lf 40134926016521) (lf 68723570745373) (lf 57731273498697) (lf 3359079)) (node (lf 50029859676187) (lf 47833655336967) (lf 9298240007368016167116) (lf 136349643374616)) (node (lf 12148121765) (lf 62128917192781) (lf 8389599349) (lf 126455917625396)) (node (lf 16040452239) (lf 16980386013) (lf 17249018081) (lf 138554572243056))) (node (node (lf 10537279629) (lf 1432179320012783646) (lf 66527500509225) (lf 3375481)) (node (lf 88521357582479) (lf 114912455614601) (lf 140203907735759) (lf 136349911810076)) (node (lf 3288670217) (lf 123709085556881) (lf 2097401) (lf 17046683715)) (node (lf 16174686381) (lf 8523571287) (lf 3326245) (lf 16174686381))) (node (node (lf 29139004497941) (lf 12819341489) (lf 128108474212521) (lf 3359103)) (node (lf 53328528744465) (lf 5436448837) (lf 13577312605488242360368) (lf 138549069316126)) (node (lf 1925295) (lf 14698602707) (lf 14020088509751603462204) (lf 136353804124246)) (node (lf 3557072917) (lf 140752589652128) (lf 3178821) (lf 3557072917)))) (node (node (node (lf 1351821) (lf 4228358203) (lf 108203214782563847118569510) (lf 3408225)) (node (lf 1253401) (lf 1459221259950268482) (lf 68726792429645) (lf 10200834072)) (node (lf 811043) (lf 7449731143) (lf 1007699) (lf 126455112319016)) (node (lf 7449485359) (lf 1810525) (lf 17249067257) (lf 136354877866086))) (node (node (lf 13490069641) (lf 139100906021045) (lf 62129454243881) (lf 3309933)) (node (lf 119859250970779) (lf 127007486189767) (lf 1957999) (lf 10469269532)) (node (lf 1368103) (lf 62127843385361) (lf 8389566517) (lf 136351522422836)) (node (lf 62125695672337) (lf 14832738461) (lf 3252619) (lf 139654889193596))) (node (node (lf 113810124972175) (lf 1564847) (lf 128108608659625) (lf 3473785)) (node (lf 855771900802154638) (lf 1044945627757707400) (lf 140203773452463) (lf 92369580261406)) (node (lf 128104984289447) (lf 132506252353681) (lf 8523849851) (lf 126457259802696)) (node (lf 16174686353) (lf 8523538463) (lf 3195179) (lf 16174686353))) (node (node (lf 12147957909) (lf 12685025441) (lf 136904835670185) (lf 83572547584016)) (node (lf 88521357598865) (lf 7315497029) (lf 132507192074417) (lf 13422362659)) (node (lf 4094042157) (lf 14094467220) (lf 1153060609606910140) (lf 126458870415456)) (node (lf 103366241173668) (lf 6913040483) (lf 3375433) (lf 103366241173668)))) (node (node (node (lf 1613989) (lf 12685107355) (lf 128108608413863) (lf 3514795)) (node (lf 88520954929289) (lf 15369576645) (lf 139104396091621) (lf 109961363914776)) (node (lf 10773132750418941878306) (lf 16040714439) (lf 111830139851395718072385586) (lf 136350717116456)) (node (lf 11879702695) (lf 68725987057693) (lf 141304224751857) (lf 16108052592))) (node (node (lf 92919001391241) (lf 12684992669) (lf 62129454227529) (lf 3375473)) (node (lf 6936696433977169445004) (lf 126457663258823) (lf 69826572574799) (lf 109961632350236)) (node (lf 127005338443943) (lf 114912858284177) (lf 8121147479) (lf 14362001475)) (node (lf 97318524493969) (lf 8523620443) (lf 3547567) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 17114325167) (lf 136904835915977) (lf 3219847)) (node (lf 18144022470673) (lf 1695949) (lf 9372026984762365821102) (lf 117658348077086)) (node (lf 8560081976655523119240) (lf 8855446076609906966672) (lf 16980598971) (lf 138551887888456)) (node (lf 3557187603) (lf 6510321697) (lf 3375413) (lf 3557187603))) (node (node (lf 1286293) (lf 140750240579760) (lf 893035) (lf 109960827043856)) (node (lf 88521223381137) (lf 14832771277) (lf 9445818464107210014928) (lf 15435874339)) (node (lf 11879686309) (lf 5839151175) (lf 2089087) (lf 136354475212896)) (node (lf 12819259543) (lf 107598678076773038304280612) (lf 3490121) (lf 12819259543)))) (node (node (node (lf 4765048839) (lf 68723570860085) (lf 1071983720075411622) (lf 3424613)) (node (lf 84122707067016) (lf 1876165) (lf 139104396091565) (lf 126454038577176)) (node (lf 125905692598437) (lf 62127843434569) (lf 1859795) (lf 109963242962996)) (node (lf 12819226791) (lf 139103322218715) (lf 17249050865) (lf 16913358972))) (node (node (lf 1155085) (lf 9298010295745849426076) (lf 57731139051561) (lf 3482023)) (node (lf 8117414157133615890572) (lf 12101532530700077023300) (lf 110621361578709332567638062) (lf 126454307012636)) (node (lf 1384489) (lf 123709085556937) (lf 2039929) (lf 1925187)) (node (lf 11879686313) (lf 6510272543) (lf 3473689) (lf 11879686313))) (node (node (lf 7674638256168252850312) (lf 12819226783) (lf 132506789388489) (lf 3441021)) (node (lf 53328528793617) (lf 1925327) (lf 62129722695729) (lf 10604077086)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 14020088513050675347548) (lf 126458199326806)) (node (lf 1482805) (lf 123709890896033) (lf 3522875) (lf 1482805))) (node (node (lf 47830433718291) (lf 140750106263712) (lf 1958123) (lf 126453501706256)) (node (lf 10805780625) (lf 15906480325) (lf 9445818464106941382832) (lf 16912449571)) (node (lf 15906218149) (lf 14430126230) (lf 140754603163838) (lf 15301697636)) (node (lf 12752142486) (lf 1062977070778040484) (lf 3293515) (lf 12752142486))))) (node (node (node (node (lf 1351817) (lf 8120606761) (lf 108203214782563847118798918) (lf 3178845)) (node (lf 14429659287) (lf 1613893) (lf 62129722662989) (lf 139647641436176)) (node (lf 303139) (lf 1695823) (lf 974947) (lf 117659019165736)) (node (lf 1433647) (lf 16846135515) (lf 17249067261) (lf 15435915366))) (node (node (lf 40134926082057) (lf 12685107381) (lf 57731273498665) (lf 3408231)) (node (lf 102815008792731) (lf 56630687883271) (lf 8855504637150434525356) (lf 138548666662936)) (node (lf 125906229502117) (lf 53331750395921) (lf 8121131109) (lf 12080472116)) (node (lf 8781505959783715618958) (lf 15101304989) (lf 17248952545) (lf 139654083887216))) (node (node (lf 11611021453) (lf 1564859) (lf 132506789404901) (lf 3408249)) (node (lf 87421577519247) (lf 1044949476249747652) (lf 140203907735727) (lf 138548935098396)) (node (lf 97318121824421) (lf 132505178579089) (lf 2040040) (lf 117661166649416)) (node (lf 11879653521) (lf 6107619359) (lf 3227943) (lf 11879653521))) (node (node (lf 10537345173) (lf 12819341473) (lf 136905372803273) (lf 3383707)) (node (lf 88521357631641) (lf 6241787981) (lf 13577312604388730732592) (lf 139648580960286)) (node (lf 128655344124076) (lf 14832787605) (lf 141304224653501) (lf 138552827412566)) (node (lf 93091568025196665124454420) (lf 140752589553824) (lf 3227973) (lf 93091568025196665124454420)))) (node (node (node (lf 1613965) (lf 94905178124558541550665754) (lf 108203214782563297027211302) (lf 3440993)) (node (lf 2214797321) (lf 13758963909) (lf 68726792429613) (lf 92369177608216)) (node (lf 1351717) (lf 14027448519) (lf 1007667) (lf 11275165736)) (node (lf 4228243495) (lf 68725987057755) (lf 141304358904033) (lf 138553901154406))) (node (node (lf 11342651529) (lf 12685058221) (lf 66527500755017) (lf 3211631)) (node (lf 1286173) (lf 127008023060679) (lf 69826572574823) (lf 92369446043676)) (node (lf 56628003282983) (lf 62128917192721) (lf 7852564533) (lf 138550545711156)) (node (lf 62125695639569) (lf 16980353181) (lf 3293443) (lf 62125695639569))) (node (node (lf 113261375783055) (lf 1564831) (lf 136905372803303) (lf 3506553)) (node (lf 855771350710796430) (lf 1044949476249747592) (lf 131407143362735) (lf 98966650126366)) (node (lf 128104447402121) (lf 8855446076609906966728) (lf 8389615707) (lf 13422649416)) (node (lf 8855234388183685070992) (lf 8523472927) (lf 3244331) (lf 8855234388183685070992))) (node (node (lf 1253525) (lf 17248526513) (lf 9150666052579048063176) (lf 85771570872336)) (node (lf 10805829785) (lf 5167947789) (lf 132507191877809) (lf 14362001443)) (node (lf 7315267629) (lf 120960373522580) (lf 1153060609606779068) (lf 15033262176)) (node (lf 103366241173652) (lf 15504023779) (lf 3408201) (lf 103366241173652)))) (node (node (node (lf 882795696851353736) (lf 16845873339) (lf 1071984270166999238) (lf 3539297)) (node (lf 720660063086346376) (lf 1646789) (lf 132507057823949) (lf 117657945423896)) (node (lf 10773348923201055662114) (lf 13893165199) (lf 2056419) (lf 138549740404776)) (node (lf 12819243183) (lf 68725718491165) (lf 141304224751841) (lf 16643981419))) (node (node (lf 110511187435657) (lf 16980091053) (lf 62129454227497) (lf 3408241)) (node (lf 8117288054694580748428) (lf 126458200178887) (lf 69826572574767) (lf 117658213859356)) (node (lf 15503532199) (lf 132506252353743) (lf 8523800679) (lf 15033172035)) (node (lf 132503030849705) (lf 6510305311) (lf 3383707) (lf 132503030849705))) (node (node (lf 7674566190327676371080) (lf 17114325151) (lf 136904835915945) (lf 3375485)) (node (lf 53328528793629) (lf 1794253) (lf 9372022478413690945710) (lf 123155906297886)) (node (lf 1044928033423917192) (lf 8855446076609906933904) (lf 17114816731) (lf 139651399532616)) (node (lf 1482931) (lf 6510223393) (lf 3391797) (lf 1482931))) (node (node (lf 12147990677) (lf 140750240579744) (lf 909419) (lf 117657408552976)) (node (lf 10805813401) (lf 15906513101) (lf 9445818464107210014896) (lf 1925155)) (node (lf 12685025453) (lf 12618104419007622332438) (lf 14093884496544902529086) (lf 138553498501216)) (node (lf 12013854871) (lf 107598678058756990325784612) (lf 3162443) (lf 12013854871)))) (node (node (node (lf 1122313) (lf 68723570860061) (lf 1908841) (lf 3457381)) (node (lf 87971199107208) (lf 1630279) (lf 132507057627309) (lf 10201423896)) (node (lf 12148088997) (lf 62128917192783) (lf 1859763) (lf 117659824472116)) (node (lf 11745419407) (lf 16980353243) (lf 17249050849) (lf 17046683755))) (node (node (lf 24740957921293) (lf 1564735) (lf 66528037642313) (lf 3359091)) (node (lf 1302559) (lf 12101532526851584983048) (lf 140203907735783) (lf 10469859356)) (node (lf 26940786663461) (lf 132505178579145) (lf 1693419988264583272) (lf 16107044931)) (node (lf 97318390276241) (lf 8523620431) (lf 3522841) (lf 97318390276241))) (node (node (lf 7674638256168252833928) (lf 17114325167) (lf 132506789388457) (lf 3473789)) (node (lf 18143888220177) (lf 1925339) (lf 62129722499121) (lf 15771877406)) (node (lf 1433773) (lf 5839151123) (lf 14020088513050675347516) (lf 14362173526)) (node (lf 3557187621) (lf 141302345474209) (lf 3211583) (lf 3557187621))) (node (node (lf 47830836387863) (lf 565315) (lf 1925347) (lf 9664552976)) (node (lf 123705863905425) (lf 13758931085) (lf 9445818463007429755056) (lf 17046683683)) (node (lf 12684992653) (lf 118211594469526) (lf 140754603065534) (lf 15772450916)) (node (lf 11946737814) (lf 1044961022799544484) (lf 3342667) (lf 11946737814))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7ca3d7c1d703f9 0x59a039c073023e 0xfa23d8c24b04aa 0x196c30d47b38b26) (w 0x18023dac6370c37 0x196c32c47b78cce 0x10623dcc60d0cb3 0x12bc2bb47bb8a3e)) (q (w 0x1efe28c85788f7b 0x1f061b4801306d5 0x85405647c386c6 0xdaa056c0b7017a) (w 0x1f162b580b78a32 0xdf23e3c5530ad5 0x199c33247c9810a 0xdb23e6c6570f97))) (q (q (w 0x1f4603c87cf852e 0x15743e9c6590c6d 0x76c05547d589c2 0x16642d287768faf) (w 0x92412981668fb3 0x94e077809e8493 0x19123edc3ed080d 0x15ba3eec6650cce)) (q (w 0x1b8a3efc5530b0e 0x1eb23f0c77501e6 0x1b5a3f1c58d0b32 0x14523f2c10101de) (w 0x151a2dbc5b70c7e 0x10a4272463f88aa 0x1ea42c387aa8fcf 0x18f430247e98fc6)))) (q (q (q (w 0x12fc2bd46058c52 0x98410047eb84a2 0x1fbe13081fc8fdb 0x106a3f8c46507f5) (w 0x185430947f3826e 0x1fd614783688c27 0x1daa3fbc5530ad9 0x199c32b47f98846)) (q (w 0x1ff60de81668ff7 0x18d23ffc34907d1 0x200e31288018cce 0x1cc2402c46d0a8d) (w 0x18242fe480780e2 0x20260ae82d30ba2 0x15ba405c1c904e9 0x95c13d480d8466))) (q (q (w 0xd841b5480f81de 0x204e12881fc9023 0x59a40ac5390f55 0xebc1b548178aaa) (w 0x206e0eb81ee9033 0x175a40ec17502cd 0x10cc34d45d78cb6 0x4cc100481f8d46)) (q (w 0x208e290836e9043 0x1d62412c1010e41 0x192c32448278202 0x20ae33386249053) (w 0x572416c52103fd 0x200433245d18ba2 0x20060e4827a8ccb 0x562417c3950165))))) (q (q (q (q (w 0x1972418c46b0392 0x10542a348338c96 0x20de1ca8560906b 0xdb241cc38d0ac1) (w 0xd841be483b853a 0x20fe03380a0907b 0x17c2420c29507fd 0xb0430788438c96)) (q (w 0x211e2a98578908b 0xfec1ff817d0951 0x5e40be815a9093 0x8ec0b3484b8952) (w 0x146c2c0422d845a 0xf643dc8560909b 0x214609281f0909f 0x17ea429c29d1091))) (q (q (w 0x142c1fa48558c86 0x21660eb81f090af 0xfea42dc02b02b5 0x4441fb44a18942) (w 0x16c62d985b090bb 0x195a2d9c1db0a45 0x76c0b3485f8f6e 0x218e3dc83d890c3)) (q (w 0xf62432c24704ed 0x127c17048678652 0x21a627e84f7061e 0x13d627e817909e9) (w 0x17d2435c55902cd 0x16d42df45f58c2a 0x9ec11a82488b7f 0x230ac0eb04fa)))) (q (q (q (w 0x9d22d5c5ad0b56 0x12aa2d6c19d032a 0x21b627b84fd05ee 0x1582437c0a70191) (w 0xbb42ae48718436 0x4e443081fc90e7 0x21de0eb81ec90eb 0x2ea43cc13502cd)) (q (w 0x16d42ed40bb814e 0x176e0e3805e8b6b 0xffa093c12710ed 0xca415e487b850e) (w 0x173e2e7815c90fb 0xb4a21ec43d0f01 0x89c0b345fb8bf6 0x18ee31e863a90ff))) (q (q (w 0x2a62ab80a90715 0x7ba1c5c61b0bdd 0x18f42f948818022 0xcbc33a45bd8b7a) (w 0x93c13945f38652 0x21ae240886a8ceb 0x9ca441c54b0b01 0x76c10c488581e2)) (q (w 0x22262a9857a910f 0x1602445c29d07fd 0x7c02e488d84c2 0x224614e8370911f) (w 0x224e38383bb0e31 0x17212dc25b0b01 0x12142ae4895806a 0x122c110855e912f)))))) (q (q (q (q (q (w 0x96e2ac825a9133 0x28244dc19f009d 0x21343f7489d8076 0x227e041884d84c2) (w 0x225243fc22f10fd 0xa5442448958396 0x228e1b0836c9143 0x13da333c6670c31)) (q (w 0x142452c4fd05ee 0x220443b48a7833e 0x22a60eb887f1103 0x101a455c5a50a89) (w 0x21fa456c3770a22 0x22be13d82770372 0xdb2458c32d0581 0x1e40f888b3802a))) (q (q (w 0x22de0eb8880916b 0x7ea45cc04b00b9 0x29440448bb849e 0x49443b48bd8146) (w 0x91c126887f02ce 0x1e6439681d703f6 0x49610582051156 0x59a2d0c5a10a85)) (q (w 0x162c2a248bf899a 0x66c0bb81ce8b17 0x1872460c27b04ee 0x5445148c39066) (w 0xdea462c1d703e2 0x1e446248c786ca 0x242464c72d118b 0x9442be48cb80f6)))) (q (q (q (w 0x22ac4648764919b 0x22a2464c20b040a 0x1e64102872d033a 0x3cc04548a98416) (w 0xdc2467c373011a 0xd8c05548d1802a 0x233c04588b50196 0x8c443f8227033e)) (q (w 0x2340fe807903de 0x22a40eb879906e6 0x49410582050e5a 0x8d40b341259192) (w 0x16fc04848a98452 0x157c3fd8624916b 0x18961f684850812 0xdda3fdc4610a8d))) (q (q (w 0x1892302c40d0c0a 0x22ac09246258a56 0xb042de8090824b 0x23262d285488b7b) (w 0x7c2467c10f03e5 0x23560eb88d38256 0x22da46bc31509a9 0x12ec40448d984d2)) (q (w 0x1e446944b98972 0x23761f7841891b7 0x4ea31cc64b0c71 0x148441681fd033a) (w 0x1534257862491bf 0x238e00381f091c3 0x9ea472c06d0142 0x93445448e78376))))) (q (q (q (q (w 0x2192474c27b04fa 0x7140dd81671152 0x1c40f8486591d2 0x1876325861c91d7) (w 0x9dc13e81c50491 0x18a631e86288c97 0xf9a060c0c10161 0x65409d48ed866e)) (q (w 0x20fa478c1fb11df 0x12142af483f8062 0x23d620981fa91e7 0x187a47bc2510af6) (w 0x1404d461f8c7a 0x241b6463d813e 0xdc247dc0a111f3 0x241b848fd871a))) (q (q (w 0x2406224854691ff 0x17c2481c07103dd 0x65413d45f18c72 0x8bc43f82490c73) (w 0x9f40e18248920b 0x12c0d3490784ee 0x21fc48282490372 0x59a482c907045e)) (q (w 0x9f4123824d038a 0x4e40fd490984ee 0x158441986489217 0x1534419c53f0c93) (w 0x1edc322490d8a4a 0x2446298890c921f 0x1e40f888d1071a 0x4e434e84310d4e)))) (q (q (q (w 0x93410d81d703f6 0x1a4411986a110fe 0x15fa468c6a5040e 0x1aa42c981fb0342) (w 0x1a8443f824d11a2 0x1a94103869103ae 0x1f763ee853e91a3 0x15ca489c24702cd)) (q (w 0x9440fd4915874a 0x81c45b8690922f 0x2332468c6a511a2 0x29c05c49198b26) (w 0x22ac09288d08173 0x23460eb8902824b 0x246e22284310e99 0x24760eb810111c9))) (q (q (w 0x247e3b182a30ea1 0x2072300c6670c01 0x75c4724667832e 0x243e487853e903b) (w 0x139a490c07106d9 0xffa3e9c55d0fa6 0xcb416149238012 0x249e1b08920924b)) (q (w 0x24a622e834909f9 0x22f22d8c5b10001 0x35405880b3007e 0x24b62a687d29257) (w 0x7ea497c1bb10fd 0x21fa31cc24d0c72 0x24c613e827b049a 0x332499c2a30819))))))) (q (q (q (q (q (q (w 0x12fc09d49358096 0x85c2bd81fb098e 0x12b42bd421784b2 0x24e60d081fa926f) (w 0x75c3d7819d03fd 0x13942f882c0833b 0x10222f8c32d095e 0x86c467493b87da)) (q (w 0x24f62568580919f 0x33249fc23f03f5 0x97612e8201033e 0xa8c4a0c3ed0815) (w 0x247409249438a76 0x2476435857a824b 0x1bc4a2c3a506d5 0x9ec0ca81fb0a42))) (q (q (w 0x8dc1158167049a 0x1ca41e888250b3e 0x85a4a3c125040e 0x5dc0dd816703b6) (w 0x25260cd886a842f 0x241b8838d1219 0x243629a806f0142 0x210414a800705a1)) (q (w 0x1c94391834907de 0x10c421d871d0e56 0x252e20f84450882 0x73c1b685210c71) (w 0x1bc05080290012 0x94413d8177042e 0x86c394890d0e62 0x164c4868730929b)))) (q (q (q (w 0x209409e894b129a 0x251c397821b07a2 0x59a486c207024a 0x18f24a3c2370456) (w 0x253638f894b810e 0x81c1e88825121a 0xf34367490d824a 0x9441278731129f)) (q (w 0x81c1e8882504ee 0x253a486c90d024a 0x1cc431e89518106 0xf44412890d0b26) (w 0x20944a68125040e 0x243609283d1040e 0x8f60af81630479 0x25364a3819b1111))) (q (q (w 0x66c4a9c51b0af5 0x2556128827b0c72 0x73a4abc3ef082d 0x9dc13d8177042e) (w 0x1eac2c9825112aa 0x1bc0508029079a 0x1e6409e80830dc6 0x40431e890d0202)) (q (w 0x25561278200842f 0x252c3b24959825a 0x85e4868101042e 0x20f2486c0830135) (w 0x22ac10b495b810e 0x1a44105872c842f 0x81c10286a492bb 0x22ac4aec95d12bf))))) (q (q (q (q (w 0x2052092c125042e 0x131c43542178a6a 0x179a40ac57f0afa 0x1fba42ac2d310aa) (w 0x24224b0c1d70106 0x9f2497c931125e 0x1002498c22f038a 0x11f426b49638a2e)) (q (w 0x134e23e84d289af 0x129226ac47d09a9 0x11ec25344a588f6 0x12a623d84a8894f) (w 0x235a255c47b0955 0x11d424948d788fa 0x4c608481308927 0xaa2146c27f0519))) (q (q (w 0x41c08a42a98502 0x12f623b84bc822b 0x45a145c27f0515 0x10944a14117820e) (w 0x5860b088689287 0x241a23dc47b1095 0x1084470484b81e2 0x181629d860490d3)) (q (w 0x12e2470c26f1299 0x3c448244b988ee 0x18962108624920b 0x22f8c42b0be1) (w 0x172c0ae40018b5e 0x5762e6815c8b5f 0xb4a107c5dd041d 0x17e416945cb8bee)))) (q (q (q (w 0x17762fe82d28b9b 0x1452169c5ff05a5 0x170228ac65b0c82 0x178c10745c18bc6) (w 0x16be32985ae841f 0x5722e5c6530b95 0x19542e6415d8caa 0x170e32185c28b9b)) (q (w 0x179a2e3c6430b8d 0x190c2f545e38c86 0x630480008bcf 0x17122eec6090bb9) (w 0x21d410045c58bc2 0x17ae29b88688bc3 0x1002132c26511c1 0x4441fc45f78906))) (q (q (w 0x17f614a82d08bf3 0xb822ffc34908ba 0x14ac47946098f32 0x190e0c0856e8c83) (w 0xbf428c8653894e 0xe943e2836b06e2 0x196e3d881fc8cab 0x1f1638e82a30e49)) (q (w 0x21a622984bf09ed 0x21d639584af0e49 0x1c8a470c11f03e1 0x1d2a479c72b0866) (w 0x1e2a483c433087e 0x15aa4a6c4230866 0xcdc1f046538ca6 0x149c294872292cb)))))) (q (q (q (q (q (w 0x1c7421c872292cf 0x7ec12c866692d3 0x114c3dd815902ae 0x21aa12cc137097e) (w 0x15ec20c8499026a 0x117c1f784bf10d2 0x199e0bb8948826b 0x9944a4c25504f5)) (q (w 0x70c4894265928e 0x244e13e82770372 0x6e44b5c24d04f5 0x9da4b6c913128e) (w 0x3405e426584ca 0x142c2ae496f83e6 0x14ac30d865907ea 0x15bc0bc881692e3))) (q (q (w 0x154c2be48178ae6 0x15bc28d888092e7 0x70c0dc816692eb 0xc7c19282d292ef) (w 0x25e612781fc863f 0x25f60eb897b8112 0x10dc3c1497f8dc6 0x94437349818882)) (q (w 0x15542b74983849e 0x261e155837a930b 0x25ca3fac3ab0fe9 0x95c13c49898b0e) (w 0xfb425784069317 0x4341fa86f2931b 0x12141f9498f820e 0xa1439c87431323)))) (q (q (q (w 0x1534320499384fe 0x265e2a88560932b 0x6342bb4999843e 0x161c3fb418b8316) (w 0x262e2c8898a9337 0x25ca4cec2af06f5 0x22441e499f84c2 0x9d411788149343)) (q (w 0x15924d1c59104a2 0x62449d49a582da 0x187c326418d831a 0x26a6119881a934f) (w 0x21da4d5c4bf09f9 0x94413a49ad8466 0x26c625f857e935f 0x25024d9c36106dd))) (q (q (w 0x9c16049418a66 0x123c0b6855e936b 0x26de19582c282db 0x5b6247885702d9) (w 0x24ea0b7c16f1349 0x17d432749a58a66 0xdb417d83b09373 0x26f6314864c9377)) (q (w 0x3ac40a81c504f1 0x124a4dfc59104ae 0x15ea249c5dd0c5a 0x4e420c462d8f62) (w 0x71440a44c38986 0x268e2c882511346 0x9d24e0c76105c1 0x21141ec49c3849a))))) (q (q (q (q (w 0x271604486e2908b 0x271e2c887b11029 0x7140dd87b11239 0x14641b4491d8b22) (w 0x8c403b881a9393 0x27361d586089397 0xb942ae88c307e5 0x26724e7c52b091a)) (q (w 0x31402c499d86c2 0xcfc30440c580be 0xed42fd49d18666 0x110c21e49d3877e) (w 0x275624284e6887b 0xd3a4ebc3150b01 0x68c43f49d9861e 0x3c44258905115e))) (q (q (w 0xc9e19383d89097 0x22be0e281bb02cd 0xfca482c5a30a89 0xd843e849db85ca) (w 0xa4e14982d093bb 0xb1a4efc54f0ab9 0x237a167c2cf0012 0x1f2c2bb437986f2)) (q (w 0x278e0d184d293c3 0xfd449d813f09c5 0xeac3e3413f8c76 0x674116449b8936) (w 0x279e2c4854093cb 0xfca4dbc023136d 0x27a62958289091a 0x12f200ec01d0551)))) (q (q (q (w 0xaf439942a98c5e 0x16a4f5c28104fe 0x7ea4f6c05d0006 0x12b420449ef8266) (w 0x15842a5850b0b02 0x191c32286591056 0x20ca4f8c5330a7e 0xb82284c5090a1a)) (q (w 0x20ce1b483a30736 0xdb24f9c6130c9d 0x168c2a449f5852a 0x1ec100454988ce) (w 0x27e603780a093ef 0xcc41f349fb8062 0x12bc2a687d493fb 0x28062cb854493ff))) (q (q (w 0x1b6018806d0141 0x14fa501c10113f5 0x12542b54a05885e 0x9961288264940f) (w 0x25aa504c3a507c9 0x24241158947115e 0x282e2cf8a089213 0x14844904a0d8202)) (q (w 0x27e2472c8e50012 0x12643d84a0f8202 0x284e27b827b1423 0x23c250ac4bf1239) (w 0x22bc12582770426 0x1c4450a85a70202 0x285e128827a8497 0x13fa2f8c2a30be1)))))))) (q (q (q (q (q (q (q (w 0x12fc5094a19892e 0x1c4c386870b0496 0x1c5421f842f0872 0x1c14388841f1192) (w 0x23262c981011406 0x1002509c1011295 0x1c2c1f787b102ea 0x120c242870d0afe)) (q (w 0x139c14382a3095a 0xc6c16182c109ca 0x6a42c9871107ce 0x287603783709437) (w 0x17d431d801f1435 0x14d429f864f0c9a 0x92c3898a130e0e 0x1c142c988c9142e))) (q (q (w 0x149450781011406 0x1b32125ca0d0e2e 0x1c1c31e8083079a 0x1c5412587190202) (w 0x92e45581011296 0x151a464c58d0a89 0x21c1be494b883e 0x27429088f89427)) (q (w 0xef436680830fde 0x1c244ad87071126 0x21c04e4a178496 0x285a50dc36d0012) (w 0x16642a24a1780de 0x9d4275899a943f 0x13ae44484c7128e 0xdb2510c06f0f9d)))) (q (q (q (w 0xa741fd4a2380de 0x9962c38264944b 0x14fa444c5871111 0x16744844a27887e) (w 0x28a601480a09213 0x134a515c44f0a8d 0xcbc27344118822 0x12c41508406945b)) (q (w 0x24c43d882768543 0x1574282853e945f 0x183430786591052 0x1c14217870c9463) (w 0x28d646185649467 0x203a51bc3050951 0x218c2b24a398b22 0x28ee322853e90c7))) (q (q (w 0x28f60338029012d 0xdc249cc1a31271 0x272c3804a3f852e 0x290650b868f0412) (w 0x13344a9c953122d 0x16342a14a438272 0x14ac2198a30948b 0x29043574a47890a)) (q (w 0x75c46d46af872a 0x8e41d787de9483 0x1fc01180909493 0x293622485429497) (w 0x26424bac23312e9 0x13824c8c3ed0a56 0xa1c1b446658cca 0x29461b08368949f))))) (q (q (q (q (w 0x15fc2be893910d5 0x104c09d4a538f62 0x3c44bb82728827 0xf0c4be86cc94ab) (w 0x29662c6857c94af 0x93c38c83c30d99 0x104c48b4a5b84a2 0x15f42bf851b1272)) (q (w 0xdf2209c58d0a86 0x22452ec1fd0a42 0x1c6444983c30d9a 0x224a209ca5b0826) (w 0x27c2449c71914ae 0x1c3429286af0852 0x21fc11981390e2e 0x1c4c52d87110436))) (q (q (w 0x224c48b812d1346 0x1c54104870103ae 0x22dc50b868f0826 0x104c38a82090e02) (w 0x294a209ca170d1e 0x8bc20987090b26 0x1c12357c71103ae 0x10bc389870b1252)) (q (w 0x65438684290846 0x1c2449c81fb0272 0x1c5c10d89110826 0x21fc12681d70466) (w 0x24a635787190e22 0x17c252bc29506d1 0x204438345f18046 0x3cc03c86cd079a)))) (q (q (q (w 0x1c24494838d0c72 0x1c4443f81d70826 0x2492366c6af0e32 0x236c38549258046) (w 0x14fc32386590c82 0x75c2928705087e 0x28fa382c54d0a62 0xfbc450492980f2)) (q (w 0x10a4219870d0e16 0xe341d18911083e 0x104c38487111252 0x1c4c38287130e2e) (w 0x104c38486cd0b4e 0x1c6411987170436 0x20ac45646af8d5e 0x22ac38a46cd8f6e))) (q (q (w 0x104c38486af0e0b 0xd2427f46af916e 0x2286081896c8e2b 0x1abc38082090e09) (w 0x104c3848a170d1e 0xfb421083f48827 0x219c3dc85648d1f 0x14fa357c3930912)) (q (w 0x3841ec4705934e 0x22b603a8a3e8f73 0x9fc140843f10f9 0x10e2dc80429253) (w 0x1f222dcc43b07ed 0x26e415f47c986c2 0x85411880aa92db 0x9fc08885b8934f)))))) (q (q (q (q (q (w 0x1cea2dcc529050a 0x13142bf49b99282 0x15c61d78570942f 0x128c2a982370ad9) (w 0xa1413f885c8947 0x217619c83e6850b 0xbee1b582fb06d9 0x101a4ddc9bb06d5)) (q (w 0xe9c1f24a3f895a 0x297e092870294b7 0x298639c852b1325 0x1382531c36106f5) (w 0x264a3dac3f30f6a 0x1ce421a82bd0716 0x15f24c9c27f0502 0x1fd24f1c57913c6))) (q (q (w 0x1ac40c47f586c2 0x17d4327853e94cb 0xf92494c929087e 0xf8a533c59f0202) (w 0x72427f4a69867a 0x29b614a837094d7 0xffa537c1830951 0x167c4064a7187de)) (q (w 0xa044b6853e94e7 0xc442bf496d84fe 0xda428c856a94eb 0x29de17a82f305ee) (w 0x151a530ca610e85 0x1ac4084a7988ae 0x29f619984fc94f7 0xdea53fc06f1075)))) (q (q (q (w 0xa545284a81856a 0x2a0e037809c94a3 0xfea542c0870062 0x1c1ff4a878a3a) (w 0x1b42544c1fd0a3e 0x1b42545c737077a 0xeec1de874512c2 0x20c5448252951b)) (q (w 0xeec1de86d11306 0x2a2639b895b0e6a 0x10bc39f85ff0e65 0x55c09b873b0852) (w 0x14fc092824b0246 0x1ec1bb87b70c8a 0x92e29a82830502 0x1cd41258101013d))) (q (q (w 0x297a125ca8912b6 0x92e1258a89005e 0x2a1a544c13702ad 0x7bc49083710ad2) (w 0x1d0c38d81d700e2 0x92e12585250a52 0x92e12585470e81 0x1cdc547c3bb0e89)) (q (w 0x1cda548ca010b06 0xf343a2858b077a 0x1cd446f80830da2 0x2404037836d06c2) (w 0x20b22c5c24b08c6 0x20b61be8381082a 0x2a4e04f80ff0ce5 0x2482511c3611445))))) (q (q (q (q (w 0x81c38d48df91be 0x1bc4fa852111a6 0x1d0412584650e06 0xbc04e48d38b16) (w 0x27ac19686729243 0x193c39b85f501fe 0x27c294853f1252 0x2484038802f0e36)) (q (w 0x2a4c39b49218e66 0x25b4494801f004a 0x1c44f281ee9253 0x14a43a1871b03ae) (w 0x248438189290a4a 0x1ccc3a0841f0e7a 0x3fc0768a8a8e7b 0x9404f867301ff))) (q (q (w 0x1c6c294896d003e 0x111c381853511be 0x107c39e873f08be 0x234c39985350496) (w 0x288c39a858b0e82 0x1cf603788d4813f 0x191429f85290e36 0x27c03d83770f6e)) (q (w 0xa0451187350a6a 0x1d04125841f0506 0x64425e409f8b16 0x162e096840a8497) (w 0x2a3a2c1c5830a89 0x4dc4dc47439192 0x16e43f68703025a 0xef403d871b0da2)))) (q (q (q (w 0xeec1bb8745151a 0x191430d87b71056 0x149c219853f0c8e 0xa043a187410a6a) (w 0x16e604f87390506 0x1d1436884bf113d 0x1cfc39d83bb077a 0x4b43f686d08e87)) (q (w 0x25043a283bd00f6 0x1edc41583bb06ee 0x108c29a82830502 0x149c3a184231476) (w 0x16242a247438a6a 0x150a44fca8f0b13 0x227c3a045958b2a 0x1ce42dc873f0e86))) (q (q (w 0x228c39a45b9813e 0x8022dcc06f0b72 0x26f429f474384a2 0x1cda469c941113f) (w 0xb4246ac5b91156 0x1ccc38183490076 0x10cc21c843b0e7e 0x16e439b809f0e72)) (q (w 0x297a46fc8d50e82 0x24862dc87370076 0x24a62dc81010e6d 0x29724dcc01f13f1) (w 0x1cd43a2808704a2 0x23543a085350a62 0x24844b68732937b 0x4044fc801f137a))))))) (q (q (q (q (q (q (w 0x149c2dc873711be 0x27c39c88d50e82 0x24a44dc896c91bf 0x1ce446a87410a4e) (w 0x27e46f841f013e 0x16e439b8921141d 0x16e404f87328b73 0x1cec043882c813f)) (q (w 0x27c29a85330e6a 0x27e46a874111be 0x7fa2dcc3a506d1 0x4c04e41ff826e) (w 0x151a416c09f0012 0x116c2a348d588d2 0x237e03889a888b7 0x149c21c890f06ed))) (q (q (w 0x1ec14182810a6a 0xa7439c80870e6a 0x27c41682970e66 0xddc3008a60921f) (w 0x1cfc39d853b1522 0xa0c14088d508ae 0xa74043873500f6 0x107c2a2809f105a)) (q (w 0xa0e48787410a8e 0xafc07f80250ce5 0x1c0c14286210bea 0x1c6c20f852f0506) (w 0x1d0442c85470142 0xa5c39c8733121e 0x54037829d0012 0xa0441680870e6a)))) (q (q (q (w 0x1652012c09f04fe 0x238c04e409f889e 0xa06096840e81ff 0x7f2141c12110b1) (w 0xcc0ab42858a36 0x66c26a440f88b2 0x4840ec81ec89ab 0x16560d987fc83b3)) (q (w 0xbc6178838505a5 0x101c20581910261 0x18861f787f28c03 0x149c242870507e5) (w 0xa8621582a08ce7 0x1e2a381c6a105c1 0x542382c42f087e 0x542001c00d0006))) (q (q (w 0x20da006c011000a 0xe0239cc54d0446 0x1134310473b810e 0x69418c84d28c43) (w 0x18e628d86388ffb 0xf0c37780890d95 0x20b62c686ff0776 0x151241bc3291089)) (q (w 0x20b609286f1105a 0x21fc471c24d13dd 0x1bdc41686e9116e 0x1bdc43f482d83ae) (w 0x20b645b882d033a 0x42429d82a30815 0x12141fa490f821a 0x263c461855c9243))))) (q (q (q (q (w 0x1022494c6f3090a 0x1e4470496d895e 0x19262a5864891c3 0x23aa4dcc2331101) (w 0x75c47048eb83ae 0x27960cb8152937b 0xef42bf85930de1 0x9341e686ff1272)) (q (w 0x1b2c04386ef03ae 0x82c346819d0106 0x20b437d89bd0dd2 0x237609c88dc833b) (w 0x82c346887f11a1 0x1ba441686fb0dee 0x7ea0cec19d137a 0x119c37c482d8276))) (q (q (w 0x102448784af0dda 0x27ae20f810d0212 0x1bb2511c89f121d 0x113c23386f5121e) (w 0x28ee0778276889f 0x54a52ec36113e9 0x12b42bf4a5f8232 0x2a2e231854694c3)) (q (w 0x24a2546c46913cd 0x1bfa494c6f30a56 0x4244b64a8f8b1a 0xe541ec4a91821a) (w 0x2a5601780a09527 0x263a54bc0e10d59 0x76254cc6f3090a 0x1ec447341d9844e)))) (q (q (q (w 0x89e517893110fe 0x1ac0f382230d59 0x14b4083810b00c2 0xdaa473c19d0dd6) (w 0x14b447386591072 0x20e62eb819d0dd6 0x20e2400c2511001 0x1bac296851506b6)) (q (w 0x20e6085810d033a 0x288a498c3150565 0x3dc47d4a23885e 0x239c41c82230d5a) (w 0x14b428a835b0bae 0x42c086819d0dd6 0x263c24286f88a2b 0x107c23184690de6))) (q (q (w 0x1ab60ce86eb0a5a 0x1bac10286e90a8e 0x2a6241cc61b033a 0x23ee0ce86eb0a5a) (w 0x188420c84c10565 0x1bcc37483ef026e 0x10e422286f50df2 0xae420f842f087e)) (q (w 0x2a6647d86f8945f 0x1bea54dc453089a 0x67437588390412 0x21a228ac5150d1a) (w 0x1bc209ac1351422 0x3bc08086cb077a 0x1bac104868d113a 0x131453e4839833a)))))) (q (q (q (q (q (w 0x29f609188409423 0x20e447382090d19 0x1bea41cc19d0dd6 0x107c41c8a9d8a8e) (w 0x12642c8862c9073 0x12fc14a83ef07f6 0x110437a86f30df2 0x291437d84310876)) (q (w 0x152c37b88390dd2 0x18b620f854d0dfe 0x1bcc50a85910269 0x10e437a86e90df2) (w 0x1bdc2178445087e 0x107c31686ed153a 0x1bfa09ac54d0dfe 0x20e62a6862d9192))) (q (q (w 0xbc54fc11b02b5 0x76c099859502ce 0x94437b81fd0402 0x284415b82cc9543) (w 0x1be437685911547 0x48c37a88fb1446 0x5640ad8137002a 0x674375852d06e6)) (q (w 0x28dc00b4aa5805e 0x23ec14e81230806 0x2a940e481bd0df2 0x1ba434688e7005e) (w 0x67437582070412 0x4d42a686ff0ab6 0x145441c86fb0c36 0x119454c4a378bae)))) (q (q (q (w 0x1bd451186ed08d6 0x14b410386e91536 0x186c09a819d0dd6 0x175c28a88390df6) (w 0x107c2274135946e 0xf34365444f93ce 0x1456128824f0dfe 0x3bc37883c30d95)) (q (w 0xbc0ac45d78202 0x169c1dd86f09073 0x82434685d704f6 0x1bac10386e90392) (w 0x96455145d7833a 0x28bc04a86ed052e 0x1bfc2c88aa104f6 0x1a340e485150bae))) (q (q (w 0x107c10382090dd2 0xdcc0ce86eb0dee 0x1bac296853e84b3 0x96409a8647033a) (w 0xfec17b82d084b3 0xa541f7803b1092 0x175e17b83fa8a2b 0x1bb437985150de9)) (q (w 0x107c21f84330852 0x227228ac6f90dee 0x145429f489d80de 0x81c10486e90d1a) (w 0x1bac296855b04b2 0x96609a8647033a 0x115437a89eb151d 0xe341ad836a8a2b))))) (q (q (q (q (w 0x1bfc2a689290b6e 0x18642da858d11ce 0x1bd422488fb0c46 0x151c28a86ed121e) (w 0x14b4086810b0a8a 0x4d4313819d0dd6 0x151a085c2590df6 0x1bfc51586f513d6)) (q (w 0x189c08586f9089e 0x42e12c86fb026a 0x1bb44878a2b0de9 0x1bec09a86270a92) (w 0x96454e435b84b2 0x115c10286e8889f 0x674375890f0dea 0x1bd4548862c8a2b))) (q (q (w 0x113c28a86ed08aa 0x42c346835b0df2 0x96437d81350c4e 0x67410286ea8217) (w 0x42c20f844e826b 0x9660ed81fa8217 0xd6e1828183094d 0xdba227c21b04e9)) (q (w 0x287c37e45158a32 0x3f413d45b78216 0x243e26389468c5b 0x263a0dac1b51171) (w 0x1bac29486f30866 0xc3c15b48b9833a 0x263e16682d11253 0x279e01d829508ca)))) (q (q (q (w 0xdcc2028a230dda 0x1a3410386e90a52 0x1bac2db86fb0412 0xfbc53e49eb833a) (w 0x106418a82b3089a 0x18841f78137089a 0x288c4f586f49447 0x1bec10386e906e6)) (q (w 0x27ae0ce86eb0b6e 0x12b437f82511111 0x43408484091522 0x266c52189469447) (w 0x28be37b858704a2 0x1bd451783bb0dfd 0x20ac45c84831446 0x14fc32386450c36))) (q (q (w 0x14a44f586f30866 0x8243468a0d0de2 0x42c37e819d0dd6 0x20e245cc5b70df6) (w 0x20e60e48453026e 0x242407783bd0d95 0x283437888b90df2 0x16dc37d82090d1a)) (q (w 0x1bac37b810b0dfa 0x232437d410b833a 0x42c29c86ff0a6a 0x16de1c687c08217) (w 0xebc3788a9710cd 0xa1c1b485b9071a 0x184c35683f70dfa 0x1024313862b0c36))))))))) (q (q (q (q (q (q (q (q (w 0x232437f84af0a6e 0x1bcc37686f50a5e 0x151c231846d08ae 0x42409a86e91296) (w 0x674375810d020e 0x1bbc1b089050df2 0x14dc4b641078216 0x187c47d84490dea)) (q (w 0x4242ea85d91056 0x107c48286f9021a 0x4244738a1a8213 0x287c37e88c90dfe) (w 0x1a3408586ef06c2 0x1baa083c547020e 0x41c37d819d0412 0x43610386e88213))) (q (q (w 0x1a34043802f1505 0x43408586ef0212 0x67437581070df6 0x960128692820f) (w 0x128a084c30514dd 0x108c4a0410b8b0e 0x4d621189a4821b 0x1f0a0cec47505e1)) (q (w 0x10844c642f1873e 0x128e29785f88893 0x273a2dcc52d0e71 0x149451845d985ce) (w 0x140e28185088bf3 0x2282113c591044d 0x14ec36645098b3e 0x19ce21986728c4f)))) (q (q (q (w 0x13aa0b5c16b02d9 0x14944f8416d8b0e 0xd6416a835689d7 0xd6629b844886af) (w 0x5aa224c25f1485 0x10ec3bd416b8a56 0x4644d6468d8862 0x1ab648d8a328d27)) (q (w 0xa2a1adc35b0179 0xdda365c5fb0bc6 0x14ec151835f00fa 0xca424288628d9b) (w 0x14d429d878c8dd3 0x1bb615184068dd7 0x6409846ef87da 0x219c4b8860c8033))) (q (q (w 0x27cc1ec46f1890a 0xa8c1bb46f38a7e 0x40405046f58a76 0x1be619586f28def) (w 0x1da237dc3951221 0x1b9a37ec3c3077a 0x1bf637e86d50776 0x241c3c084390ea1)) (q (w 0x1ba629586e88dff 0x190239cc4cd0b01 0x234c3b547c390ae 0x28d434748578546) (w 0x22e624289fe9143 0x22fe20e847d117d 0x234e197832b0ea1 0x6260c4819109c9))))) (q (q (q (q (w 0x231a473c137122d 0xf2c40442af855e 0xb82463c107078a 0xdba47dc3450672) (w 0x41c45e49078a3a 0x246e083892a917b 0x16c225cc1070971 0x41c2d545b1820e)) (q (w 0x608380008b57 0x173a2e8c1070ba1 0x41c2d745cf820e 0x576083815c8b5f) (w 0xfca083c1071011 0x1062404c1070512 0x24ae1f78137089a 0x5d60be817509f1))) (q (q (w 0x173e2e785c70261 0xb824a0c32909c9 0x16c4169494b8ee2 0x2636128898892db) (w 0x54a487c90f1111 0x104a4d2c159000e 0x14cc3c8495d92ba 0x181c1cc49cf8a62)) (q (w 0x4a420143998b96 0x12d418484e08c0f 0x17ea4f5c64d0c76 0x21824f8c3b90766) (w 0x2186100865b0266 0x1224f9c7b10b01 0xa5c50e4a1b8306 0x1e841e686de9447)))) (q (q (q (w 0xdf236fc251049e 0x27041b0852303ea 0xb7416c84810dbe 0x10620fac47f05be) (w 0xbc4fc46df888e 0x1ef62a687bc945f 0x41a518c3611501 0x75c4164a338916)) (q (w 0x28de14f8358946b 0xb642d283bb1295 0x17f216cc2df05ba 0x160216fc4650076) (w 0x7d6240847d03ea 0x148a23ec2a30579 0x75c23f848106c2 0x12062a6855c88ff))) (q (q (w 0x148e022829d002d 0x27e22fec1250825 0xd843e04a4381fa 0x80253ec3a514df) (w 0x75c0fd4a8f8106 0x5c40b983f49523 0x2a5e043820082e3 0x27da54cc0850701)) (q (w 0x12cc0834a9b847e 0x2a862a6855e953b 0x1722551c10f02a5 0xfd2000c6010002) (w 0xb643d045c99546 0xb7451842d98b1a 0x20ac30e813e8c03 0xfb432b865d0cbe)))))) (q (q (q (q (q (w 0xe5453d86c0827f 0x1c4409f855d071a 0xb643b0860108da 0x15342a3852b083e) (w 0x1e5425784850a6e 0x1e242c687a10b46 0x1e2646487a08d83 0x1dc41dd895b0ec1)) (q (w 0x151c3c484570bfa 0x1ca423f87608f2b 0x1e5435082050776 0x1c442fe87710f12) (w 0x1d8223fc54708ae 0x151c236860105b2 0xeec518876085b3 0xb74360877f08c2))) (q (q (w 0x1e742d287710a8e 0x15142c687a10b32 0x236451a42dd88fe 0xb7435082050e52) (w 0x11fc2a282d90e22 0xe2c15e416582ca 0xa1c47e42d987e6 0xe2e1c6892c85bb)) (q (w 0x14b41f681111241 0x594105879888ff 0x2042d846018e22 0x8742af407d80fa) (w 0x180435046c18aa2 0x1c4601e805e8c03 0x12242ae82e709c1 0x193431d86470cb2)))) (q (q (q (w 0x1e26127827a8eff 0x1ca40eb88e10c01 0x5943cc86a10412 0x180603a889082cb) (w 0x17f2350c12d0819 0x5940808729945e 0xd3427d47718ee2 0x1e6628584088f2b)) (q (w 0x7d43b883bb0f41 0xc9e1c9832683eb 0x63e0c781930811 0x5920c9c31b0591) (w 0x5960fa876112b6 0x1e4a0fac2571311 0x3ec36b476189c2 0x6a413c477181d6))) (q (q (w 0x26fc11a88148f3b 0x1a4118896e8f43 0x23664c686a880d3 0x3dc03448fd8d4e) (w 0x91c126816680d3 0x1e6a490c16503fa 0x255a4b7c4750902 0x100a4abc447097e)) (q (w 0x1cc24dfc49508ba 0xc642c04a2f9352 0x146c4094a35819a 0x161c2cf877894f7) (w 0x29ee53d85809547 0x1b7e1f784bf0dbd 0x26b63bb89ad0e41 0x1cc4552c5531199))))) (q (q (q (q (w 0x2aa628b83fa954f 0x2a9e3988587154d 0x2aae1f7844707f5 0x59a3d8c1650f61) (w 0x594124416782ca 0x214e0b288528493 0x18522f0c1650bc1 0x594436461582ca)) (q (w 0x21260b2884890db 0x22a243fc16510fd 0x59447448a982ca 0x192e0b2864a91d3) (w 0x251a497c165125d 0x594116494782ca 0x196e0b2865a845b 0x244a170c16505c1))) (q (q (w 0x59440b491382ca 0x25de0b28976902f 0x271a48ec1651239 0x5940b649c782ca) (w 0x212e0b2884a82db 0x20ca457c165115d 0x594113483382ca 0x28560b28a14844f)) (q (w 0x992484c1651211 0x594432426582ca 0x294e0b28a5290cb 0x142252ac16514a9) (w 0x5942ca450982ca 0x23ee0b288fa8b2b 0x21e24f9c16513e5 0x594487487982ca)))) (q (q (q (w 0x5960b28860921f 0x7d636781f50e61 0x1a2a430c87f03e5 0x2ab63f2869901e6) (w 0x1ae2557c2311035 0x1ae2558c0f70202 0x20c4bc4aaf955e 0x159255ac1d71567)) (q (w 0x1cba467c971119e 0x3ac3374ab7954e 0x7243c4466f81e2 0x191c32c88ce9573) (w 0x1aaa467c4850a7e 0x2aee3b886b901e6 0x1ec255ec13310fd 0x2afe13b827d037a))) (q (q (w 0x117c08e849907f9 0x47424c84029583 0x146c2be4ac388be 0x1fbe04182610fde) (w 0x9ca40ac2511029 0x8ac2ca4ac58b2a 0x3bc4078abf158f 0x9ea407c5870d9e)) (q (w 0x8ac564c7b10b2a 0x2b2e2c38abf046e 0x1652566c2ed09c1 0x2b3e13e8277048e) (w 0x8ac4a3859512d5 0xfb41fa496b959e 0x864061808a95a3 0x30e0b2816703b6))))))) (q (q (q (q (q (q (w 0xfda10cc44d14e1 0x98c39c4a7187da 0xfe624283f895a7 0x2afc11482351591) (w 0x12c02a42298b26 0x6dc0e08166957f 0x7060c68106836f 0x1e42564c12110ed)) (q (w 0x2b1c3c44ad58c42 0x2b160538ac48f13 0x9d40d981bd0185 0x1ec40b240c384a2) (w 0x1c84141876a82cb 0x2b6608783f495af 0x1c8a56dc2f70595 0x260c0fe4add88ca))) (q (q (w 0x59a56fc07f00f6 0x51c1ff4ae1848e 0x147c3f94147829a 0x120c1fa4ae383fe) (w 0x2b9e09b81fa95cb 0x167c0798789159d 0x9f40de824895d3 0x9345704a3b9476)) (q (w 0x188446b892a95c3 0x2bb62d3886495d7 0x21be124886f02cd 0x138a562c8a91589) (w 0x114c5714aef896e 0x117c24a8aa895c7 0xb9c15e4a07940e 0x23a40d988a89553)))) (q (q (q (w 0x21ec15f4acf959e 0x2bc646b841890f7 0x2bce2018109002d 0x2bd60eb88e310fd) (w 0x150a57bc4850e45 0xd143044af988ae 0x132427d43458672 0x2bf607c827295f7)) (q (w 0x194c2b582f707c1 0x2bbe0c58aee8ad7 0x28ca57fc58d0f21 0x95c52c4a338912) (w 0x182426885809603 0x2b3a268c5210152 0x131c4364acf81f6 0xb82436c8a9046a))) (q (q (w 0x1eea1cec39d0752 0x4dc0ff8ae31262 0x1eee15183588753 0x1602571c4cb0565) (w 0x100a581c0cd0ffa 0x2c1623281230532 0x2b62152c2a512d9 0x1134544496d8c3a)) (q (w 0x2b660d484e49513 0x2c1e072832f07b1 0x2c262ca826b04b1 0x8a2585c33f09fd) (w 0x22a413e422981f6 0xcdc26b4b0d81ee 0x2c461dd8774961f 0x2c4e2ad87e90b3e))))) (q (q (q (q (w 0x1e2607787891475 0x28ee1dd899f0f55 0xf3458ac98d0f55 0xef451d86e2962f) (w 0x127457082749477 0x154c0614b198392 0xe40ad40c392d6 0x65e0cb88169637)) (q (w 0x15f4085c10b0f61 0x13b6276891c902f 0x20b258ec2050825 0x8022d6c1fb0b5a) (w 0x14ec37641a18342 0x2c7e26781668ddb 0x1e8a590c49d0f61 0xffa591c783086a))) (q (q (w 0x9d2095c2990256 0x10ec3b54b258366 0x81c2094b278e12 0x2cae2ca81589653) (w 0x1062444c4cd1111 0x10ec3804b2d899a 0x11043c54b2f8e46 0x10448d44418e1a)) (q (w 0x66c46e491b8166 0x2376578841a8337 0x1a4c578cae103f5 0x2222598c1d7026e) (w 0x22264a382370f62 0x1b62599c69315c1 0x269259ac76b15d2 0x2ba43674b378266)))) (q (q (q (w 0x1e04214877a9673 0x59c43c8b2c9677 0x128614884a090f3 0x15cc596c49d02cd) (w 0x15bc28b85550986 0x109e2138ad0967b 0xf9204cc0830131 0x20fa1cec9fd073a)) (q (w 0x12c454e483f81ea 0x9840418b02953b 0x286e1828a1a95a3 0x1bba240c5250901) (w 0x149451346ef8a76 0x1ef629b87bc944f 0x11fa44cc52d1131 0x149c44b447f8842))) (q (q (w 0xfe629583f89607 0x2002576c0fb15d9 0x14ac44b48018b22 0x28ce23a8a32912f) (w 0x2a7258cc59d1631 0x95c3d04a9d88ee 0x2cfe294853e8f43 0x30a562c0eb1589)) (q (w 0x114c1d440c38b0e 0x1bc621a86f08753 0x134209fc42d027d 0x164443644d18a36) (w 0x233e29388ce90db 0x1e82377c4250ddd 0x15d456f47a18b22 0x2cfe2988b3e95bf)))))) (q (q (q (q (q (w 0x21b2131c26309a1 0x10cc46744d18472 0x15cc2aa8b2c90db 0x146c10148cf8ade) (w 0x24ac4988620965b 0x92449a886e8c43 0x1c2c211870c90df 0x10c4389468d8d1a)) (q (w 0x10c43c8470b8852 0x147c0fe470d8e32 0x6dc0b088789263 0x1c8c2118724836f) (w 0x1fe63fc876c926b 0x1a725a0c0831261 0x59a5a1c69b0846 0x1d32116c22d130a))) (q (q (w 0x1dea4c2c4390846 0x26164c2874b085e 0x15ba4a6c94d1675 0x76c43c4b3b8a2e) (w 0x4dc3d881fb0a3e 0x2d160d18aea90f3 0x2d1e39584290e49 0x8b409989e503f5)) (q (w 0x48420185670ad2 0x8ee564823b03ae 0x159e3a884290e99 0x7d61dd83bd03e9) (w 0x1f7a46cc3bb11b1 0x441b849e59112 0x2d2e14e888b1693 0x1f1a5a6ca1f12b9)))) (q (q (q (w 0x2f2321c5530c86 0x3323e3c04500ea 0x112c4204b4f809a 0x65c13e4b5187de) (w 0xe7c4e6419784ee 0x2be62cc8af8939b 0xdb4004801502a1 0x14840ed8595001a)) (q (w 0x2d4e09b824f03f6 0x2d560e48b1909fd 0x2d4c5abc3bd0dc5 0x251a5a9caf90eea) (w 0xe9459e81c9166e 0x24e446b4b378b3e 0x2cec28d84190fe6 0x26923f9c1370ade))) (q (q (w 0x4dc59b87f304da 0x167c4b583a513ca 0x2ba458b86e28fe7 0x235e5a68af916a6) (w 0x2cde1f781231115 0x292a59dcb451255 0x25ac367867101a2 0x14262cf8ae90a12)) (q (w 0x1c7428481f50e41 0x14fc32885bf0412 0x107c22c844d12ce 0x222406145098a6a) (w 0x22260e489a48187 0x1c84525c3bb0e61 0x14243f980c30412 0x142646b8b4d06e6))))) (q (q (q (q (w 0x1fce57483cd0d15 0x30e1b980c30d52 0x30e06188d90d31 0x1382284cb4d0a12) (w 0xa2415248d7887e 0x2062152c2c30582 0x8e41d7856f0a32 0x19403082090d8a)) (q (w 0x17941464b3d8a12 0x2cf41048b12968b 0xf3459c87209627 0x7d6589895d03ea) (w 0x293432a4b3995f2 0x2ce458e4a4d8b2e 0x1d4421b874a9673 0x27c526443d887a))) (q (q (w 0x293618882e0813f 0x18404f83bb0e41 0x7d659c850903ea 0x2be65898af91639) (w 0x2be40fa899f0e61 0x2c4e256888c933f 0x7d43988587133d 0xeac170499f95f2)) (q (w 0x154c2c287ea9673 0x1cc41d289e4967b 0x1c820facaf903ea 0x267c36781f5077a) (w 0xe7c59c41f595f2 0x3c0048056933f 0x2ce62cf865495f3 0x30e0fa80c312b9)))) (q (q (q (w 0x1aa25a6c1371111 0x27c34c8b538776 0x7d428480610186 0xf3436b409f931a) (w 0x1426100824f0187 0x146c59d859f0ad5 0x4dc1d281ff0402 0x24c2cf896a83ff)) (q (w 0x7ec59d8b388ad7 0x7fc2b589450a42 0x15ae04f85fd026e 0x2ce609b85090ef1) (w 0x2ce459dc0830185 0x15ac3ba87791652 0x25440ff456b813e 0x15ac39887210bfa))) (q (q (w 0x167c0cb41ff813e 0x25461a182e08ad7 0x2826080859b1411 0x5b22f0cae10bc1) (w 0x9b457d416d84a2 0x27d259cc9470ad2 0x125414a845d150e 0x2d6610486a2950f)) (q (w 0x266e4cd8b2104e9 0x1eaa590c1dd12b9 0x14840fd4b5b8776 0x11ac1998b5496bb) (w 0x46608c81ec96ab 0x2d7e34180230ea5 0x243e11b87b1121d 0x2bea503c29d140d)))))))) (q (q (q (q (q (q (q (w 0x8ae1158947115e 0x1de257dc20b0d31 0x1e2436b816d079a 0x233e4a388ce96c3) (w 0x2d845b1c2090d31 0x25d64ba87750e42 0x202c0d383131671 0x7244b5813315c2)) (q (w 0xe7c4a584c902be 0x1e2406141a78756 0x251c0e4899b0ef2 0x95c50b41a7834e) (w 0x1e261a184fa8993 0x2ba4570808b1041 0x1ec44b9482182be 0x266e3bc864312e7))) (q (q (w 0x1de250bca610c4d 0x1bc32a4aa5954a 0x2ba404581649673 0x5961b983a50c86) (w 0x159a321c209154d 0x28340b245678e0a 0x2d864de87308e0b 0x2034090851b03d9)) (q (w 0x129c48a41ed8466 0x194c28d82330232 0x3f44844653874a 0x1a6446f8720901b) (w 0x2456384820b1652 0x2ade2ad8b29156d 0x260c0388989145d 0x7741de820b11fa)))) (q (q (q (w 0xeec209855b156e 0x28be04189549313 0x24522b7c9c90add 0x146453249159312) (w 0x1ac07b835b0ae2 0x94a1adc239075e 0x167453542538106 0x6d402684d68ae3)) (q (w 0x13e40768035112a 0x6d61d4879081db 0x3b21d4c9bd12cd 0x113459b40ed8396) (w 0x26f440787308397 0x11dc377878689f3 0x11d423b8760901f 0x17340c882a88ec3))) (q (q (w 0xaa640786ef1286 0x1e42407c28d0579 0x2a3c09681371286 0x263437e87851306) (w 0xea429f86451056 0xeec4c4853506e6 0x178c4f843a9877a 0xaf41758895901e)) (q (w 0x14fc32785f50de6 0x3b434349c98a6a 0xa8c4e4831b0656 0x117c24a8621036a) (w 0xfc415c808d004a 0x1bf41dd80830f3e 0xa8c56a40ed86e6 0xca43d341b5853e))))) (q (q (q (q (w 0x23401280ed1392 0xeec0da879f07e2 0x1cc4403828281db 0xea44c680ed0a52) (w 0x51a076c3bb1312 0xaf45a08273050e 0x6d44c18955128e 0x17d41eb83bd0752)) (q (w 0x14d4294853f0c9e 0xdcc37e808304ba 0x3444c483bb131a 0xeec4c484f901da) (w 0x3bc44e40ed877a 0x3b44c686fd0eae 0x3b64c483730776 0x23620a3c9bd0d21))) (q (q (w 0xa5416540ed81da 0x149c29f41b588ca 0x14441ba84068507 0xeec32180ec86eb) (w 0xdd4125840a81db 0xea614f840c86eb 0x8cc599859d1015 0x3b44de898889f3)) (q (w 0x190e232884081db 0x1a8a403c209168d 0xb3246cc69d0852 0xa5401d82df1252) (w 0x25342b388d91253 0x135c27b49c9883e 0x4cc4a38b1916aa 0x20c40e4859d131a)))) (q (q (q (w 0x3b420f89850076 0xeac1a848319312 0x203427b8311140e 0x12540e4859d0ae2) (w 0xdcc4188929101b 0x3b420f898907a2 0x13e410489349063 0x20c407689891686)) (q (w 0xbc453b8a4c9063 0x7242ce857109ee 0x2624418841f092a 0x107c444449581da) (w 0x262424a80ed026e 0x1c94217871c892b 0x1a7421786948ae3 0xa5411d88069063))) (q (q (w 0xdcc4a685671392 0x1254076841f1312 0x2cac12382588477 0x4dc20f881f0076) (w 0x2cc40fa42598dfe 0x262412c81f5811a 0x2cdc24a80ed0476 0x2624076841f0476)) (q (w 0x8ee2fe891481db 0xe72054c3630151 0x1cc41e686cf01e6 0x16740d3897484b3) (w 0x1fda0d3c0ed0a7a 0x26940de826d094e 0x1de44cd8acb0756 0x250c3dd812d1546)))))) (q (q (q (q (q (w 0x1d2429f86451056 0x8ec29a853d08de 0x1dcc3b585270ff2 0x99c4f7439d81da) (w 0x5a24ac521128e 0x15b42538a1b02fa 0xa5c1b68519092a 0x25ac07e803b06b6)) (q (w 0x22720bec3ab00de 0x2a8c1e68699155a 0x69c1ce8a2302fa 0x5f611d80ed0d32) (w 0x233c1adc3731041 0x8ec504859d074a 0x167c59c439d82fa 0x1f0424a856e894f))) (q (q (w 0x19541d2896b0026 0xa3c2b744958b3e 0x12522b6c6530466 0x5f611d817d073a) (w 0x13e41cec2090e41 0x1256076817d0476 0x5f4467808d06b5 0x167424a83a50476)) (q (w 0x12565518aa486b7 0x14fc322882b06b2 0x1dcc3a485270546 0xd6607685350ed6) (w 0x26f438e87bb0e55 0x1914415820916c2 0x59429a85270a7e 0x13e604683590b3e)))) (q (q (q (w 0x13e43c283cd1669 0x3b41ac859f02ca 0x26f41ce4359811a 0xe760be823b01da) (w 0x13e62cf83a50ad9 0x59427c820904b1 0x8ec1ac839d0b3e 0xd6c4a6817d011a)) (q (w 0xccc19f82e082cb 0xa8c366800082fb 0x20415386268003 0x9661d28a068103) (w 0x9ea153c0ed0929 0x1aa4080856b158e 0x2a8c15383a50e0a 0x42c3bc435981da))) (q (q (w 0x1c1453386a88217 0x2a8c1ac810b074a 0x42e11d816501da 0x1b5a1acc45f1019) (w 0xf3403d812d12aa 0x1dcc2578627081a 0x1d24151853506b2 0x14fc322882b01da)) (q (w 0x14d41b9869913ce 0x14a40b2823b01da 0x167412c43598216 0x167c080896a84b3) (w 0xd6408587f30476 0x24a434c410b8476 0x272421782590e92 0x1c456b4259883e))))) (q (q (q (q (w 0x42c1f886990e42 0x3b411d816504b2 0x7b21acca0d06e6 0xd640a3435b8b3e) (w 0x3b41b982590216 0x26b2085c1650476 0x156c10487210242 0xd6c398414781da)) (q (w 0x3b455183a50e0a 0x5940858209028e 0x2ba44a742598476 0x8240a383a506b6) (w 0x8ec0b2810b04b2 0x3b4506876c8217 0x59a0a3c10b0d3a 0x155408c85951386))) (q (q (w 0x1c941198a730a36 0xe9411d859f0412 0x51c08580ed0eda 0x46612388868217) (w 0x26f4153857503fd 0x42c29e8699034e 0x2212076c91501da 0x7d40764147838e)) (q (w 0x129a076c10b122a 0x3b4085809f1412 0x594598810a82cb 0x4dc54841658476) (w 0x3b4506809e834f 0xe941ad410b8216 0x594076823b0216 0x42e51d877481db)))) (q (q (q (w 0x63db882b0001 0x42a0b2c5af0ba5 0x156c3f4410b81da 0x3b43ba83bb01da) (w 0x15142cc810b8216 0x134a085c5fd0216 0x5840b341f5862a 0x155c2ac84c3082e)) (q (w 0x12fc50a857b0a2e 0x1d820b0c2510b22 0x2c720ffc7930652 0x1e5a11dc54708ae) (w 0x82439342599192 0x82c470870e854f 0x1e7c12c82a703ae 0x9663af895b0d3e))) (q (q (w 0xf82153c2ab14c5 0xd6619b859b074a 0x298a1adc2a70e9d 0xe941f0839d861e) (w 0x7b432944578b2e 0xe9410487270bfa 0xd6422b87970b3e 0xb543af895b0d3e)) (q (w 0x19fc08183e283db 0x235c1c6831b065a 0x193432c863b12de 0x11dc23a8a270c8e) (w 0xd6c3cd85250a62 0xb3e15582ce86b3 0xfbc15884c10839 0x1c3c3c3877d026e))))))) (q (q (q (q (q (q (w 0x1d3c222842f0872 0xb3e19b841f059e 0xa7c15884070f0d 0x14fc322882b14c6) (w 0x1494298847908ee 0xd643c982cf0f36 0xb3c4558796859f 0x7b63af825903da)) (q (w 0xa6c167c39b05c1 0x1d7c1b088330f82 0x268436e41ed83da 0xe3453743598786) (w 0x7b41ac876e86b7 0x2ae20f6c75f04b2 0x26942fe42598b4e 0x127411b857286b3))) (q (q (w 0x1a5c104876488af 0xf4458b87e088eb 0x11de50080ed1416 0x11dc38f8a0108ea) (w 0x2ccc592822c88eb 0x167c23a82330d26 0x8b653e83a50bfa 0x1d6a1d2c31509f5)) (q (w 0x11d638387650876 0x107223bca0d0459 0xad223cc37b0a3a 0x14042b24495861e) (w 0xe8405444a78ac6 0xa5423284028153 0x11f6215847c8983 0x130e26582b1082d)))) (q (q (q (w 0xde33880370e39 0x59c435821311ed 0x112413d827702ee 0xe54496421384a2) (w 0x3dc2d188648893 0x14060ed88ae89f3 0x15562a8854f1465 0x13822b1c11b02a1)) (q (w 0x22a413b456b953a 0x27a4083456d81f6 0x96607982588adf 0x2aa22b9c0ed0e3d) (w 0x137c407459785d6 0xc2c08344df890a 0x1ef454d86268617 0x6c22ccc7cb095e))) (q (q (w 0x74203416582ca 0xe3c4ef401d8812 0x101e2fb855c8363 0x28c22cdc39b07c9) (w 0x9442bf459f85b6 0x16be2c982b5062a 0x15722e9c08910dd 0xaec1f945f78912)) (q (w 0xfce15081068577 0x194e0eb887f03dd 0xa1612882851199 0x15fc13d866704ed) (w 0x199e57781068cab 0xe5c1c8821f044a 0x105c09b84728d27 0x6dc20b4473883a))))) (q (q (q (q (w 0x114c28b85570ab2 0x6de2c787eb097e 0x1436282850d06ed 0x2122165c3410595) (w 0x29fa1a0c2c70bae 0x1a4c32045d78a3a 0x12142a6848113d6 0x19143e586470cb2)) (q (w 0x1bf2349c64d0c76 0x14fa36ec0ef06e6 0x14ec00046ff8876 0x47c39840018042) (w 0x1c3e09287188e0b 0x269c065819f03f5 0x1b9c43f826904e2 0xd841b18769077a))) (q (q (w 0x1c3c00a877906da 0x1eac2a281eb03d2 0x7ae1c983d883d3 0x7a445b470f8642) (w 0x2d220f4c7310e0a 0xc4c02a4761802a 0x1e1e07c877d80be 0x1aa23cdc1b91151)) (q (w 0x3bc37e47f3963a 0xdb405083610fef 0x1de40378007002a 0xd52406c8ab100f) (w 0x20343f9482185ea 0x14841b647f38f56 0x7ec0a58546901b 0x54008880c9067)))) (q (q (q (w 0x1fcc05f89831066 0x143c32047f38f56 0x54008836c8a1f 0x1fcc0f4480d86c2) (w 0xef4406876883d3 0x1b9c2a285a50ef2 0x59a0f4c1e90f56 0xb823f9c92103b6)) (q (w 0x1e1e1d683a10f0e 0xeb4419c3a105c1 0x21be158837a90cb 0x1d84443c3a3059d) (w 0x82c49386a89113 0x22745948730913b 0x22760f48719002a 0x256c35482090e09))) (q (q (w 0x1c6244ec1e9113a 0x7a410582090e0a 0x14941ca86f883d3 0x4436e8a948df3) (w 0x4454a46dd8ef2 0x22743b486dd0202 0x1be236ec1e90d52 0x201c35446f981c6)) (q (w 0x7a636e85fd03d2 0x79a146c2e50519 0x187c2da865f0a1e 0x1214296868f0c46) (w 0x143e2a4875685cb 0x151230fca790bf9 0x1b761e886238fb2 0x1f02382c58f1355)))))) (q (q (q (q (q (w 0x2c2a1b2c3650736 0xb6c1d84719893e 0xaac170480785aa 0x13062608722913b) (w 0x1c7a0d2c1a500a1 0x23042bd48cf94c6 0x235e1d182e09183 0x274a0d1c1a302cd)) (q (w 0x287c39748f78bce 0x248604486ce922b 0xcdc4a84927907a 0xf9447688d6866f) (w 0xcda46bc3e50736 0x6040d148ed8b36 0x23b410884ff09fa 0x17f40e4827b04fa))) (q (q (w 0x8463ee87bc8347 0x1cbc29287250a6e 0x13a3eec3730ae6 0xf3436780cb0626) (w 0x6cc0e38595042a 0x8fc1f3827b04ee 0x68c3958b470fba 0x13e2fe88ab0e5a)) (q (w 0x13e02780f3129d 0x121438e82df0e45 0x138c338831b065a 0x68e0d481c709ca) (w 0x1c8c2418b411449 0x9cc10d86410abe 0x1cac292854d0346 0xd020d1c0f3047e)))) (q (q (q (w 0xa7c3e283eb052a 0x62c098840d0812 0x14dc1f1831b09ca 0x1cbc39288750a9a) (w 0x2444391838d0e56 0x20ac32386590c82 0x17ec2e3864d0c76 0x1f2c1e287270796)) (q (w 0x14fc3bf871b0c8a 0x21d439587250a6e 0x1cbc2a68525168e 0xfea098c3730ae6) (w 0x1c8c0c7829507d6 0x120c2428a330e3a 0x6a433884e30be2 0x86c1068273028e))) (q (q (w 0x68c34880810262 0xf341e586cf01e6 0x18ec1e28577047e 0x193432c882b0f96) (w 0x4f429f86470c8a 0x153439285370e36 0xdcc2b9872f0a4a 0x169c5a388750e56)) (q (w 0x17f4455872d009e 0x187415d87da809f 0xfb432b865d1056 0x4c60e3885a8103) (w 0x1c7a0c5c1db1059 0xf0c36783bb1342 0x1c8446487310347 0x856396820d9156))))) (q (q (q (q (w 0x61c2b285550ac1 0x21aa15dc21b1152 0x13f417084c70e32 0x15642ab88af1422) (w 0xd06280827485bf 0x13f607b89491619 0x722aac3c3124d 0x17c6415856591ee)) (q (w 0x3ac32581bb1151 0x1e6c489464b8c2a 0xcfc50c479b91d2 0x125e24b8aaa867f) (w 0x15c42228b370e01 0xb323eec41f0e3a 0x13cc0ad482d8066 0x20b41628123160a))) (q (q (w 0xcc16842c5852a 0x1c04162c295058a 0x26743928b470862 0x2cba279c41f0fba) (w 0x13cc4798935169a 0x82c38044f3883e 0x1bc00886910432 0x8661b0829d06da)) (q (w 0x1c823eec0110801 0x494390482d8bfa 0x23b637c867090b7 0x69247bc0890705) (w 0x842d541a58632 0x1c7421f872a8633 0x24a654c86ce8b57 0x1942321c1230c85)))) (q (q (q (w 0x15ca45ac023116a 0x14c45534949873a 0x267a4a6c0e10de6 0xacc4ab49499292) (w 0xd3c2b8896912ab 0xcc415782e092d7 0xcdc19885aa855f 0x16ae17a839b05c2)) (q (w 0xbd417083111255 0x15c438e84450e02 0x25ac525496f92d2 0x1c8417a896f05b6) (w 0x25ae279871f0b56 0x23cc14a83ef1091 0x584398496f883e 0xbd44b7841f0776))) (q (q (w 0x16ac390894912d6 0x292a4b7c4f30e3e 0x10c43808ac3138e 0x13cc38f8721052a) (w 0x25bc3928935168e 0x1f3a2d5c96b0b56 0x1cc412b85810a32 0x1b3c348806b0776)) (q (w 0x19c437983bd01ca 0xcc419a87210762 0xe3418d82e10622 0x2524397852505ea) (w 0x267438f85350b56 0x13844fa8af692d7 0x95c2c084ad00de 0x1a4431d83bb0e62)))))))))) (q (q (q (q (q (w 0x14fc07086cf0c9a 0x1c8435886f3077a 0xd8c1cd83a1070e 0x267438f853512d6) (w 0x16ac292838d0636 0x25ae39589490e5e 0xbd44b7c9d914c5 0x21bc167497592d6)) (q (w 0x25d617a897506c2 0x1a4c391844d12b9 0x14743df84170e62 0x14fc29e87270e36) (w 0x3324c4c5250e56 0xdb24cdc07b049e 0x266c04880611312 0x37c0118925050e))) (q (q (w 0xc4418783130ce2 0xe6c35882e111f6 0xbd41ed83dd074e 0x193c2fa86510b7e) (w 0x25d438f85350a7e 0x1cbc292872b0b56 0x25ac38e86911292 0x95c12d8a549313)) (q (w 0xc4440387310576 0xd3c1ab83bb060e 0x191c32c89890e42 0x25d438f85350a7e) (w 0x149417a838d0e36 0x2524397872b0b56 0x864391497592d6 0xef41ec871f148e)))) (q (q (q (w 0xe3418d872101b6 0x1a444a4872f0e56 0x25724c4c9750d9e 0x11e629e8479026e) (w 0x24ac03182a50e45 0x16fc2fa8091078e 0x194432785fd0d62 0x14d403f853f074e)) (q (w 0x8c06c84790e3e 0xc4418783390ce2 0xc6c393871b060e 0x252439785ab0a4a) (w 0x1b3c4b5871d0d22 0x2624167898912ea 0xbd4167406385ea 0x6ac0d6856e81b3))) (q (q (w 0x139c285854f0aa2 0x196430d84851606 0x6b6326863b0c8e 0x1c6c0d6892b0e45) (w 0xc44183831b0e4e 0x1c7a0d6c3390ce2 0x6b429f85350e76 0xe3406c830f0bfa)) (q (w 0x1cbc39585ab0a4a 0x18c4b5871d1292 0x1144bb805481b3 0xeec367873104b6) (w 0xc4c1888721077a 0x201c1ab80f50052 0xbd44b580d9069e 0x2764467894900c6))))) (q (q (w 0xa64b582f501b2 0xa4031c39b066d 0x6b62c887ea81b3 0x1ac40708a130d21) (w 0xb8212dc3610742 0x14c4379825b073a 0x149417a838d0636 0x1cbc06c87210b56)) (q (w 0xe1c0d6425b9292 0x1cc41ce82e1054b 0x96e01482f504b6 0x1cc415287a10761) (w 0x1c7c1de86cf0776 0x1c8401482f504b6 0x14c94901b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,68623504908040331697814292929934729225),(1,96768366002317),(6,96768366002325),(12,1324083581899038729),(14,59489565169092874325779411905010057288),(18,548888),(20,8523391172482507415604),(27,6641516992599805034512),(33,1747438439814529037),(39,70126184053331279255101492),(49,132506252452049),(52,120958427046041),(54,110513066606745),(57,103366241099933),(62,1842020080779730967),(64,63306876910825187903366614014541570121),(76,720663361822556296),(79,1139537711398584407),(84,140202430685341),(86,66498963579883554308522124),(91,16846127252),(92,66497856896837421320347796),(93,66497856896837421320347788),(96,703177749932507119473033191444),(97,1008893186473197655),(98,62870636590030026458628232),(118,16979533911),(127,815249399357816980),(131,262470492037476332793191841836),(132,138554573168781),(133,16979918935),(134,13208413748962578186278),(138,1315079681447624741),(139,1315106069726691365),(140,137451571470490),(146,1843241),(147,125906699329709),(149,1044961022799585461),(152,127554691563665),(154,13208413752811003355174),(159,7727890247903576009709022910128169),(163,855787294636105873),(174,1769972931565568044),(176,140203907678439),(178,32038674262801896899411984),(179,12483674284),(181,114861087508177387602190381),(182,17114833137),(183,14020088509750529368109),(184,107598678058756990325727277),(186,8892402627796626940069),(190,132505782591689),(196,13577312602188096593959),(197,1035932380450635944),(198,108203214755541699464142895),(199,108203214755541699262930991),(201,905332389907071057),(203,1153060607593250976),(205,1044962122512343215),(206,1837528577592639554),(208,131404391637142),(209,98964570120244),(210,16040312975),(211,127006345175209),(214,140204511731943),(216,14020088509751603503195),(218,8449545644995675234440),(219,1148550411634614441),(224,32702415023542671729334191421990178057594792714284),(229,15504023721),(236,125906632220841),(244,17047003262),(245,12987070831176628936736),(246,876630),(250,1080995317645107374),(255,13577884560991651110985),(262,16711581748),(263,130870721258093759498174490),(264,2576175541247943486333639845535806),(265,1153061707977646240),(266,12080578612),(267,139654620700759),(268,8523427204578061262900),(275,140203907260576),(276,140202833420445),(277,77380587593334830743019709),(278,16980385944),(285,136904700239897),(286,1135011022027219100),(292,12819202207),(293,13503584177088541343783),(297,10671562888),(300,132506252026015),(302,96218006151318),(305,5172628533689108663350128387793016),(306,17114833056),(320,108205022599515166208704582),(321,1693419988264484965),(322,17181958294),(325,178125984563269),(326,178127595249733),(329,1044949476518207624),(336,108203214796074095909396553),(339,14430101705),(340,3992146471252161624255490651304732565120294978),(343,8523409190181498618057),(349,7707783638177435263216175209365570),(354,1085495068914688169),(357,70125261608051102956265608),(359,123709890871500),(361,15053020595190753755202),(364,2353026940507877404997256078737476),(366,9932873797),(367,77380661425349872244621513),(368,14631420108),(370,309519165776233357734404456468),(376,2072795),(381,14094540948),(389,262470491963666838500216782892),(396,14647043593583743614985),(399,123314603042287727034376258),(403,12987070831176427241489),(411,132506252427473),(415,77380144830940816575373488),(416,1153054008510218419),(418,9150598490336890331256),(428,127558449758374),(429,1761373),(434,15101288663),(442,4081523676618269354056376563383321140663009350),(444,1035946125956800680),(453,4482726996960209666830567738048560),(460,262472305979671133941301526556),(462,14430118095),(466,77380144848943670346965168),(468,108206203191135883687157798),(505,32702415033070910310111986987623380248706257633324),(508,107599010140684363212816420),(515,7707882694237168135828368356442204),(519,1040442026183934116),(520,8855513643798457016494),(521,1376296),(531,107598678076772488547999780),(542,1080989268317118505),(544,8855473075661977755750),(548,21104030021522241194728415153336221725),(551,140750240481341),(555,1153060609002799277),(557,16712081637),(569,614090803816416130059610947782),(570,9150611998933997396054),(571,2072801),(573,76171182140357687318487176),(574,99136086636478846428848196),(575,107599010140683813456879657),(576,14020097521899533074524),(585,2271899778577775274351287710793772),(586,126457864585415),(587,1085494519158907076),(589,1153061709319905485),(592,9335097462319832735945),(593,107598382910851808959569961),(594,1135039063399366860),(595,1711436585126035516),(596,1135039063399170220),(597,1135037413527748780),(604,314470321470415540720478142508),(606,13503584177088541343790),(608,71334039759121605213323316),(609,9408884439714182652111),(612,1153061708514320543),(616,77077913376036608451936413),(617,1080995317645164718),(618,1144046262788145329),(619,1144045712428351662),(623,54504919637412299927881254596147462193),(629,5172484903929500846065002436067366),(630,140203907686577),(633,968372884052189236),(634,9445818464106941382829),(636,136905372180633),(638,1153061704151834777),(640,16174702769),(641,4612231011163079073852),(644,8264889025031918321751),(646,1540298698364862486),(647,1144051210724032584),(650,138003474841748),(657,8449347462419459481736),(676,16712081609),(682,968372884454776884),(689,792728653515767944),(690,267899006101345203906108404914640204904977497737199682),(691,1080990367828877417),(693,500914421643819640010504582637496452988972),(694,1153045212417081501),(696,8486403092796035375156),(697,1139528365549494324),(705,17114833145),(708,17114800369),(709,108205022599511867673821254),(714,12483698857),(715,12101532537847171063878),(716,8377046200789189599088324385628230),(717,140752589643936),(719,126458535796936),(720,136905372795105),(725,8154402231865909780532),(726,9445768898119808204968),(727,1148544363917803719),(728,224854557212678),(729,137454121795771),(730,3547445),(731,1720413),(732,14020097521897922011165),(734,2109568691251538281200733216997384),(735,3547417),(736,3547421),(737,3252517),(738,3350821),(739,3252519),(740,59155351767262780600931854200850915426),(741,14352044320389790793794),(742,14499618272979467206722),(743,32038674249289998237229062),(744,1819512527466643500),(745,7932874658802616737937),(747,15369789593),(748,37783433336941040001228877),(749,7674606730970861240456),(750,14942340130748496445506),(752,15503556758),(753,3252549),(755,3252551),(757,38388006967746293205008422),(760,309054892208583430082724169803930734738488558147403842),(761,900799097895395409),(762,3514697),(763,114852565098911132782657613),(764,13023964332520066842716),(765,14610298737421724516418),(766,1843368),(767,1085493419378811016),(768,15369732253),(770,272378244514514778272773226518),(771,1062977070777794733),(772,1117012568181407864),(777,3514721),(778,140749300818077),(781,3416421),(782,3449189),(783,16711999713),(784,1040457422366900393),(785,16711123040),(786,2535603293493525574025291447631910),(787,124825649627337670324174870),(788,3481959),(790,1153025970023899281),(796,140754334113952),(797,3481969),(798,10738671766),(799,16711999689),(800,14020088513050473963580),(801,125909249630377),(804,13909975503810734030908),(805,140753662894237),(809,12148129940),(810,1153061709185269920),(812,3416445),(813,140199679328406),(818,14130714927699797540944),(819,2341928568337607267378997527106624151769555512739267821612),(823,88521356574736),(825,37783396506509884636545092),(826,103365905481887),(838,1035953269896061033),(839,107598678099293235598630948),(841,513166913346809106055698241195081309110301),(848,108205022599515166275854406),(854,1035937876733272169),(855,309520072839514945129158246432),(864,14020088509751603191861),(869,32039854985043498058162242),(870,12618036865012607426579),(878,16711950460),(879,1148550411634647206),(884,309519165702428384634585186336),(885,136354877857879),(886,108202919607636519910301769),(887,13208364209366677250121),(888,309519165702428384634584989728),(889,299617157098853710880593018912),(890,12618036865013211799574),(891,123705326993544),(892,309521584181288440345229762577),(893,38388007003775639711350813),(894,139652339318881),(895,13872496543863466139689),(897,981897982155882520),(898,77077913376038260135559344),(901,1080956277666685031),(902,9371981909726180876393),(903,12987070831176427577376),(904,7674638256168252801037),(906,77380144848956865694474416),(908,77380144830927622167199917),(916,15100805273),(924,1148555359436652719),(926,15369412761),(929,17114120342),(944,1802405),(952,88521222914078),(958,7637744768020833730696),(959,933444573054567718107344601165),(963,8154253600435433734280),(964,77380144857966263972503728),(970,77380144857966263972266129),(972,108203399286036679835312166),(973,140748227059857),(974,1153025970829262897),(976,140203907080349),(983,12752167062),(984,17114325164),(985,1148541614803255456),(986,2353039321721917269672125079879748),(987,3383639),(988,12986944727638283100185),(989,108203546837467422882717769),(990,14093884498193834369086),(991,140754603065555),(992,1802450),(993,63145550647122476797166260155119534116),(994,8486403092793753395252),(995,990895282853224593),(996,14429708441),(997,3383679),(998,3137917),(999,14094508180),(1000,14094508213),(1001,2535603292889062655211326757535792),(1002,2535603292889062664220725840937040),(1003,119858781192347),(1004,141303955292256),(1005,108203214782563847118823494),(1006,1062975421309026453),(1007,140204712886460),(1008,1116981226327769118),(1009,141303955308668),(1010,88520954478622),(1011,111225640025578959729721392),(1012,141295700902008),(1013,1153061709118578919),(1014,140198873915542),(1015,140754602418329),(1016,8707894651363880632489),(1017,11678351510),(1018,139102650998985),(1019,1144031963902058593),(1020,8486529217774857560160),(1021,16711983305),(1022,131957436235919),(1023,9445818456959310438560),(1024,140203907162272),(1025,3023207),(1026,16711753897),(1027,1135030266232430748),(1028,266401423530833523479219857332663364526229284976967724),(1029,1153054008510218409),(1030,1761445),(1031,812186592599971416576866459718),(1032,14765711508),(1033,17114218646),(1034,140754603090092),(1035,1153061709319979237),(1036,139102315061396),(1037,12617949332),(1038,12148015257),(1039,8855464059666629992472),(1040,8855446083207178076304),(1041,120959433859220),(1042,810736453881167924),(1043,963858841211764822),(1044,3449209),(1045,3383655),(1046,98967321575476),(1047,703187724824897537175839735820),(1048,8486403077402872586264),(1049,121509860966557),(1050,136904701436071),(1051,279805884528888644087987830792),(1052,132506654679193),(1053,15369650324),(1054,1761430),(1055,110511455936657),(1056,1044961022799585444),(1057,3449161),(1058,257520848017045989606123896840),(1059,140754603188462),(1060,76171182117838041390874820),(1061,140749636362385),(1062,140203705753750),(1063,309521886338924839761984585760),(1064,99517749108884),(1065,9298240004618901536972),(1066,11990861078954968186946),(1067,310374739470241607276848575133075726999590),(1068,12148048020),(1069,98962489376809),(1070,1153045213557817489),(1071,3121495),(1072,99517480599700),(1073,309520072655047512638869700640),(1074,14832746653),(1075,12987016787981905764384),(1076,77380661380311127124476073),(1077,140204578291884),(1078,448179029088864419654016999516),(1079,127008023134415),(1080,14020376745076497219676),(1081,114852565098911131373248581),(1082,8855473082259450224692),(1083,12617949348),(1084,1148545463831855273),(1085,6653204823395318155408606977638408),(1086,99136086640987943144570948),(1087,12685058222),(1088,12617949362),(1089,140203706007675),(1090,855787295105867921),(1091,15101305038),(1092,15101182117),(1093,127558718603428),(1094,140204511707295),(1095,7674638256168252850185),(1096,15369732244),(1097,1144013822429503528),(1098,446468079780833630306555479992862046208066),(1099,14020088513050473963612),(1100,14020088513050473570349),(1101,113260906021007),(1102,981902929958609095),(1103,1616858794599284840),(1104,2535588436701712375976671587041316),(1105,14430011540),(1106,9445818464106941358256),(1107,113260906135695),(1108,12685000861),(1109,2040033),(1110,14765596829),(1111,16174760113),(1112,99136086640974748803276808),(1113,14094213268),(1114,113943951867442494758354961),(1115,1540277),(1116,2576175539736601690325922993635408),(1117,11946737823),(1118,2150128559605231334346751075393563),(1119,77077544414117043620905126),(1120,633902378359568138588464087184),(1121,3121509),(1122,1761461),(1123,314468809722782156182425813036),(1124,2089209),(1125,10330856742414945779720),(1126,17181958394),(1127,108863731449908),(1128,12617949337),(1129,1080973868241920017),(1130,16712081577),(1131,140753663434912),(1132,8855473066865884733464),(1133,15369412786),(1134,76775645027646455489609894),(1135,16980025497),(1136,12148162729),(1137,11946811561),(1138,99516540985481),(1139,140203236147369),(1140,140749300826269),(1141,12148048025),(1142,29910550881665117162165147605722890269),(1143,126455716839591),(1144,1035932379846680744),(1145,8855464075059792781364),(1146,1076488419549888690),(1147,118211594469535),(1148,14094073993),(1149,123709689569425),(1150,83571340443672),(1151,14765162633),(1152,16711999717),(1153,103366241173657),(1154,2040049),(1155,124809335308436),(1156,16980517024),(1157,127006345150639),(1158,87971601784980),(1159,140204713058493),(1160,4686036011203080978492),(1161,140750106132625),(1162,136901278269492),(1163,17114218662),(1164,17114808545),(1165,3166850113202627106908418604445470220431294481),(1166,140203907727537),(1167,8855401035659521876039),(1168,968372886065020958),(1169,1044961022799282313),(1170,99136086640974748669124625),(1171,118209580007454),(1172,7932991763387641135134),(1174,2576175539736601708340870654853168),(1175,140753663074464),(1176,15235268758),(1177,886400735498763035596462563366),(1178,8486529193585601749044),(1179,1153061709118161007),(1180,16040476847),(1181,108203214782563847118823462),(1182,140204511314031),(1183,11946737727),(1184,111225344864159682557190192),(1185,13208332683068834390054),(1186,139103322128532),(1187,16980091054),(1188,9335047911725727686708),(1189,1008926177124515936),(1190,344395665408353681198692160607007608643609),(1191,810734802868822068),(1192,1085491219885859022),(1193,1153061708312854694),(1194,77077913371533560258347208),(1195,1148550411634647238),(1196,10671538215),(1197,1761433),(1198,136351522816152),(1199,136349642825769),(1200,140199880548505),(1201,1130533264211607716),(1202,1153054010859290831),(1203,125356406153333),(1204,8412616116501197168692),(1206,127245530462460982172885090),(1207,8855446079908643176648),(1208,126035128867289459990429732),(1209,140754603188396),(1211,12483698833),(1212,11946680470),(1213,14429864095),(1214,14429888671),(1215,1117010917235556382),(1216,1117018059497611305),(1217,12818825246),(1218,1035953272043544681),(1219,118211594543305),(1221,9408924948467973095583),(1222,2089213),(1223,8560325195776761823368),(1224,107599010140684363347304516),(1225,76170738873498934113280067),(1226,14020097521898996146236),(1227,14020088509750529458235),(1228,14020088509750529450013),(1230,15503909065),(1231,16980353230),(1232,1761439),(1233,17114734773),(1236,16980025492),(1237,77380661380308928101482672),(1239,140754602655920),(1240,1153061708514517182),(1241,120960709066900),(1242,99135754491495030974652441),(1243,99135754568056224505602065),(1244,16980025522),(1245,9298167939327006572692),(1246,1482921),(1247,9335137994714801275044),(1248,981902380337037398),(1250,1117010915222290462),(1251,17114734764),(1253,1482909),(1254,1139547059999326328),(1255,139653412757623),(1256,9150670547930928717944),(1258,111225787599528250737033264),(1259,1148555357826113726),(1261,881448370804924729788667142221),(1262,14430052533),(1264,15237582629114894729278),(1265,9445881521099331387598),(1266,140204712976604),(1268,107599010100150317097787465),(1270,936845490254913678),(1272,14610298741270619193410),(1273,140204511707308),(1274,125908175888532),(1275,12752044055),(1276,10738671752),(1277,13490192537),(1278,1153045213558153376),(1279,2576175539736601708340871393149008),(1281,15101141145),(1282,13872496543863466156105),(1287,15100747912),(1288,77380661380308926490812592),(1289,14430126233),(1290,140203907670193),(1291,8377269068684285231402574584266774),(1294,14765555865),(1295,2072825),(1296,14094508185),(1297,14765596825),(1299,13872514559911377379401),(1300,87971199090833),(1301,16712081639),(1302,111225344855152483302244369),(1303,11141374105),(1304,126458267287752),(1305,309519165997544756919495245870),(1306,77078245304819051872379030),(1307,13208765042928458195045),(1308,1148550407943086233),(1310,720662262310944913),(1311,108207678930658481849253958),(1312,1876149),(1313,10268844168),(1314,17114800360),(1315,13023964332520402362460),(1316,17114833053),(1317,1144013267908878388),(1319,14765670469),(1320,125908847091913),(1321,140754602573996),(1322,855787295776956561),(1323,125908847050953),(1324,140204511797438),(1325,140752589160605),(1326,125908511432852),(1327,8560104498502420471974),(1328,140754602672239),(1329,1761478),(1332,1013430876196380832),(1334,125908846977172),(1335,1802455),(1336,107598678058758090038738980),(1338,1153061706366836926),(1340,16711999657),(1341,140203706007702),(1344,1035946125889749192),(1345,10268885128),(1346,14430052505),(1347,1139543212245459092),(1348,1040457419346706568),(1349,16711983273),(1350,140204444623017),(1353,12987070831176628568093),(1354,92919471218836),(1355,118210252030105),(1358,279808000370424893023302664236),(1359,1044931882184417416),(1360,14020097521899197530172),(1366,88517128732696),(1367,1008905832266203164),(1368,88520954478620),(1369,11946680473),(1370,12148007065),(1373,88517128732700),(1374,103915996913831),(1375,53199193144132843315757192),(1376,1085493419445690537),(1378,7010546467264196223131),(1380,125906699329705),(1382,111225344864159681416372293),(1383,140752589234333),(1384,77078245453459829808160921),(1385,1148555359436529823),(1388,13577600837514064363600),(1389,71637415024765417651994760),(1390,8597088060841141239860),(1391,1148515767353024535),(1392,1564844),(1393,9408915964910768816327),(1394,107603142224867673034735652),(1395,127006345150633),(1397,9372026980363983503529),(1398,16175079581),(1399,7748791630851748451635522859499567),(1400,11946786982),(1401,623994323909329218578687361160),(1402,12685058217),(1404,936857035127005326),(1405,1008889887535661097),(1406,855787295105851537),(1407,1157562008867946598),(1408,140204511797407),(1409,114852565098913881561800796),(1410,129757741654185),(1411,12987016787981905371153),(1412,141299123822758),(1415,76775681952659250477670574),(1416,1117015861414002775),(1417,140204511060079),(1418,139104864944248),(1421,8560194570494699405457),(1422,11274723353),(1423,1076487318427615404),(1424,136350717378613),(1425,9150666049822886010953),(1427,8412724196295184293984),(1428,11275280437),(1430,138001461330070),(1437,8264830478786518319191),(1438,140204713058535),(1439,1693423287000694837),(1441,8486529178192438960152),(1442,213311967297605),(1443,8855473082259047522356),(1445,127558718603484),(1447,7637807818416556523665),(1448,127008962584740),(1449,1143997874746089496),(1451,1116979577060335703),(1452,1080947481573720117),(1453,1144050652847808599),(1454,14161526950),(1455,9150485859658302169097),(1457,1008889887535661109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c435883351065 0xc6c3798b0701c2 0x2a1434882f5071a 0x1cac29f864f0c26) (w 0x252439785250b56 0x36601487250a66 0x3643908331059d 0x39437940d985ea)) (q (w 0xd2c1a486710e42 0xc6c542869101b2 0x25243978525071a 0xa439285330b56) (w 0x19c419d883281b3 0xbd407080e50d62 0xa439285330de6 0x252439785250b56))) (q (q (w 0xe0212dc38d0636 0x35c3678085092a 0xe8406c80290d62 0x1bcc17a833b05c2) (w 0x16ac01487250a66 0xc6c4a4872f0a4a 0x21612d8691071a 0xd4406e830f1251)) (q (w 0x96c34880850ce2 0xe3418d83d10de6 0x2524397852505ea 0xa439285330b56) (w 0x18c390408581b2 0x1efc1bd4085810a 0x139411f879c84b7 0x244443a87bd0436)))) (q (q (q (w 0x1254188825b0e62 0xf6c1ee839b05c2 0x16ac17a838d0636 0x193431d86450f96) (w 0x1c74042872b144e 0xa4392853301b2 0xbd44b789490e5e 0x19c2042c0d9010a)) (q (w 0x20c34880e514aa 0x95c06680cb014e 0xc4c06886cf0576 0xb8437983bd060e) (w 0x1c6c1d383a10e42 0x1c7c17a838d0636 0x14fc3238659010a 0x252439785250b56))) (q (q (w 0x36601487250a66 0x1b3c1c38ad10d21 0xef41d880d101c2 0x14941c683d10de6) (w 0x1cbc26c87250a66 0x29d417042a58d62 0xa9439083db0736 0x252417a831b04a2)) (q (w 0x16ac042871f0052 0x13bc13d40d981b2 0x1b3c12b85910afe 0x1c8437983bd01a2) (w 0xc6c06c872b00c6 0x25243978525071a 0x1c7c01487250a66 0x231a06cc5ab010a))))) (q (q (q (q (w 0x19c424484e50356 0x23ec39588751332 0xe9c1cd80630d62 0x12040b983bb0e42) (w 0x191c32686590c76 0x36439889110a7e 0x1c9429980850e3e 0x1cbc29285ab0052)) (q (w 0xc6c393871b1292 0x1302014c215071a 0x205a031c483090a 0x7dc1c140858b0e) (w 0x261c17040d98a42 0xd8400983688357 0x156c48a872d0ae6 0x245439685731022))) (q (q (w 0x15cc155899f0ab6 0x4e2ad89150e5a 0x2454396837b0ae5 0x15cc1b080130ab6) (w 0x4e2ad89150e5a 0x174a0fbc5850935 0x1be439742a581d2 0xaee38f85730a6a)) (q (w 0xb3e1f3802907c9 0xc4e091803302b5 0xce60e685a70f29 0x23fa1a5c06f11f1) (w 0xd841a5435180de 0xe1e07b80a086af 0xf1e07e88ed1049 0x41a1eec593059d)))) (q (q (q (w 0x73402f4479876e 0x130640184e08937 0xd8429f883b12cd 0x3c436744ef89e6) (w 0x24007849b0786 0x126e14389b70ce2 0x1caa2b7c2970e39 0x1c8c2a688970936)) (q (w 0x1340788af88937 0x1cbc4cf83c30d9e 0x15bc4db86710936 0x13cc1c68029053a) (w 0x193c2fa86470cb2 0x256c348872109de 0xa1c106872d0a62 0x248224dc36106d6))) (q (q (w 0x126c1b644ef8786 0x20ec391449b86c2 0xf9c2d3872b112e 0x191c32c854d01e6) (w 0x1cbc29885250a7e 0x1cb42798361128a 0xd8441d456f841a 0x41c0c785768b0b)) (q (w 0x1c8c1f6848d0972 0x1534393871b0b0a 0x14fc32287cb1056 0x251439785310a4a) (w 0x83439684f306c2 0x12042b786cf0792 0x191c10f82250cb2 0x14c4279853f1222)))))) (q (q (q (q (q (w 0x1cb44a2872f0a4a 0x1c9418386b1041a 0xe6c170836110de 0x126c1c68029074e) (w 0xd8417d836106d6 0x1c84277837c860f 0x1ac2240c3610746 0x1204537449b80ea)) (q (w 0x13be08185da8903 0x19c22b7c07b1079 0x1494277853f116a 0x2c002830f0e3a) (w 0x8b41bd89870e5e 0xd84069856f12ba 0x18439684f30d22 0x14c4170892712b6))) (q (q (w 0x1c84183820d0e5a 0x1c841b284810aaa 0x2e183849b0aaa 0x2a82116c8a904e5) (w 0x22a405d43078a4a 0xa9205dc1b912ee 0x8d603a80bd046a 0xa9600583dd0e61)) (q (w 0x1c8406d82350d9d 0x256c34880d1054a 0x19c407086b1008a 0x344152872101ca) (w 0x25ca11ac95b0d22 0x1cbc3ef8587046e 0xe340058731072a 0xbcc1a942378d62)))) (q (q (q (w 0x1844ae8371036e 0x1c7424a80230b7a 0xc3c14f853d0d22 0x278a0dbc6710636) (w 0xabc1a482e10aae 0xc3c08181b7067a 0x298c167807b07c2 0x256c1b0837d0b26)) (q (w 0x854279800b0e62 0x1d41b541b7846a 0x26ca157c361054b 0x16444d842cf853a) (w 0x1c84157823685e7 0x6da11bc38d036e 0x146c0fd42af910e 0x101415443538b02))) (q (q (w 0x6c629581b08553 0x1a8a1b2c9d70565 0x49a1b5c7a30416 0x2172093cae110fe) (w 0x92c3ed437d8206 0x1602125c533021a 0x12062a5850b147e 0x12561cd83a30c11)) (q (w 0x110224dc0a70195 0x164426444418e16 0x13be2ab88cc8993 0xcfa2aac52d0d81) (w 0x1634142433f88ba 0x49e12681268adf 0x148a141c4330505 0x149c37f452380ea))))) (q (q (q (q (w 0x8ae2ce822a8b57 0x20205dc0f90175 0x10cc3494081884a 0x6013800081f3) (w 0x137a06ac0d51235 0x66402844dd89ba 0x1e3a028c05f00ae 0x1b620ccc755085e)) (q (w 0x297a26fc6db0846 0x69c1238ae10b2a 0xa4424b41a7826e 0x163c2ab87ea892f) (w 0x21ac0ca84188ba7 0xe142b041958a2e 0x153444b45db8a9e 0x17de17585f68ca3))) (q (q (w 0xa741ffc90707fd 0x2b040b346938246 0x2c6a360c51f03b6 0xa3415f46ff838e) (w 0x8c342428d8582 0x1c2e1d388ac857f 0x1cee1b1839b14ad 0x4840ec859502a5)) (q (w 0x76607286848243 0xb2a342c033153d 0x18e40e742cb8522 0x9ec13b81771182) (w 0x155c2be417784a2 0x3fc290834a839f 0xef4372409d813a 0x40407780ff8eee)))) (q (q (q (w 0x16444d5434b903a 0x1a9c10587168c73 0xa4456d83fa8e2f 0x276038809c8523) (w 0x274043834b0ecd 0x86c08788a0813b 0x7be24281ef03e2 0x91c57085950ac5)) (q (w 0xb4c18f81ea8697 0x18f20f5c3b90766 0x1c0218fc08301de 0x256c38f45638b56) (w 0x126c4bb89ec8f2b 0x19c412b82e1009a 0x1b3c01483ad0742 0x34406d823501ca))) (q (q (w 0x2c398895b0d22 0x1c940e48868846b 0x14fc2c8853312ba 0x291c41484830e56) (w 0x149429e860f0bf2 0x8d435845f9842a 0x8d64ad869101c2 0x191c32c844f0ac1)) (q (w 0x1c942a585330a7e 0x149412882f30afa 0x1cac0e68591042a 0x13cc433832b0ce2) (w 0x8d41ec800b0e62 0x124a0e6c215046e 0x92e2ee86330496 0x297414a83eb0fb9))))))) (q (q (q (q (q (q (w 0x225c26d8723003a 0xba42fd85e70496 0x15842ae81730906 0x2c1b9871b0e4e) (w 0x14cc38e852509e6 0x741288480803b 0x20ac4d086cf076e 0x14fc32386450cb2)) (q (w 0xdec392829f0a66 0xc240e6871d133a 0x13cc1b0823707b2 0x149411a800b0e62) (w 0x14cc392401d842a 0x20a4391853f0432 0x149400e860f0bf2 0x854279823712b6))) (q (q (w 0x253200ec00b0e62 0x8dc59e872b0652 0x256c348821509e6 0x2c3988a490d62) (w 0x7439780130e3a 0xca40b6872a82e7 0x5cc39285330de6 0x1cc410a84f3046e)) (q (w 0x4c38e82350016 0x2120b9c01d0e5e 0x21600587310aa6 0x1cbc042896702e5) (w 0xf6200ec215003a 0x5ce197808581ba 0x1c945a385330a7d 0x14ec2888374839b)))) (q (q (q (w 0x15742a5888c842b 0xe4c19082bd05da 0x1c6c393862f0b9a 0xef436783b30772) (w 0x1b3a10cc3bb0e62 0xeec39883bd109a 0x1c0211ac6f500f6 0x4bc39182030d82)) (q (w 0x12b420686ef025a 0x14cc3958187046a 0x1fb2097c42f0546 0x10bc256840d025a) (w 0x1b3c37a807b1056 0x19143db82a3077a 0x1cbc2928533140a 0xeec39883730ae6))) (q (q (w 0x12f43508b2c8407 0x4bc1018219111a 0x10bc37a807b04c2 0x17d441586470cb2) (w 0x1edc1de86cf0c9e 0x14942998a050c8a 0xa8c1b985730e5e 0x4be1dd87310772)) (q (w 0x173418c83210581 0x4bc10a862f0c62 0x1c9c1dd83b90766 0x20ac151842f0e36) (w 0x1edc366864f0bea 0x14942998a050c8a 0x1a441b985730e5e 0x1c9414f8472825f))))) (q (q (q (q (w 0xfd421382c107d6 0x139c2568143028a 0x186c2fa863b09c2 0x158c323864f0c9a) (w 0xca400e871f0a6a 0x10dc26c83f10e3a 0x4f42fe87210a4e 0x516242820d0e5a)) (q (w 0x19c41ca883f0d61 0x12140a181af12e2 0x158c323895d028a 0x1c8400e871f0a6a) (w 0x4f4106872d0bfa 0xdc5214143886e 0x18ec0a18a2d0ce2 0x1c7c29a85630c9a))) (q (q (w 0x1c844ae8437003a 0x834396813d0bfa 0xde0a282b9090a 0x1cbc0a1c01d0ae5) (w 0x8343968037028b 0xde09e85fd0e42 0x15fa101c01d0e41 0x1c7a10ac2510b26)) (q (w 0xa6c1b842198016 0x8de0198292846b 0x2102125c0051145 0xa6e28e8293800e) (w 0x1602000c0010c15 0x103a174c4d310d6 0x3cc3ff43098236 0x96436743758b4e)))) (q (q (q (w 0x1c842fe872b079a 0x9cc127894e876f 0x1ac407d8acf1612 0x1c8c32080f90436) (w 0x14c438d87270c42 0x834396854d06e6 0x4dc32386590e62 0x14c451382b90e42)) (q (w 0xedc046809f0e5e 0x83439687311496 0xfae52587210bfa 0x112c42482d51111) (w 0x1c8c1f78b51052a 0x103e26c8701006e 0x14fc07c870b0d61 0x103c0e5872311e6))) (q (q (w 0xedc26c83eb0e3a 0x1cbc2928a4b0e42 0x14c438d8727013e 0x234106872d0e62) (w 0x1c7a04fc7310432 0x256c398885b0776 0x1e521dbc09f0d22 0x1cc404f86910776)) (q (w 0x1c840178a0e87d7 0x1a441db870107d6 0x24303409f813e 0x4740a98a8902f2) (w 0xede09b844d10f2 0xe344438b070e41 0xa7c239836f0996 0x27c2fa86130582)))))) (q (q (q (q (q (w 0xcb4106872d12d2 0x80a1f5c71d0e56 0x14fc29a871f1232 0x25a44b383eb0c9e) (w 0x146c106872d076e 0x27c47385210a3e 0x19c40de815308a6 0xac00480050d22)) (q (w 0x80e09b801f005e 0x80c09b81bd02a1 0x1ce40b342038236 0x1ec4573851b03b6) (w 0x21e2101c09f0406 0x27c10184590612 0xf1c3584203826e 0x14d404f821309fa))) (q (q (w 0x1cb42b9872f0e3e 0x114438e895d041a 0x12fc2c88161123a 0x27c21d80370e56) (w 0x83439682030e02 0xc262c984ee8427 0x16ca1dbc3950f71 0x25721e3c16710d6)) (q (w 0x21221f5c20d0406 0xa5450e83fb0602 0x584106872d0ae6 0x1c8c1f7809f0896) (w 0xff20b0c3eb0426 0xc3c435849902ea 0x255c4aa813906ca 0x5d61f786df088e)))) (q (q (q (w 0x105c15982d510a5 0x834396857307de 0x103c20a8352881f 0x584109872302ea) (w 0xe34203440f813e 0x152c435836f0252 0x149414e85810a32 0x1cb451386470cb2)) (q (w 0x107409c806f041a 0x27c0ba872b081e 0xfbc2b9872f0a6a 0x58438f871d07d6) (w 0x84c391820d0e5a 0xfec1808b4a8273 0xd8c17088f5053a 0x84c39183ef0a42))) (q (q (w 0xdb404f81390996 0x1c8c1f5806f053a 0x256c4ae41398426 0x94409c8203041a) (w 0x1f14467409f813e 0xb7c4664139853e 0x7438f41618b22 0x1cc2101c3bd02eb)) (q (w 0x7438f83bb02c2 0x1cac06883d90636 0x4c3978395160e 0x3bc34880eb0d62) (w 0x80c36780f10ce2 0x25720b0c64f0c26 0x2c1c395816108d6 0x834009872f072a))))) (q (q (q (q (w 0x3bc348864f0c26 0x3ac35880f10ce2 0xaea0b0c2030d9e 0x58438e8571003a) (w 0x3c407586710d62 0x1b3c106872d013e 0x64400c41618406 0x1cac01b86ef1286)) (q (w 0x171c2f187a1101e 0xeec4f882c10e62 0x20ac38d872707a6 0xae43e285970c8a) (w 0x1c94217864f0bea 0x1c7c106872d013e 0x1ac400e82030d9e 0x641ca81448033))) (q (q (w 0x1fba00cc20d0e5a 0x4bc39881458b22 0x1c94106872d0776 0x5d4097c72b013e) (w 0x1b3c00c83d90652 0x6632786130406 0x120458185f71129 0xeec09782bd0e62)) (q (w 0x1f14397852507ae 0x1c9c00e871f0ae6 0x1b3c12785330e36 0x20ac32386590406) (w 0xae432785f50c8a 0x1c94106872d085e 0x641ea8019013e 0xeec3d087308033)))) (q (q (q (w 0x80c36783950d62 0x6438e80130e5e 0x152c438898a825f 0x16444e388cd038a) (w 0x80c36783bb0e62 0x14940b086470cb2 0x6438e80130e5e 0x5d4097820d0e5a)) (q (w 0x8344ae412f8e56 0x18c3474175811a 0x190c08d81150e46 0x21ac0b48175027a) (w 0x1cb4009872f0a4a 0x2572031c517041a 0x223428d806311c6 0x1ff4046820d0e4a))) (q (q (w 0x1cc42e284d9013e 0x7438f83bb03d6 0x80c367871b0e4e 0x193c30986470c36) (w 0x6438e80130e5e 0x2a4c358401d825e 0x15402e80450636 0x25dc0e3818a80c7)) (q (w 0x184c01680630372 0x1b3c0b0824f0c9e 0x1c74009872f0406 0x238a031c09f0032) (w 0x1d40ba8ac51046 0x2c1c1c683950d62 0x32c14b80630ce2 0x80c367824f003a)))))))) (q (q (q (q (q (q (q (w 0x1cbc0b0864f0c26 0x4bc00c871d0026 0x12c0228054803b 0x71c01c81471152) (w 0xa405d4063849e 0x2232014c05500ae 0xa43fe804b10d6 0xb429187310252)) (q (w 0x22438f83bb008a 0x1c0401b8723013e 0x1ac4072867100c6 0x1c7426c801d01c2) (w 0x80c36781610032 0x2cb44464029825e 0xf5c56c4037849e 0x1cc42d484af04f2))) (q (q (w 0x80c367824f07a2 0x4c0b0864d0c76 0x10a426c80190e3a 0x1c94106872d025e) (w 0x22a409d8037013e 0x18c04f87fd0096 0x38435880e50ce2 0x6438e84d9003a)) (q (w 0x4bc10186cf02c2 0x93c01480cd0052 0x4e0b082030d9e 0x1a4404181610c79) (w 0x4e10186cf0026 0x6610681430e59 0x13240e7833f05c1 0x7340e487310b22)))) (q (q (q (w 0x10c449a87010346 0x1494502853f0e3a 0x93c00980190e5e 0x1c9429982030d9e) (w 0x4e106872d013e 0x72420f83130ae1 0x1c942188701126a 0x66106872d013e)) (q (w 0xf34398825112a5 0x1bb44a184ad025a 0x28141f686451056 0x11ac22f871d0e46) (w 0x149404f87250a66 0x642d384770e5e 0x964367820d0e5a 0x271a00cc0130e42))) (q (q (w 0x26bc19b84ff0302 0x64027873109de 0x1c842d3809f0392 0x4c39085fd0026) (w 0xaba00ec2190033 0x1cc4128857f098a 0x169c00c871f003a 0x245a00cc0130e42)) (q (w 0x12b428d840d025a 0x9442bf88cd0272 0x2d1c29f86451056 0x27c39285330032) (w 0x1c8423b872f0a4a 0x76106872d0026 0x1b3c206807b12b1 0x1c7c1e687c50c4e))))) (q (q (q (q (w 0x1914415800b10ea 0x14cc00c8b470a7e 0x1cbc292809f0e4a 0x1cb4009872108ee) (w 0x164c00e400b841a 0x4c390800b0e62 0x763cd81768017 0x29a2014c5930452)) (q (w 0x221a01bc2e1110e 0x1c841b081b7130e 0x19ca025c00b0026 0x8343968533149e) (w 0x1cbc04f872507da 0x2c52b872308ee 0x6439580130e42 0xf3455d803680c7))) (q (q (w 0x1194391853f01f2 0x134c10a8731009e 0x14cc38d872711c6 0x11dc39785250e4a) (w 0x27c00c8b470e56 0x1c7c005820d0e5a 0x18c1b185210096 0xde0098721110e)) (q (w 0xde01b80131059 0x2c01b833107c5 0x1cc2031c0130e42 0x1b3c1e683e10b26) (w 0xdc198806301e6 0x1c84025871f0016 0x165422740378026 0x23342a585590ac2)))) (q (q (q (w 0xf34398406384a2 0x3cc1ef86cf00c6 0x1c7c29f86470cb2 0x14cc00c8b470096) (w 0x1cbc292809f0e4a 0x1cb4009872108ee 0x18e01b838d041a 0x1cc402780f915b9)) (q (w 0xe9c358806307ba 0x1c6c393853f006e 0x1cbc29287250a66 0x1cac009872108ee) (w 0x1cb404f8019168e 0x12c38f800b041a 0x2e00987210bfa 0x2952009c3170569))) (q (q (w 0x23c200cc0b5014e 0x2a01bc27b0a02 0x8cc005404b90fe 0x18e1758872809f) (w 0x1dda04fc09d0e2d 0x294a053c6dd0776 0x57c05387ad0fd2 0x194a053c7a903ae)) (q (w 0x29e05380b580f2 0x29a08ac07910a1 0x23143b3409f813e 0x2ec55f409f813e) (w 0x92424d40a79152 0x16205dc9770386 0x14d429f412f808a 0x50e1d182348273)))))) (q (q (q (q (q (w 0x1e9a04ac09511c9 0x152436941478a1e 0x24143a841618dc2 0x1dcc1e1816082eb) (w 0x23240a3810101de 0x5d44fd81750a92 0x12341da86ca828f 0x18741df842714e2)) (q (w 0x1b0c1ca85610cba 0x206c087821b0462 0x1c4c295807910b2 0x11b42a687810f16) (w 0x1dcc20f846108aa 0x1e943a887930e7e 0x241445585470f4e 0x58600588c9143e))) (q (q (w 0x1f3a0bacb1d0d45 0x51c0ba417780ea 0x51e3a8880502c2 0x58627f8b0f09ed) (w 0x2c720a3c905028d 0xd840bb418b900a 0x64607d8a5a82ef 0x21c3d782671205)) (q (w 0x1d8a0d1c00b03ae 0x68e0d181b7877a 0x1c4a0e1ca410015 0x2af409041cd86d6) (w 0x1cc09881048243 0x26f40054131823e 0x51c0d181cd03d7 0x6dc3b941a38ee6)))) (q (q (q (w 0x1e8c0d18b59150a 0x1e8a0d1c751028e 0x1a8a0dbc1470412 0x68c3a881b713f6) (w 0xef44ee87628347 0x1dcc0d1800b0ea2 0x6de041863c8347 0x732101c2090015)) (q (w 0x1e8c3518203137a 0x51c0d186e1063e 0x17f410481ea8347 0x68c50186a3039b) (w 0x68e0a387a30ea2 0xc4c11b86850955 0x17f40e4846b0e2a 0x16b2106c3490b4e))) (q (q (w 0xc0425542138682 0x14d4299875c842b 0x8a60e287188433 0x8360d184770419) (w 0x2a119c92f0015 0x82434a42379346 0x96612c85fc84cf 0x1a5205cc0750171)) (q (w 0x169c46b8101039a 0x80e57a8202839b 0x73610681cd0345 0x2a106c5af06f5) (w 0x20e459442799652 0xf0c36942af8346 0xabc0058ab50577 0x16443ab81cd0e92))))) (q (q (q (q (w 0x24bc13c42af8346 0x9e60d18839055e 0xbca157c0ef0575 0xabc3ab82df84a2) (w 0x7343a481a304f2 0x256c1de874684f3 0xabe07786d30e92 0x1d5c35a821b0df5)) (q (w 0x89c4e589030d5a 0x1d2400581d7137a 0xabc59489090eaa 0x89e0d181cd04f2) (w 0x9e6128859104f5 0x1d5c4ad83bb0e8d 0x68c15782271002 0x2a113c1cd0e92))) (q (q (w 0x89c13342af9396 0x1d1c4be82ba844f 0x2c4d187570776 0x7340d18749044e) (w 0x4860908ac8844f 0x87c32284b90be1 0x244429f85d9044a 0x1d6c1f684230de6)) (q (w 0x149429887350eba 0xefc1da83bb0a9a 0x25f4098827284cf 0x8fc25c89e08263) (w 0x1764112821f0c8a 0x244429f83ed0262 0x1b4436d86d90de6 0x99c4be820309be)))) (q (q (q (w 0x72423581a70242 0x1534292808d0a62 0x7b41da83c301c2 0x82c44941218776) (w 0x7340d181210263 0x4862ba800b044e 0x1ada098c5750261 0x69e4be86750462)) (q (w 0x1ce355823100e5 0x25f40d380eb0d6d 0xeec09881c900e6 0x2c09081a30786) (w 0x904121810680e7 0x1e43b081f08243 0x2c039838d03ae 0x27e4de809e80e7))) (q (q (w 0x1a9a039c00b00e6 0x25f43454131813a 0x2c1e183bb0d2e 0xd8c0be84fa834f) (w 0x1cf451187d1042a 0x9b443f81d71272 0x1b4468822f04e2 0x89c0d18073034e)) (q (w 0x1b2c1fb406d8016 0xe441f6861b0796 0x43c3b68647072e 0x1dac48585ab1222) (w 0x21fc3848b2703e2 0x238403c88db0436 0x14c44e586b91102 0x2b84292876f0e6e))))))) (q (q (q (q (q (q (w 0x27743ac407383ae 0x2c0eb811500e6 0x89c0e6806d0eee 0x202c50a88ee80db) (w 0x24c4dd407384ea 0x4564d187788127 0x18bc2e6849102b9 0x1024205830d097a)) (q (w 0x15844cc850b0a9e 0x191432c882b094e 0x149429f83950c8e 0x1eb43648791139e) (w 0x268c3cf87450e1a 0x2b840c3890b0266 0x4540eb812d10fe 0x2bc411782310436))) (q (q (w 0x21da08ac1d7045e 0x68c0e6811503d2 0x16440398916834f 0x1b408a81a704a2) (w 0x2c0eb81cd0346 0x1b600581d71372 0x1d62039c0ed0eb9 0x6ec13a411581da)) (q (w 0x5742ef8244834f 0x856188834e82bb 0x1dda10fcb1d0015 0xbe410a42258dba) (w 0x132c158825a844f 0xa607d80288463 0x2d4120c24d1215 0x29e410f80b583ae)))) (q (q (q (w 0x9161de86e08487 0x90c35187731566 0x2c0437042438c3e 0x146c1dd83bd0f4e) (w 0x90e30f87730486 0x2d4005895b02e9 0x5d6121876314f2 0x804290883506fd)) (q (w 0x96e1e186a88487 0x99e41e80871192 0x2244bd824f0485 0x90e4ad82670d16) (w 0x90c53c88c5043d 0x23241dd8756843f 0x762c6801c8487 0x28a2121c2430e8d))) (q (q (w 0x1bf2133c06b01ea 0x87c46487f7036e 0xbe64648b528577 0xe5434580eb0d11) (w 0xc0606883d9077a 0xaee11d82bb05f1 0x19dc1a881af0715 0x1d9c51480a1090a)) (q (w 0x14bc1948a1f00de 0x112217cc7690d2e 0x287c3b3430d890a 0x1adc0d7830d062f) (w 0xbe407e80f70cee 0xaec34b88c90ed2 0x90c194843d0a5e 0x5d4480821f0476))))) (q (q (q (q (w 0x90e1dd875a8477 0x8ec12188c90f09 0x104c31f821f1202 0x2d4005421f94f2) (w 0x19643e1421f843e 0x8ee242852b0c36 0xcb43e9838d06a1 0x1ac33c80a1035e)) (q (w 0x1c2435c8ab104ce 0x16343bc854d0e92 0x2acc06141af8a8a 0x79c030836d0a42) (w 0xfe41fa82870a26 0x198c32e85b50c3a 0x1de40d78223132a 0x42c11284850b1a))) (q (q (w 0x10dc4ad85450eb2 0x2c29787090222 0x5d431f876b016a 0x87c30f890114f2) (w 0x42c58e86988217 0x87c53c80b50016 0x1f0205aca2b0c3e 0x219411a410b90ca)) (q (w 0x230c328411185c2 0x5c60b8880882eb 0xb82038c0710015 0x211a0d7c33d0662) (w 0x234c340421f8996 0x1de03b800a846b 0x1ada121c99f13c9 0x172c5a24267872a)))) (q (q (q (w 0xbe63e689948577 0xa5439d81af05a1 0x195c19285f0861b 0x121421088970faa) (w 0x15341f68537095e 0xf4c2608564864b 0x14dc1df83250726 0x12bc242842107da)) (q (w 0x3a40418a3c864b 0xcde14b898e8663 0x1f020bcc1790c0d 0xcec115433d873e) (w 0x1214244880e8457 0xcfe468800a8677 0xc921a0c4211321 0x201c51843258a56))) (q (q (w 0x216195808486a3 0xdb21bfc8810015 0x242c0838b8a32 0xde41c04215842a) (w 0x2a1bcc0871426 0x9840e741ef83de 0xe462ce84568703 0x2a0f8c1f10015)) (q (w 0x7cc005422f845e 0x1e603c800a83e7 0x2a08fc11f0015 0x21dc00541d783ae) (w 0xf5e42c800a87a7 0x2a1eec9610015 0x77411e43df916e 0x8f64bf800a83bb)))))) (q (q (q (q (q (w 0x2a1f1c9a90015 0x25f400543eb9036 0xfe63e8800a87ef 0x2a203c84b0015) (w 0x2774005440d91be 0x105639e800a881f 0x2a034c0690015 0x2ad4005441790da)) (q (w 0x10ee430800a884f 0x2a21ecaaf0015 0x194c005412b8256 0x49e093800a888f) (w 0x2a224c8db0015 0x23ac005409d813a 0x4c6098800a889f 0x2a04fc09f0015))) (q (q (w 0xf24090400b812a 0x18843ad4095879e 0x111421c875d0e0e 0x1ca2090c2b9085e) (w 0x1e62222c759104e 0x1bc44844518a0a 0xc340028a6c88ab 0x115e10486a6861b)) (q (w 0xe8c1cd83610355 0x155c2bc446d94de 0x7242c889ae88e7 0x69e2c881a6891b) (w 0x3dc41386f90d6d 0x209c46486fc8923 0xcac33b449381de 0x126e06880fd07b2)))) (q (q (q (w 0x1bcc10c81cb1651 0x34407e86770656 0x2ca20e5c7470a52 0xe3409081cb152a) (w 0xb420e5c74708aa 0x2ca20bec45d02fa 0xdb428e81cb0c86 0x72e20a8445053a)) (q (w 0x28424180070801 0x14b43ac83290faa 0x1d8c2a684af0926 0x1d1c3b385a5083e) (w 0x151c22d875d0ed2 0x23243fd8a1f0a8a 0x14740e58765016a 0x115414e838d06da))) (q (q (w 0xbe43de41cb882a 0xdb6455876485f3 0xb6c16b834f00a1 0x19c1988045015a) (w 0xe544ff405181ea 0x1ac3a386b70652 0x1da41b68759100a 0x1084242852b0b1a)) (q (w 0x168c3b180b50eba 0x2a2c3ad85450eca 0x2a2c3b240ad8eca 0xb5e2a2876481eb) (w 0xca44ff82dd0f69 0x1da425788050e8e 0x121421082d70b1a 0xfb429588d50ec6))))) (q (q (q (q (w 0x1d7405680f50eb6 0x1d941b68759016a 0x1d92056c765062e 0x1d6405f86fd1192) (w 0x3bc36a40f586da 0x109c37e40f581ea 0xb5c2c6836d0eb2 0x1bc0e542d78eca)) (q (w 0x2d43ae847f0eb6 0xb763b280ad0e0e 0x187416e89050ec5 0xdb43ac85b90cba) (w 0x1d94464876905ae 0x1d8a16bc765062e 0xb5c35b876509f2 0x1ac48686fc85bb))) (q (q (w 0x136400e836d0eb2 0x3d416b86b705ba 0x1c1a00ec765015a 0x2702056c46b040e) (w 0x233440a85570452 0x1d1c03680ad1422 0x9b448787670922 0x1d8c16f82190b22)) (q (w 0x2b607e8677003a 0x1d6a07ac80b0425 0x108c38387470626 0x2b420f84310242) (w 0x3d43ae801d04da 0x1d8c2c8825105be 0x2b44008036815b 0x1d8c2c8825105be)))) (q (q (q (w 0x1a5c1058706806f 0x80c24640ad806e 0xdc34b8763015a 0x131c58e804a815b) (w 0x94413a857f0d2e 0x1644546854309da 0x1d8c01b80ad0eca 0x10040c18016806f)) (q (w 0xf3437140ad8252 0x201c07687ab0243 0x72c0508a0301ee 0xd8428c89f304a6) (w 0x29b418a82d108c2 0xc4164806f015a 0x112c15b82950a3a 0xd8414a82d10592))) (q (q (w 0xbd41d841298062 0xd8c09481af1446 0x72e03583868307 0xb820c1c0310306) (w 0x3fc3b34203861e 0xb3417b820281ff 0x147414a84650fe2 0x84e094803106c6)) (q (w 0x147416684a10405 0x8a64cf8a1c8407 0x2b41dd89f30f55 0xd84594801d0eea) (w 0x146450e83670a3a 0xb5e096893e84db 0x1184114831104d9 0xc414a81830406))))))))) (q (q (q (q (q (q (q (q (w 0x84c1b18129035e 0x27d2094ca21082a 0xb841b18183800a 0xb3416382f50666) (w 0x27d2101c45d052a 0x2c82109c3630022 0x14f422e8129058a 0x9b614d81828453)) (q (w 0x271214dc5ff08ba 0x11cc3ba87ab0786 0x20f427484f10a82 0x440be82d10806) (w 0x297422e8295000a 0xada114c22908da 0x201a162c2d5092e 0x80c14dc2b70536))) (q (q (w 0x84c17042dd8452 0x80c16282dd055a 0x4454342138452 0x26fc14d42138426) (w 0x80c14a821316a2 0x14745a542038452 0x117414a820306d2 0x5f2109c6010407)) (q (w 0x80c10983a104da 0xfe20bec45d052a 0x11740be812b0a3a 0x5f60ec86a68257) (w 0x15ea0ecc5250ab9 0x86c1f542038f62 0x8a643288ac8427 0x70a0c1c51d0305)))) (q (q (q (w 0x4a4232826d9642 0x2c820c1c1830526 0x6bc168829388ca 0x4a414a87750e76) (w 0x1bfa14dc1c30306 0xb4417a83550246 0x201c0c1812b052a 0xab6232829b07a2)) (q (w 0x2c820dac2b70369 0x70c09480af055a 0x119423d8b04815f 0x60c094812b1642) (w 0x2bc36283ad0386 0x1d0403e850c815f 0x1f1c362407d853e 0x86c11186830cde))) (q (q (w 0x196430584a7160e 0x1ea403e86030f6e 0x71c590407d8f46 0x2c1c34180f100be) (w 0x1f42ae86610c26 0xee41de82d30dc6 0x1e8c3cb87410766 0x17e35287a90a5a)) (q (w 0x1b1403a86931641 0xbdc241805f072a 0xfec1718291060a 0xa541f7844b1092) (w 0x70c3d4812b0306 0xa6c0578a510eca 0x4a4136405f8252 0xb5417b81b480fb))))) (q (q (q (q (w 0x2c14232812b08f6 0x17c0578a510306 0x93c442405f80fa 0xaac14982cc80fb) (w 0x4a414a8a51139a 0x2be02f81c30306 0x1d9414d898d16b5 0x1ab2057c05f015e)) (q (w 0x11420c1c68d0256 0x63c1f941b58312 0xa461e1869884db 0x1ef4353829388ee) (w 0x14dc49d86290cd6 0xa4c354429b895e 0xa4e127868b04a2 0x41c45e81d3041d))) (q (q (w 0x15dc1f684bb13d2 0x21bc3e5861d0d3a 0x1c0c33186570cba 0xdc41c6839b0ac2) (w 0x3400482230286 0x942ca834b03d6 0x1a2c123823f0d3e 0x15345708169049e)) (q (w 0x94435485310a56 0x10e41b082930d4e 0x17f434d846d0d2a 0xf3c1e481910d12) (w 0x93c345883d03f2 0x1a5a0c8c2510d52 0x93c3458191079a 0x1a9414882510d52)))) (q (q (q (w 0x93c34582510d52 0xf3435441918a8a 0x83e2d2829083a7 0x1a5c34a846d0521) (w 0x1aa4127868b03a6 0x17242fe41d384a2 0xa6c334812d0c36 0x1a8c23787bd090a)) (q (w 0xae41e186990b4e 0x1a745a183ed03a6 0x9ac10786a50a56 0x1a9c34d8191047e) (w 0x1aa4127868b0526 0x12940c241d384a2 0x46c00680030286 0x1a642d385fd026e))) (q (q (w 0x9a413581d30786 0x9443548ae10322 0xe149824f0d16 0x17f2006caeb0bf9) (w 0x96c34c800d1582 0x117c0b0400d87de 0x169c45784990bfa 0x1a8c46c82108287)) (q (w 0x14b445586a50286 0x49c006869d0a6e 0x1a2c14986a70006 0x9341238ae1049e) (w 0xa4412886a9047e 0x93c34582510d52 0x361e084788007 0x106a093c5550ba1)))))) (q (q (q (q (q (w 0xf620a1c41915c6 0x15da071c32f01c6 0xf743b441618cca 0xe545238172830b) (w 0x7403883e30ece 0x1adc36a84150eb6 0x209c07e867701ee 0x6163b48037030a)) (q (w 0x6461ca82af0d6d 0x90432e896d0875 0x1414283821903b2 0x64420b81d70a4e) (w 0x9943b38071090a 0x7401b8433088a 0x11d20c8c4150eb6 0x105400e853d03d6))) (q (q (w 0x1da40c2819083a7 0x74c1098910830b 0x61600e818500e2 0xe341ca80690d6d) (w 0x10343b34069830a 0x104a034c44500d2 0x56c209418583d6 0x1a1c37c86c882b7)) (q (w 0x17cc11a41918eae 0x1a64ad806883a7 0x104a107c7ab0776 0x1c05042119516) (w 0x83e10787748427 0x110211ac0af0f05 0x24e42c041838306 0x24442b081e90a96)))) (q (q (q (w 0x14fc323865903ae 0x1d82123c5350a4a 0x1a40c18247071a 0x7ac027809d0436) (w 0x9041178ae1089e 0x2760eb833f0096 0x1a446483dd16ad 0x84a034c09d041e)) (q (w 0xcfc227854504e2 0x60c3ba80690307 0x2c37b4069813a 0x1a4080809b00d2) (w 0x195452c400b80e2 0x16343bc40698b1a 0x1f2436c40718b4a 0xeec3d6409b9516))) (q (q (w 0x14f44ad801d1192 0x26a04eca1f044a 0x14f41dd801d0786 0x1daa080c09d090a) (w 0x2a2c04e84851156 0xca43b541018202 0x107c2d2874b09c2 0xd042a385451516)) (q (w 0x60e04e8371050e 0x2ac435c85a504f9 0x138427183290352 0x60c03586b50856) (w 0x157410d8223071a 0x195c30c86350abe 0x60e005809d0a5a 0x7ae0468aad1529))))) (q (q (q (q (w 0x26c1b08a3706f5 0x1bc0f583bb003a 0x4040c1882b0a7a 0x2742a684af100a) (w 0xf344ad801c8137 0xde204dc53d0136 0x6dc36b4101816a 0x741e68aad1156)) (q (w 0x26c29e808d0202 0x4061dd801c8137 0x14f404d818392b6 0x22ac0c1876c8137) (w 0x26e04d853d016a 0x24140dbc3c30dc1 0x1f2408041eb8136 0x1dca080c53d03d6))) (q (q (w 0x40448281eb9156 0xc7c373409b8136 0x1c41de809b1192 0x129a04dc09b0a8a) (w 0xd42080c223072a 0x28843e080a101ee 0x22ac04e855b00de 0x26c00e835706c2)) (q (w 0x104a04dc0b50a7a 0x145c0d6409d82ae 0x90402541578986 0x15ec28d8b2904ea) (w 0x29d44a541ad942a 0x155c50a88a50c72 0x164425f82510af6 0x12fc12881ac841f)))) (q (q (q (w 0x114c05a87750b22 0xcf444e41ad841e 0x213a107c3610fea 0x1ef2109c39501c2) (w 0x1f2c2aa889904da 0x18dc31a86591056 0x27fc2708393071e 0x1534296848507da)) (q (w 0x10ac25785370652 0x93605a875c848f 0x96e215843f0f19 0x104a132c0f30f65) (w 0x11ac2094269900a 0x9b600588fc84d7 0x28c2138c0b515fd 0x1d4088427d816a))) (q (q (w 0x69e12a81a68223 0x2bc212ac46d0b3d 0x9fc365429383ae 0xa6e022878684ff) (w 0x3e205dc0eb0175 0x141424040f98a62 0x29e07880a68557 0x62156c48909b9)) (q (w 0x14ac0f7401981d2 0x7be234841281d3 0x104a0dec1bd0825 0x46c20941bf837e) (w 0x6ce0d984128237 0x104a0e3c1c70825 0x118c20941c98392 0xb3622f8412858b))))))) (q (q (q (q (q (q (w 0x104a169c44d0825 0x114c20942dd88ca 0xb8e22c841285bf 0x104a0a6c14d0825) (w 0xe42094035806a 0xee01d84128073 0x104a017c02f0825 0x47c209402b8056)) (q (w 0x53e0a78412823f 0x104a099c1330825 0x4742094137826e 0x48e0918412823b) (w 0x104a019c0330825 0x52c20941498292 0x54e0a984128297 0x104a0a8c1510825))) (q (q (w 0x554209415982b2 0x4ee09e813a82ab 0x56209ec13d08e1 0x4dc20d42f58392) (w 0x80e435820285ef 0x3d2182c1ef0a8d 0x7bc2d0431184a2 0xc4e09b820083df)) (q (w 0x80413981331151 0x83218fc089049e 0x9ea106c46d06c2 0x46c57043318392) (w 0x1a72199c09d03f6 0x56219ec0b50136 0xb9420f878d026e 0x14b428981df07ea)))) (q (q (q (w 0x4dc48b41df890a 0xace15982f685cb 0x1d4c3418b5f1161 0x1c00283fe867f) (w 0x17a418e880e8697 0x8418c85b10bf6 0xc760178a0e8043 0x1f021a7c0ed0d4d)) (q (w 0x48c0a9435196ba 0xd8e08d815086af 0xd9e043802f1505 0x81c035803b070d) (w 0xde604d877486db 0x4b428d89370269 0xe1e12887431026 0x146c2ab80931025))) (q (q (w 0x81c1bc40938a32 0x4a43a443798016 0xeb63fc842f0743 0xcda02cc34700b1) (w 0x14845ae82e50296 0x52e128803b1442 0xb4416484110b01 0xc0c024835502be)) (q (w 0x5c07e8093100e 0x1bc0508a23052e 0x45401d814b04a2 0xcda024c09b0eea) (w 0x48c445409384d6 0x1dd2050c2d307de 0x2c0a0a5c8c916c6 0x191432c882b0556))))) (q (q (q (q (w 0xec2155c4290c8e 0x76c199430380ea 0x5640de81b302ce 0xf5a199c2e3026e) (w 0x92a1a3c079101a 0x4cc0b3424b8012 0x196c3d881db0402 0x53c0a4887a86ab)) (q (w 0x1bc3b58097003e 0x24c4100812d021a 0x1b5c3f2824f0106 0x191441582a3079a) (w 0x14d429f864f0bea 0xdcc08a87770a4a 0x30a086c09b0eea 0x4343a4803b04a6))) (q (q (w 0x26c3ba800b040e 0x101404d8775075a 0x4dc59d85088187 0x2a061c0c30eda) (w 0x26c3ba80c3040e 0x4dc16f81588187 0x24cc1d0876a821b 0x26c3ba8535026a)) (q (w 0x1fe444f81348293 0x1ddc29285350ed6 0x26c3ba8373022a 0x227c49941358eda) (w 0x14d40948749085e 0xdcc08a87770a4a 0x4d43b6809b0eea 0x2c1b680488253)))) (q (q (q (w 0xd8a024c03b0126 0xf1c049c1bd005e 0xb9409b851f0a42 0x10641718364826b) (w 0x133428d851f117e 0xb9409b815f02c6 0x81c09ac251026a 0x1de41b9809b0eea)) (q (w 0x5420a7c00b0186 0x289c3b981c91166 0xd4c25686270c8a 0x1ec3a482a3005e) (w 0x1d0c5ae804900de 0x4543bb853504a2 0x1db4061877906e6 0x26c3ba8379029e))) (q (q (w 0x12242cb81d882c7 0x58e096816283b3 0x1d243b9803b05e9 0x58c20f842f0852) (w 0x1db404d8775025a 0x1d220b1c379029e 0x26c3ba83730092 0xde40a780c30ef2)) (q (w 0x5ec25682028093 0x94407a81330252 0x53c0b1815902b6 0x30c3bc83790b22) (w 0x14d416688568253 0x12421781630a4a 0x1ddc1bc814f0eda 0xdcc04d8775022a)))))) (q (q (q (q (q (w 0x80c01781288407 0x94453d412986f2 0x12b428886f500f6 0x1edc41581490816) (w 0x1ddc29a8a270c8a 0x30c3bc8373022a 0x26c3ba842f02c6 0x53c3b680490546)) (q (w 0x1dcc0e481288093 0xc2a024c3790092 0x12e42bb87db031e 0x30e2a6853707da) (w 0x14b4247811307e9 0xe0c18783a48227 0x4a64ad8b62822b 0x12c149820b0265))) (q (q (w 0x256c34c8129045e 0x4a40d683108253 0x52601982d08253 0x254a0a7c10f02a1) (w 0x69a0b1c4c70266 0x87c121418f83ba 0x1c1427a8194834f 0xc545404195897e)) (q (w 0x6b61b08a630afe 0x80e172851b1231 0xf9c1f2839b035d 0x1741138054843f) (w 0x12b43fe87e70352 0x7fe0ff874e80bb 0x24ca113c0490eb1 0x58c454422f825a)))) (q (q (q (w 0x1a240b1c2510622 0x11dc35342438b22 0x2504435893c8527 0x9cc0d481bd0366) (w 0xbd616e83fa85a3 0x15b2185c1c715f9 0xc3e07d827b0366 0x1a621b2c4850201)) (q (w 0x130c4a8436d844e 0x163c3f58517032a 0x55c17041958ba6 0x55e25f859108e6) (w 0xde6351843f0d29 0x12fc16f88a502ad 0x4d20abc1c90b22 0xe6e1288137152e))) (q (q (w 0x4dc1f782d30285 0x97c0d089f28287 0x7d406c415f82be 0x57c10081fd0b02) (w 0x67c09d415f8a36 0x22a42ac81188277 0x15c0dc8977018e 0x2cb202bc0eb018a)) (q (w 0x20c0668ad10276 0x31e2c88128818b 0x265a08cc00b0d35 0x83c1bd4129843a) (w 0x15540e0413b86c2 0x12144ea81130542 0x1d4167869b07da 0xe4c1c783950d12))))) (q (q (q (q (w 0x67e1948025071a 0x174454813306a5 0x19b416886890056 0xf640b980d101ae) (w 0xad447b868b033e 0xdcc0f6825106c2 0x196430d898d0d4e 0x184c322882b0c8e)) (q (w 0x14fc326863b0c9e 0x159c294869d0a66 0x1a5435186990652 0xc0c1c541a192b6) (w 0x21f42c0828706d2 0xb541b0829f062a 0x1143be41b985b6 0x19b434481c70056))) (q (q (w 0xf640b980d101ae 0x6e447b868b033e 0xd8434c83290342 0x1a541b981ed04a2) (w 0x186c4c686a70d46 0x191441586470cb2 0x18ec32786130bea 0x1a74299853f0c9a)) (q (w 0x5ce2b3852912b6 0x9440b985930359 0x6cc12882e882e7 0x5cc0c2419f837a) (w 0x57c0fe41738412 0x5ce0b9818482bf 0x5620c2c20911b1 0xaac096869b05ba)))) (q (q (q (w 0x88c1ca853f09d6 0x14a434e86890a66 0x67c09d84570412 0x9441b0837b053e) (w 0x68c4ad80330296 0xa9c114846d0572 0x103c4ad818502e6 0x48c0ad413b82e6)) (q (w 0x56601982dd0297 0x5420b9c587034d 0xf1c0de811b0496 0xb941a9851f099a) (w 0x4ec09b836104a2 0x175c10488308277 0x261424c811d07fa 0x47609d89c7083e))) (q (q (w 0x47409582091685 0x5b422b411d8276 0x19220b6c95b0276 0x14fc4668223072a) (w 0x1a7429985910486 0x4ec0b682090a52 0x55c09d80c712b6 0x256c08e40c78276)) (q (w 0x8dc09d8157018e 0xb7c0ca40c78276 0x5b612881ac823b 0x476236811d0b1e) (w 0x81c063c13b018e 0x94417981ac8277 0x82c13641858b22 0x65609d80c70aea)))))))) (q (q (q (q (q (q (w 0xf620cfc20b0d29 0xe5406b869b148e 0x1a2434584490652 0x8dc15783f70d46) (w 0x4ec0ca895b03ae 0x256c0cf80c70416 0x35e09d80c7081e 0x35c063895b15f5)) (q (w 0x35c09280c681af 0x35e044868a818f 0x35a09dc133128d 0x8d43a940d7810e) (w 0x6563c6825b0842 0x7f20cfc2c50a85 0x686124816703b6 0x5520d3c13d0a8d))) (q (q (w 0x23740cd81231246 0x55609b82d307de 0x58629b84af02c1 0xcca0cdc2470d35) (w 0x3ac18f41ad8066 0x11401580a68373 0x54a053c0eb0f8e 0x1e09b810d000e)) (q (w 0x16440b1415385be 0x13541ab415782ae 0x4dc17b84190562 0x2b820b1c2d307de) (w 0xe0a0e0c8e9037a 0xcfc048829f00f6 0x1d4c59187a316be 0x83e019815a83eb)))) (q (q (q (w 0xa8454e81b5020d 0x1544245882b0c76 0x1844282850b0a9e 0x1abc42788630c16) (w 0x1e5c3a9832910ce 0x4c06742298e82 0x93c4bd83830fae 0x6ac1e186e30112)) (q (w 0xe7c1d5898d0f56 0x33e537877506c2 0x147c0ed8b1f0839 0x54408d8ae103f6) (w 0x210c0fa81c70056 0x219c30b860f0b7e 0x4dc0aa81ad0ea6 0xd840b9899f0562))) (q (q (w 0x19407087a306b6 0x1a943628775019e 0x2942e540cf94de 0x26842f286e30782) (w 0x2c41a082ef0516 0x19742e0861d105e 0x1e0c24281010cc6 0x65411482b9015e)) (q (w 0x1d043cb835b0f1a 0x88c296806501c2 0x6b4374875282ab 0x88c0aa80a10f06) (w 0x1b1407080cf0f52 0x1e8c3ba86a506b6 0xd8403a8818819f 0x6f40d981a082ab))))) (q (q (q (q (w 0x33a0b9c1b90112 0x6c42b5415582aa 0x1ec0f180908357 0xc2c2df8b5f02be) (w 0x8a4433821b0c2e 0x9440ca852d0ea6 0x36c3c683c30f56 0xd6c3d181730dc6)) (q (w 0xf0c3d5415f82ee 0x1ba40f086f082ef 0x1e0c0d6875303eb 0x248c04e423586b6) (w 0x147c11a82d30246 0x36c3d1817705ca 0x5cc371815f026e 0x1a9406781550f52))) (q (q (w 0x4ec13a409d8eea 0x22412780cf8402 0x127408a89cc81b7 0x7240678ae10722) (w 0x8aa067c3610b3a 0x544d989cd0ad2 0x251c09981510022 0xd8a008c02b0392)) (q (w 0x4413a8ae103f2 0x16740e480cf0056 0x7242ce80db020a 0x10c05940119212) (w 0x1704190832b0b96 0x198c42783b5077e 0x88c29685b90a9a 0x10c0c287aa8087)))) (q (q (q (w 0x1d043cb835b0ea6 0x10c135820e8087 0x4cc0b3811b02d2 0x93c4bd820103b6) (w 0x1822021c1c90112 0x5fc26281a500b2 0x23344e3857f0aae 0xc4412881050056)) (q (w 0xf0c3d5859104f2 0x3840e480430dc6 0x1943ba80110f52 0x4604e86a50d8a) (w 0x1e16f81c9000d 0x5da008c09d0022 0x440b986e302ae 0x464af8775013a))) (q (q (w 0x1e3406980c10f79 0x1f2c4d081630dc6 0x158433186570b82 0x14b41ad87ab0a9a) (w 0x88c35280650f46 0x10e00884770f52 0x1f0424a82310419 0xd8436280430b26)) (q (w 0xd141f440438022 0x40c1be859b092a 0x12dc25a80d480b3 0x53a04ec32d09c2) (w 0x1543be81e7114e 0x40c0e3802b03be 0x1d043cb809d0d06 0x197430e87530a5a)))))) (q (q (q (q (w 0x2cc01e865f0c76 0x16d44d086e301a6 0x198c2e086a500ca 0x88c3d18485094e) (w 0xd6c00884770f52 0x164c101816c807b 0x1e0c591803d0f56 0x4436287530086)) (q (w 0x441d38a6e807b 0x12a201ec95f007a 0xb740ac840302f2 0x2760918af28087) (w 0xf6008846d0079 0x56a060c11d0f55 0x33e16681230496 0x35616f813706b1))) (q (q (w 0x3543c684250185 0x1d043cb80cf0f06 0x164341803f0082 0x20ac3a981c90b4e) (w 0x28c05986570f96 0x170406980b1014a 0x88c2a685610cc6 0x19423b87a90a5a)) (q (w 0x964371835b0d4a 0x4401e8aed0d8a 0x16c0d28338807f 0x93c570817f0302) (w 0xd34081891304f6 0xfc06040418b4e 0x44236803d0022 0x9da008c95b12be)))) (q (q (q (w 0x164427e403d8492 0x71c0158150807f 0x3ac0de803c80b3 0x88c109403d8c2a) (w 0x16340cf405b8a5a 0xe7400989ec8147 0xdec13e80d10cfa 0x184c0d48867160e)) (q (w 0x19442428661125a 0xca41b0852d086a 0x1e2c3c8878f0ef6 0xac09740a5816a) (w 0xdec13e839d0026 0x4e0e38361016a 0x1b2435f82470d75 0x1a1c33f82468163))) (w 0x84405880130cf6 0x5f400986c68163 0x13943e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7159948112750666827519011227639817),(1,12819038232),(3,16175128616),(5,1253428),(6,262472607583828641704283832351),(8,136353871233077),(9,5050852365978057998510621425147932),(12,57430913123625262937940108),(14,117658012811350),(16,29962043701684232370269960798107313023407433596937),(18,548888),(20,140203840512157),(21,9731907624),(23,10268778536),(25,13490004008),(26,84122371432488),(27,140202094755926),(28,110510650499112),(29,110511187370024),(30,1153024869371453480),(31,1148550407943069849),(32,132506252083345),(33,623994323798536166896672473128),(36,123155570753623),(37,12685000756),(39,16980090932),(40,594278926820349149864971608200),(43,631412290044935664519632486536),(44,91270472146984),(45,37783433305404294717218841),(46,33617214073382753418512698437070616409984692183120),(47,1135043460908785784),(49,14020088513050675093573),(52,140204444205216),(54,66527970263092),(56,141303955308640),(57,1139537163924217958),(59,10537312308),(60,1220660),(62,103365905473681),(64,7727890247903465320234632484626505),(66,12986944727637813354513),(73,95118897127464),(74,38387305824817962513956895),(76,720663361822556296),(77,2039961),(78,623994323909329218577613520936),(79,16912449588),(80,15504023592),(81,140204444524584),(82,23204148725484217603049351605109693444858921263129),(83,990879339733196840),(84,140202430685341),(86,8449626707038510940296),(87,136354811420792),(88,190088111948442580390275689925647125606136606986829840),(90,2040039),(91,16846127252),(92,8117414171977224282269),(93,797224555756265614),(98,631421964071078863756231647273),(99,17114521721),(106,1085494518890233896),(107,118207633670168),(108,118210789007527),(109,9445872494654327611432),(113,12987016787981905403921),(116,440751388853116100960460701748),(118,16979533911),(122,1153054011194589372),(124,7646782895130054720405976321114141),(127,1135030265762267260),(128,14020088505352818434077),(131,262470492037476332793191841836),(132,138554573168781),(133,14094549149),(134,1085494515601571880),(136,14631420061),(137,107599010100150317097590829),(139,1315106069726691365),(140,125351036878872),(141,11611185192),(143,11073388584),(144,1116979577530286167),(145,15369281576),(146,1843241),(147,1000370404307623117354906796076),(148,14020088509750529450037),(149,16175112393),(152,138546787024920),(153,11745419304),(154,1148544912935034920),(155,15503515688),(156,1693419988130267223),(158,8855486620552901754921),(159,7727890247903576009709022910128169),(161,9408879935014238224424),(162,140203907080345),(163,16711024712),(164,1044949476249731112),(165,1044961019443609640),(166,128104984272936),(168,792724804889280552),(169,132506654736424),(173,1044931881580167208),(174,3910993502291873857566),(176,314473646385435442613838282814),(177,9372026980363983839272),(178,32038674262801896899411984),(179,12483674284),(181,114861087508177387602190381),(183,14020088509750529368109),(184,266401423530833523479219857332663364526229285178392622),(186,13171547294508356771932),(193,84121163333729),(196,13577312602188096593959),(197,136902686973977),(198,108203214755541699464142895),(199,9408974517200865165365),(200,42207045734372627534467959089575821409),(201,905332389907071057),(202,1117019159479066729),(203,1153060607593250976),(204,9298194951023394496617),(205,2542491865415608982813342769176060500073947160),(206,1837528577592639554),(207,140754200338472),(208,95669055643798),(209,16107044936),(211,9187559539077065277481),(213,284383374490709483017527385077221442864563974878740524),(214,15503794216),(215,123709689569481),(216,14020088505353087230043),(217,11879702568),(218,7464813136390581461053062255345711),(219,1080950780511256673),(220,968370687579496488),(222,11879686184),(223,97318390079528),(224,1153026518706004008),(225,1876020),(227,11879456808),(228,16174686248),(229,10537345160),(230,123703179214920),(231,140754602909886),(233,1080973871396167761),(235,1466420),(236,63144982739655388234294234751724757062),(238,1135011021691519029),(244,17047003262),(245,136905304703072),(246,876630),(247,136905372737576),(248,97867541938228),(249,103365100077108),(250,309519165702428384634585128992),(251,140204713058509),(255,13577884612119143186529),(257,140203236532264),(264,16711983144),(266,5172608727857590496924832931938441),(267,139654620700759),(268,126458199482487),(271,140752589496480),(274,138555176222816),(275,123159664861280),(276,2765564651282955630849193586066229704822063136),(278,855780697901891741),(279,886415545135228242131799433289),(281,140753662902324),(283,17114734644),(285,126035128889807458127020068),(286,1117010913141358622),(288,15503605935),(290,1080950779504500823),(291,21104030014092485154350856366438498357),(294,136903559790678),(297,10671562888),(298,126458938482903),(300,16175079583),(301,1117019159009239113),(302,96218006151318),(305,5172628533689108663350128387793016),(306,1148541614803255455),(307,7895909093815544946774),(308,16711753768),(309,132506789158952),(312,141303955308646),(316,140203907219616),(318,136903627751624),(319,3911115110478942634053),(320,108205022599515166208704582),(321,1693419988264558693),(322,17181958294),(326,99143871166988697842794504),(328,1008889887937781784),(329,123705259687960),(333,995392285209403528),(336,108203214796074095909396553),(338,14765670557),(340,487305287043602413890328299680920874065986),(342,812186593374793230410540695601),(343,1286196),(345,70126220951341723301773352),(349,32040223973969267557703746),(351,9297807599670575439881),(354,136904835899432),(357,70126147069782688925884552),(358,132506789388328),(361,128108608659496),(363,11945893927),(364,2353026940507877404997256078737476),(366,128108474212392),(368,14631420108),(369,128108608430120),(370,140203236147240),(376,2072795),(378,8707894651363880632360),(380,38388006967746293205024828),(381,14094540948),(384,871558452529520404046543454232),(386,16712081448),(387,14020097521899533074492),(388,17114603739),(390,1044961022732632265),(391,1153045212416942120),(392,1153061708514508988),(393,127006344921128),(395,136903559970902),(396,14647043593583743614985),(398,15100747816),(402,21104030014092485154350856367310962754),(403,12987070831176427241489),(408,1153054008509988904),(411,1044961571750092936),(413,6653432572926306143540192479879238),(414,16710942744),(416,13134644792563942072388),(419,1761332),(421,1044961022396891273),(423,684615321202122776),(424,14765506726),(425,140203706007718),(426,140199276494888),(429,1761373),(434,114852565058370488725053469),(435,14429659176),(437,1117024659184681001),(438,123159664394264),(442,1085491220020011167),(444,8855337958877063618584),(447,12617924660),(448,140754602909855),(451,108208306736975426899206245),(453,16845930644),(460,262472305979671133941301526556),(461,140203235942440),(468,108206203191135883687157798),(475,12987070831176628543513),(489,12617809972),(491,11007066164),(495,1540148),(515,140748159852596),(542,1008887686834323484),(546,117658012614742),(547,11678154804),(551,11007107124),(566,15101255881),(571,2072801),(574,99136086636478846428848196),(575,107599010140683813456879657),(586,1117016417478754424),(589,871574471128797791999782207561),(593,107598382910851808959569961),(595,1711436585126035516),(612,140203907473567),(616,77077913376036608451936413),(619,1144045712428351662),(641,4612231011163079073852),(646,1540298698364862486),(650,138003474841748),(676,16712081609),(682,1711436585125765173),(691,1080990367828877417),(695,17114800278),(705,17114833145),(706,15369691284),(708,17114800369),(709,108205022599511867673821254),(715,12101532537847171063878),(716,8377046200789189599088324385628230),(730,3547445),(731,1720413),(732,14020097521897922011165),(734,2109568691251538281200733216997384),(735,3547417),(736,3547421),(737,3252517),(738,3350821),(741,14352044320389790793794),(743,32038674249289998237229062),(748,37783433336941040001228877),(749,1711436585662898236),(750,14942340130748496445506),(752,15503556758),(753,3252549),(757,38388006967746293205008422),(762,3514697),(765,14610298737421724516418),(770,272378244514514778272773226518),(772,1117012568181407864),(777,3514721),(778,140749300818077),(781,3416421),(782,3449189),(785,16711123040),(786,2535603293493525574025291447631910),(787,124825649627337670324174870),(788,3481959),(790,1153025970023899281),(797,3481969),(800,14020088513050473963580),(805,140753662894237),(808,14020097521898996146268),(812,3416445),(819,2341928568337607267378997527106624151769555512739267821612),(823,88521356574736),(839,107598678099293235598630948),(855,309520072839514945129158246432),(878,16711950460),(884,309519165702428384634585186336),(885,136354877857879),(890,12618036865013211799574),(892,309521584181288440345229762577),(894,139652339318881),(901,15101141149),(903,12987070831176427577376),(904,7674638256168252801037),(906,77380144848956865694474416),(925,125909182669001),(929,17114120342),(952,88521222914078),(959,933444573054567718107344601165),(964,77380144857966263972503728),(986,2353039321721917269672125079879748),(987,3383639),(989,108203546837467422882717769),(990,14093884498193834369086),(997,3383679),(1003,119858781192347),(1004,141303955292256),(1008,1116981226327769118),(1009,141303955308668),(1017,11678351510),(1021,16711983305),(1022,131957436235919),(1027,1135030266232430748),(1033,17114218646),(1034,140754603090092),(1039,8855464059666629992472),(1040,8855446083207178076304),(1045,3383655),(1047,703187724824897537175839735820),(1051,279805884528888644087987830792),(1057,3449161),(1058,257520848017045989606123896840),(1060,76171182117838041390874820),(1063,309521886338924839761984585760),(1066,11990861078954968186946),(1071,3121495),(1073,309520072655047512638869700640),(1074,14832746653),(1075,12987016787981905764384),(1086,99136086640987943144570948),(1089,140203706007675),(1095,7674638256168252850185),(1099,14020088513050473963612),(1100,14020088513050473570349),(1101,113260906021007),(1108,12685000861),(1109,2040033),(1116,2576175539736601690325922993635408),(1117,11946737823),(1121,3121509),(1124,2089209),(1125,10330856742414945779720),(1126,17181958394),(1132,8855473066865884733464),(1134,76775645027646455489609894),(1149,123709689569425),(1154,2040049),(1155,124809335308436),(1160,4686036011203080978492),(1163,17114218662),(1167,8855401035659521876039),(1170,99136086640974748669124625),(1174,2576175539736601708340870654853168),(1176,15235268758),(1177,886400735498763035596462563366),(1180,16040476847),(1181,108203214782563847118823462),(1185,13208332683068834390054),(1197,1761433),(1199,136349642825769),(1201,1130533264211607716),(1202,1153054010859290831),(1208,126035128867289459990429732),(1211,12483698833),(1212,11946680470),(1213,14429864095),(1216,1117018059497611305),(1217,12818825246),(1218,1035953272043544681),(1222,2089213),(1225,76170738873498934113280067),(1226,14020097521898996146236),(1232,1761439),(1242,99135754491495030974652441),(1256,9150670547930928717944),(1258,111225787599528250737033264),(1261,881448370804924729788667142221),(1268,107599010100150317097787465),(1270,936845490254913678),(1273,140204511707308),(1275,12752044055),(1276,10738671752),(1278,1153045213558153376),(1279,2576175539736601708340871393149008),(1288,77380661380308926490812592),(1291,8377269068684285231402574584266774),(1295,2072825),(1297,14765596825),(1299,13872514559911377379401),(1303,11141374105),(1305,309519165997544756919495245870),(1306,77078245304819051872379030),(1308,1148550407943086233),(1314,17114800360),(1328,140754602672239),(1335,1802455),(1358,279808000370424893023302664236),(1366,88517128732696),(1382,111225344864159681416372293),(1384,77078245453459829808160921),(1385,1148555359436529823),(1391,1148515767353024535),(1394,107603142224867673034735652),(1398,16175079581),(1399,7748791630851748451635522859499567),(1401,623994323909329218578687361160),(1405,1008889887535661097),(1408,140204511797407),(1411,12987016787981905371153),(1416,1117015861414002775),(1417,140204511060079),(1418,139104864944248),(1425,9150666049822886010953),(1439,1693423287000694837),(1441,8486529178192438960152),(1447,7637807818416556523665),(1449,1143997874746089496),(1451,1116979577060335703),(1453,1144050652847808599),(1454,14161526950),(1455,9150485859658302169097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4c29689930161 0x3941948211143e 0xf0c372401381c2 0x201c13e40b18f5a) (w 0xf0c36c40b394de 0x268405881f50f0a 0x4e1088a1f0026 0x4c3d389a1036d)) (q (w 0xd6c50f8211014a 0x66c35340138022 0x1a7c34e86a30d52 0x287c1088013004a) (w 0x42009c011016a 0x6aa009c0131192 0x186c32c863b13d2 0x1834308821d0442))) (q (q (w 0xfb419488670dd2 0x10d43bd40a5890a 0x1d405940b18856 0x69c50f83d10b0a) (w 0x4e0088013016a 0x1d2a059ca1f0021 0x2cc3aa83250422 0x1d3c39983730eae)) (q (w 0x1d4400880b50e9a 0x81400888c90026 0x27fa009c0130d2a 0x194425785370102) (w 0x1db43bc876b090a 0x84405a80b11156 0x23240f582250a5a 0x441ad80130166)))) (q (q (q (w 0x3ec0e0830e8103 0x20445587488163 0x814040c0130022 0x2cc09286988167) (w 0x4404d80810026 0x20621088b88027 0x4a059c3250d35 0xcf2060c01104d2)) (q (w 0x1fec05940c3840a 0x943548a1f0d4e 0x8141b981ed0572 0x2ce15c81a30186) (w 0xa4c34d817508fd 0x1a7435486990ff6 0xd6c0d180b3040a 0x4c15c8011016a))) (q (q (w 0x26c00888c90182 0x241400840138022 0x2d6c3b240118026 0xf343f040138022) (w 0x2ce3d580110eca 0x306415822f0b31 0xa32061c2a3095e 0x45c0f381d50632)) (q (w 0x19411185c30bc6 0x22642cb83990bf6 0xf2c32b85d50bda 0x96c15180c3070a) (w 0x1e5c3a080a10f1a 0x443a98765042e 0x11dc3d4854d0a5a 0x2861f887ab0eea))))) (q (q (q (q (w 0x237420c84cf0565 0x33e1f782d3026e 0x1e8c00980a10d49 0x155457781708143) (w 0x186431a866b0c82 0xe141e586290cae 0x14b43dd83ed0186 0x54207dc4850a9a)) (q (w 0x3c00480bd04de 0x2c403a836f002a 0x37c048400f8d8a 0x16400ac68316be) (w 0x16fc2da81e7021e 0x19411189950cc6 0x1ec007852d0f46 0x7ec5ae820103a2))) (q (q (w 0x48423b87a9049e 0x1eac35280110eca 0x1e34007c1370f06 0x2843c18b2301f6) (w 0x1dd423b87a90166 0x1e8c3cb87410026 0xe343b282170f56 0x2c4202cc0110ea6)) (q (w 0x257c02c40a188ee 0x1d9405087a880b3 0x59a050c7ab0022 0x22a413981bd0172) (w 0x156c02f40b1849e 0xbac17387b48173 0x4b411f835081bf 0xe6411185eb05f2)))) (q (q (q (w 0xf2c1c687970e82 0xfb406f80110eca 0x14b425784850842 0x1eac00887650776) (w 0x1d9405c8783078a 0x1e3205cc7ab0022 0x16405080b9035a 0x11f202cc95f0f46)) (q (w 0x20ac2fa8635159a 0x33a05cc3230c56 0x1e340088783024a 0x1344f640df8eea) (w 0x3c13d849507b6 0x5207dc1c7049e 0x93c07d806513ee 0xf341d386e30d8a))) (q (q (w 0x49409b80b3001e 0x1a943c680df07e2 0xeec3ba86630b7e 0x2842a6852d0ac2) (w 0x443b280590f56 0x2ce4af80ce801f 0x37e3c680110f06 0x1f2c1e5863b0ccd)) (q (w 0x121444b86570cbe 0x1e5c3a080df086a 0x1e8c02c8765042e 0x443a987ab0a9a) (w 0x2840078221043a 0x1e3400880b281bf 0x249425181648167 0x2c8c144892d15de)))))) (q (q (q (q (q (w 0x187431d80b30f06 0x197432f87cb1086 0x1224191855d0cae 0x1d9410b879701be) (w 0x15343d1852d00b2 0x1a9400887530f56 0x2840078221043a 0x2ce4af81ac801f)) (q (w 0x1d92007c00f0f1a 0x3c3d58011078a 0x15840608656801f 0x96c257854d0a5a) (w 0x1d943a982a3080a 0xc8c0b040c18022 0x1534083815d1466 0xe9c4af80b081bf))) (q (q (w 0xf3437183bb0eea 0x37c0c380110eca 0x88c10e82210d8a 0xf2c1e687e10182) (w 0x1d4c12d83bb078a 0x443b287970e82 0x176413f40c1880a 0x1e0c1f680810682)) (q (w 0x156c3cb805f032a 0xf2c15c84050a9a 0x443b2865d0c3a 0x17c3c140818a5a) (w 0x3042ad80810ca2 0x85c02c80a1001e 0x1e8c3d580110eca 0x1eac0088765078a)))) (q (q (q (w 0x1664c687a8801f 0x13341a9405f801e 0x3ac12881370162 0xb9429082a48103) (w 0xe341ca86c512be 0x257c10140a1801e 0x17c05087750183 0x1822050c78d001e)) (q (w 0x22a426580bd05fe 0xdc405b8ad30b02 0x2f607580a904ae 0x132c070810b0d89) (w 0x1e0c1a98b5d0dd2 0x1e8c4af8143026e 0x94435280110ea6 0x1e340608775001e))) (q (q (w 0x132c43240c1801e 0x94409b808106a6 0x1dd41de86e312be 0x1b14008800f0eca) (w 0x88c36280290446 0x206007878d0182 0x17a060c95f0285 0x8a2040c0a10102)) (q (w 0x1d4c215839501c2 0x2d7c01380a68143 0x2dc58940df8ea6 0x16f42f680610c4e) (w 0xe341ea80df0582 0x1d4c194842b0546 0x2de1de86e30f46 0x2ec02a821513d9))))) (q (q (q (q (w 0x1d402282d5009a 0x2a407582510222 0x1ec12e80b0809b 0x21141c680b7040a) (w 0x1343418b5f01ca 0xca421582a301d6 0xef437187a30ea6 0x13600887650eea)) (q (w 0x15629682230141 0x1dd402a804d0d89 0x13600787a30d4a 0x1b8c3f080ab0195) (w 0x15f42ac830907a2 0x223a02ac59304a2 0x24408188fb12ee 0x34c31385bb002a))) (q (q (w 0x1b14032805500fe 0x1d4c00887650546 0x12b42be85590612 0xa412885930afe) (w 0x1014352857f0ffa 0x9443a987a30856 0x17c040804d0b26 0xe43884029801e)) (q (w 0x81441780f1038e 0xc6c19785c10d06 0x38408088630cc6 0x13629680650446) (w 0x1563c680b30051 0x2d74131807505f5 0x257c0588133122e 0xe5436280eb04a2)))) (q (q (q (w 0x2d5c007838d00b2 0xf8202fc0110eca 0x1dd42c98309035e 0x3c014838d00be) (w 0xb4022805680bf 0x3ac1288335169e 0x9cc10d8862805b 0x1a0c0d9832f01ca)) (q (w 0x3ac12880a70162 0x18340f08970808b 0xcbc0728b0710c6 0x114432802d0d06) (w 0x1b8c02686c512be 0x14bc0ca805f077a 0x1542028059090a 0xa40578783001e))) (q (q (w 0x1e8c00887650d4a 0x1162c98284805b 0x164c10f80f30116 0xa4008802d0eea) (w 0x217c37a400f801e 0x1822014c35d0bb6 0xeec3d584c903ee 0x1d9423b877505e2)) (q (w 0x1d92016c00f0022 0x1dd2026c0110776 0x3c026805584b2 0x107c31340578f56) (w 0x158418d865709fe 0x152c0e2849f00b6 0x15fc2be8815095a 0xe5411185910a5a))))))) (q (q (q (q (q (q (w 0x1d4c00887650546 0x16441c0860904ae 0x166352800f0992 0x132424a834304c9) (w 0x16432586c480bf 0xe04304805f0eea 0x1ea402b85910992 0xb6007878d005a)) (q (w 0xb4007895f000d 0x15e075822c805b 0x164456f851b1199 0xb400783bb0f56) (w 0x15400887650d4a 0xa3c163402d801e 0x73c15b89d10c12 0x1d941dd87ab0992))) (q (q (w 0x156135824f0022 0x3c02a859116b5 0x257c0088765005a 0x724019810c80ab) (w 0x3c016805512be 0xdd44fe849480ab 0x1543ba87e10b4e 0xb600780bf005a)) (q (w 0x156008876516ae 0x146c2568281122d 0x144412888cd0afe 0x20ac1e686f50f56) (w 0x19400a85bb0f6e 0xa8c57680410d8a 0x1b8c03f878d0dd6 0x1a940088765005a)))) (q (q (q (w 0x1d4c02a87750b4e 0x7240a9800f0392 0x1d9200ac95f001e 0xb43718011079a) (w 0x182417e82c6805b 0x1eac1848a11056e 0x9ac0e48715005a 0x541a485a70022)) (q (w 0x257c00780550eea 0x540e480d4802b 0x257c00780550eea 0x3c0c18b14801f) (w 0x6cc45440158f52 0x2b42016c615007a 0x4d404181fd0a36 0xef437180ef04ae))) (q (q (w 0x1343d580110eca 0x12c442a403d801e 0x10627384e50676 0x2d5a026c02f012d) (w 0x443b2800f04a6 0x166035809880ab 0x3c0e48a390025 0x17e008876516ae)) (q (w 0xf201fc1c9007d 0x314007403d80be 0x206129800e80bf 0x14843eb838906dd) (w 0x204c06480050012 0x3bc12b80810106 0x162002c013001e 0x2f2004c00f01de))))) (q (q (q (q (w 0xa1c1c5405980d6 0x158432e88430586 0x219426585810a96 0xca40358059071a) (w 0x95c3d187530886 0x17c0028009003e 0x95c00780ef0a5a 0x2d5c00a803d0026)) (q (w 0x152002c0110eca 0x1600780050062 0x1d941dd81450f55 0x1d945ab800f0022) (w 0x9da002c0050022 0x62004c5a90382 0x9cc05d805300ce 0x28d200cc0f704ae))) (q (q (w 0x204c066889b0a36 0x95c00c80830402 0x443b283bd0dc6 0x1b1407b80130436) (w 0x3c00280150446 0x20c073804c800b 0xa74237401380d6 0x5440ad8017026e)) (q (w 0xd4037811b008e 0x4242004015837e 0x1418e87748033 0x143ba8125001e) (w 0x88c1ca884e800b 0xeec364400f8a5a 0x1a1c1dd8678803f 0xca400740318cee)))) (q (q (q (w 0x15343b186b70e8e 0x287c002403d8776 0x1da401e8766808f 0x13600883bb007b) (w 0x20dc3c280270421 0xa8c2158395014a 0x1d143d387570f5a 0x7c02686a90f22)) (q (w 0x1405a8011007a 0x1a5c070803c809b 0x142c000403d8d6e 0x11c0264053906e) (w 0x1340708b52809b 0x11c008803d003e 0x25e418c88ca807b 0x45c0f381d103aa))) (q (q (w 0x6742fd85c5040a 0x157c44c8995072e 0x195c2dd85d50ac2 0x14e421580650186) (w 0xf2c1e2854d0a5a 0x1b5c3b787370446 0x13605a876d079a 0x172c04785e50519)) (q (w 0x17b42b08995072e 0xf2c02680c30cae 0x14b4111854d078a 0x89421585390546) (w 0x1cdc3b787590d72 0x1dcc3a487790eda 0x44023803d06da 0x1201ec005016a)))))) (q (q (q (q (q (w 0x1201ec03d0136 0x16a023c03d0b06 0xca407083b700a6 0x1361ca842b0546) (w 0xa845198a9d0369 0x1544245882b0c76 0x1844282850b0a9e 0x3c43186af0c16)) (q (w 0x14b4111839507b2 0x1d9c194842b01c2 0x7439a875d0d2e 0x1405a80110ec6) (w 0x814138819e80a7 0x88c1ca86e90ef6 0x15605a869d0f1e 0x1ec07882bf0b79))) (q (q (w 0xef42b780690dca 0x13202cc2510546 0x28c02c852d1326 0x814032842b0652) (w 0x18ec0c48408809b 0xee45198a9d1056 0x122c244860b0c22 0x218c1ec850b0aa2)) (q (w 0x88c1ca800f0766 0x13401286a70a5a 0x15d402a853b0856 0x944034404d8652) (w 0x136026805581a2 0xe544228001076d 0x3c4122400181c2 0x40e981c704f6)))) (q (q (q (w 0x1cfc051878107da 0x107c2c680b50f16 0x247c2c682510a86 0x81435180b50f16) (w 0x1e9435180050022 0x14c002803d009a 0x6002809b008e 0x145401180610b79)) (q (w 0x2334355866f00f6 0xa1c1de80690ade 0x12141f6838d05b2 0x1acc05186bb014a) (w 0x1af421582a30652 0x9442c6852d016a 0x1400886b7040a 0x1b1c361800500aa))) (q (q (w 0x13404d8688809b 0x11c01e80050002 0x3c40e9800e8003 0x98458080690a96) (w 0x1a5407083bd0da6 0x26c0088747000a 0x1400087550d6a 0x82000c047007a)) (q (w 0x24cc048835f0172 0x16ec2f686050c4a 0xa448b8627025a 0x1ec28d854b095a) (w 0x9442b788cd0afe 0xa8c29d80650b1a 0x1cdc111852d0856 0x1dcc05a876d0ede))))) (q (q (q (q (w 0x1d6435c8047044a 0xf4008836d0e92 0xf402a8001000a 0x26c3544001800a) (w 0x8604d86a6801f 0x12014c09b0d35 0x287c010403d8316 0x4002803d0043)) (q (w 0x11fc4618100807b 0x9a43fd8029090a 0x62c15c81a3067a 0xa601e8001000a) (w 0x1adc00288c9003d 0xdb200fc0290022 0x44000801f0316 0x22ac0024001800a))) (q (q (w 0x1b7400240018002 0x7600e8696803f 0xebc0cb83cd0ee1 0xeec11287d90472) (w 0xb437e4029862e 0x232401487790fc6 0x81400880050002 0x7e00f80050042)) (q (w 0x97402b81bd0341 0x2bca010c24f01d6 0x1d4091829d0696 0x91c108875a8053) (w 0x1d743af8735003e 0xf60088005016a 0x245c454814d04e9 0x23342bf851b1272)))) (q (q (q (w 0x1634023c54304a2 0x1d1c01e8769009b 0x9a400280110002 0xf600280110eb2) (w 0x71c053802b0535 0x2d41dd876c8057 0x2152029c03d000a 0x11f4270833b00c6)) (q (w 0x10ac15184af0a9a 0x17b432b83cb078a 0x30c018832d0c6a 0x10ac1e686d70056) (w 0xeec39b876f0e92 0x14b4000801100a6 0x7c01e85390aea 0x1b6a029c00504d2))) (q (q (w 0x9c40168055877a 0xb202bc0b50eda 0x1d5c369802d8b1a 0x1e14162802880b3) (w 0x17bc0f181e50476 0x211416085bd071a 0xc403d80e50046 0x3ac034802b0042)) (q (w 0x7c2ad80010022 0x13437e401f800a 0x260c151842b003e 0x14c02b801100b2) (w 0xf41de80050002 0x7c1948058803f 0xf40008005077a 0x7e002826900a6)))))))) (q (q (q (q (q (q (q (w 0x7c3bc8071008d 0x7e002800100a6 0xeec370802d0f4d 0x1d8c0028001077a) (w 0x7e00f87730022 0x8612780eb00d1 0x1a2a00fc205003d 0x14007809b0042)) (q (w 0x741b683bd0776 0x22ac000801f0022 0xb2c0214001800a 0xddc14f82990246) (w 0x200fc03900f6 0x861028005060a 0x4401083bb0039 0x3e0108005001e))) (q (q (w 0x1400785890001 0xecc1dc82a8801f 0xdb40f78000803b 0x49400280110042) (w 0x44010800f06da 0x160b180ce8003 0x80409683a901b1 0x20ac127897b0112)) (q (w 0x824000400f895e 0x1a5c1e180d68023 0x1a6400183130776 0x4434e80110d52) (w 0x8e1e1868a8043 0x841dd8697001e 0x1aa459f85310c8a 0x441bc86a30d32)))) (q (q (q (w 0x410380010572 0xa6039878e8043 0xd4a015c2a3142d 0x1a6c24284e1095a) (w 0x14f40608003026e 0xd3c34c86a30652 0x1a5c09c864d0c76 0xde42948021018e)) (q (w 0x4434e80010572 0x49a016c001040e 0x178c0c682ad02d6 0x17ec2ee80410576) (w 0x6c0a085ce8063 0x1434259816f0816 0x4a427084e70a16 0xc41c9848903b2))) (q (q (w 0xee4151847d0582 0x17d431d83b3005a 0x186c32c87b71056 0x191c322864f0c9a) (w 0xca429a834f0272 0x1a8c34f86990d2e 0x31c008802506f2 0xae400085290042)) (q (w 0x8623b87668037 0x2d7434d85b70ca1 0x1a8c0018137000a 0xae432c85750526) (w 0x14c451386470d3a 0x1a8c000801b0526 0x80c35440058022 0x4400d869d000a))))) (q (q (q (q (w 0x1a2c44c8094800b 0x3c2a687bd0efe 0x31c35484af0526 0x1a8c012801b0d2e) (w 0x1f2c32386590d3e 0x14299853f0c8a 0xae400883790a52 0x30c322400f8002)) (q (w 0xde429485330a7e 0x14351834f0572 0xb600780010022 0x164c015807b0089) (w 0x14cc29f86450036 0xc15c83790a52 0x1aa40078001000a 0x41038011005a))) (q (q (w 0x3e01b8768800b 0x6e3c880c70eb9 0xb63ac80c70ef1 0x1201bc0ed0eed) (w 0x1e008869d000e 0x167434c80db0045 0x31c35486a70526 0x440e480010d2e)) (q (w 0x6e40114039800a 0x31c35485b90d12 0x196400880050392 0x10bc294853f0c8e) (w 0xf600080070a66 0x259417084d70f11 0xc1c12a838d0906 0x9d411181dd1222)))) (q (q (q (w 0x1a6457685a70d12 0x14fc3238659007a 0x14cc21784050a52 0x406386a9000e) (w 0xc2ad80050392 0x4434b80390022 0x2ab42d383308073 0xc1dd83cd0d32)) (q (w 0xf60088039000a 0x4b42bd84ad1265 0x1ec0fe82010a36 0x1aa42c880030056) (w 0x20ac2998005007a 0x14a401c81390c8a 0x440008007085e 0xaf417684a6800b))) (q (q (w 0x24ca003c3210726 0x81c002403994c2 0x843ac40058002 0x121c4ed84e08043) (w 0x191c30d80010a52 0x1d6a01ec64d0c76 0x1d5a020c785018e 0x1a52021c747018e)) (q (w 0x1a5a022c00508da 0x1a5a023c0111342 0x1a2c1488011008a 0x1a5c06386a9008e) (w 0x402022c0110002 0xc6c34484ff0906 0x11e188830109a2 0xa5442483a30619)))))) (q (q (q (q (q (w 0x402280ed07de 0x14008869505c6 0x18c2568882809b 0xd040d8827f007a) (w 0x1429483ed090a 0x191c32c861b0d3e 0xf600880010006 0xce01980750139)) (q (w 0x136446c804d103d 0x40088005039a 0x140d68694809b 0x152c2be40538022) (w 0x7342c980030c82 0x440008045069e 0x1c2c3444057800a 0xd3c00286950446))) (q (q (w 0x1660008011008a 0x19644ca80570d51 0x14a402c853f0c8e 0xd3c00281cd0a6a) (w 0x1a640268001008a 0x6bc0a4404d8022 0x1a6c16e82950e76 0x1434a8699009a)) (q (w 0x6b45a1404d8022 0x400880050d2a 0x4400286950256 0x1644023827880af) (w 0x4ac1a781c904d6 0x196400280110d2a 0x14fc32786130c8e 0x13429a852900ae)))) (q (q (q (w 0x2d4c02980450002 0x11e022804d0022 0x1434a81ad11b1 0x15e02380010022) (w 0x19b417a801f1261 0x40407185030906 0xc2ad8689072a 0x184c3db86470cb2)) (q (w 0x1a5414a82dd0c9e 0x1aa401e869b000a 0x1a7432283b90776 0x14a429f834f00a6) (w 0x11c351804d0a6a 0x44022800100ae 0xb742ad80328007 0x1aa401e869b052a))) (q (q (w 0x14c34e83b90776 0x14d4294853f069e 0x15c02386a3009a 0x4434a80450002) (w 0x88c0014005800a 0x1141a780050d12 0x410380110002 0xa002c4450007)) (q (w 0x24c2f04011863a 0x7e0018137010e 0x1600280110eda 0x14001831d0091) (w 0xd40e3815a800b 0x4dc51786fc8023 0x141b98003026a 0x7c3b44033880a))))) (q (q (q (q (w 0x7e00180330736 0x1b5201ac02f0005 0x4dc517803d8786 0xcc00f8405000a) (w 0x1600183670006 0x7e001802f13f1 0x19f2019c03b066d 0x1163a686bd0df2)) (q (w 0xe40ad82cd0e95 0x1fcc1c3812d02f6 0x14fc322882b0e86 0xbc0e480010a52) (w 0xc002825101ea 0xef436940398b22 0xe403d802b008f 0x63c51c862d008a))) (q (q (w 0x14128803f0b22 0x14a429f86450006 0x1bf2015c1c90002 0xc7411380398026) (w 0x743c2403f8006 0x88c0088007059a 0x23401286c90322 0x20ac32386590006)) (q (w 0x14fc32785f50c8a 0xa8c26c80010a52 0xfc00287910eae 0x89c076802b03d2) (w 0xc18e80050432 0x20c02a40118002 0x11200ec0050006 0xd5404b801501ee)))) (q (q (q (w 0x4002853d003a 0x76001802f00de 0x1444256858b06a5 0x1edc15186f50c4e) (w 0x14a429f86451056 0xa6c028402b8002 0x20c0158046807f 0x74001825100f6)) (q (w 0x11bc14e80ac803b 0x24c40de811b02b6 0x1bc017801d06aa 0x14000853d04a2) (w 0x24364401d8006 0x1c06881010436 0x21f4018870f0912 0xa8c1d983290772))) (q (q (w 0x743c887570f4e 0x184c31d801103fe 0x186c32c882b0bea 0x191c322864f0c9a) (w 0x94294853d0a7e 0x3b40028219011a 0x4001831d044e 0x724017814a800f)) (q (w 0x1c20f89850ace 0x1e00180050002 0x1ec04b80ef01fd 0x944015806f005e) (w 0xa43d68755063a 0x1410c80070332 0x1e001800101da 0x201c1ec82b70325))))))) (q (q (q (q (q (q (w 0x1414b8a23071a 0xc74113803b0396 0x184c001801f01a2 0x864294853f0c9e) (w 0x4002800701da 0x2420f80328013 0x1e0018007000a 0x62004c1c7007d)) (q (w 0x48c14e8017120e 0x1554089800c8023 0xfb44ea8485031a 0xc9c1c680110082) (w 0x2433b80dd010a 0x23401280130daa 0xbc037831d0ebe 0x186c021832909b2))) (q (q (w 0x191441586470cb2 0x193431d864f0c26 0x14a400184450a7e 0x6c00784290432) (w 0x156c0008005000e 0xa744b189f28013 0x126c00a805d0246 0xe5433b80410906)) (q (w 0x1adc37c83650202 0xbc18e853d0012 0x10c19484d90ed2 0x193c30986470cb2) (w 0x111429f864d0c76 0x10a410c85290006 0x14003801b001e 0x26343b340098002)))) (q (q (q (w 0x2600387690012 0x3615b88210591 0x3f4006898d100d 0x72c14b8a23003e) (w 0x3c01784d90012 0xc0038769063a 0xeec1134007800a 0x260018007063a)) (q (w 0x19642dc80390d6d 0x1d1c217853f0c8e 0x15d400082190a52 0x1114002875d000e) (w 0x1bf2002c0090006 0x1114002803b04a6 0x2400385750006 0x1bc01a8096800b))) (q (q (w 0x1bf4001808301de 0x2400385750042 0x256c0014005800a 0x60008207000a) (w 0x40e140038016 0x40058696800b 0x2600081f0800f 0x1da005c00103e5)) (q (w 0x403c400d8002 0x4600081d6801f 0xf4a009c001009d 0x41eb40158002) (w 0x66000804a802f 0xf7a00dc0010465 0x411e401d8002 0x860008236803f))))) (q (q (q (q (w 0x10f2012c00106fd 0x422340298002 0xbe00080e88057 0x4c2018c001089d) (w 0x404f40338002 0xe6000806c806b 0x101a01dc001055d 0x408f403f8002)) (q (w 0x10e00083468083 0x1d92000c0010231 0xb43ba4045849a 0x52016c6990092) (w 0x2200ac21b021e 0x2a023c00f0082 0x44023400b8082 0x2e007800a8083))) (q (q (w 0xc10589a10045 0xc0208afb0082 0x11e07c82828047 0x19dc37e821b00f9) (w 0x72421c86f91222 0x14c42ba87630072 0xe54003820b0eb6 0x1cd42988047000a)) (q (w 0x11e002875f0eb6 0x11c3b380130015 0x1c105803b0d6e 0x7a005c0230eb2) (w 0x2c3b287750786 0x10c01e87588017 0xcac10d884e803f 0x7c01f8677004a)))) (q (q (q (w 0xec06886b7072a 0x1d8c0a385a30036 0x1d6c18b852b0a9a 0x10c3ac800b0022) (w 0x99c328401f800a 0x1214257813f0076 0x1d642958537003e 0x10c18b80450eb6)) (q (w 0x14005853d0082 0x7e10580408017 0x92011c3bb0015 0x4e00880350026) (w 0x2c01b86230ee9 0x7c3ba40358046 0x8c005837306da 0x1b5c09688ba806f))) (q (q (w 0x1dac41583cd1286 0x14008800b0046 0x1fc4bc86d6807b 0x441b9836d00f6) (w 0x43c57284fa807f 0xac00b81bb1272 0xc6c01f809100c2 0x16ec2f68619136a)) (q (w 0xc140688027007a 0xa8c21280110036 0x51c2d1876d07da 0xdb43b98037016a) (w 0xd4295800b06e6 0x5e00280230ed6 0x3e435c800d0051 0x2c29c84330a7e)))))) (q (q (q (q (w 0x5c295876f0e6e 0x14011876b006a 0x24ec16b87bc801b 0x2c29c882b0f96) (w 0x1db421084af006a 0x4400b876b016a 0x14011800d0eea 0x265400a868e8017)) (q (w 0x1db400586570c32 0x12140068775016a 0x1dac01a852b002e 0x102005c0050046) (w 0x1a22005c00b024a 0xc352400d8006 0x3601d800c802f 0x2c35481e90061))) (q (q (w 0x8e2c487508037 0x9e00180390d49 0x119c001c0030d45 0x6c01385470046) (w 0x7c2a487aa8047 0x2c3d387570046 0x7c01081a2803f 0x440078008803f)) (q (w 0x84004c00b03d2 0x4f4522836a8043 0x23401280190482 0x843d380110006) (w 0x104005801f0572 0x2d43bd4003800a 0x1044c08437085a 0x54253401f800a)))) (q (q (w 0x1214006839512e2 0x191c32c80ed0066 0xc00f802d0a7e 0x1c29a80010a4e) (w 0x1400b801b018e 0x82c02081250016 0x9043c640018082 0x3c1ca8019005e)) (q (w 0x1e0c01d86c5003a 0x4c00880010eea 0x10409280050006 0x91192) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  intro h28 h44 h47 h64 h66 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2592 u122 122),Z3716⟩,⟨Z521,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z3914⟩,⟨(R u96 Z822 96),(R u101 Z1939 101),(R u57 Z2915 57),Z4017⟩,⟨(R u85 Z1111 85),(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R Z3263 u111 111) u123 123),Z4144⟩⟩,⟨⟨Z150,Z1518,Z2648,Z3782⟩,⟨(R (R Z617 u92 92) u108 108),Z1771,Z2796,Z3935⟩,⟨Z924,Z2022,(R u121 Z2944 121),Z4041⟩,⟨(R u85 Z1168 85),(R u106 Z2362 106),Z3307,Z4161⟩⟩,⟨⟨Z262,Z1569,Z2665,Z3835⟩,⟨(R u47 Z740 47),(R Z1843 u44 44),Z2838,Z3956⟩,⟨Z995,Z2050,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4097⟩,⟨Z1221,(R u47 Z2391 47),Z3458,Z1221⟩⟩,⟨⟨Z459,(R u91 Z1598 91),Z2687,Z3878⟩,⟨Z790,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2880 u64 64),Z3977⟩,⟨(R u85 Z1064 85),(R u121 (R u106 Z2093 106) 121),(R Z3181 u64 64),Z4128⟩,⟨(R u28 Z1299 28),(R (R Z2482 u108 108) u111 111),Z3613,(R u28 Z1299 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u28 Z1410 28),Z2616,Z3756⟩,⟨(R u91 Z557 91),Z1724,Z2767,Z3918⟩,⟨(R u21 (R u1 Z842 1) 21),(R u47 (R u37 Z1960 37) 47),(R u57 Z2921 57),Z4025⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3295,Z4149⟩⟩,⟨⟨(R u66 Z178 66),(R u96 Z1529 96),Z2652,Z3789⟩,⟨Z648,Z1787,Z2803,Z3939⟩,⟨(R u66 Z928 66),Z2028,(R u57 Z2950 57),Z4045⟩,⟨Z1182,Z2369,Z3311,Z4165⟩⟩,⟨⟨(R Z297 u69 69),(R u96 Z1582 96),Z2675,Z3860⟩,⟨(R Z773 u111 111),(R Z1866 u108 108),Z2842,Z3960⟩,⟨Z1018,Z2054,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4105⟩,⟨(R u96 Z1226 96),(R u47 Z2398 47),Z3505,(R u96 Z1226 96)⟩⟩,⟨⟨Z497,(R u96 Z1636 96),Z2691,Z3882⟩,⟨Z805,(R u37 Z1908 37),Z2888,Z3981⟩,⟨Z1076,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3204,Z4132⟩,⟨Z1319,(R Z2487 u108 108),Z3641,Z1319⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u85 Z1475 85),Z2626,Z3761⟩,⟨(R Z587 u44 44),Z1750,Z2773,Z3923⟩,⟨Z898,(R u101 Z1987 101),(R u57 Z2926 57),Z4029⟩,⟨(R u21 Z1142 21),Z2339,(R u96 Z3299 96),Z4153⟩⟩,⟨⟨(R u66 Z182 66),(R u96 Z1538 96),Z2656,Z3821⟩,⟨Z694,Z1808,Z2812,Z3944⟩,⟨(R Z957 u27 27),Z2042,(R u57 Z3000 57),Z4049⟩,⟨(R Z1203 u32 32),Z2379,Z3327,(R Z1203 u32 32)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u96 (R u91 Z1586 91) 96),Z2679,Z3864⟩,⟨Z777,(R Z1870 u108 108),Z2852,Z3967⟩,⟨(R Z1036 u92 92),Z2059,(R u57 Z3112 57),Z4110⟩,⟨Z1235,Z2435,Z3524,Z1235⟩⟩,⟨⟨(R u106 Z501 106),(R u96 Z1648 96),Z2696,Z3901⟩,⟨(R u96 Z811 96),(R u37 Z1913 37),Z2899,Z3999⟩,⟨(R u21 Z1081 21),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3209 u122 122),Z4136⟩,⟨(R (R Z1338 u92 92) u122 122),Z2541,Z3654,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1496,(R Z2642 u123 123),Z3775⟩,⟨(R Z613 u108 108),(R u66 Z1754 66),Z2792,Z3931⟩,⟨Z920,(R u101 Z2000 101),(R u121 Z2940 121),Z4033⟩,⟨(R u85 Z1158 85),(R Z2351 u42 42),(R u96 Z3303 96),Z4157⟩⟩,⟨⟨Z186,(R u96 Z1542 96),Z2661,Z3828⟩,⟨Z720,Z1818,Z2823,Z3952⟩,⟨(R u91 Z980 91),Z2046,(R u57 Z3011 57),Z4087⟩,⟨(R u96 Z1216 96),(R u47 Z2387 47),Z3372,(R u96 Z1216 96)⟩⟩,⟨⟨Z402,(R u91 Z1592 91),Z2683,Z3874⟩,⟨Z782,(R u101 Z1892 101),Z2859,Z3973⟩,⟨(R Z1040 u92 92),Z2063,(R u121 Z3144 121),Z4124⟩,⟨(R u121 Z1268 121),(R (R Z2461 u44 44) u64 64),Z3568,(R u121 Z1268 121)⟩⟩,⟨⟨(R u106 (R u66 Z505 66) 106),(R u96 Z1656 96),(R u37 (R u21 Z2719 21) 37),Z3909⟩,⟨(R u96 Z817 96),(R u101 Z1935 101),Z2908,Z4009⟩,⟨(R u85 Z1106 85),Z2211,(R (R Z3258 u111 111) u123 123),Z4140⟩,⟨(R u91 Z1384 91),Z2567,Z3663,(R u91 Z1384 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R u91 Z1393 91) u123 123),(R Z2593 u122 122),Z3718⟩,⟨(R u91 Z544 91),(R u37 (R u1 Z1677 1) 37),Z2753,Z3915⟩,⟨(R u96 Z823 96),(R u101 Z1940 101),(R u57 Z2917 57),Z4020⟩,⟨(R u85 Z1112 85),(R (R Z2222 u111 111) u123 123),Z3291,Z4145⟩⟩,⟨⟨Z159,Z1519,Z2649,Z3783⟩,⟨Z621,Z1773,Z2797,Z3936⟩,⟨(R u66 Z925 66),Z2023,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4042⟩,⟨(R u85 Z1170 85),(R u106 Z2366 106),(R u96 Z3308 96),Z4162⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1573,Z2666,Z3854⟩,⟨Z751,(R Z1844 u44 44),Z2839,Z3957⟩,⟨(R u28 Z1000 28),Z2051,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4099⟩,⟨(R u96 Z1222 96),(R u47 Z2392 47),Z3491,(R u96 Z1222 96)⟩⟩,⟨⟨Z460,Z1599,Z2688,Z3879⟩,⟨Z792,Z1905,(R Z2881 u64 64),Z3978⟩,⟨(R u85 Z1066 85),(R u121 (R u106 Z2096 106) 121),(R Z3182 u64 64),Z4129⟩,⟨(R u28 Z1300 28),(R (R Z2483 u108 108) u111 111),Z3620,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u28 Z1414 28),Z2618,Z3758⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1734 u2 2) u42 42),Z2768,Z3919⟩,⟨(R u21 (R u1 Z847 1) 21),(R u47 (R u37 Z1969 37) 47),(R u57 Z2923 57),Z4026⟩,⟨(R u21 Z1131 21),(R Z2325 u111 111),Z3296,Z4150⟩⟩,⟨⟨(R u66 Z179 66),(R u96 Z1530 96),Z2653,Z3791⟩,⟨(R (R Z669 u69 69) u73 73),Z1796,Z2804,Z3940⟩,⟨(R u66 Z929 66),Z2029,(R u57 Z2951 57),Z4046⟩,⟨Z1192,(R u106 Z2372 106),Z3321,Z4166⟩⟩,⟨⟨Z334,(R u96 Z1583 96),Z2676,Z3861⟩,⟨(R Z774 u111 111),Z1867,Z2849,Z3961⟩,⟨Z1019,Z2056,Z3105,Z4106⟩,⟨Z1227,(R u47 Z2399 47),Z3517,Z1227⟩⟩,⟨⟨(R u106 Z498 106),(R u96 Z1641 96),Z2692,Z3884⟩,⟨(R u96 Z806 96),(R u37 Z1910 37),Z2889,Z3983⟩,⟨(R u21 Z1077 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3205 u122 122),Z4133⟩,⟨Z1331,Z2488,Z3645,Z1331⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u85 Z1478 85),Z2627,Z3762⟩,⟨Z592,(R u66 Z1751 66),Z2776,Z3926⟩,⟨Z901,(R u101 Z1988 101),(R u57 Z2927 57),Z4030⟩,⟨(R u21 Z1144 21),Z2343,(R u96 Z3300 96),Z4154⟩⟩,⟨⟨(R u66 Z183 66),(R u96 Z1539 96),Z2658,Z3824⟩,⟨Z697,(R (R Z1813 u67 67) u97 97),Z2813,Z3947⟩,⟨(R u91 Z967 91),Z2043,(R u57 Z3001 57),Z4079⟩,⟨(R u96 Z1213 96),(R u47 Z2383 47),Z3328,(R u96 Z1213 96)⟩⟩,⟨⟨Z382,(R u96 Z1587 96),Z2680,Z3866⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),Z2855,Z3969⟩,⟨(R Z1037 u92 92),Z2060,(R u121 Z3132 121),Z4111⟩,⟨(R u57 Z1242 57),(R u47 Z2437 47),Z3545,(R u57 Z1242 57)⟩⟩,⟨⟨(R u66 Z502 66),(R u96 (R Z1653 u92 92) 96),Z2699,Z3904⟩,⟨(R u96 Z813 96),(R u101 Z1932 101),Z2901,Z4001⟩,⟨(R u21 Z1085 21),Z2170,(R Z3210 u122 122),Z4137⟩,⟨(R (R Z1340 u92 92) u122 122),Z2562,Z3656,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1500,(R Z2644 u123 123),Z3776⟩,⟨(R (R Z614 u92 92) u108 108),(R u106 (R u66 Z1756 66) 106),Z2793,Z3932⟩,⟨(R u66 Z921 66),Z2011,(R u121 Z2941 121),Z4036⟩,⟨(R u85 Z1159 85),(R u106 Z2356 106),Z3304,Z4158⟩⟩,⟨⟨Z187,Z1544,Z2662,Z3829⟩,⟨Z721,Z1819,Z2824,Z3953⟩,⟨(R (R Z985 u67 67) u81 81),Z2047,(R u57 Z3013 57),Z4089⟩,⟨(R u96 Z1217 96),(R u47 Z2388 47),Z3432,(R u96 Z1217 96)⟩⟩,⟨⟨Z403,Z1595,Z2684,Z3875⟩,⟨Z784,(R u101 Z1895 101),Z2862,Z3974⟩,⟨(R Z1041 u92 92),Z2064,Z3158,Z4125⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2475,Z3570,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z512,(R u96 (R Z1657 u92 92) 96),(R u101 (R u85 Z2736 85) 101),Z3910⟩,⟨(R u96 Z819 96),(R u101 Z1936 101),Z2909,Z4011⟩,⟨(R u85 Z1107 85),(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z3259 u123 123),Z4141⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2588 u122 122),Z3665,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u28 Z1408 28),Z2594,Z3721⟩,⟨Z545,(R u37 (R u1 Z1678 1) 37),Z2764,Z3916⟩,⟨Z825,(R u101 Z1941 101),(R u57 Z2919 57),Z4022⟩,⟨Z1128,(R u47 (R u37 Z2278 37) 47),Z3292,Z4147⟩⟩,⟨⟨Z160,Z1520,Z2650,Z3784⟩,⟨Z622,Z1774,Z2800,Z3937⟩,⟨(R u66 Z926 66),Z2025,(R u57 Z2947 57),Z4043⟩,⟨(R u85 Z1171 85),(R u106 Z2367 106),(R u96 Z3309 96),Z4163⟩⟩,⟨⟨(R u66 Z284 66),(R (R Z1574 u27 27) u32 32),Z2667,Z3858⟩,⟨Z755,Z1851,Z2840,Z3958⟩,⟨(R u28 Z1006 28),Z2052,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4101⟩,⟨(R u96 Z1223 96),(R u47 Z2394 47),Z3496,(R u96 Z1223 96)⟩⟩,⟨⟨Z471,(R u96 Z1634 96),Z2689,Z3880⟩,⟨Z795,(R u37 Z1906 37),(R Z2884 u64 64),Z3979⟩,⟨(R u85 Z1068 85),(R u121 Z2102 121),(R Z3184 u64 64),Z4130⟩,⟨(R u28 Z1302 28),(R (R Z2484 u108 108) u111 111),Z3632,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u21 Z1449 21),Z2619,Z3759⟩,⟨Z565,(R (R Z1737 u2 2) u42 42),Z2770,Z3920⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),(R u57 Z2924 57),Z4027⟩,⟨(R u21 Z1133 21),Z2329,(R u96 Z3297 96),Z4151⟩⟩,⟨⟨(R u66 Z180 66),Z1533,Z2654,Z3816⟩,⟨(R (R Z670 u69 69) u73 73),Z1797,Z2806,Z3941⟩,⟨Z936,Z2030,(R u57 Z2953 57),Z4047⟩,⟨Z1198,(R u106 Z2373 106),Z3322,Z4167⟩⟩,⟨⟨Z335,(R u96 (R u91 Z1584 91) 96),Z2677,Z3862⟩,⟨(R Z775 u111 111),(R Z1868 u108 108),Z2850,Z3963⟩,⟨Z1022,Z2057,(R u57 Z3106 57),Z4107⟩,⟨(R u96 Z1228 96),(R u47 Z2401 47),Z3519,(R u96 Z1228 96)⟩⟩,⟨⟨(R u66 Z499 66),(R u96 Z1646 96),Z2693,Z3895⟩,⟨Z808,(R u37 Z1911 37),Z2892,Z3993⟩,⟨(R u21 Z1078 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3206 u122 122),Z4134⟩,⟨(R (R Z1336 u92 92) u122 122),(R u57 Z2490 57),Z3652,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u85 Z1481 85),Z2630,Z3763⟩,⟨Z596,(R u106 Z1752 106),Z2790,Z3928⟩,⟨(R Z904 u2 2),(R u101 Z1996 101),(R u57 Z2929 57),Z4031⟩,⟨(R u85 Z1156 85),Z2345,Z3301,Z4155⟩⟩,⟨⟨Z184,(R u96 Z1540 96),Z2659,Z3826⟩,⟨Z718,(R (R Z1814 u67 67) u97 97),Z2814,Z3949⟩,⟨Z969,Z2044,(R u57 Z3002 57),Z4083⟩,⟨Z1214,(R u47 Z2385 47),Z3339,Z1214⟩⟩,⟨⟨Z400,(R u96 Z1588 96),Z2681,Z3868⟩,⟨Z779,(R u101 Z1889 101),Z2856,Z3971⟩,⟨Z1038,Z2061,(R u121 Z3138 121),Z4112⟩,⟨(R u57 Z1245 57),(R u47 Z2439 47),Z3563,(R u57 Z1245 57)⟩⟩,⟨⟨(R u106 (R u66 Z503 66) 106),(R u96 (R Z1654 u92 92) 96),(R u37 (R u21 Z2710 21) 37),Z3906⟩,⟨Z814,(R u101 Z1933 101),Z2906,Z4003⟩,⟨(R u85 Z1103 85),(R u47 Z2181 47),Z3211,Z4138⟩,⟨(R u91 Z1379 91),Z2563,Z3658,(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1507,(R Z2646 u123 123),Z3778⟩,⟨(R (R Z615 u92 92) u108 108),(R u106 (R u66 Z1758 66) 106),Z2794,Z3933⟩,⟨Z922,Z2017,(R u121 Z2942 121),Z4038⟩,⟨(R u85 Z1166 85),Z2358,(R u96 Z3305 96),Z4159⟩⟩,⟨⟨Z247,Z1551,Z2663,Z3830⟩,⟨Z723,(R Z1839 u44 44),Z2830,Z3954⟩,⟨Z989,Z2048,Z3052,Z4092⟩,⟨(R u96 Z1219 96),(R u47 Z2389 47),Z3436,(R u96 Z1219 96)⟩⟩,⟨⟨Z404,(R u91 Z1596 91),Z2685,Z3876⟩,⟨Z786,(R u101 Z1896 101),Z2872,Z3975⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),(R Z3179 u64 64),Z4126⟩,⟨Z1288,Z2476,Z3596,Z1288⟩⟩,⟨⟨Z516,(R u96 (R Z1658 u92 92) 96),(R u101 (R u85 Z2742 85) 101),Z3911⟩,⟨(R u96 Z820 96),(R u101 Z1937 101),Z2910,Z4013⟩,⟨(R u85 Z1109 85),(R (R (R Z2219 u108 108) u111 111) u123 123),(R (R Z3260 u111 111) u123 123),Z4142⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2589 u122 122),Z3668,(R (R (R u91 Z1390 91) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u28 Z1409 28),Z2615,Z3742⟩,⟨(R u91 Z548 91),Z1712,Z2765,Z3917⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,(R u57 Z2920 57),Z4024⟩,⟨Z1129,(R u101 Z2310 101),(R u96 Z3294 96),Z4148⟩⟩,⟨⟨Z161,(R u96 Z1527 96),Z2651,Z3786⟩,⟨Z647,Z1785,Z2802,Z3938⟩,⟨Z927,Z2026,(R u57 Z2948 57),Z4044⟩,⟨Z1180,(R u106 Z2368 106),(R u96 Z3310 96),Z4164⟩⟩,⟨⟨(R u66 Z285 66),(R u96 (R u91 Z1580 91) 96),Z2674,Z3859⟩,⟨Z761,(R Z1865 u108 108),Z2841,Z3959⟩,⟨Z1016,Z2053,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4104⟩,⟨(R u96 Z1225 96),(R u47 Z2395 47),Z3501,(R u96 Z1225 96)⟩⟩,⟨⟨(R u66 Z496 66),(R u96 Z1635 96),Z2690,Z3881⟩,⟨Z804,(R u37 Z1907 37),(R Z2885 u64 64),Z3980⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u106 Z2150 106),Z3199,Z4131⟩,⟨Z1313,(R (R Z2486 u108 108) u111 111),Z3635,Z1313⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1470,Z2620,Z3760⟩,⟨(R u28 Z582 28),(R u106 Z1749 106),Z2771,Z3922⟩,⟨Z883,(R u101 Z1985 101),(R u57 Z2925 57),Z4028⟩,⟨(R u21 Z1140 21),Z2332,Z3298,Z4152⟩⟩,⟨⟨(R u66 Z181 66),(R u96 Z1537 96),Z2655,Z3820⟩,⟨Z671,Z1799,Z2811,Z3943⟩,⟨Z943,Z2031,(R u57 Z2955 57),Z4048⟩,⟨Z1201,(R u106 Z2374 106),Z3325,Z1201⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u96 (R u91 Z1585 91) 96),Z2678,Z3863⟩,⟨(R Z776 u111 111),(R Z1869 u108 108),Z2851,Z3964⟩,⟨Z1025,Z2058,(R u57 Z3111 57),Z4108⟩,⟨Z1231,(R u47 Z2402 47),Z3521,Z1231⟩⟩,⟨⟨(R u106 (R u66 Z500 66) 106),(R u96 Z1647 96),Z2694,Z3896⟩,⟨(R u96 Z809 96),(R u37 Z1912 37),Z2895,Z3997⟩,⟨(R u21 Z1080 21),(R (R u106 Z2168 106) u122 122),(R Z3207 u122 122),Z4135⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 Z2516 121),Z3653,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u85 Z1482 85),(R Z2641 u123 123),Z3764⟩,⟨(R Z612 u92 92),(R u106 (R u66 Z1753 66) 106),Z2791,Z3930⟩,⟨(R Z906 u2 2),(R u101 Z1997 101),(R u121 Z2939 121),Z4032⟩,⟨(R u85 Z1157 85),Z2349,Z3302,Z4156⟩⟩,⟨⟨Z185,(R u96 Z1541 96),Z2660,Z3827⟩,⟨Z719,(R (R Z1817 u67 67) u97 97),Z2815,Z3951⟩,⟨(R u91 Z971 91),Z2045,(R u57 Z3010 57),Z4085⟩,⟨Z1215,(R u47 Z2386 47),Z3341,Z1215⟩⟩,⟨⟨Z401,(R u96 Z1589 96),Z2682,Z3873⟩,⟨Z781,(R u101 Z1891 101),Z2858,Z3972⟩,⟨(R Z1039 u92 92),Z2062,(R u121 Z3143 121),Z4113⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u47 Z2444 47),Z3564,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u106 Z504 106),(R u96 (R Z1655 u92 92) 96),(R u37 (R u21 Z2716 21) 37),Z3908⟩,⟨(R u96 Z815 96),(R u101 Z1934 101),Z2907,Z4006⟩,⟨(R u85 Z1104 85),(R Z2194 u44 44),(R Z3233 u64 64),Z4139⟩,⟨(R u91 Z1381 91),Z2565,Z3661,(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨Z141,Z1510,Z2647,Z3780⟩,⟨(R (R Z616 u92 92) u108 108),Z1765,Z2795,Z3934⟩,⟨(R u66 Z923 66),Z2019,(R u121 Z2943 121),Z4040⟩,⟨(R u85 Z1167 85),(R u106 Z2361 106),(R u96 Z3306 96),Z4160⟩⟩,⟨⟨Z261,Z1553,Z2664,Z3833⟩,⟨Z724,(R Z1842 u44 44),Z2837,Z3955⟩,⟨Z990,Z2049,(R (R Z3073 u44 44) u64 64),Z4095⟩,⟨Z1220,(R u47 Z2390 47),Z3439,Z1220⟩⟩,⟨⟨Z405,(R u91 Z1597 91),Z2686,Z3877⟩,⟨Z788,(R u101 Z1901 101),Z2875,Z3976⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),(R Z3180 u64 64),Z4127⟩,⟨(R u28 Z1290 28),Z2477,Z3608,(R u28 Z1290 28)⟩⟩,⟨⟨Z519,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),Z3912⟩,⟨Z821,(R u101 Z1938 101),Z2911,Z4015⟩,⟨(R u85 Z1110 85),(R (R Z2220 u108 108) u123 123),(R (R Z3262 u111 111) u123 123),Z4143⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z2591 u122 122),Z3670,(R (R (R u91 Z1391 91) u92 92) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
