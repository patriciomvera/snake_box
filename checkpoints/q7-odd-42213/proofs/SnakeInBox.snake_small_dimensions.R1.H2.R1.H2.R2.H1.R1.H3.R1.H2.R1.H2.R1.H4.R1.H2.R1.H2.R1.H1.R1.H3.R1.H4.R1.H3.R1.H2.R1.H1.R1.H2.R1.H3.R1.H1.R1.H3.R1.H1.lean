import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2751537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369446043676) (lf 57349) (lf 57349)) (lf 125906229502117) (lf 1044953874766020804) (lf 16040960233)) (node (node (lf 9887797121271134789636) (lf 12214689846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 90673421238059478307602444) (lf 14698602707) (lf 991329)) (node (lf 17044108140551) (lf 846777897163456660) (lf 1126020867820241050) (lf 3277107)) (node (lf 51129505521685) (lf 4228309023) (lf 127008828350631) (lf 3375461))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 1695939) (lf 13651140118577370775602)) (node (node (lf 82209907429036952849072140) (lf 14227865684) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 91277957943850287122137102) (lf 972894631594852500) (lf 3211529)) (node (lf 100615985504407) (lf 855785096552530070) (lf 121510330736797) (lf 3522881)) (node (lf 86441664369572614550798350) (lf 499761) (lf 16712016103) (lf 3285391))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331913224) (lf 15906480325) (lf 16712007896)) (node (node (lf 46731190509587) (lf 1925216) (lf 46731190509587) (lf 46731190509587)) (lf 11215841098488869093392) (lf 1777753) (lf 3490073)) (node (lf 10330573011789929414664) (lf 1116994424628740248) (lf 6510338137) (lf 3293515)) (node (lf 18143888220177) (lf 11953868503918561476612) (lf 893035) (lf 3309947))) (node (node (node (lf 9731907719) (lf 12080144436) (lf 9731907719) (lf 9731907719)) (lf 876589) (lf 1513254010252525584) (lf 68727732019293)) (node (lf 117110136283283) (lf 12148170899) (lf 136903762043033) (lf 3309863)) (node (lf 50029859676187) (lf 4094074909) (lf 130307497435301) (lf 3178845)) (node (lf 811043) (lf 15503843527) (lf 15906480301) (lf 92369177608216)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 1044953874766020744) (lf 130857723298000)) (node (node (lf 112710479093893) (lf 14228676692) (lf 112710479093893) (lf 112710479093893)) (lf 15906250925) (lf 1744981) (lf 3227907)) (node (lf 47830433718279) (lf 34638307581975) (lf 51133398294557) (lf 3473717)) (node (lf 85837127663781805736280076) (lf 12819325111) (lf 1044962122311188646) (lf 3539301))) (node (node (node (lf 13221568645) (lf 10603986974) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 1679437) (lf 1859795)) (node (node (lf 7674638256168252850316) (lf 136353669906516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 48934106488855) (lf 3293455)) (node (lf 118209782161559) (lf 101717107974313) (lf 995415378645057692) (lf 3260741)) (node (lf 855771900802187406) (lf 565315) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 128105521160359) (lf 1695823) (lf 136904768684216)) (node (node (lf 29138736029701) (lf 15301697636) (lf 29138736029701) (lf 29138736029701)) (lf 11879686289) (lf 66526963769431) (lf 3326235)) (node (lf 88520954929289) (lf 4228358203) (lf 6913040483) (lf 3391829)) (node (lf 6509830173) (lf 13758931077) (lf 1958123) (lf 3383707))) (node (node (node (lf 9731907717) (lf 125356405981236) (lf 9731907717) (lf 9731907717)) (lf 1532077) (lf 14027432081) (lf 139104127525053)) (node (lf 99516071190661) (lf 1482805) (lf 16711884953) (lf 3457321)) (node (lf 87421711769747) (lf 103916399665309) (lf 1062975421309026468) (lf 3293533)) (node (lf 29139809902597) (lf 15503777927) (lf 139104127393965) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 126454307012636) (lf 1597575) (lf 1597575)) (lf 30239321546759) (lf 876621) (lf 129757943038128)) (node (node (lf 96217938927759) (lf 1597536) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 102762089264516544363790356) (lf 3318163)) (node (lf 47830836371463) (lf 11437512780695877238806) (lf 68725718556749) (lf 3408183)) (node (lf 8117414157133615890572) (lf 12819292319) (lf 66527500755045) (lf 3506535))) (node (node (node (lf 13221666949) (lf 136350046027806) (lf 13221666949) (lf 13221666949)) (lf 1035927981531652230) (lf 6241755205) (lf 8121147495)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 16040452239) (lf 103367511432038939215151126) (lf 3522835)) (node (lf 100615985488007) (lf 136901614297257) (lf 53332690034775) (lf 3211591)) (node (lf 18144022470681) (lf 1614019) (lf 15638241449) (lf 3408249))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 6789194545579406164104) (lf 7449731143) (lf 8255135803)) (node (node (lf 46732801187861) (lf 136354877866086) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 53332287332377) (lf 3490079)) (node (lf 6789122479188201341064) (lf 12819341499) (lf 1876069) (lf 3539285)) (node (lf 6509830161) (lf 125908377247941) (lf 68726792429645) (lf 100065222246416))) (node (node (node (lf 10268844169) (lf 138550545711156) (lf 10268844169) (lf 10268844169)) (lf 3288703013) (lf 5839167571) (lf 139104060407996)) (node (lf 117108525670533) (lf 1387137825643986964) (lf 8255152219) (lf 3244331)) (node (lf 120407060603027) (lf 139100905971885) (lf 56631493189671) (lf 3318163)) (node (lf 55528894275589) (lf 14027382981) (lf 1958119) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 10603487262) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 12175328519692063703106) (lf 1007667)) (node (node (lf 26939175854089) (lf 16644595832) (lf 26939175854089) (lf 26939175854089)) (lf 4228243495) (lf 12544200349672429617172) (lf 3514795)) (node (lf 87421443301523) (lf 105015777091751) (lf 139103053766869) (lf 3211583)) (node (lf 52228882915351) (lf 516157) (lf 1621361843598311464) (lf 3309933))) (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (lf 57727112224777) (lf 14027432133) (lf 7986798647)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719377) (lf 118761685926038) (lf 3293463)) (node (lf 1253401) (lf 136901614280857) (lf 52232641437727) (lf 3162443)) (node (lf 2214846489) (lf 1613893) (lf 2040041) (lf 3539321))) (node (node (node (lf 22541666164741) (lf 11275165736) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 16040730831) (lf 16980598971)) (node (node (lf 99516071190675) (lf 16912449643) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 136903762043093) (lf 3260709)) (node (lf 7969822190145161560200) (lf 4094124085) (lf 13134568226422340206628) (lf 3490135)) (node (lf 88521290514576) (lf 56630687948871) (lf 15906676941) (lf 138548129792016))) (node (node (node (lf 15944059559941) (lf 117659958689846) (lf 15944059559941) (lf 15944059559941)) (lf 4094009381) (lf 6107586579) (lf 1949886)) (node (lf 1237015) (lf 846777897163571364) (lf 6376087579) (lf 3391789)) (node (lf 1286173) (lf 1564735) (lf 108203214755541699262988326) (lf 3514795)) (node (lf 99517145063557) (lf 15638143175) (lf 1958063) (lf 136349643374616))))) (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 972891882010476680) (lf 16040960209)) (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 14430134419) (lf 3162371)) (node (lf 30238650343447) (lf 1499191) (lf 1810525) (lf 3375413)) (node (lf 51129237020685) (lf 4228243487) (lf 131407143297191) (lf 3391845))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 1794255) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 125358553464916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 990909030104334484) (lf 3227913)) (node (lf 118208171548823) (lf 828762948696850582) (lf 139103053717661) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 499745) (lf 1908967) (lf 3342703))) (node (node (node (lf 4765048839) (lf 1925155) (lf 4765048839) (lf 4765048839)) (lf 101716168335525) (lf 13758931085) (lf 16712007864)) (node (node (lf 46732801122323) (lf 16643981408) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 53332287348821) (lf 3522841)) (node (lf 10330573015638421454856) (lf 1116994424628641944) (lf 6510288929) (lf 3342667)) (node (lf 2214830105) (lf 11953940561512599404548) (lf 909419) (lf 3342715))) (node (node (node (lf 92919001325703) (lf 116560312827956) (lf 92919001325703) (lf 92919001325703)) (lf 876603) (lf 1712335) (lf 8389369917)) (node (lf 86321931657349) (lf 12550856883) (lf 16711885013) (lf 3326247)) (node (lf 10404369013426501156891) (lf 8389107765) (lf 1062977070778040516) (lf 3195229)) (node (lf 1351717) (lf 13893165191) (lf 139104127590605) (lf 98966247473176)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1044953874766004360) (lf 130857723297968)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 12684992677) (lf 48933972254741) (lf 3252619)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 53332555767885) (lf 3506485)) (node (lf 85837127663781805736230924) (lf 12819325087) (lf 1071984270166769830) (lf 3359079))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 819750800968704134) (lf 5436448837) (lf 1859763)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 52232641372183) (lf 3326223)) (node (lf 100615985488019) (lf 101717107974297) (lf 1135028616763703452) (lf 3293509)) (node (lf 855771900802154638) (lf 581699) (lf 15638257833) (lf 3539315))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (lf 101716705222821) (lf 5436465223) (lf 2056315)) (node (node (lf 46730922074117) (lf 136354743648356) (lf 46730922074117) (lf 46730922074117)) (lf 11879653521) (lf 53332287348761) (lf 3440925)) (node (lf 101715631349911) (lf 8254890043) (lf 106993846205060452603936802) (lf 3424597)) (node (lf 2214797329) (lf 15369674949) (lf 1925347) (lf 83572547584016))) (node (node (node (lf 92919001325701) (lf 126455917625396) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 14027432081) (lf 139105000063196)) (node (lf 117108257235077) (lf 33538661834773) (lf 1117012018962530456) (lf 3522857)) (node (lf 102815008792731) (lf 139100906021045) (lf 1062977070777794724) (lf 3342685)) (node (lf 55528894308389) (lf 127008023109831) (lf 9298226494919463764140) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 10469859356) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 745551) (lf 974931)) (node (node (lf 113810124972175) (lf 15301640259) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 12544200349672429731860) (lf 3326211)) (node (lf 47832447049751) (lf 11437512784544503480342) (lf 51132995575837) (lf 3473719)) (node (lf 1302559) (lf 12819226783) (lf 57731273498665) (lf 3539303))) (node (node (node (lf 13221798021) (lf 138549069316126) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 7315497029) (lf 8121147479)) (node (node (lf 82814444134824463330082835) (lf 14362173526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 103367511405016791359471638) (lf 3178773)) (node (lf 118208171532423) (lf 136901614297241) (lf 53332690001999) (lf 3227975)) (node (lf 2214846493) (lf 1630403) (lf 16712016101) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 11275075624) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123428) (lf 5302181903) (lf 13946297033705294348346)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 66526426865689) (lf 3522847)) (node (lf 7969714099905612644488) (lf 12685107355) (lf 55531981545509) (lf 3359063)) (node (lf 88521357631641) (lf 125908377182341) (lf 68726792429613) (lf 117657408552976))) (node (node (node (lf 11342585993) (lf 12214362166) (lf 11342585993) (lf 11342585993)) (lf 4094042157) (lf 6107603027) (lf 2048238)) (node (lf 117110136348821) (lf 11363464594523139899412) (lf 6241869851) (lf 3260715)) (node (lf 120409073885339) (lf 139100905971869) (lf 61029808136231) (lf 3342687)) (node (lf 88255274414894044026257412) (lf 14564253893) (lf 16040911055) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 92369580261406) (lf 2483101701) (lf 2483101701)) (lf 88859811120685952352403462) (lf 1695949) (lf 811091)) (node (node (lf 44531361898505) (lf 16912449603) (lf 44531361898505) (lf 44531361898505)) (lf 3154436111) (lf 121510599237829) (lf 3547567)) (node (lf 100615582834835) (lf 105015777091735) (lf 121510733455517) (lf 3350935)) (node (lf 34636696838159) (lf 4228259873) (lf 15638257893) (lf 3342701))) (node (node (node (lf 4764803079) (lf 14227767331) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929636) (lf 14832771277) (lf 7986667575)) (node (node (lf 1220629) (lf 15301640288) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 972895731106496662) (lf 3375385)) (node (lf 18143619768341) (lf 136901614182553) (lf 12913153249393756454942) (lf 3195211)) (node (lf 53328528793625) (lf 55531042086981) (lf 16712016041) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 136350717116456) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 16040714439) (lf 2056411)) (node (node (lf 117108257235091) (lf 16913358972) (lf 117108257235091) (lf 117108257235091)) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3309861)) (node (lf 1269787) (lf 4094124061) (lf 13134550210374361710628) (lf 3539287)) (node (lf 303139) (lf 56630687883271) (lf 15906676909) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 12214599734) (lf 24740957921293) (lf 24740957921293)) (lf 3020201997) (lf 14430150867) (lf 16779165886)) (node (lf 17044108140563) (lf 846777897163571348) (lf 104576584825608357357961242) (lf 3522863)) (node (lf 33537051025429) (lf 4228341815) (lf 108203214782563847118569510) (lf 3539297)) (node (lf 125906229469349) (lf 14564335813) (lf 16040714415) (lf 138548666662936))))) (node (node (node (node (node (lf 155655) (lf 100066027552796) (lf 155655) (lf 155655)) (lf 810742502202318980) (lf 1044949476048404616) (lf 16040960177)) (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 14698569875) (lf 3187075)) (node (lf 47830836387863) (lf 34638307680279) (lf 53332555817045) (lf 3391797)) (node (lf 51131384569877) (lf 11732412989545260630046) (lf 1071984270166999238) (lf 3457381))) (node (node (node (lf 10000343173) (lf 116558836432926) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 1794243) (lf 2056403)) (node (node (lf 7674566190327676371080) (lf 126458065109076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 990910679573102740) (lf 3326217)) (node (lf 100615582834823) (lf 855785096552431766) (lf 139103053652125) (lf 3178821)) (node (lf 105014032031887) (lf 401441) (lf 15638257833) (lf 3482023))) (node (node (node (lf 10134560903) (lf 16643981347) (lf 10134560903) (lf 10134560903)) (lf 92919941079177) (lf 15906611405) (lf 16711876792)) (node (node (lf 29139004497941) (lf 16912449632) (lf 29139004497941) (lf 29139004497941)) (lf 11879702673) (lf 66526426882133) (lf 3244315)) (node (lf 10330573015638421438472) (lf 1116994424494424216) (lf 106389051217826615441096736) (lf 3342673)) (node (lf 53328528777241) (lf 14295867589) (lf 876643) (lf 3391869))) (node (node (node (lf 10268778631) (lf 117659824472116) (lf 10268778631) (lf 10268778631)) (lf 10994736881380318609442) (lf 14027448465) (lf 68726792364093)) (node (lf 99516339658901) (lf 12282388627) (lf 14564368537) (lf 3375401)) (node (lf 10404369013426366930962) (lf 4094009373) (lf 1062977070778040484) (lf 3244381)) (node (lf 29140078370853) (lf 15503909063) (lf 139104127590573) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 10469769244) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 647245) (lf 130857723101360)) (node (node (lf 9961593105863934074886) (lf 14362894422) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 51132995510293) (lf 3260675)) (node (lf 47830836371475) (lf 11437512784544503578662) (lf 68725987057749) (lf 3522869)) (node (lf 6936696433977169445004) (lf 105015642808479) (lf 1071983720075411622) (lf 3408231))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 1035923583082487942) (lf 7315529805) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 14362083414) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 103367511432038939215151174) (lf 3522833)) (node (lf 118208171532435) (lf 136901614297269) (lf 1135028616763637916) (lf 3342661)) (node (lf 855771350710796430) (lf 680003) (lf 16712016101) (lf 3252619))) (node (node (node (lf 11208417415) (lf 11274838056) (lf 11208417415) (lf 11208417415)) (lf 101716168319113) (lf 5436465167) (lf 8389615707)) (node (node (lf 46732801155093) (lf 138553766936676) (lf 46732801155093) (lf 46732801155093)) (lf 797232803100295312) (lf 66526426882073) (lf 3490077)) (node (lf 101715631349909) (lf 4228341787) (lf 15504023779) (lf 3473749)) (node (lf 53328528744465) (lf 14295801989) (lf 2056427) (lf 86871082516496))) (node (node (node (lf 10268778629) (lf 12080472116) (lf 10268778629) (lf 10268778629)) (lf 128655344124076) (lf 1712273) (lf 139105000063164)) (node (lf 117110136316053) (lf 1387141674136125476) (lf 1794139) (lf 3162411)) (node (lf 120407194837147) (lf 139100906021021) (lf 1892455) (lf 3211615)) (node (lf 55528088969221) (lf 118211393151111) (lf 1957999) (lf 117657945423896)))) (node (node (node (node (lf 106662426886276) (lf 136349911810076) (lf 106662426886276) (lf 106662426886276)) (lf 56627600613383) (lf 876623) (lf 974899)) (node (node (lf 96217938911367) (lf 15435874371) (lf 96217938911367) (lf 96217938911367)) (lf 4228259887) (lf 12544182333624451366932) (lf 3350935)) (node (lf 47832446984199) (lf 93696104730988573316399126) (lf 68725718556701) (lf 3506487)) (node (lf 52231030448159) (lf 860289795624386718) (lf 66527500754985) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 11274616867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 5167947789) (lf 8121147447)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 103367511432038939215052822) (lf 3211543)) (node (lf 118209782210711) (lf 101716973658265) (lf 53332690001951) (lf 3260743)) (node (lf 53328528793629) (lf 1728707) (lf 136904835899561) (lf 3473785))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 7449862223) (lf 2072827)) (node (node (lf 83417800140907063963435012) (lf 16643981419) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 66526963769369) (lf 3178789)) (node (lf 7969822186296669536392) (lf 9224227824150620029082) (lf 57731139018789) (lf 3408215)) (node (lf 88521357631633) (lf 8412670172895966150788) (lf 13429788191944845393964) (lf 9664462864))) (node (node (node (lf 11342651529) (lf 13087719478) (lf 11342651529) (lf 11342651529)) (lf 3288702989) (lf 5704933395) (lf 16779165886)) (node (lf 117110136283269) (lf 1387141674136010772) (lf 6376087635) (lf 3309867)) (node (lf 981886983818403986) (lf 139100905906333) (lf 108203214782563847118798918) (lf 3375457)) (node (lf 99517413531813) (lf 13356277897) (lf 16040911023) (lf 10201423896)))) (node (node (node (node (lf 4630585349) (lf 98966650126366) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 1679555) (lf 811059)) (node (node (lf 26939175837705) (lf 16913031292) (lf 26939175837705) (lf 26939175837705)) (lf 7449600047) (lf 990910679573217476) (lf 3383707)) (node (lf 118207768879251) (lf 105015642742935) (lf 139103053766813) (lf 3375425)) (node (lf 52231030431767) (lf 516145) (lf 136904835916005) (lf 3244399))) (node (node (node (lf 4764852231) (lf 14362001443) (lf 4764852231) (lf 4764852231)) (lf 10920940888539839889416) (lf 15906513101) (lf 2039929)) (node (node (lf 29138736029715) (lf 15435874400) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 118761685827734) (lf 3408153)) (node (lf 13745439023113) (lf 833265998702641304) (lf 6510338141) (lf 3244363)) (node (lf 2214846481) (lf 46734412128261) (lf 1908905) (lf 3219847))) (node (node (node (lf 9739988966106397196292) (lf 138549740404776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 385069) (lf 1712209) (lf 2056379)) (node (node (lf 99516339626131) (lf 138555109113976) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 16711885015) (lf 3326245)) (node (lf 17044376608787) (lf 68723570860061) (lf 13134568224772871192612) (lf 3359067)) (node (lf 319523) (lf 12027736546106338197510) (lf 16980484301) (lf 86871619387416))) (node (node (node (lf 42333143965709) (lf 125356540198966) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 14698586323) (lf 1024121)) (node (lf 30238247673875) (lf 828761849185206420) (lf 16846135515) (lf 3211569)) (node (lf 51129237069845) (lf 4228341791) (lf 128108608643271) (lf 3309923)) (node (lf 125905424130181) (lf 15638143173) (lf 16040911055) (lf 86871887822876))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026915284316102788) (lf 1044953874094915720) (lf 16040730801)) (node (node (lf 112711552868493) (lf 14227767363) (lf 112711552868493) (lf 112711552868493)) (lf 11879686285) (lf 8043744303020015894674) (lf 3195139)) (node (lf 30238247673863) (lf 30239992635415) (lf 68725718605909) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 105015911309471) (lf 1071984270166999206) (lf 3506533))) (node (node (node (lf 11074084997) (lf 117658348077086) (lf 11074084997) (lf 11074084997)) (lf 127004935774343) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 15772319828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 1761367) (lf 3244301)) (node (lf 118207768879239) (lf 855784546461073558) (lf 1135028616763703500) (lf 3227973)) (node (lf 855771900802187414) (lf 1441185969645944864) (lf 16712016103) (lf 3359091))) (node (node (node (lf 11208302727) (lf 16912449571) (lf 11208302727) (lf 11208302727)) (lf 101716705222823) (lf 8707854109071898083468) (lf 136904768684216)) (node (node (lf 46731190542357) (lf 126459138850916) (lf 46731190542357) (lf 46731190542357)) (lf 11879686313) (lf 48934106603545) (lf 3277083)) (node (lf 101715094462613) (lf 1531963) (lf 1859683) (lf 3375445)) (node (lf 2214830097) (lf 15369609413) (lf 1007723) (lf 3416479))) (node (node (node (lf 11342520455) (lf 12080382004) (lf 11342520455) (lf 11342520455)) (lf 1433773) (lf 1712333) (lf 14020088513050138345532)) (node (lf 117108525703317) (lf 12550824083) (lf 136903762026649) (lf 3408169)) (node (lf 10404369013426501148690) (lf 68723570810909) (lf 1044961022799544484) (lf 3277149)) (node (lf 55528357437477) (lf 14430036103) (lf 130307497500845) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 125354795368476) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 745549) (lf 130857454665904)) (node (node (lf 87420906365063) (lf 786499) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 12544200349672429731908) (lf 3293443)) (node (lf 47832446984211) (lf 11437512784544503578646) (lf 53332555767837) (lf 3359031)) (node (lf 8117288054694580748428) (lf 12819292335) (lf 1908841) (lf 3457383))) (node (node (node (lf 11074183301) (lf 10604077086) (lf 11074183301) (lf 11074183301)) (lf 1035927981128999046) (lf 5436448781) (lf 137454121795762)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 103366625961301253300994070) (lf 3490067)) (node (lf 118209782145171) (lf 101717107875993) (lf 1135028616360984732) (lf 3162439)) (node (lf 1318945) (lf 811075) (lf 1908965) (lf 3375481))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 128105521160357) (lf 6375989319) (lf 8389615675)) (node (node (lf 46731190509573) (lf 15435915366) (lf 46731190509573) (lf 46731190509573)) (lf 1466419) (lf 66526963769429) (lf 3522845)) (node (lf 119307817394325) (lf 8254906427) (lf 1053968771944571074) (lf 3490133)) (node (lf 6509830169) (lf 15369543813) (lf 1941613) (lf 9663963152))) (node (node (node (lf 11342520453) (lf 136351522422836) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 1728595) (lf 139104999932092)) (node (lf 99516339626117) (lf 1387141674136125460) (lf 6376104027) (lf 3195179)) (node (lf 102814874558611) (lf 103915996946589) (lf 57731273252903) (lf 3277151)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 1648378493627121710) (lf 10201333784)))) (node (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 876635) (lf 1007715)) (node (node (lf 927837191354310790) (lf 16643981379) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 12544200348022960848916) (lf 3416479)) (node (lf 84022336846697872777953286) (lf 105015777091763) (lf 105181121531399715726917660) (lf 3522871)) (node (lf 34636696870935) (lf 4228358177) (lf 66527500738601) (lf 3178861))) (node (node (node (lf 1543577607) (lf 12080021539) (lf 1543577607) (lf 1543577607)) (lf 22542605918217) (lf 7315628109) (lf 7986798679)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 26941189333009) (lf 118761685926086) (lf 3227927)) (node (lf 7896026205551422750854) (lf 136901614280873) (lf 52232909938719) (lf 3342663)) (node (lf 18144022437905) (lf 1859779) (lf 15638241449) (lf 3506553))) (node (node (node (lf 22541666164743) (lf 126455112319016) (lf 22541666164743) (lf 22541666164743)) (lf 8560118005452542083208) (lf 14027448519) (lf 16980599003)) (node (node (lf 86321931657363) (lf 16644923512) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 14564384981) (lf 3195173)) (node (lf 7969822190145161576584) (lf 1548349) (lf 13134568226422340206660) (lf 3473751)) (node (lf 88521223381137) (lf 1630279) (lf 16980484325) (lf 136349106503696))) (node (node (node (lf 6198790635083801870468) (lf 116560447045686) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 6107619411) (lf 2048190)) (node (lf 6641530511650192507012) (lf 103916265447589) (lf 8255168603) (lf 3326251)) (node (lf 981886983952621714) (lf 851282596235411612) (lf 108203214782563847118798886) (lf 3408225)) (node (lf 125905692598437) (lf 14564335815) (lf 1958095) (lf 15771828248)))) (node (node (node (node (lf 2483200005) (lf 100066161770526) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 1794253) (lf 679987)) (node (node (lf 44531361882121) (lf 117661971955796) (lf 44531361882121) (lf 44531361882121)) (lf 7449468943) (lf 990910679573217428) (lf 3178761)) (node (lf 87421443301511) (lf 855785096552530086) (lf 139103053717709) (lf 3408193)) (node (lf 86441664369572614550798358) (lf 516129) (lf 15638257893) (lf 3260783))) (node (node (node (lf 2617434119) (lf 786467) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929608) (lf 14832738501) (lf 1693419988264484952)) (node (node (lf 46730922074131) (lf 876640) (lf 46730922074131) (lf 46730922074131)) (lf 3288670225) (lf 118211594469526) (lf 3473689)) (node (lf 10330573015638421454868) (lf 1116994424628740264) (lf 53332690051105) (lf 3260747)) (node (lf 6509830175) (lf 55531042021381) (lf 16712016041) (lf 3277179))) (node (node (node (lf 9740061023700435124228) (lf 100067638165556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 483373) (lf 53331750412305) (lf 2072701)) (node (lf 117108525670547) (lf 12550840499) (lf 14564384921) (lf 3211559)) (node (lf 32437673631771) (lf 4094074925) (lf 13134568226422339960868) (lf 3391835)) (node (lf 417827) (lf 14430101703) (lf 16980484269) (lf 10200834072))) (node (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234829) (lf 14295916691) (lf 1024097)) (node (lf 47830433718291) (lf 846776247694688404) (lf 14832853147) (lf 3244337)) (node (lf 51131384569883) (lf 4228309039) (lf 128108608413863) (lf 3342691)) (node (lf 99517413499013) (lf 14564335753) (lf 16040911023) (lf 10469269532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b2329c5c70ca5 0x228246fc3d90a66 0x22b2470c89f0992 0x133e47084cf098a) (w 0xc82470c5231029 0x7e418048e385ba 0x11c425840ef81de 0x239e3e3878291cb)) (q (w 0x12be25a8613095d 0x12d635d869d0ea6 0x23a616880cd05dd 0x1c3a475c7c90ea5) (w 0x23be35d88ed8f92 0x334168813f061e 0x1f163e387c491e3 0x4fa479c62b0b0d))) (q (q (w 0x19ca47ac10b098e 0xd4c0bb48f78c4a 0x1aea0bbc18f0322 0x23e6258818f91d6) (w 0x23ee30a861f0961 0x44c47ec2d1061d 0x240632a866a91ff 0x12ca481c1230971)) (q (w 0xf3425049058226 0x314177490781ea 0x21a2484c61f06c2 0x15d2485c8710bae) (w 0x138c431490d8a92 0x1394454490f90de 0x138c3f5491189d2 0x230a489c9110ff2)))) (q (q (q (w 0x127a48ac7ef09d2 0x16fc324491781da 0x1d4c3e487469233 0x11c425684911237) (w 0x1c1c3d986ca923b 0x24863e3871e923f 0x19ba491c5d71201 0x1e9c31049258caa)) (q (w 0xce442d47a78d3a 0xdc43374927866a 0xe4c13649298caa 0x1c1e3d987069257) (w 0x230a496c4df1159 0x1d5a497c8531232 0x1c0a498c78f0f4a 0xe44192493391da))) (q (q (w 0x24de1c88320926b 0x1ddc49cc7c70e91 0x130c2a284911277 0x16cc3fc449188e2) (w 0x175c2b1493d8fe2 0x25062db8562927f 0x247e0c5891f05e5 0x24861d389210e09)) (q (w 0x1d2a4a1c3e50975 0x125c3a5c6cb0f66 0x24ec2a244978316 0x24ee1e2849c8f67) (w 0x249c424833b10dd 0x251e32a866c928b 0x22ea4a4c3e70979 0x1ad408b494b8b22))))) (q (q (q (q (w 0x13e427985448d6b 0x13e6274886e89e7 0xc324a6c3c50949 0xb44178470f8e1e) (w 0x21bc07688a8929f 0x254e2eb867092a3 0x1b32348c6910d71 0x1dc43a046b98d32)) (q (w 0x1b3613284190dea 0xbea4aac5f904d9 0xf9c00a495785c2 0x256e2fc860a92b3) (w 0x1bda4aec3570cdd 0x1ec237bc2650d2a 0xc924afc7050f8e 0x18742ad49618446))) (q (q (w 0x25961b9866e92c7 0x127a35bc7ad0d6d 0x10e420449678a46 0xa0c1364439880e) (w 0x25ae3e3870492d3 0x220a44cc8990029 0x19c24b6c32f0676 0x1c2a4b7c5250bba)) (q (w 0x25ce3a789718ef2 0x25de24a897585e2 0x13a445b497985a2 0x1e943a6497b89be) (w 0x156c24a897d8f0a 0x148406f84a492ff 0x19544b24981878a 0x26161c4826c9307)))) (q (q (q (w 0x190a3a7c7790e9d 0xecc4ac4987866e 0x26260e9882892b3 0x1ec24c5c5cf0ce1) (w 0x1f243c5498d9272 0x26462eb8608931f 0x12524c9c6570a01 0x1bd413249958c3e)) (q (w 0x214c19d88c28deb 0x16ac1138258932f 0x12140b885009333 0x1a743c5857482e3) (w 0x2676163825a9337 0x267e2ef82c70c21 0x1c1418786970e21 0x268631a894f05a2))) (q (q (w 0x182a411c8230029 0x268e2de825b051a 0x25324d2c4fd0c5d 0x15fc320494d8a42) (w 0x19fc45c49a78982 0x1fac19c88629353 0x1f8c19687e49357 0xccc19c885e935b)) (q (w 0x19fc45549ad935a 0x1c143e386e6935f 0xf2c2b349b18476 0x26d630f82ee9367) (w 0x1f724dbc4e30c81 0x195433949b9837e 0x26f633f87fb1377 0x1bc44dfc7ad0d11)))))) (q (q (q (q (q (w 0xdc413649c1800e 0x26fc39e49c386d6 0xbb24dfc419000e 0x1eb439e49c585a2) (w 0x26f62c189bc938f 0x14060b6851d0a01 0x9b24e4c2d10619 0x156a4e5c36d06ea)) (q (w 0x1a5434949cd83d6 0x123c30d85568d27 0x1a5634b87490f06 0x1c543c1c7790eb1) (w 0x255e06e8956939f 0x9b24e8c1eb0475 0x195c31749d385c6 0x143c068849293ab))) (q (q (w 0x11c431d84ac93af 0x115c2f0842693b3 0x276e1d9860f0c16 0x277630782890c11) (w 0x12ba4efc4d90c81 0x18ec47f49e1939e 0xa8c123822a91ff 0x279632e826c93c7)) (q (w 0x1b0a4f3c9cf0621 0x31c40146c38d36 0x1a2c344800693d3 0x1a2e34e870e8d13) (w 0x17aa387c61f0925 0x17ae305860f087a 0x50a4f5c16b034d 0xb7417c49ed80b6)))) (q (q (q (w 0x1bae34d86ea93df 0x9b238bc69b0e2d 0x3344a749f18442 0x1a6e34d870c93e7) (w 0x992386c9c104c9 0x1cf420c46f18de2 0xdbc1b4826c8e7b 0x270602a814486d3)) (q (w 0x19ca4fac5831375 0x17ac4ed89f78cb6 0xaa418c822b048e 0x27d446d86430cf2) (w 0x91e2c1857f00a2 0x109c13685e70ac9 0x8ac32d865d0486 0x19e415483190ce6))) (q (q (w 0x236c02883b30c86 0xfac2c085830afe 0x1c143e386bc8487 0x91c4dd824287d7) (w 0xbea121c67f0b06 0xa2c17d4247805e 0x17ae06682f08bcf 0x27ba382c0cd13d1)) (q (w 0x17942b248db865a 0x27e649c86bc93d3 0x1a0e3428683000d 0x1a1634b87490925) (w 0x1a7435d81cf0285 0x18ec08584b30ea6 0x27ee19686428d2f 0x205c0ea846d0155))))) (q (q (q (q (w 0x4fc41987d9018e 0xe0402d82ab0546 0xcdc42e822b039e 0x1aec38a83130c86) (w 0x1d4c3ac869d0d32 0x221431d810b0966 0x15fc028820b07ae 0x1a6602a8471134e)) (q (w 0x1a5a34ec57f13f5 0xf5c34e88850d32 0x22e423889bd134e 0x23ac38146978486) (w 0x18ec08589f30966 0x1e94374469988e2 0x19e235fc6bf0d3b 0x1a6444283190b06))) (q (q (w 0x19e234cc9a707ae 0x42c47886e986f2 0x217411288850c76 0xfcc2b388cd03d6) (w 0x16042c1857f0c82 0x90c45c89bd134e 0x16060f1869710e2 0x23d43a9c18f0965)) (q (w 0x205e238863b0216 0x21c434c81cf0b01 0x26f412188b90d2e 0x12ca121c57f0c86) (w 0x17344f2458193ce 0x124c4fc813e8d2f 0x76c0ef85ea8d33 0x269e08381428bd7)))) (q (q (q (w 0xc4a121c67f0485 0x19d24dec63b0702 0x278c30749e58caa 0xfdc321858300a2) (w 0x27924fec57f0c82 0x190c2c189fd0632 0xc2a121c57f0486 0xde4185c3130c2a)) (q (w 0x27f616883108627 0x159a4ffc67f10b9 0x3240a24a0187a6 0x27d412189ae9407) (w 0x1b044b882ee8487 0x2a616480a892e3 0x19ea4fac3d30949 0xc6433c4a058716))) (q (q (w 0x15fc4db8242940f 0x282627486408487 0x1b92121c2430afe 0x18ec2c04a0b8f92) (w 0x28361c089c88b03 0x2812507c47b0971 0x273c2594a118cba 0xc5631d83151427)) (q (w 0x19e250ac4e70c81 0x1441158a178552 0x196c4ed86969433 0x131c43249db8b9a) (w 0xbba50dc7e310c6 0x276c3394a1d9266 0x2864110805113c6 0x160c503857f0b06))))))) (q (q (q (q (q (q (w 0x205a2bfc57f0c86 0x8ea4edc0c70386 0x11ec25049e38dd6 0x276e26389da940f) (w 0x2866178861d0ab1 0x287e307843d0c15 0x205a04bc2ab012d 0x186c2ba42ab898e)) (q (w 0x31c40245758966 0x2ae04880aa902f 0x1b32510c5150925 0x190a0b0c15f02c2) (w 0x91c46d4a238b42 0x120425b424785ba 0x239448d8492944b 0x191e2d98646944f))) (q (q (w 0x28a62bd89310965 0x9a416f820705f1 0x28b63e3878c9457 0x15e2517c61b0af1) (w 0x1d6430e87790f22 0x1d6631b84b3062a 0x1e3a3c8c97d0aad 0x28b43a4478f8f4a)) (q (w 0x124c2a485790e93 0x1e2e505878a92fb 0x12ca3c2c7a50f09 0x23ac3d747a5945e) (w 0x5ae0b583549417 0x8aa4c6c98d0925 0xc76154831d009a 0x25a2516c5d70cd9)))) (q (q (q (w 0x3b42504969854a 0x28c63118674945f 0xbf2519c62b05f1 0x1a4c0034a358c56) (w 0x17e42f8822c8d27 0x26161c78984946f 0x19d451cc2ad063d 0x9b451dc655071e)) (q (w 0x15da51ec37106d6 0x179c17e4a3f8a92 0x2c00481368bcf 0x1c863918720826f) (w 0x15e2471c98511c5 0xb7451e4a418a92 0x13142388a20947b 0x289e2388a269443))) (q (q (w 0x1a5a369c7230da5 0x290e33c86770bf2 0xf0c20c89c70e4d 0xb740908936938f) (w 0x28444958a42948b 0x188c2b4492b8be2 0xe2c33b45698cd6 0x25a508c69704da)) (q (w 0xecc1f740978096 0x153e1db854e87df 0xf52243c3b5090d 0xcac52243d58762) (w 0x17562e085d4948b 0xb6a10dc1dd0435 0xea41e142db83be 0xf761d583dc8787))))) (q (q (q (q (w 0xf022f7c5c30bdd 0x17142a543c18752 0x7ce0ed81f28a97 0x2662099c1331291) (w 0xcb4123494980ce 0x237e31b88de848f 0x268a4ccc1131379 0x18dc51449a3858e)) (q (w 0x1a3e3478006937b 0x1a343c687000d 0x1abc05940078d1a 0x2ce35880b28d1b) (w 0x992357c6ed04c9 0x1bcc13246b18dde 0xa0637c828084cb 0xb6a150c6fb0541))) (q (q (w 0x1ce420c42db8e02 0x1bbe39d84188ddb 0x1062379c73f0831 0x1d0c20c46f98e82) (w 0x1bee3ae84fa8833 0x152a27dc75f09f5 0x1df42a547018efe 0x1ce63d486208a97)) (q (w 0x194a310c7ab0c41 0x1f0c329473b8f7e 0x194e3e086528e7f 0xa0237dc7c90df5) (w 0x1f1c27d42818f8e 0x1ce63e3873889f7 0x1b42360c7790d81 0x1de434646d18ef2)))) (q (q (q (w 0x1b3e39186ce8d1b 0x2ca356c7230d59 0x1c8c15040b38e46 0x1c8e3dd872e8543) (w 0x1bb2357c7bb0d5d 0x1ef436b46ed8f76 0x1cbe3de87628daf 0x1ac2343c7bd0d0d)) (q (w 0x1ef437746b18f7a 0x1a8e3d686a28ddf 0x1cca393c7ad0e4d 0x1e8436c47338f5a) (w 0x1d063d0879e8db3 0x1cd2394c7a10e51 0x1e8400347358f42 0x9963d08264800f))) (q (q (w 0x1aa2379c7a10de5 0x1dc439546a98ee2 0x1d0e3b887688e57 0x1be2347c7710d1d) (w 0x1c6c35546f98ee2 0x1b7638d86dc8d57 0x1b8a364c71b0d91 0x1c6c35246e38e36)) (q (w 0x108621080148d4b 0x521dac3b50029 0xecc00a43b18762 0xede1db80148767) (w 0x5220ec41d0029 0x222400a4425884a 0x1d7644e80148e37 0x523afc88d0029)))))) (q (q (q (q (q (w 0x1fa400a476390ea 0x5644880148ed3 0x109a009c013084d 0x44213400d801a) (w 0x109e0f087008023 0x28622a5c1e10a95 0x7ac2af470183d6 0x7ac4b182ec8ee3)) (q (w 0xb54169870c8ef3 0x16bc1e5840a8efb 0x25ac47387788eff 0x4400988988ef3) (w 0x22623cfc8d7001a 0xc3a3d0c1250236 0xc3a3d4c3810226 0xa0c10447ab8e2e))) (q (q (w 0x89c2d5894904ae 0x1eb64af82ee844f 0x1eee0fd82e105f9 0x1b323dec9850641) (w 0x156c2e082770866 0x17c430547bf8ab2 0x19dc15783948f83 0xbf23e1c6551376)) (q (w 0x1f2616e87c783f2 0x1fa631984c511c9 0x95c18f838912d1 0x17c42d288f304b2) (w 0x16944794389844a 0xee42ab48758be2 0xb4450e88fe9113 0x8942c3488d8702)))) (q (q (q (w 0x22462d8854d0be2 0xbe244ec4d11151 0x28ac16f88f3805e 0x258e39283c09293) (w 0x26fe23a8473137d 0x51450cc9f90931 0x24e44ca82ee9453 0x13643224a2b92d6)) (q (w 0x83c10a870c948f 0x292632a8676841f 0x252616f894905f5 0x28fa525c0fd0d11) (w 0xb7c0b54a4d8426 0x195c240850082d7 0x293e16c830e8a03 0x140c4c54a5181fa))) (q (q (w 0x29562e7894694a7 0x4fa52bc5530e71 0xc3a07dc0bf01f6 0x23b4249861f0c26) (w 0x4fc35e86bb1272 0x196433746138206 0x296e109857894b3 0x1e7a52ec3df096d)) (q (w 0x251c33784450a32 0x147c49d4a5f8caa 0x15c08081429277 0x292e0838a4a8203) (w 0x123a530c4d7093d 0xd0a531c3ad0752 0x299618082ff05ba 0x170437687970ba9))))) (q (q (q (q (w 0x29a613b85d494cf 0x21fc535c5f11375 0x29be1c88a4894db 0x1a52538c5c50ab1) (w 0x15e22e8c5d10776 0xa4c51f46958082 0x32c0a24297852e 0x1e143da4a7380b2)) (q (w 0x18c42a4863f0ab2 0x12641dd89be8f6b 0x1a5253aca630926 0x1b0c3dc4695807e) (w 0x29e61bc830c94ef 0x29ee21884370abd 0x19ba530c47b14c1 0x155a53ec2ff0c4e))) (q (q (w 0xe444194a7f886e 0x2a0e23684049503 0x19aa520c6311481 0x17045384a858b9e) (w 0x2a1e01983b094e3 0x8f24d3c057134d 0x17c433d4a89803e 0x2a363188a3e9517)) (q (w 0x2a3e0a286bf0481 0x622548c5f10b15 0x10fc296407f80fe 0x17dc4dd4a938942) (w 0x2a5e2ef8946952b 0x25241364a9986e2 0x2a7610583269537 0x128a54fc0130765)))) (q (q (q (w 0xaec37a48899112 0x260c4054aa1856a 0x2a8e286850f1172 0x4c00680110ebd) (w 0x261433b4aa5916a 0x235c553c6551532 0x123a555c8dd1553 0x270c54d4aad88e6)) (q (w 0x2abe2fc89ba9537 0x237446b8a991536 0x1e7a46bcaab0686 0x235a54dc5250a3a) (w 0x1a0411981390cfe 0x2ac631c8a4c91af 0x15e23c5c78b047d 0x15242c98a4d08a2))) (q (q (w 0x9b2526c2130c72 0x19642c48585055a 0x19c433785df0c46 0x118c233879e9567) (w 0x2ade32c866c956b 0x29244dd82af1421 0x91c1034ab99532 0x162a123c32d13de)) (q (w 0x177c3364abb8bea 0x1a2255ec26d1386 0x40608080fb14e6 0x161a543c011150d) (w 0x17c43398abf8c46 0x188c2c24ac18b42 0x2b042f882430ce6 0x1c5c3c94ac18b42)))))))) (q (q (q (q (q (q (q (w 0x2b161c98a429587 0x23be0a188ef0615 0x23ba345c68b0dc9 0x136424f4ac78206) (w 0xe045634ac988f6 0x2b2e1b9896e958f 0x18e4109878b0af1 0x50a3c5c5930a92)) (q (w 0x19ca35fc23f0d7e 0x2a7a2e4c5c90b9a 0x296a54fc3df07ce 0x3841d94acd8c72) (w 0x2b4623d8906959f 0x11a4569c3c90815 0x10e41ea840695ab 0x2b560348ad495af))) (q (q (w 0x10022a7c5cb0a9d 0x1282014c4090052 0x23cc17d40e181c2 0x23ce2dc86408b97) (w 0x2b6e46b8ad989ba 0x2b7625e80f90615 0xb1434b8a0504d9 0x2b6c4d44a058592)) (q (w 0x177428f89009353 0x17e41c9867495bf 0xcb451e824695c3 0x2b8e2718644848f) (w 0x91c336828d11b5 0x91e1968655147a 0x21e445a82331352 0x183a46dc8d715b6)))) (q (q (q (w 0x140c5514a05940a 0x2b9654a8aa49547 0x2b2c4b28ae78a3a 0xde45244ae98caa) (w 0x2bb65708a1095d7 0x31c5758613104e 0x227c5518ae91016 0x195454c84c109c6)) (q (w 0x73c45a88d70c82 0x16e44d488db15b6 0xe04187461391ae 0x1d3c24748278206) (w 0xe040d147878f0e 0x85c18648b58206 0x161246bc63906fe 0xc2a46dc5f10b46))) (q (q (w 0x2a8e08189a98702 0x2b6e1df80cb0931 0x15fe2c2857f0b0d 0x14aa574c4e10c89) (w 0xbea20fc52f083e 0x3a40ac452b81ca 0x175c335415980da 0x2bae2ec86108a5f)) (q (w 0x8b2577c1290971 0x160e02882ad0b06 0x1fa2578c0650769 0x1a044294af38226) (w 0x28d651a856695eb 0x2bde34187250785 0x159257cc0830159 0x161a57dc5db0402))))) (q (q (q (q (w 0x190a121c5850486 0x15342b14afd8b5a 0xabc51c459d8b3a 0x2bfe23d84ba9473) (w 0x8b2580c63711c9 0x24c42bc4b03809a 0x19dc51c86969263 0x15d2582c9850cf2)) (q (w 0x12522bac8eb131e 0x13d42494b078f22 0x42c25944f589de 0x2c2e2a6862e9613) (w 0x1902586c3cd0939 0x286409f4b0f8b66 0x31c0e2850f09a2 0x2c462868a629433))) (q (q (w 0x4fa589c0c5027d 0x143c24c4b15839e 0x13a44794b17818e 0xeac2638b089633) (w 0xbba58dc63b075a 0x17e433c4b1d92e6 0x19e415881aa963f 0x1a6c4ae88e88563)) (q (w 0x3c41e684a492bb 0xeb41d589049643 0x17f41f08584920b 0xcd40fd83009647) (w 0x2c9e2f88672964b 0x2ca623d84db1205 0x19e2595c681111d 0x246c5314b2d8bee)))) (q (q (q (w 0x241631a84c5120a 0x812597c0d105dd 0xeac52d4b31851a 0x15842514a5b875e) (w 0x2cce1e584a08ac3 0x1e223d5c7ab0eb5 0x19545704b3593c6 0x2ce634d8788966f)) (q (w 0xaaa59dc4d90971 0x1c0c1774b3d819a 0x134458b4b3f8f4e 0xdcc4ed8806962f) (w 0x1d6c34d88e910c2 0x276e1ab83ab1636 0x1912549ca93093d 0x168432044e789ce))) (q (q (w 0x12dc02784b89683 0x12f25a1c4d908f6 0x17c42c243ed87da 0x13425d4b458a9a) (w 0x2d262dd8642968f 0xbdc2b24b4b866e 0x2d3e2dd8640969b 0xeb41d584cb1611)) (q (w 0xb441774b518c76 0x11ec26b893a96a7 0x2d5607389669277 0x102a5abc47b09b6) (w 0x1a0444b4b5988c6 0x3b41e584a496b7 0x2d7e23f83b496bb 0x18fa5b0c5970c7d)))))) (q (q (q (q (q (w 0x11fc24f4b638c6a 0x2ade2eb8ab696cb 0x18325b0c63516c1 0x49c1f64b67854a) (w 0x2da6262863e87db 0x4fa5b5c47f1665 0x2c7424a4b6d8386 0x2dbe4b582ee963b)) (q (w 0x19125b8c4590cf1 0x18e452d4b738672 0x221c0e78b3c94b7 0xcec43084e30fce) (w 0xeac32189870c82 0x2d4259ec88f10e6 0x221c3f38b111236 0x250e24189429237))) (q (q (w 0x130427484e31235 0x2b64445888f10e6 0x28b248dc5b90c82 0x164c4498b758caa) (w 0x224a52dc87314b6 0x251c51685cf0aba 0x15761d783a90caa 0x15fc0f1862b05fd)) (q (w 0x296c44a85f10aba 0x1e3c4308b3d109a 0x1d5c05d80cd11ce 0x2d4415589db0eaa) (w 0x138c3f38887039e 0x246c44d88f309d2 0x16e444788730756 0x190a2aecad91116)))) (q (q (q (w 0x28b2439c5bb0676 0x225a48dc65506e6 0x183a2aec55d1656 0x116430549db88c6) (w 0xf2c2004a5b8c22 0x2cf61ef84630b5e 0x2d725a8c5fb0c15 0x120425c4b5d89ca)) (q (w 0x2de6233840a96ef 0x158a5bdc6290ac5 0x18a4598c5671662 0x2dae06d8b6a96fb) (w 0xeac31f8a0b0965 0x2bf25bfc633075a 0x157459588970666 0x82c49a88209657))) (q (q (w 0x2a12410c53501f2 0x298c49ac5570a06 0x221c588889b0caa 0x1d1c1d783a909ce) (w 0x20842bc4a858f02 0x23ac4c784ad0966 0xebc1d683ab150a 0x221a410c6370aba)) (q (w 0x2462542c4c309ce 0x20842c9884d09d2 0x288c44a4821950a 0x224c34088971042) (w 0xccc5ad48219656 0x20862ae8821112b 0x225a44ac8950ab9 0x222c44a868115d2))))) (q (q (q (q (w 0xc8a410c88f1042 0xccc3224895844a 0x288e1c883269233 0x231a542c32905f5) (w 0x23d2595c8af0c6e 0x23ec1884b5b819a 0x34009871a9703 0x5aa38dc8a70022)) (q (w 0x1a5c1b4816b8716 0x229e16482c504da 0xc441bd80af0e19 0xbe25c1c30d11ae) (w 0x182a5c2c1fb05be 0x19c44e585f50586 0x8841618258970f 0x2e2e01982049713))) (q (q (w 0x188c2b285630516 0x2e362eb89530cd6 0x1f360e881bf0f99 0x1a4a4dcc1cf1371) (w 0x1da25c7c0c301a6 0x1fdc00680110026 0x2e464c289e48fef 0x42c31d88fb061d)) (q (w 0x9b25c9c8eb11da 0x19bc335828f06a2 0x6c60d88b12972b 0x179a3bec77d05dd) (w 0x10c2594b1381d2 0x1ebc38b88eb0622 0xf725cbc1150f72 0x251c2934b998896)))) (q (q (q (w 0x28c052828908d2 0x6340c8816d034a 0xe4c1b48a110106 0x1f3c40c81d50cee) (w 0x15402d85350ffe 0x50c47280bb018e 0x1b043c1864b027e 0xc4438887150e72)) (q (w 0x73c238863b0216 0x137441f883b107a 0x20d447984c109c6 0xcb419b87df1072) (w 0x210c0ef81dd0672 0x1be432940a383c2 0x4fc53b863e82db 0x6962dc86428323))) (q (q (w 0x3d43e341e1865a 0x192e26b8ad08513 0x1f223e3c6811089 0x26ea3e4c32901d2) (w 0x16c0a247cf8bda 0x29de2ee8946906b 0x20ea568c10b0621 0x28c321483b936e)) (q (w 0x20f626e883c8147 0x2cca051c5b90145 0x20fa5cdc47b09ae 0x17c44f24b9d8d02) (w 0x2e765ce8844973f 0xce457440a38146 0x139e19c84e69743 0x7760ef81dd15a1))))))) (q (q (q (q (q (q (w 0x5420efc2211575 0x276a55dc12500c6 0x138c47949db8bee 0x2e8e33f883e95a3) (w 0x76c4f9893303b9 0x190a0edc0a3106e 0x24ce2dd81dd8662 0x5424c5c3571315)) (q (w 0x130c41f4ba580ea 0x76c58c87de974f 0x2cdc4e541db973a 0x1ffc28188190cde) (w 0x4fc4eb8493020a 0x1c2c360874f0caa 0x1f7c06681cf0bd6 0x20dc23888430666))) (q (q (w 0x76c41c81a50146 0x2e745d18847174e 0x1e4a051c83b107e 0x16e405141db8d36) (w 0x124a051c83f0f8e 0x188c33945eb92e6 0x15fe2d085f10afe 0x18cc42286371082)) (q (w 0x28e479883d0146 0x250a2d0c35714a5 0x28c5ce47c7823a 0x1f7e41087e68147) (w 0x109a2a5c3af0a95 0x2c6c3ef43af875e 0x1f9e23d8b3a884f 0x1f1a3ffc4e516d5)))) (q (q (q (w 0x164452047c789be 0x20862c88a8c9033 0x2e2241bc63316d1 0x135c59e48398b4a) (w 0x77e2d281de9077 0x1ea241ec32f1575 0x16443da47a98c76 0x20fe0dc88b48f6b)) (q (w 0x89a420c63b1611 0x18dc2ba42278012 0x210e31d8b968aeb 0x2e1a422c63b1701) (w 0x164c55848478b4a 0x89e0338226916b 0x2e322e8c5110ba1 0xc456b49438b5a))) (q (q (w 0x165c4634031880e 0x19c44c4a418b2a 0x142c20c4a5390b6 0x15244e64a8d8a0a) (w 0x29f43128560939b 0xdcc291866f0ce2 0x4c543456181e6 0xfec30785fb150f)) (q (w 0x1104103824f0496 0x128c17d826d0066 0x196432b828d093e 0x19c42e686250c4e) (w 0x3cc1b9896514fa 0x1eb431f424f8a46 0x2bc34a870c8b9b 0xbc417682950692))))) (q (q (q (q (w 0x1a6c4e483110476 0x18e416887170dd6 0xbb214ac0a30426 0x1a6c14a823b04e6) (w 0x9ce10982d10dd6 0xa5c14e868b0475 0x22d410986390b26 0x1a54057868e852b)) (q (w 0xbc42ad83110042 0x1b944b588e711da 0xc0c2ae82d10dce 0x164c0f586390a92) (w 0xbc21a4c0a30426 0xb4434d82730032 0x1882139c3030aba 0x1a3c1e0864d08ea))) (q (q (w 0x1efc00e843314d2 0x9cc3c4855b0ab2 0xd2411e823b0076 0x1bd4357872b0f2e) (w 0x15e452683030aba 0x152431c82130b26 0x170c0f582d1052a 0x188214ac0a3116a)) (q (w 0x18821a4c65108f2 0x1c9c32783c1137e 0x28c219873d14ce 0x1a0c239896288eb) (w 0x11d432883490c42 0x15642198277052a 0x157413987890ab6 0x22d42e18a4d0606)))) (q (q (q (w 0x15e411e803b0476 0x152431c82130b26 0x1e742f742738146 0xa560f882f084ef) (w 0x18421a4c0a315ed 0x11d62ef84738592 0xd5c249897305e9 0x11e6335866d0a06)) (q (w 0x193632b851d12c9 0x2112345c3fb0c11 0x156a34ac8ed11d6 0x2392373c2f11672) (w 0x23420c7c13f031e 0x214a386c6330c6e 0x1c9e43d88bd116a 0x14aa3cec10b0281))) (q (q (w 0x88c12b452b866a 0x1db429d47ad80c6 0x3d456747bf8dde 0x128c1f9849e81eb) (w 0x74c0ba43f381ea 0x123a0bac1ab035a 0x1a4c1a484190a0e 0xb6418841ad8146)) (q (w 0x1acc06a4845821e 0x2e9206ac0a30d06 0x9c40f946b3866a 0x2d8434a87ae84e3) (w 0x20da4b1c4cd0216 0x1fa63f48a0b9416 0x29f6319863510f1 0x22da558c5ff0cf5)))))) (q (q (q (q (q (w 0x29f653e88830c76 0x35255dc5491179 0x2b3e085810f022a 0x1ec434d88e70e01) (w 0x134c066863f0f72 0x2a1616e8a8495af 0x2bde08285370961 0x1a4c584c73707b9)) (q (w 0x50c09f803b0196 0x125258dc0a301f6 0x1bbc34380cb077a 0x294402183dd0e62) (w 0x210458d81950616 0x1c5c361893911d6 0x1ee43d887af0a6e 0x41423888370fd2))) (q (q (w 0x6e40a143bd8146 0x28c0b04b1b820a 0x83e051820e82c3 0x1a341c0a30d05) (w 0x28c34340078146 0x26fe05189be8d0f 0x1a22349c0a30d25 0x28c34746898146)) (q (w 0x1bd605186f48d1f 0x1bc237bc0a30ded 0x28c35746f18146 0x1ac605186b08d5f) (w 0x29d2132c0a304c9 0x28c3664a758146 0x2a860518aa08d9b 0x292a080c0a30201)))) (q (q (q (w 0x28c5c14a4b8146 0x1df6051877c9677 0x962051c0a3171d 0x1bd259ec0630446) (w 0x7ac4284b698d1e 0x10cc2ea4b6b915e 0x7ac2a489cd0ab2 0x2e0e341869e9703)) (q (w 0x13c40b64b8780be 0x5b649c873914ea 0x2e2631d810b031d 0x4c00680110029) (w 0x119c30448c19182 0x1a4c20c4b8d8bba 0x149428e87f6971f 0x2e5e1bd8aa08fef))) (q (q (w 0x263c188861d0aed 0x1ee43d78b9d8e2e 0x120c09784b89747 0x2ea60f582f0974f) (w 0x2eae12c802704a5 0x23925d6c9f10b15 0x1a1c35a4baf898e 0x6e4082818e8d6b)) (q (w 0x99c13583769763 0x27be19489ee9767 0x1cf25dac0af01a9 0x274a5dbc5330a62) (w 0x274e19287bd043a 0x2cba5dcc9850cf5 0x13942524b2f86c2 0xc3a5ddc3cd01d6))))) (q (q (q (q (w 0x2ef6168863b0216 0xf725dfc59b0b0d 0x1ee2399c73d0e66 0xc8a4f1cb6113c6) (w 0x44c3ac4bc18252 0x2f1610989c89787 0x2f1e10981030615 0x12625e4c1b70285)) (q (w 0x84c4b14bcb8772 0x2f36109823e92c7 0x2c0e18f8b030641 0x2c2259acb350ab1) (w 0x187c4204b098d26 0x2e2c2b14bcf8622 0x38c0a84b8b8aca 0x134025817482a3))) (q (q (w 0x4a40ab404b801e 0x38c06b83b282eb 0xbfa0ebc1d702a6 0x12ac1854bd18496) (w 0xb541074bd39032 0x2e0c02e4bd585a6 0xf6c08a87a49707 0x84c5e989628f4b)) (q (w 0x1ebc4c787b90e2e 0x2f4e09184bc92c7 0x2d1a5ebc20f0475 0x1bdc3d14b4780a2) (w 0x2f6e0f182ec97b3 0xbb25eec1e305e9 0xaec1204bdf83d6 0xefc2ad4be183ce)))) (q (q (q (w 0xf6c40c4be383da 0x4243494215842a 0x142c3664be581fe 0xec01c8bce97cf) (w 0x10c3494bcf8216 0xd361a6816297d3 0x15da078c0f113e9 0x1ac0a846178c2e)) (q (w 0x44c47d87a882a3 0x8643d249f58a6a 0xa6414e85768f4b 0x8ec1678a9c8533) (w 0xa7634d86eb05da 0x2a761bc820b1391 0x2fae02b81090281 0xec5f6c043047d))) (q (q (w 0x1045da4bef87ba 0x11c431987e9095a 0x20dc3d788eb098a 0x4140c84bf18fbe) (w 0x123a5f9c6330372 0xf6c2594bf58692 0x2ab25fbcbe50d26 0x1cb420c83c309de)) (q (w 0xeec53f848e955b 0x2fe655388c494ff 0x171c13182db0f4d 0x206422885ee84c7) (w 0x29a43da8235147e 0x8d614b879b0f46 0x20a216dc5ef0aed 0x8dc51f47b59446))))))))) (q (q (q (q (q (q (q (q (w 0x17a40cc5c314e2 0x1d9c28b4bfb8396 0x1dac28b4bfd8de6 0x12cc2568be509ea) (w 0x10c41d487af11d6 0x24e42388493092a 0x13ac2034bff8f62 0x300e20985169803)) (q (w 0x2fbe39b876b17de 0x19f42e48bf910f5 0x301633e851697f3 0x17a5fcc68117f1) (w 0x2fb2603c4190d4a 0x2f9434984b300ae 0x30261c8867897db 0x2e3a605c5c504c5))) (q (q (w 0x84c45a88450b86 0x8dc53886ee981b 0x2c241ee88450e62 0x10c41df8bcf181a) (w 0x124c24a879d09ea 0x24e43dc86c30e2e 0x109c4c787b111ce 0x13142388841089e)) (q (w 0x1ebc475810b175e 0x9da398c633106e 0x258c45a868906fe 0x9de3d7898f042a) (w 0x2fc065844f1611 0xc2c1cd823e92c7 0x258c4d3821100ae 0x1cc406580bf04ee)))) (q (q (q (w 0x1ee437586c30e2e 0x11c4420844f084e 0x23ac0858baf098a 0x9de31988370f5e) (w 0xefc0e58bcf180d 0x23d43ce84f50862 0x113c2138493092a 0x2ebc26284711082)) (q (w 0x214a1cdc6330216 0xf6c53f8689176e 0x210421388e70a92 0x42c5d784c508e2) (w 0xe6c05f80cb0c66 0x24e43d788eb10b2 0x1ee438b86c30f62 0x258e5fc8277106e))) (q (q (w 0x210422784271611 0x42c5d784c508e2 0xe6c05f80cb0c66 0x24e43d788eb10b2) (w 0x1ee438b86c30f62 0x258c5fc8277106e 0x50c1cf830a84ef 0x210413b8bcf0086)) (q (w 0x1b0c4758bf90216 0x20dc3dc87af0e2e 0x9de26284710c66 0x8f412082930435) (w 0x1d8422786ec8737 0x10c427a851717fe 0x24e42388493092a 0x15c0a044278f62))))) (q (q (q (q (w 0x8f24b1cbe50d26 0x15c2598bff8086 0xd343464c078212 0x294416c81c1036e) (w 0x1b24352869300be 0x10c41df8bcf0832 0x125447a879d09ea 0x11c4420844f0926)) (q (w 0x18cc0858baf098a 0x1e7607f83488383 0x23ac25683ab0212 0x246c4024a518862) (w 0xe941204c0f90fa 0x740118a731823 0x20cc16e8a229827 0x304c5284a23910a))) (q (q (w 0x1bac3618493092a 0x13143d889390f72 0x20dc3d784710c66 0xe141d34c158fd2) (w 0x7cc12f825d04f2 0xb743da438584e2 0x19f451147b5981e 0xe1411e820b0f6a)) (q (w 0x1a3c38c86db0d02 0x32c09d813d0d0e 0x9dc1748c15018e 0x3e43dc86eb0e42) (w 0x41408480ff0216 0x131425683ab0fd2 0x1ebc47584710c66 0x1b8c1cd413b906e)))) (q (q (q (w 0xe161d48348827b 0x8c60846e381fe 0x1b8c539801d0dd6 0x9dc24a8beb0862) (w 0x131424987b90d86 0x20dc3d8893908e2 0xe961d28a728e33 0x16429f88bf138d)) (q (w 0x12cc0a08191089e 0x13d41d484310e32 0x11c43198493092a 0x1ee43618277098a) (w 0x1ebc47587b11272 0x301238cc13b106e 0x1d8434480c7176e 0x1ebc0038c0b0d06))) (q (q (w 0x32c05f863308e2 0x13bc174810b0212 0x142c29d47b5906e 0x4ec27787b5081a) (w 0x2fc343876d020a 0x1ed608487190196 0x14ea511c1090dc5 0x424343876d020a)) (q (w 0x288c206840f0d02 0x131423887b5091e 0x20dc3d8893904ee 0x1c6405f80cb0276) (w 0x2c4448d889a8f6b 0x1ed44498807111e 0x1ec449c8277098a 0x1ed638c80c7106e)))))) (q (q (q (q (q (w 0x2fb43498271180d 0x7cc60348078dba 0x98460586d9000e 0x1dcc29d426191d6) (w 0x32c05f8b7f100e 0xba413b87b90dd6 0x23ac3da84b3089e 0x13bc23886330f5e)) (q (w 0x131441b87190276 0x231236cc13b0a7a 0x1444449c8bb1246 0x2dfc40382610832) (w 0x1ebc47580cb017e 0xba441b87b90dd6 0x140c3198471098a 0x269c5e38b0884c3))) (q (q (w 0x14d413081b90702 0x1b0c38b84ef0db2 0x2dfc09d84b3089e 0x1c6406580bf0f6a) (w 0x20dc3dc87af11d6 0x18cc23884c504ee 0x105c2078aac84c3 0x4ec259844f0a76)) (q (w 0x1ed45bf88070ee6 0x23ac38c80cb017e 0x9dc3dc86eb0f5e 0x1ec449c863305d2) (w 0x1b662628471106e 0x84c5e682710479 0x1c663478b090db6 0x300236cc6810db1)))) (q (q (q (w 0x122431e88bb0b5e 0xee41eb8139094e 0x1ec449c848f00aa 0x18cc3d788eb0966) (w 0x1ee43618b1b08e2 0x1b6429a84c5106e 0x4ec3da827704c2 0x8f4138823e8277)) (q (w 0x4ee09d885284c3 0x271a13bc01d0691 0x12cc0a0844f003a 0x10c45d784f50db3) (w 0x1ed62388493092a 0x201e206840f0a75 0x2e0209dc6810275 0x288e0f582f506be))) (q (q (w 0x288c42f89371039 0x2c242a487a7059e 0x18cc28b841309e2 0x199417a4a238756) (w 0x288a332cad703d6 0x3e4473869b0cfa 0x10c408281090216 0x1ec449c8493092a)) (q (w 0xeac4b1879b0ed6 0x23ac2388633095a 0x1b0c3f480ff0f5e 0x5e426288370f72) (w 0x125452884929623 0x20dc3d787b11272 0x18cc23884c50fd2 0x206420c4a519622))))) (q (q (q (q (w 0x263c3d888e71612 0x21c240cc3ab0f5e 0x2c4642f881d14de 0x2dfe0f5836105e9) (w 0x239c34d8a231622 0x10c4082810b01f2 0x1e6c3b581090926 0x18cc25683ab12c6)) (q (w 0x1fa407f87af11d6 0x11c424a87b90d86 0x131441b87b11272 0x2884332880292c7) (w 0x1ee434d863312c6 0x24e423884c50926 0xd2452888370f62 0xeac3f4810901fe))) (q (q (w 0x1ebc4758633095a 0x131424984950862 0x20dc3d8893908e2 0x131423884951826) (w 0x24e43dc86eb0d86 0x2c424b1c8370f62 0x258c0668a218cfa 0x1fa4082810b068a)) (q (w 0x258e31e81390276 0x2c42511c4170a2d 0xd8421347318e62 0x2b5c0f582f50b82) (w 0xea43dc869b0c66 0x24e423884c5092a 0x1cc22e0c8370f62 0x170626285c117e6)))) (q (q (q (w 0x23ac43686e30db1 0x1e7236cc3a917d6 0x1ee436186e397d6 0x124c24a84310752) (w 0x1cc63d8893908e2 0x171c2e282d50f4d 0x9de0a087b504ee 0x18cc2e086d90e62)) (q (w 0x1b0c5f587af11d6 0x10c41d484f50f72 0x11c42628493092a 0x170641b87b11272) (w 0x1a6c319866510cd 0x11c426284930f72 0x1ec449c89630b82 0x1b8a2e0c13b106e))) (q (q (w 0x23ac36c82770752 0x10c41d484f517d6 0x17042388493092a 0x1ee436184c50c66) (w 0x20dc3d787b11272 0x219a13bc9630276 0x9dc09d85c1819a 0x90436183a484ef)) (q (w 0x11c406584950046 0x1bac26287b11272 0x9dc02c88370f72 0x7bc17a42778d02) (w 0xd8c2e643a586be 0x29bc49b885d059e 0x212406683450ccb 0x212c07c8633098a))))))) (q (q (q (q (q (q (w 0x1fa4082881b0216 0x9dc31e81390276 0x64401d8bfa8db3 0x1a945f284b30282) (w 0x3e433246a58c66 0x1a9420c844f0966 0x18cc1df81c11096 0x1ee436187170f6e)) (q (w 0x216442687af11d6 0x11c424984950862 0x1ec449c86d909ea 0x2fcc40d8345106e) (w 0x33431e8139098a 0x1a9613b813b1092 0x3e408586651095 0x2fcc40d86a50f6a))) (q (q (w 0x1ee43618633068a 0x216442687af11d6 0x24e413b8849019a 0x4e409d88370f62) (w 0x231209dc4c50c7a 0x1a9640686659306 0x142428388670a06 0x1f9453787dc8db3)) (q (w 0x1f72371c10f021a 0x2e441c987e515e6 0xf643f985ff13ca 0x270c37186930832) (w 0x1043ef8929124a 0x11c431984c5095a 0x19f43fd46e38b92 0x1fa409d87e30dc6)))) (q (q (q (w 0x1ebc47584310a06 0x124c24a86d9077e 0x131441b87b11272 0x291441446e388e2) (w 0x43c086873190f6 0x10c43ef84190d26 0x12541df80410926 0x11c441b87b11272)) (q (w 0xcac471479d898a 0x2a841d3484d8b92 0x8a406c801492c7 0x21341918b130bce) (w 0x8a645e832b05ba 0x19543378ae11385 0x2916414884d8b92 0x2314114887b15e6))) (q (q (w 0x3e409d879d07b2 0x1ebc47584ad0fd2 0x124c36c85030c66 0x131441b87b11272) (w 0x19f443386e308e2 0x98c6068b088453 0x17143d380b1000e 0x8a42e38415082e)) (q (w 0x1c5c09d87df077e 0x1254218898f0f72 0x1043d889390926 0x20dc3d788eb095a) (w 0x1fa42388633098a 0x140c49187fa8163 0x24e4249867d0fe2 0x11c426288370f62))))) (q (q (q (q (w 0x4343988b108453 0x10c43ef8349021e 0xcac19142638082 0x1b6460788848db3) (w 0x21c449188688dc7 0x1e9c16786e28e63 0x682371c4f10a12 0x2340d9816106fa)) (q (w 0x1adc3558517022e 0x1cf420c86cd0ec2 0xeba355c7df0dda 0x4f611e8571027a) (w 0x6cc1be815f0341 0x1ac43488517022e 0xe6c36f86e10e5e 0x1b8c355845307b2))) (q (q (w 0x10407c8471027a 0xafc11e820b0526 0x2a4208bc2410576 0x84c45d88bd0b3e) (w 0x8f41058731022e 0x98c001801d0046 0x1ee436986eb0fd2 0x12b41eb84310a06)) (q (w 0x131441b87af11d6 0x125433e84710c66 0x20dc3d889390926 0x2c41148471098a) (w 0x19f446c40038276 0x24e424985031246 0x11c441b84c50f62 0xe05880031192)))) (q (q (q (w 0x203a058c62b064d 0x45e32a892312ca 0x2e3a001c6810005 0x4f606785090a26) (w 0x1b62114c0191511 0x82c3f7887b05ba 0x2fc400c801f047a 0x1ee437587e901f2)) (q (w 0x28402e4263906e 0xdf410d8aa1047e 0x114c1ec81a10706 0x1b7c605813d0896) (w 0x1a1c34780070d42 0x6040c1817d0d6a 0x2bc3ef8263019e 0x1ee435686d30dd6))) (q (q (w 0x1ebc47584ad0082 0x11c431984c5106e 0x260c406405d8fd2 0x171c2e287a68307) (w 0xa4e2d18a9084c7 0x8f41058213117a 0x1bac5f88019003e 0x131425683d70f72)) (q (w 0x23ac02e84710c66 0xeba00cc8370f5e 0x4f437881e707b2 0x194c131823b0f4e) (w 0xdec1bf83050612 0x6140c08471074e 0x1a2434985150a12 0x10405780cf0d1e)))))) (q (q (q (q (q (w 0x2bcc2818a448303 0x231441b87af11d6 0x4ec02e80190a2a 0xadc378405d8006) (w 0x7941af82f4830b 0x9f613e85d4856f 0x112e0f5870105ea 0x123c3b885a10ef1)) (q (w 0x17162cd8b448b43 0x171e21881eb0691 0xbd4331844b0691 0x1f7c349879b0b8e) (w 0x10c447387b90d36 0x1ec449c8493092a 0x1ebc47584ad0082 0x11c431984c5106e))) (q (q (w 0x29bc415444b8fd2 0x254c348c87d0b8f 0x7ac1ab8663118a 0xb5408682f105de) (w 0xe84120410d8a06 0x112c0f4801d05ea 0x24e42498495021a 0x1a6c23884c50f62)) (q (w 0x1fa441b87b90dd6 0x1d9c39483c2821b 0xa225c4310a2e 0xe9a086c13b021a) (w 0x8fc1c18b83037a 0x1a3c3448aa10de2 0x145e3ef820f0fbe 0x224a331c9231175)))) (q (q (q (w 0x1a8633e850303d6 0xde4331829d1109 0x9045c181bd074e 0x1c8416982eb1542) (w 0x19f43ef868f0dd6 0x2c242068bee853b 0xd7c1ac823b041e 0x34414e82ed0742)) (q (w 0x1a6c37580c301a6 0x1f7c05188370f72 0x1de214ec67d0a06 0xa7453d855f04fa) (w 0x1ec447380f90d42 0x30c06986b5106e 0x1f7c02080a30f36 0x288a13ec67d091a))) (q (q (w 0x34433e827d0822 0x1f7c02080a30ed6 0x1444283873c84fb 0x61615e8184853b) (w 0xaf62eb85af0ad5 0xee446281e31176 0x1ec449c827d091e 0x19f42628471106e)) (q (w 0x2a8414085168abf 0x1f7c34782d305d6 0xd7c1ac8bd68503 0x2c2414082ed0742) (w 0xd242068433086a 0x1a6c37587210abe 0x34c02086b50f72 0x9f424787df0186))))) (q (q (q (q (w 0x11c441b87b11272 0x13ea140c8bf098a 0xf641d38819032e 0x9745c1821b037a) (w 0x2a842ea82410476 0x187416982eb0ab2 0x1ee437587210c32 0x1b7c3cd868f0d6a)) (q (w 0x29c43ef80410d0e 0x86e3d888e703d6 0x2e0c5cc829b0141 0x8ec5c080810de2) (w 0xe8c1af83590482 0x29c410d82ed0742 0x19f414081eb0776 0x1ab434d86eb01a2))) (q (q (w 0x1e6c39b88e70f72 0x10434486a70146 0x123c3ef80d30186 0x1ebc47584ad04fa) (w 0x1ec449c87e90c66 0x2062628471106e 0x20210dcb830735 0x1cc2040c10d0276)) (q (w 0x62213ec50300ba 0x9ec140c3a7032e 0x6cc0f9827106ca 0xd941ad820e84e3) (w 0x2e0c050819b074e 0x6cc3ef82410476 0x2a840af81888143 0x10d458480a10742)))) (q (q (q (w 0x9c41a4840d0856 0x1c0d986db1816 0x845da86b50d1e 0x4ec3ef827d091e) (w 0x434057867d0102 0x1ab436786eb0e42 0x1043d889390f72 0x20dc3d788eb095a)) (q (w 0x1fa42388633098a 0x21ac1bc8b9e8143 0x21c422983d90342 0x1f7c02e817d027a) (w 0x1ee436980af0276 0x1ebc47584ad0082 0x11c431984c5106e 0xe0c378417d8fd2))) (q (q (w 0x2e0c11f419b86fa 0x1bc40d0808b0536 0x6cc1d3835b02f6 0x22e3ef86890336) (w 0x2a8415f815f00fd 0x123c1dd808b0742 0x6cc3538c0b02fa 0x1ad4344868f000e)) (q (w 0x1f7c00f81e7176a 0x2bc33e80810276 0x1b4c3758721021a 0x1ec449c87b90d9e) (w 0x1ebc47584ad0082 0x11c431984c5106e 0x219a03fc0a10fd2 0xa0202ec08100ba)))))))) (q (q (q (q (q (q (q (w 0x22c5c1836500f6 0x6cc05787df0482 0xafc11a821a8117 0x1a4c34386df0116) (w 0x841dd8bb50d6a 0x1fc538805d091e 0x263c25680410142 0x1b3c49c88e711d6)) (q (w 0x2bc39086eb0da6 0x1fa43dc87b10f5e 0x11c4319867d106e 0x43409d87df098a) (w 0xd74333405d8102 0x1034601407f8c9e 0x8ec10686f08103 0xe841af83590117))) (q (q (w 0xd22050c2d105da 0x43624984950862 0x2fd20bec2131675 0x2c240cdc40d0102) (w 0x7ac0f2810d02fa 0x131433e8b2f0142 0x1ee434d86eb0e2e 0xb4413187b11272)) (q (w 0x18cc23888370f5e 0x286349876b0d12 0x686278834b0e7d 0x43c09d87df0141) (w 0x7a44a740a1822a 0x2a84045421b81a6 0xb44176835f06b2 0x1a4c3b5819a8117)))) (q (q (q (w 0x1a6c10d80a08337 0x20aa050c8370f72 0x8d62e488c71256 0x10341a48181091d) (w 0x7cc11d82131612 0x43c34786db08e2 0x71c0c44271822a 0x103c38c81671706)) (q (w 0x6042478349081a 0x1ebc26284710c66 0x1b3c37587210226 0x20dc3d889390f72) (w 0x45408786890d8a 0x97c13c827b0fbe 0x23ac2568bf104e2 0x1bac3d8893908e2))) (q (q (w 0x20dc3d787b90e42 0x18cc26287df0fd2 0x104c39f87a682cf 0x84c1838b090a96) (w 0x9c412f81670476 0x24e43dc86eb0e42 0x1ebc47584ad0f62 0x11c431984c5106e)) (q (w 0x43c347869317e2 0x59e3f481150fbe 0x23ac25680a104f9 0x18cc26288370f5e) (w 0x123c02e87e908e2 0x2e0c38c840d0692 0x1ee43758167057e 0x28400187b11272))))) (q (q (q (q (w 0x20dc3d788eb095a 0x43c2388633098a 0x1fa408a813b0fbe 0x17bc30b416780ba) (w 0x7cc13c825d0cce 0x84c5c181850476 0x10cc584871900fe 0x123c1a4840d0822)) (q (w 0x1ee437581670a2a 0x263c3d887c51272 0x12b4050800317e2 0x131441b87af11d6) (w 0x1e8c34484710c66 0x43c34786db0d26 0x1fa408a813b0fbe 0x5ec1d3407f80ba))) (q (q (w 0x71c30c83050df6 0x79c09e841902fa 0x278c2e18a7f1706 0x84c45a8549179a) (w 0x1f7c349898f1612 0xc1c15086f082cf 0x1c9a0bdc2d7060a 0x616186820b0526)) (q (w 0xf5c181873f069e 0x43c3ef81150d26 0x131425684510826 0xe9a0c4c4710c66) (w 0xc240e386f106b6 0x90411d8b83041a 0x5ec0c487a70aa6 0x114420a8689131e)))) (q (q (q (w 0x239c03f816708a6 0x123c08781150e2e 0x1ee439086eb0302 0x12b4050800317e2) (w 0x1f7c3f487af11d6 0x1ec449c86330276 0x1314238805d106e 0xc240e383a682cf)) (q (w 0xd945f0823b1706 0x43c3ef816703ce 0x1ee43758721022a 0x284001813b17e2) (w 0x20dc3d788eb095a 0x1fa42388633098a 0x22d20b3c07f00ba 0x1a4c3d18b090bde))) (q (q (w 0x2a8416b818482f7 0xad40bd841508a2 0x1ee438b8303073a 0x23ac25683d7131e) (w 0x18cc26288370f5e 0x59c03f868f08e2 0x43c09d87df022a 0x1fe33e805d0fd2)) (q (w 0x33c247801910cd 0x284001807f0042 0x1ebc49c88eb095a 0x17441b87e90f62) (w 0x4ec26284710c66 0x248c34840038d02 0xd5c5ee85688033 0x198a02ec5d712a6)))))) (q (q (q (q (q (w 0x6628180190a6a 0x290c4dd835112a9 0x195451682bd0516 0x2861dc807f8b92) (w 0x28434841679176 0x6424781670a6a 0x1a04462401988e2 0x24e4262801902cf)) (q (w 0x6600188370f62 0x1e6429987430101 0x29ec2ea8a6706c2 0x1c0427a82b705ea) (w 0x6060f584710926 0x61643d8a6f1051 0x444259803b17fd 0x14e429b84190146))) (q (q (w 0x1f7c1dd818508e2 0x24e42d0411183d6 0x11c4088818991ce 0x44647381eb14e2) (w 0x29b20e3ca6b1059 0x1a2410a81c714de 0x11c40c483bb176e 0x29c43d7898f098a)) (q (w 0x20dc3d888e703d6 0x131431981110a6a 0x1ee437587b10fbe 0x34c41b87af11d6) (w 0xdc11e41118186 0x161c1eb820b0966 0x2a2c2d186230b0a 0x1a2410a88d30be2)))) (q (q (q (w 0x11c431983bb176e 0x23ac3dc86eb098a 0x239c53887af131e 0x62646288370f62) (w 0x1de453d835f14cd 0xe440c4848f0ee2 0x14d429985311066 0x11c40888885118a)) (q (w 0x60406180d303d6 0x1a6c3d8893911ce 0x1f7c00188370f72 0x44600c84c50276) (w 0x4340c0c10f0d19 0x210c10d87b702fe 0x131424982d105de 0x1a6c3d8893908e2))) (q (q (w 0x271a0bfc8370f72 0x10c40bf844b0a66 0x24e4249849509ea 0x1ee434d821b0f62) (w 0xb4431987af04c6 0x5fe23884c5106e 0x13dc3b9819b0a75 0x7940be83af0f4e)) (q (w 0x1bac38b87a90116 0x1ebc13187b11272 0x1a3c05180d10c66 0x210c0bf80c30d12) (w 0x1f7c23884c505a2 0x20dc3dc869b0436 0x1a0409d81110006 0x1a3c344808a82fb))))) (q (q (q (q (w 0x5f40f5894f0186 0xb4410d82631086 0x131423886330222 0x1bac3d7813b0fbe) (w 0x22e41b87b90d36 0x4462a685f1177d 0x15ea045c67d0115 0x49400a417d8426)) (q (w 0x6262e48aa682ff 0x1cac36d419b9102 0xdc01f82610786 0x6000844f0966) (w 0x158a01fc07f1175 0x30409e41c78c46 0x12cc1098732827b 0x11c408985391332))) (q (q (w 0x233c08888c883cb 0x84410981e5041b 0x1c5c31989990416 0x13d43d788eb0f72) (w 0x131424984950862 0x20dc3d8893908e2 0xa3c29782348437 0x8d632a866f0cd6)) (q (w 0x8d2120c59b0ac5 0x113c12ec45502fa 0x1efc49188c884bf 0x43c527425f84be) (w 0x263c319825e84e3 0x7411e425f8f5e 0x9e642286930046 0x10c428184f504bd)))) (q (q (q (w 0x11c42628493092a 0x86c41b87b11272 0x21aa10dc8c50fbe 0x2c2212fc8690222) (w 0x4f408b427b8042 0x83413d848f0a06 0x82c108821304be 0x1f7c1c0899904e2)) (q (w 0x1ec449c87b90e2e 0x23ac26281130966 0x11c431988370f5e 0x234a09ec5390436) (w 0x266410582130222 0x1ee438b813d119a 0xec130413d906e 0x12ca12fc211041b))) (q (q (w 0x1a1c08a8211041a 0x1794102420d8dae 0x9ee045886684c3 0x1c8c13ec21307b9) (w 0x1b74392825f04f2 0x103c20b8aad0786 0x1c5c3ef84c50c66 0x1ec449c87b90dd6)) (q (w 0x19e212fc021106e 0x15e42f6861d14f2 0x1f0a140c21302fa 0xbfc137836b15da) (w 0x2a8411d81e303e6 0x1e9c16782d7060e 0x263c1818281075e 0x1b5434786930176))))))) (q (q (q (q (q (q (w 0x843ef80af0d06 0x1bac38b85c90caa 0x12cc08a808b0f72 0x20dc3d788eb098a) (w 0x97c09d84710c66 0xc09d841709ee 0x9f425941f38116 0x1cd4002810f108a)) (q (w 0x14ec3b6876f041a 0x1314238863303e6 0x22c001813b0fbe 0x23ac3dc86eb0e2e) (w 0x1601088370f5e 0x425980af0691 0x84002840d089e 0x1f7c26284710c66))) (q (q (w 0x1ebc47587b90dd6 0x6409e821b106e 0x9ec09d80030116 0x18741bf82da8003) (w 0x8d410983110616 0x12ac29d876f0e82 0x1ee438b8633089e 0x140c41b87af131e)) (q (w 0x33c0c1400589de 0x1bac29d876d041a 0x2bc27785030f72 0x24e424780050966) (w 0x13143ef813d0f62 0x18cc41b87af11d6 0x1412e821b08e2 0x18cc000848f0a06)))) (q (q (q (w 0x1ec449c84c508e2 0x4f441b87af131e 0x4ec001808b0032 0x902000c8c504f6) (w 0x172413640058a9a 0x2be2e489ca8033 0x24aa09ec5c906d1 0x17244b441838b92)) (q (w 0x8362e4898483e7 0x284210dc5c91385 0x172451e42358b92 0x9762e488e28483) (w 0xe2212fc5c90f79 0x1724006426d8b92 0x462e48010801b 0x2ae2009c5c90025))) (q (q (w 0x1724559427b8b92 0xa6e2e48abc84fb 0x91a150c5c91409 0x172454f42478b92) (w 0xb6e2e48b04856f 0x2e42175c5c91729 0x172442343058b92 0xc262e488a6860f)) (q (w 0x2ee21a4c5c9150d 0x17245d6434b8b92 0xd6e2e489f0869f 0x233a1aec5c913a5) (w 0x46c0bf436994d6 0xdf61bf86f48237 0x8cc33e86810001 0xd2e51c834a8003))))) (q (q (q (q (w 0xb7419580e505f9 0x1fbc433887b101a 0x1f740c187f28707 0x29fc5f18c0c8713) (w 0x11c42a48a4d042a 0x8cc13b87df0c66 0x239c49c87b90e2e 0x2d843d7898f0f62)) (q (w 0x23121cdc001098a 0xebe34083a18cfa 0xf7600680130ec5 0xb74195824105f5) (w 0x1a0443d440d90f6 0xb6e2f382da881f 0x1a040458bf910cd 0x8444cc44118466))) (q (q (w 0x1f7c1cd87bf0e66 0x1a043dc871704ee 0x24e424783bb0822 0x131423888370f62) (w 0x8cc001844f0002 0x105e009875c882b 0xdfc1bd82650edd 0x2b3c3d4830f0a76)) (q (w 0x7b40f384950c3a 0x2ff453d83bb14fe 0x22c262863308e2 0x19f400082770fbe) (w 0x239c49c87b90e2e 0x104434088370f62 0x7b6119800309de 0x9964148a990305)))) (q (q (q (w 0x105445e84b30226 0x1ebc47586330736 0x11c441b83af0822 0x8cc0458867098a) (w 0x211406a44158d02 0x1f7c3198213042a 0x112e2fe89ba81ab 0x149446080d5117a)) (q (w 0x356433880d1306 0xa4410a817b0501 0x5ee0c1821b117a 0x1f7c3198a99124a) (w 0x2a640bd89468307 0x3040c18529088a 0x14dc41480d502f2 0x219c20a841309da))) (q (q (w 0x1f7c04586330912 0x1ee438b800304ee 0x104434087af131e 0x123c1df8493075e) (w 0x8cc41b87b11272 0x35600084c508e2 0x7b4108851303c9 0x131431985391332)) (q (w 0x1ee438b82770fbe 0x104441b87af11d6 0x8cc00180d509de 0x60e13288bc82f7) (w 0xe4c11a41e590ce 0x1f72108ca4903db 0x1a040f24215909a 0x354277839b02f6)))))) (q (q (w 0x22c0018411075e 0x22d40cd40038466 0x20dc3d7898f06d2 0x22c43685c30002) (w 0x19f400188d90466 0x409d87e08003 0xeec5fb84188007 0x124c2478a63017e)) (w 0x1314319847115b6 0x1ebc49c88eb077a 0x18cc48288370f62 0x8b898a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,6198790622437203173461),(2,129757876101316),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496864),(12,12483674284),(20,1044953874766020741),(24,70126110225840184721842312),(31,139101375070304),(37,65893467769506650234495111),(46,93096623194273017586163732),(63,16980418756),(64,12839492374438441771036),(69,1349339381516689874353465862358704813160783897),(75,113260906135695),(80,16980418629),(81,15089819494550180372486),(84,7674624745369370738828),(85,62870636662092569238446216),(87,139100905914525),(88,1022421581300023446),(89,130869245464505973024653331),(112,7969952822025031950483),(119,6936804533563372576901),(120,8449599696438547423365),(122,959376134184804486),(125,84628054382804577703632915),(128,8052809885671217246535492279984153),(134,56494218279722429378911210699348819972),(136,15504023718),(139,1139531664151314460),(141,824242854582845536),(153,118761685508231),(155,963870386419851397),(158,103915996954781),(168,55616823422432118175875205),(172,7969822201690503454853),(176,2150128559605231334346751075393563),(179,16912449657),(181,9224218816401206665373),(182,171550077709074456614355968252598698018700844874648557318087688196),(184,1126020867819806867),(186,65289927187904618030112904),(187,544759509646406076895413289100),(190,886400735498763035595321565225),(191,6752197464743610450016),(192,1062178850868946647605405974547),(193,1139510218372939806),(194,139094663807006),(196,16980041909),(199,2393557092557860909331686183059476),(200,299617156656059759778901180436),(208,1837536825943236669),(210,2039992),(214,31058303734152935885262388348378034268950423977988),(216,84628054238688839737745430),(224,2630018293968935261291329570106953346507667367636290969620),(227,1130533264413204676),(235,534850246823776878918754173062),(237,2941237),(238,136904768413865),(239,127006881996969),(240,16711606453),(246,12819202207),(249,105015844151461),(262,12819292332),(263,2150190453584585897409895756611588),(264,16979951775),(266,9335043392731057733656),(269,139100905971886),(275,8523422683936004055175),(276,10920940888539839766533),(282,11678351519),(288,1139514621923090613),(289,9187550532977523703905),(291,9335174022960856342696),(295,1139536064345972893),(302,828762948898226326),(303,828762948696899734),(304,76473302878739515617616004),(305,1860051524471373874),(310,1040432681274646664),(312,11437512798288868728851),(313,59488956659663841706005026728650768388),(316,4560924392418323822031692019704357676793511942),(317,16980025503),(318,9335097463418941653180),(324,7859141737249454235781),(329,15503769766),(330,11363649242107861958661),(331,108203214755541699464142895),(332,108203214755541699262930991),(333,1139548157161939118),(334,119688268305299409180672066),(336,1071984268622946449),(341,26297272838392927807021076),(344,855780147206545558),(347,981902929958592644),(350,139103590449316),(365,828762948898275476),(373,1139548159443722414),(386,139104194322604),(387,9335115477817450897565),(388,815248850004713617),(389,1396149973036613654),(393,1396220891536605206),(394,1785067471473744778998824801976342),(398,105014636109975),(420,981897982156251301),(421,9224200799803472732332),(422,10404369016175280226331),(423,71939646596761015184359593),(429,1040433780048076967),(430,7010591510957923836054),(446,14905446627756328017964),(449,6050964431431264337944),(450,3689691126247949647876),(452,774702705636786200),(464,16912425056),(466,1387164214124453908),(471,2064505),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(480,1459212463857246212),(481,1459221259950268420),(490,1026937276964839556),(494,8043708269823003770934),(501,2531609),(502,972895730904801415),(503,1035945575865442438),(505,8117526774614909689990),(518,9334867736952159600694),(519,12214804534),(523,76170370343991457789018236),(524,15053020595190753755202),(526,112709740839044),(527,138553297895580),(528,113809252466820),(530,120406322233476),(531,282116219997737781770508379201878784282525235130040324),(540,1044953874564694152),(549,16980435151),(569,1062977069368320145),(570,1139538263033618577),(572,5132068671073385674467250186518548),(579,981902380739747986),(584,1967626492090101650069814245589012),(587,1866192158128120523177374324523020),(599,12617996333166656798742),(602,10367493556174091501590),(615,117661972242521),(627,136903493329049),(633,106389051204313616998465563),(634,12544213862120780636180),(636,977380085454536756),(640,1139531116677685405),(661,6936791021115223023769),(663,139105000005852),(679,15436906723),(686,1491011),(688,1139536614101786781),(698,1022571721747150195846537592854),(703,2040039),(704,217903744076384856869003640854),(705,131404995559591),(718,1121526065091354820),(736,810700715189280789),(738,15504023750),(739,1139536062332043294),(741,846777897163571333),(742,299617156656059775173943246868),(744,126035128849273411341033549),(746,1639378441399271468),(757,11400502217102437531668),(759,201218077605934),(777,8412530502476195242009),(784,15938536383717355175986),(803,136904567357624),(805,118211795656837),(806,139102919237789),(809,1819522427433730106),(817,139102985683040),(818,990891434360930400),(833,1751936540138848260),(834,15384998937023700680724),(835,1769950938648330244),(836,1787965337157812228),(837,1071986469257289925),(839,1823994134176776196),(841,1842008532686258180),(842,124825059259460919339827222),(843,16845750444),(844,227807566732857297717214494740),(845,3547445),(846,3481897),(849,3252489),(850,990891432146108444),(852,3318031),(855,1751958533056086060),(856,1769972931565568044),(857,6678482550991082406036),(860,3514653),(863,2109588490735310590562870363340808),(864,3514649),(865,3547417),(868,3350811),(870,262470492037476332793191841836),(871,3547421),(872,3514655),(873,3547423),(883,257522057164172478927826354196),(884,1949759),(885,3547433),(887,14499618272979467206722),(888,1783483730447679532),(889,14794766178158820032578),(890,1819512527466643500),(891,1842030525603495980),(892,14942340130748496445506),(893,124826092304153396034289690),(896,881506399244266231986032812052),(898,810733700538114069),(899,3449141),(902,136354877857879),(903,12544200349672429477908),(907,3547447),(909,981901280825409620),(912,3547457),(924,15385134061506068627506),(925,1801508028924248122),(926,14610298737421724516418),(932,2941269),(933,2793757),(935,3514709),(937,84931392655893696445202454),(940,17282053251296826546188019068156821526),(942,1134987379439861884),(943,963850593599782998),(948,684627416702812184),(958,51177427936563469212387987540404125700),(959,1031443076219535496),(961,3514711),(962,3481957),(963,13171389648178554486852),(965,31133566412661804285370376),(967,3481959),(968,12581165904211053658180),(975,1117012568181407864),(976,9150409303414520447096),(978,7261949424761318277199185171636231),(979,15237560108916392214578),(980,1396163716932059167),(981,12654997893409333985302),(982,70124486763719268796407943),(985,103064505213886385210654752),(986,31243389005767659297109763554034080070630761480212),(989,8449437547607555735699),(991,262472306053458110236139733022),(992,129757943226544),(993,139100704653470),(995,127008022667411),(996,824258248953766021),(998,86871083065377),(999,2072687),(1007,548888),(1011,136903627808918),(1012,4464580491881843695638),(1019,9335047910074916995096),(1023,125908376821907),(1027,1576312652513779742),(1035,6715317451105014849557),(1040,13208413752811003355174),(1041,711649014467035166),(1043,11437512780695877181465),(1050,84628054184646193696636945),(1051,1693419987324821589),(1052,1040432680737775752),(1053,125908511531215),(1054,6752269527285920596103),(1055,10551960978765486694414),(1056,103366404595866019574505497),(1057,113944505517494023846510599),(1058,11437512798288398827539),(1062,139102986346655),(1081,16711491737),(1082,127005606879398),(1092,7221082576900328431828264096145506),(1094,3210003715043230998548),(1096,127008962437289),(1098,8523224525002509721750),(1100,1116972980930379896),(1102,9150539889658148102169),(1114,13208364209366676987945),(1120,119860593524832),(1131,1396172513025081391),(1133,15503999174),(1135,103366958043227526810714191),(1136,9335169515514951041052),(1138,103367511432038939215175702),(1139,3416421),(1140,11363577188362450542617),(1141,3383639),(1142,3383607),(1143,217896187293743957622208512008),(1144,2393542236369772647757286555721750),(1145,2040024),(1146,84628017489329074735357972),(1147,1949907),(1148,84931392682915844300881942),(1149,12617996333166656643094),(1150,11437512784544503603222),(1151,11437373172956055117855),(1152,16980476124),(1153,972895731106177177),(1155,972894631594729605),(1156,1387154318519672857),(1157,1067452076055625780),(1158,108203214782563847118823494),(1159,977380083239649332),(1160,119307280253012),(1161,119305065365528),(1162,119305065463832),(1163,8117540287063797440665),(1164,136903694672025),(1165,139103590326429),(1166,2393557093766823631470802110021652),(1167,1866130252360779871084523250941964),(1168,1391646373744869408),(1169,16980418780),(1170,16980345020),(1171,833265447134494760),(1172,139102986346669),(1174,119307280056406),(1175,972878682635632680),(1176,103669742931986839857840166),(1177,16711606441),(1178,881489781753121847771413585988),(1179,828762948696793238),(1180,3416405),(1181,139102651064525),(1182,1049422284114919448),(1183,1139538264443338948),(1184,1062975421309026473),(1185,9335174023513095176360),(1186,833250051756556328),(1187,16980476092),(1188,8412562077158187901096),(1189,1026887242541228128),(1190,972894631258988692),(1192,9150274193224595308596),(1193,139103590645948),(1195,846777897163399315),(1196,118210855846020),(1197,129757942775983),(1198,1072132547803592818863674662937),(1199,3088693),(1200,7010591510957722353799),(1201,1000352269719145432245032263712),(1202,1139548159443640477),(1203,9335025395928627650708),(1205,3416373),(1206,833258850064728118),(1207,139101979771037),(1208,1265544484197122068),(1209,2793781),(1210,1535756613347213332),(1211,217903139613466041255649902612),(1212,217903139613466042355362856980),(1213,119307280253014),(1214,160630559239966439533659125626171646328852),(1215,2109620692289638961272484285153300),(1216,972894631258988691),(1217,139102986346653),(1219,136904768397481),(1220,725165861937872926),(1221,139102985756733),(1222,13909259411126936551444),(1223,3383655),(1224,1139541563179573456),(1225,1139531666702352538),(1226,12544182333623511703572),(1227,833250051756916776),(1228,1396163716931960863),(1229,124825944802264998271008838),(1230,8560118007651766665352),(1231,1139538263033618601),(1232,36572293687334791498874900),(1233,1071957877995151496),(1234,1017935026519163058),(1235,84628054247701536751951879),(1236,1396146123605008406),(1237,9187433413538822389784),(1238,1121498015665127448),(1239,138552692973652),(1240,11400556238304780271652),(1241,1044961022799683748),(1242,1387154318989631508),(1243,16712007893),(1244,86871619936289),(1245,2072814),(1246,2231322579062941979623303044972566),(1247,262468981064678267941168398340),(1248,10330793722806957973524),(1250,1387141674270367780),(1252,11437512784544503603238),(1254,107598235332395619655786537),(1255,2810167),(1256,89464348029142593159110694),(1258,1139534965237235890),(1259,102762273731957281459183645),(1260,103366625961301253502320695),(1261,15570952368),(1262,130857454665901),(1263,136904768676053),(1264,11474298200596664598550),(1266,16980492478),(1267,12654997889560707645462),(1268,9335097462319832473764),(1269,7010605009111549714582),(1270,84628054184646193696653329),(1271,846777347407683748),(1273,11363577185613537116185),(1274,103374594995274042564861983),(1275,1949915),(1276,2793753),(1277,136904768413877),(1278,11437512780696078565398),(1279,138549740183592),(1280,8560320698775009263749),(1281,84628054238689389224984581),(1283,972895731307806868),(1284,16712007833),(1285,1544801199621595221),(1286,11437512780696078565407),(1287,118761685950614),(1289,93998336303003415255498774),(1290,136904768659609),(1291,15973343399),(1292,3579051193653321211926),(1293,7896161325634938413108),(1294,1400652473018236948),(1295,130857454641328),(1296,810714457004474398),(1298,120411020517574),(1299,292182262422707962826025254932),(1300,227807566732794247322431291400),(1301,126033763704625420093005844),(1302,139105000005820),(1303,7969952822025031950489),(1304,15973769406),(1305,1022420481855627428),(1306,70126147029240945290018964),(1307,131402915176582),(1309,1139511873076871343),(1311,108203214782563847118823462),(1312,1035953266741813289),(1313,1556652),(1314,1139531664151281694),(1315,136903627808952),(1316,2072766),(1317,14647012062339038109700),(1318,13208332683068297371689),(1321,9150242661430939549736),(1322,16980082797),(1323,1032478869355391905498124402725),(1324,139102986404027),(1325,129757943029936),(1326,118761685926095),(1327,9335169511116435325048),(1328,120960709206164),(1330,74960337607122626161082516),(1332,1639378441399271473),(1333,2072807),(1335,16980041887),(1337,84628054382809525573066757),(1338,56494340006368608151984496294695583748),(1339,16980222140),(1342,136353804632183),(1343,7221379649562506723196548432937037),(1344,1135012121739755550),(1345,1044943978355630216),(1346,846777347407683732),(1350,123314344747336099095494722),(1351,2109588490735310581555671108583432),(1352,127558852591782),(1353,76170370389032406965518484),(1354,2072783),(1355,16980082861),(1356,16980025517),(1357,9335169515514481582200),(1358,11437841605045889982517),(1360,1819512527466668073),(1361,1396146123605008409),(1362,981902380337037398),(1364,1139547057448984696),(1365,1116993325049544824),(1367,2072751),(1368,137454457176239),(1370,136354073288824),(1371,139103590383803),(1373,126450616000608),(1375,1130534363924848806),(1376,16711999585),(1377,2941239),(1378,11745460383),(1379,26598397344524330000916488),(1380,1121517267924459668),(1381,139101979713693),(1382,108202698242201285109932073),(1384,2040021),(1385,8560262142083711697029),(1386,1044953874564259973),(1388,2040023),(1389,102762421323925919113617413),(1390,93699720981956379263033382),(1391,16980287693),(1392,16778649759),(1393,16711852216),(1394,1139530566855131222),(1395,9335047914476117663830),(1396,136903627571353),(1397,1044961021591658672),(1399,972895731106373785),(1400,950343643813716100),(1402,11275280424),(1403,846786653540582525608260788249),(1404,62870636653085369849487496),(1405,1044961022799421613),(1406,16711983288),(1407,972895731307823254),(1408,103366958029716727928627222),(1409,69520245219352135872135336),(1411,2190757759251544668354817846444052),(1412,30830486412040401280090116),(1413,1126026915805282482),(1414,990910679573217413),(1415,16711983320),(1418,10330613578821393367060),(1419,12544222866020157857817),(1420,2039961),(1421,10330573045875393896456),(1422,217903139613466045104142041108),(1423,1556655),(1424,990910679572783237),(1425,127558852821199),(1426,8449455562006065258644),(1427,2048231),(1428,118211795476633),(1429,1035953272983052388),(1430,1695934),(1431,1387155418031472669),(1432,70126147164355531113824388),(1433,1031443076219551892),(1434,267426484283635801780595769380),(1435,16979976351),(1436,2924853),(1437,3456776136663793465656812243666798028146130948),(1438,70124486763723117422649479),(1439,302093036513242585241462652948),(1440,16711999704),(1441,136903627808903),(1443,972895731106242695),(1444,16711614633),(1445,16711590057),(1446,71335183677961894706487477),(1447,16711876777),(1448,1062977069301235887),(1449,1387141674270367764),(1450,9335025395928627650713),(1451,1139528917520195737),(1452,1044953874698895496),(1453,84628017489329076144701465),(1454,1031445275242569881),(1455,117112149426308),(1457,1693419987324829751),(1458,990910679572709523),(1459,1071986467646464175),(1460,262463237744553761983627837444),(1461,8412679160296561352741),(1462,10330573013989154013204),(1463,1878034033519509524),(1464,14027448510),(1465,136903694655641),(1466,16980418748),(1467,120411020517526),(1468,1044953874564677768),(1469,1062977070777917636),(1470,70126147096801536703266948),(1471,11363649242107258052628),(1473,19948161548430509430849540),(1474,8449455565305607004329),(1475,19948751844240868136501252),(1476,232759326963799318555384815636),(1477,71335183677961894102401192),(1478,139104194724045),(1479,262470492037476332790507159556),(1481,124825059259460919809728537),(1483,14905446627756126642217),(1485,125908511531156),(1486,8783305932520993448434993025302550),(1487,16980435134),(1488,136903627546777),(1489,933442456991607486040481513494),(1490,6789163015433339715732),(1491,118761685704851),(1492,11363649242107862130708),(1493,8560118009301034123397),(1495,103367511432038389324652566),(1496,292182262275129505533585989652),(1497,103915929854108),(1499,119687567288493311217205314),(1501,120960574496901),(1502,11437373172956055117849),(1504,7932928714643804045465),(1505,17282053251296826546188019068156821535),(1506,93696104915640006664953897),(1507,93695551328666361425813529),(1508,84628054139606348930883592),(1509,12544673229832528240660),(1511,6937351642939786918192336760545287),(1512,56826339632444244713873556),(1513,972895730300870809),(1514,2150190453584401461496005454520324),(1516,1652879341253935148),(1517,1387199398966370354),(1519,11363649245956354228265),(1521,107598235323386772274356229),(1522,15089828501747556081668),(1523,17614238568165740802326436309092384812),(1524,15089756444154457636868),(1525,84628054391816724358004743),(1529,36573843362474462166589460),(1531,556758779173054506858215528194726961496068),(1534,2515281263158786803703400460992540),(1540,15973408927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751537,get4 s2751537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fa06ac5a51521 0x210a09dc0cd131a 0x66e051817b85a2 0x7960fd85b11469) (w 0x16c40fb85db0ad5 0x4841c8835c84cb 0x22e29b808a84ef 0x2c7a140cae10469)) (q (w 0x15242ac43698726 0xef61208a848737 0x842208c2df0f85 0xbec180841103ea) (w 0x3343f24211877a 0x33440e441590be 0x11c40cd44518fba 0xec259419b898a))) (q (q (w 0xca400144f18d26 0x13c458d44fb8656 0x18cc23880bf020a 0x2fa425944f1898a) (w 0xe04089899904e2 0x105a28bc7bf0832 0x1fba20bc00d0022 0x1ec441b454b8b82)) (q (w 0x15a6249855f9272 0x24341c4457b8176 0xe2622784550a72 0x145c29b827b0fb9) (w 0xeec3408a990712 0x263c249848f0042 0x1ebc38b893911d6 0x1f9441b87b90f62)))) (q (q (q (w 0xebc262863308e2 0xc4c33b43898aba 0x20a22c2cb090086 0x166e54c86550502) (w 0x21ec420844f0116 0x11c441b87af11d6 0xebc1c48681098a 0x16c42eb856a8117)) (q (w 0x16165fb85848713 0xee4340803f075d 0x20dc3d88939091e 0xfe04584c508e2) (w 0x24e424980bb05b5 0x13ec045c8370f62 0x1314238803f05ba 0x14e429b8516807f))) (q (q (w 0x168629c859a85b7 0x168428b85370b35 0x1ee43d7871711d6 0x11c405d840d106e) (w 0x1f7c1d784c50c66 0xeec1df86810272 0x13142388569007e 0x14de2a4855a881b)) (q (w 0x11c4206855f091d 0x2cdc208440d898a 0x7ec59282fd0436 0xac61c982b08abf) (w 0x157a2b4c3930cf1 0x1fc42a455f866a 0x16842af88ba8b43 0x124c24780bb0772))))) (q (q (q (q (w 0x103441b87b11272 0x426284710d02 0xd2a01fc03f075e 0x11c4045434b8caa) (w 0xfc27d82dd098a 0x1f6c06887e2807f 0x3343f8408b8e0a 0xe4c558440d90d2)) (q (w 0x19ec1c980ae8abf 0x29ac45e45a18caa 0x113c22a890d0b83 0x1ce42a485c08b87) (w 0x1ea42e187bf09ee 0x1ebc4c783af0c66 0x15740cd8773100e 0x13143d889390926))) (q (q (w 0x103c16887a908e2 0x1a0441b87b90e2e 0x1dcc3d488070786 0x219c0cd82d10e5a) (w 0x843dc87170aba 0x1ec449c8493091e 0x11c4262803f106e 0x20321e1c40f0d02)) (q (w 0x994140440f9312 0x19c2132c8290caa 0x147446044f7815e 0x177c4b786710b87) (w 0x203410685f7015e 0x124c06885c9871e 0x219c41b87b11272 0x131423889bb1492)))) (q (q (q (w 0xebc01f83c30d02 0x86a1e1c53d007f 0x282c420434b8696 0x1a4a2f3c4c508e2) (w 0x50c07d80cb179e 0x44c262863311ea 0x32c0e087b48c2f 0x9c418580430d12)) (q (w 0x24e44758617032a 0x1ebc3db87170d86 0x179c41b87b90f62 0x44c00084c50c66) (w 0xe84426881e8c2f 0x1612327c03f0a06 0x23ac24a80cb017e 0x10c43b987171272))) (q (q (w 0x14ec3dc87b10f5e 0x42c227883717fa 0x18cc23887ef0bce 0x197c01f84ef098a) (w 0x179c10a45858caa 0x161428987bf089e 0xfc27785030c9e 0x8561e183a10aba)) (q (w 0x1ea430e8a7f022d 0x1ec438b893911ce 0x11c45fe88370f72 0x197c1e184ef098a) (w 0x45e29c803f0a06 0x33c3f883bf0929 0x24e447582db1246 0x1ee43d887af0e2e)))))) (q (q (q (q (q (w 0x1cf420c8617106e 0x14e443d81170a26 0x18cc23883a1042a 0xfc2778503098a) (w 0x1a9208bc55d0786 0x13bc28187bf0a22 0x8561e1855d007e 0x407286b310a5)) (q (w 0x113c26284b301f2 0x23ac40684710c66 0x103c10a88370f5e 0x2312072c1170786) (w 0x140c0728515148a 0x1992072c3c3007e 0x856281880d0cfa 0x1d40fd85b704ad))) (q (q (w 0x33c24a83bf1176 0x23ac4cc82db0416 0x1ec43d787171272 0x85428988370f72) (w 0x11c4429887b066a 0xfc00084c50c66 0x39408b855d0786 0x8944de88bc81cb)) (q (w 0x115418f80f90416 0x1efc1c88937089e 0x13c208bc88f1052 0x1ee43d786c311d6) (w 0x10645f988370196 0x11c428881170a72 0xb7401f84ef098a 0x214c44780e509f6)))) (q (q (q (w 0x8561e187ef0002 0x20345f98513022d 0x23141de89830176 0x131423887ef042a) (w 0xb7401f84ef0a06 0x442980e509f6 0x46c12e41178786 0xd2a08dc1f503f2)) (q (w 0x145446289ef06e2 0x45c09c811b0706 0xf0c01f800110a6 0x39427d82dd0606) (w 0xfc29e886681cb 0x2bc49240e581ca 0xefc01d805e822f 0x1ed42598141036e))) (q (q (w 0x1efc3518105027e 0x144428684ef053a 0x258201dc471092a 0x38c00a41b7824a) (w 0xb1c00c421581ae 0x16f412a829d8586 0x9c41a6818085b7 0xbc424a80230d12)) (q (w 0x11c40bd82d10336 0x1c5c3db84c50c66 0x1ec449c87b90d36 0x42c3da41818d92) (w 0x66e26286330382 0x8c0a283a305e9 0x125434d8427003a 0x1b0c3d8893908e2))))) (q (q (q (q (w 0x1314319863f0f72 0x61446241c1911e 0x6c608281b0863f 0x23ac0cd81c1063e) (w 0x1edc38b86c31272 0x18fc3dc87b10f5e 0xf0c44787ef0a96 0xba400084c50c66)) (q (w 0x5b20cdc67d01ca 0x1a2416a82ef06b2 0x24e424a83bf0a92 0xc7e59388bc8383) (w 0x198c53f8b271575 0x1ec447389390caa 0x13142388bfd106e 0x1f7c01f84ef0a06))) (q (q (w 0x23140c285390272 0xd2e0cd83c30cfa 0xe9c16982970d99 0xde459783a5117a) (w 0x1a6c4c788bb0be2 0x248c4dd8a490e42 0x6cc41b87b90f5e 0xd2c068851306c2)) (q (w 0x140c31981850a72 0x1f7c072803f09de 0xf0c462819b0272 0x28c24a41858cfa) (w 0x1efc29d84310ee6 0x6043b2429789de 0x13bc14b80810ed6 0x24e423884c502f6)))) (q (q (q (w 0x4e43ef87a90f62 0x2cbc3dc871705a2 0x2d8c16887b90d36 0x19f40cd83c3030a) (w 0xfe072803f098a 0x62072ca6f1035 0x1fa20bdc38d070e 0x116c33941818216)) (q (w 0x8341ae418587de 0xa5e2ef89008337 0xb4e30185f909ed 0x1a4c2a981a10f4d) (w 0x1844153821a8697 0x17742338b8d0cda 0xa742fc860c869b 0x19b421d836b0436))) (q (q (w 0xd7632a85dd0cd6 0xd2a1aac38b06a9 0x125417882ef052a 0x87c04a80528697) (w 0xa4c54e8b9e80a7 0x96c1458670812b 0xe0e2de82c70bbe 0x207a1c6c8170fc9)) (q (w 0x221408283a384f6 0x4143fd43c38fca 0x24dc1de840f9066 0x15ec07c83c305ba) (w 0x1314238867d0fd2 0x103a1e1c03f0006 0xb740cd89371252 0x19f43f480f910f6))))))) (q (q (q (q (q (q (w 0x1a0401f83c30a06 0x41451040038006 0xc3f187e90787 0x13ec43d4003807e) (w 0x103c1e187e2881f 0x1a0401f80030fd2 0x19f413d87fa8007 0x1fa408987dd0fc6)) (q (w 0xe01f80030302 0x97408d837105f1 0x166a1b8c33505ba 0x3e41b8887b0226) (w 0x442988c50fd2 0xfc34080030cfa 0x225411288748007 0x1a0400188668787))) (q (q (w 0xbf405a817e8007 0xb7408d83710f92 0x1d41c1411b866a 0x8c086417f8336) (w 0x436178834b0047 0x223c3198937059e 0xdc62628471092a 0xc9c45d82cf0695)) (q (w 0x92644782490b6e 0x1cc0a281cb0fa9 0xee4124840700aa 0xe4433e8371092a) (w 0x3fc256882907ae 0x23ac07c81050212 0x21ec361869b1272 0x1ee43d887af0fd2)))) (q (q (q (w 0x152c31f813b0302 0x129c24484eb0fde 0x1314319863d08e2 0x214c00182e9007e) (w 0x276a09dc6810002 0x25bc28e88c10b7a 0x20341ba8297058e 0xcbc07c819b01a2)) (q (w 0x606000885310f6 0x43624a810d0925 0x21ec19780f902fd 0x24e40c084930a06) (w 0x131433e88c50f62 0x4429883708e2 0xc340813b0fd2 0x194437a413b807e))) (q (q (w 0x152446b84190e72 0x7bc176417f87b2 0x25445e418186be 0x11c41dd818102fe) (w 0x1a6c38b87b10c66 0xb441eb88370f72 0x223c069868f0146 0x25413288ba812b)) (q (w 0x231400088530772 0x152453f817e8003 0x131431984710302 0x24e43dc869b0e2e) (w 0xb4441b87b111ce 0x5fe1ac86f4812b 0x20458480950cc5 0x11c4000848f0a06))))) (q (q (q (q (w 0x23143d88939098a 0x1ee434d82d1165e 0x1dac069868f106e 0x43c086888f0146) (w 0x19f409d82d10226 0x24e447584ad0082 0x1ee43d887af0d36 0x11c444788370fd2)) (q (w 0x1a0401f84c50c66 0x83452440018006 0x17c4163860a8007 0x441ee403f8b4a) (w 0x242c2d8860a8083 0x32c349408190d2 0x152453f4095817e 0x71a086c8e71272))) (q (q (w 0x4ee29785b10bae 0x1eb459e838703e5 0xa3400c41c7836e 0x434088be83e7) (w 0x205406387f88003 0x9961dc84048493 0xd2e40680c70fdd 0xdc63fe80c70fb9)) (q (w 0x125a1c3c43117f9 0x1f628983bb00fa 0x27a21eec7831601 0x47c44c440f83ee) (w 0x17d42c341198232 0x6434b816a823f 0x157c2ff8abe82d7 0x23d2110c2210b56)))) (q (q (q (w 0x109e238849513f2 0x96222ac9311081 0x183222dc2c3043e 0x86c33482c30bf6) (w 0x13be0e18698895b 0x13c63fc88150492 0x140c28789651029 0x1b043c187b489ef)) (q (w 0x13ee38887151272 0x14362eb85b10ac9 0x13c640a850f09e1 0x2e1451989e90031) (w 0x95c12d82a30436 0x7ec03a85b70a27 0x10643d286928a73 0x14aa29dc63b11be))) (q (q (w 0x14ae09e801905be 0x144a29ec7870ab5 0x10c584451383f6 0x154e388830e8087) (w 0x156e06381c3084d 0x157e34787990ba9 0x142447688eb0a2d 0xaac34c86bb07b2)) (q (w 0x11c40e188f51712 0x1d62284c10b0c76 0x6228bc3db0432 0xbec18082df03ea) (w 0x23ac4c7853a83eb 0xeec21b8b0685f7 0x15ee3c8848e886f 0x8d22c2c935091d)))))) (q (q (q (q (q (w 0x4461459b958a 0x2aaa2facb4b0bcf 0x444180010cfe 0x23422fac5f51696) (w 0xf1c2b54617964e 0x86c516464f8bb2 0x17e4161860e8ca3 0x2a64326852b156a)) (q (w 0x285c12c452b8b7a 0xdac10d829d0bf2 0x2ec331c3350422 0x69a332c5bd00ea) (w 0x14c0a7829b0716 0x14a41eb84ff0062 0x213425981191132 0x20c447580e901b2))) (q (q (w 0x124c29a87470cc6 0x11c42448665144e 0x13dc1ae84c30c76 0xc62de80750caa) (w 0x20c2029c38b0539 0xc406cc11304f6 0x237419a85390a56 0x42fa85e70cfe)) (q (w 0x193454a879e81d3 0x3a43fc810b09e2 0x2374261847106ba 0x42fa85e70cfe) (w 0x2ad4529840a81d3 0x8cc32680ef12ae 0x2d2c074414f8b7a 0x45a4886e81d3)))) (q (q (q (w 0x21c433f886689ff 0xd6c08f453981d2 0x2abc057411f8032 0x14d4140881c86b7) (w 0x6141f180108beb 0x151402a845d080a 0x23ac36187750286 0xee42fa8baf0eb6)) (q (w 0x14742e785df0af6 0x19bc3368a770a06 0x286c31d847106b6 0x24cc42f87e30216) (w 0x21bc2dd865510ce 0x152424484a70002 0x1a621adc86910d6 0x17d640187050a1e))) (q (q (w 0x11c42fa8ac106b5 0x217c3f1810b1436 0x443788671266 0x2021adc489094e) (w 0xdb4057829d0bf2 0x28450c40818cbe 0x154451680811006 0x219c0e7865506b6)) (q (w 0x13fc4a287e30216 0x14e4499885f0466 0x206074800110de 0x1ed2050c1f112f1) (w 0x1c2c47586c10e9e 0x3a608588e90e06 0x2394188844f0085 0x10e16884710966))))) (q (q (q (q (w 0xea1adc3eb027d 0x25cc597403b889e 0x1b32259c2d113ae 0xdec1bf896b074a) (w 0x4ac098875c89ff 0x4c60fe82508257 0x27aa128c2e51131 0x19fc2f345398716)) (q (w 0x1842331c00111ba 0x130c461466588ce 0x1a3649986628ccf 0x21045d7803b0925) (w 0x1c2c47586c10e9e 0x6e409f403b8e06 0x1c4428186848d23 0x16d62da81dc8d2f))) (q (q (w 0x1a8631b863b10fd 0xea074c0cd01d1 0xee085863b08e2 0x1a8e0dc838111e1) (w 0x2452352c67f1179 0x19fc45d46a78cfe 0x1ab633f87ee8d57 0x23a2359c66310e6)) (q (w 0x33433f887b0076 0x20411983630d66 0x1fea01dc68d0aba 0xec33186b390e6) (w 0x1ade49988848d6b 0x13fa364c5351761 0x1af41dd844f0a62 0x109c1558b8911e2)))) (q (q (q (w 0x221431d810b16b6 0x204066889b0d1a 0xec46286b5039e 0xd641bf8be689ff) (w 0x1a64227853106be 0xaac5c480e911e2 0x16d4442863b0216 0x3340e784ff119a)) (q (w 0xec462889b0d6a 0xee331808108e2 0x3a61ed83d9171d 0x198c27fc4c1169d) (w 0x94444a403b8076 0x71c44c425182a2 0x74c5d2815101ae 0x2ad413241c78242))) (q (q (w 0x996281851d091e 0xd6428b80a305dd 0x1064379873b06f6 0x11c44b5810d0e72) (w 0x204168803b0cbe 0x273c47245178a92 0x154a2dac5350f52 0x145e04082d10a2e)) (q (w 0x25ac08681c1176d 0xec32f808108e2 0x85c18a41c18a66 0x1bdc1ec810f06fe) (w 0xd640d0816d0d26 0x60417782950926 0x25ac49c8739021a 0xb4401d865f08e2)))))))) (q (q (q (q (q (q (q (w 0x16d20b6c5490102 0xefc05042178226 0xc5605186930143 0x9b22a9c7ab11c9) (w 0x16022dac7a100d6 0x185c331c21907b6 0x11c454680a30d1b 0x220c1688655112e)) (q (w 0xdfc5b446b594de 0x60402187a506f6 0x1a6c475898f061e 0x123c3a887470e2e) (w 0x129c53e88970d6a 0xec537888305a2 0x34c061800108e2 0x1a3434440438102))) (q (q (w 0x34c02183bb176e 0x195429988970186 0xec537888305a2 0x11c404085351062) (w 0xe6418740438002 0x125458e87510e2e 0x129c53e82d108e2 0x14d44188a6f1106)) (q (w 0x1a3600080810076 0x194c0b180b30c41 0x145c331837b0d12 0xec32f84710a92) (w 0x1b1c30b808105a2 0xefc5db86f90de6 0x12cc021868d0776 0x14c4299889708e2)))) (q (q (q (w 0x220c2538a7d0caa 0x14d4418803b14de 0x17ba021c0810002 0x2344059c90d11ae) (w 0x1d1c38b898f164e 0x10641dd848f0ea2 0xb4444b87a3151a 0x12ac08a810f062a)) (q (w 0x29bc4418a7d0086 0x14cc29888310caa 0x11c425385e70a6a 0x444b803b0102) (w 0x58e17583248087 0x24e413283830005 0xec23888e50eaa 0x16f404080d1102a))) (q (q (w 0x61438682658002 0x20f43d0806b04da 0xec32a84a7174a 0xc5600080bb065e) (w 0x129c136818504c9 0x524197803b0caa 0x1c3228bc125062a 0xcbc0a4851704da)) (q (w 0xfdc4cf4315862a 0x55401d85bd04ca 0xc540cd80bb00ea 0x21d444a4265865e) (w 0x9941e1870c8a2f 0x1012132c32f062a 0xe0c0c2830505a6 0x129c09285bd04da))))) (q (q (q (q (w 0x49603a832f0caa 0x2264133822302c5 0x2e940a8819b01ae 0x24e424a83b9024a) (w 0x239451387550a06 0xcbc32a800108e2 0x58e19785b482a3 0x1c340b1822704a1)) (q (w 0x1544174800102a2 0xe0c0cd4151865e 0x12541dc8075024a 0x289c3aa85031272) (w 0x496197847111ca 0x145c197814904d9 0x544092870d044a 0x994197803b0102))) (q (q (w 0x8941eb80d4824b 0x289c475870d095e 0x20544eb850f0e8e 0x42388265024a) (w 0x2e7c46840d58102 0x30c069868f0cc6 0x496168889708e2 0xbc424a81a114ad)) (q (w 0x1bdc0928a2705de 0x1a6c49c81810dea 0x1d541bc837b06fe 0xb4447285530eb6) (w 0x129c06a888314fa 0x197c040800108e2 0x10c00087f90076 0x17542ab40d58bce)))) (q (q (q (w 0xbec38187810302 0x141424682d10a92 0xec32f84710a16 0x49604080d30186) (w 0x27920a4c37b06f9 0xb6a0a8c5ff0726 0x2cec37a820b068e 0x78c0f7871711ae)) (q (w 0xb44247853d0ea2 0x152406980c30d1e 0xd1c0f182da82c7 0x2cec39d85590416) (w 0x60438b87390baa 0x1c0c3c0875b0eaa 0xb4420c82fb11be 0x1e2a4879b000e))) (q (q (w 0x1d5c38b878f0165 0x10141eb89d90eb6 0x1c20984ed156a 0x4940b183b90776) (w 0x1d42de8a6b11a2 0x454051879b0f46 0xcbc4b68a7d05a2 0x197c23884a7174a)) (q (w 0xec07c8001112e 0x20406980c30176 0x66c1ba8a96800f 0x20c4089888312da) (w 0x34440a800703a6 0x3e4000803b0102 0x124c3a48a3e800f 0x96428185ed0416)))))) (q (q (q (q (q (w 0x1d42de83831346 0xb1c01f870d11a2 0x220c4b6819b0bbe 0x5fa01fc00108e2) (w 0x1d4434d82ef074a 0x235c46f8a8d0926 0x23440b687110eaa 0x284347869314d6)) (q (w 0x18ec1688115021e 0xec0408471007e 0x1c07c8001112e 0x1fe402185e701aa) (w 0x179400140078002 0x3442f58b2e807f 0x28e57080ae8087 0x28b2059c6550cde))) (q (q (w 0x35632a85f70b42 0x1e7a092c5e5128d 0x2cc292851d01aa 0x29bc44184b3102a) (w 0x20423885351062 0x400388cb0076 0x18ac28640d58bce 0x48413b893703ee)) (q (w 0xa9c035813082c7 0x66c182821d0f42 0x251a098c375015e 0x66a01fc131007e) (w 0x1c344cf88e501f2 0x15142d8889108ba 0x1d1c49c88eb0eee 0xfc40a89d70a1e)))) (q (q (q (w 0x25b40b18831037e 0xec04084711106 0x400388cb0ff2 0x2d4201fc0d50bce) (w 0x3561b680af053a 0x35455b829d14b5 0x1e7c06ac5b10bae 0x20c405985250a3a)) (q (w 0xb442598217102a 0x204238803f0c76 0x400388cb0076 0x29bc01d40078bce) (w 0x4c62ef8306807f 0x73c0c78b9f0e19 0x401f888282c7 0x58c098820c807f))) (q (q (w 0x13c434c870d0a06 0x20c408285350d92 0x11c42f381cf007e 0x1c06681390076) (w 0xfe00088830102 0x24e4515802305e9 0xbac33b402392d6 0x58e53788308263)) (q (w 0x23a20b6c44f070d 0x154c1cb875b0d36 0x18ec0668b89175e 0x2d6a0bfc10b05a2) (w 0xb440e18b2f07d6 0x1bdc1af88e8830b 0x2a341bd837f12d6 0x14cc47886990d7a))))) (q (q (q (q (w 0x7be0e78b150343 0x18ec085817f1186 0x444b8471007e 0x1e0408007019a) (w 0x1a6201fc53502c5 0x1c42111c50f038a 0x2bc13e42258d0a 0x77443f422783be)) (q (w 0x140c02e42518b76 0x24cc43987e480bb 0x15d435d813e84cb 0x94213ec10907b6) (w 0x414348425194d6 0x9961328006854f 0x19ba169c93310f5 0x9440034307815e))) (q (q (w 0x1e3448643158076 0x9f434c81c10956 0x26ec17585ed0a06 0xb4c0e784711492) (w 0x18dc49986550aba 0x1c13280cd062a 0x124a0e0c03b0102 0x267c281845d0f66)) (q (w 0x2b84524828105d6 0x2b840e0827d8caa 0x1b2440f81cf08e2 0x24cc2df865505a6) (w 0x99406683150c6e 0x70601d80070102 0x1a643a384ab1335 0x103c28185470926)))) (q (q (q (w 0xe4c2f6801905d6 0x11c452489bb0716 0x21f413e86550c6e 0x24cc40f85bf0382) (w 0x73c18a86370d92 0x11c413280cd05a6 0x70601d80070102 0x9960008915169d)) (q (w 0x2bc337844b0fed 0x5463ed87dd02a2 0x2bc33685df0469 0x1f74169c65515c2) (w 0x85c43983158fb6 0xec23882650966 0x704168863b000e 0x11c40f742658102))) (q (q (w 0x334181855d0c76 0x21020f7c10b02fe 0x125424984f502da 0x1c4438a89390f06) (w 0x7bc5248379177a 0x994066817f030a 0x11c40e083030aba 0xee01d865f0102)) (q (w 0x12c4281895d0eb5 0x18ec0668471144e 0x2ef429f822482db 0x5b433b837911e2) (w 0x18ec06684710caa 0x2ef434b82ea82db 0x7064c7827282ff 0x198a112c9e70961))))))) (q (q (q (q (q (q (w 0x25d42494265822a 0x1c2c3a789d6868f 0x1e0437581c086fb 0x15240f585590f12) (w 0x7344f641c185a2 0x7360e6883486ff 0x1c021c1c46d0c21 0x1d443a6869b0f0a)) (q (w 0xe5e34d82f4870f 0xe9617a898b0e01 0xe4c10d81250469 0x17cc2c543c39492) (w 0xdf61be82f48827 0x183a225c4e90fc1 0x9842b3444f8be6 0x80c2b342618ac6))) (q (q (w 0x11744cf4203879e 0x214c2cb88ba891b 0x1e3c5f1827289eb 0x1c4438988e70d3a) (w 0x142e16881eb0a92 0x124c3a88b9d0e8d 0xe5e1cb87b88a2f 0x104a29ec3eb05e9)) (q (w 0x118c227441387c2 0x119c2ee8610889f 0x15d62f883048acf 0xa4a2c5c2c50c1d) (w 0xc144ee831907ee 0x2aa18cc5f1173e 0x177c00140ab858a 0x13a419e4597928e)))) (q (q (q (w 0x165c2d0c6430c82 0x142c5e245b58b72 0x17ae1ba80028bcf 0x11c433484790116) (w 0x1d3c4eb88108be7 0xbd42fc870b015e 0xd5c3f980cd060a 0x2bc2fc83048bff)) (q (w 0x1e2434d82f50116 0x17fc2c985490ab2 0x7ac1ab85cf0bbe 0x19542f9866a8bff) (w 0x17ce23881eb0bfe 0x171a230c4610a89 0x2cac3f8840d0d92 0x129c32183330be6))) (q (q (w 0x164c1cd440d8b72 0x173c2e3c7850737 0x7ac17a84790e12 0x195406688bd1176) (w 0x11c420688f3122a 0x10362da835714d6 0x16822f9c5fb0c11 0x2072206c40d0b72)) (q (w 0x17d408285ff94de 0x219c0e784710bd6 0x16e41818643135a 0x190427c833c8beb) (w 0x1c52310c5b90c86 0x17d431043dd87ba 0xdf2206c5b5081a 0xd5c2f5881501a2))))) (q (q (q (q (w 0x232c0f584710b2e 0x1034461840d10de 0x1c0c28282fa86fb 0x25e417883470776) (w 0x28616884710142 0x2cec15d89b10301 0x211446180a101a6 0xb44109850b04ca)) (q (w 0x7ac2c9837d1106 0x21bc46588d10e1a 0x29ac20688d5112e 0xa0c30840a188e2) (w 0x2e2c2b283fb05f7 0x16b42a6859d068f 0xa1bec5ad0c82 0x15ac1fd8611050a))) (q (q (w 0x19544a3847903c6 0x16b432085d708e2 0x16b41a38562881b 0x103620680a0868f) (w 0x182451685fb015d 0x1fdc1a384630c46 0xccc20680cd0116 0x190457e89430bae)) (q (w 0x251a206c0a10b5a 0x28e2eb86550146 0x2842d6840d0b41 0x18dc36485fe881b) (w 0x1c12282c86710d6 0x188c51685050bd6 0x13e419e87e3068e 0xdf457e8641081a)))) (q (q (q (w 0xdf605085d70b5a 0x13b416a842f01d1 0x2c7424b891d0922 0x15ac32783b90a52) (w 0x7a4468870d0392 0xd5c535881503c6 0x251c2f584790a06 0x11c424486551246)) (q (w 0x16bc44b88d50bae 0xbec2b241e9807e 0x14743118ab51716 0x16bc2eb86710cda) (w 0x7a60f4886e85f7 0x10365c582830ac9 0x34440a85eb05f5 0xdf443788c303d2))) (q (q (w 0x17cc3cf41e98142 0x14bc292851d156a 0xdd40578b8b0c46 0xbee2d785d705f6) (w 0xbec40a84b31185 0x28423881e91106 0x392050c37d10de 0xc6442b86370d92)) (q (w 0x190422580cd0c86 0x112c32040e58b72 0x2124072884b03de 0x216c42985b910b2) (w 0x18044dd40a18142 0xdb43e140e5928e 0x5ee0bd81aa83d3 0x6ae02d81cb151d)))))) (q (q (q (q (q (w 0xbee2f185250cd5 0x2dba18cc1cf1711 0x2ec415386bd0c2a 0xdf61a8837686eb) (w 0x2bc00c85e90ce1 0x12461688b2e885f 0x193a0dbc32f036d 0x168c20944f98b5e)) (q (w 0x14162c989cc8827 0x9c22cec63b1089 0xeb44df42718c76 0x11de23b8af6875b) (w 0x2e0a2d0c6391789 0x18e40be45b58fbe 0x9de197827682fb 0x2e220b5c13d02d5))) (q (q (w 0xb7420845e3898e 0xca619483bc8823 0x1a8a074c3ab01d1 0x131c0c743ab8206) (w 0xef62638426831f 0x85a0e0c5930381 0x18ec11242178986 0x109e31d8552844b)) (q (w 0x842139c1eb04e5 0x16941134211866a 0x6b61d681ac844f 0x142a127c561049d) (w 0x18ec10b450b8b26 0xbac2818698842f 0x904092820c8aa7 0xcb451d8b03048e)))) (q (q (q (w 0x29ac050812585ba 0x21ec36483a28ac3 0x1a8417489ad0747 0x292415785528b4b) (w 0x11c445e81cf1376 0xc4a2a9c10b0caa 0x2c5435d8a4911da 0x1f3c28b43138216)) (q (w 0x17a6109810b08e2 0x20342ad83bf0a11 0x17a4281843712ca 0x195423885490b26) (w 0x10de1098313117e 0x19544dd85f90ca1 0xc4c21b88bb0a13 0x1a842ae85530426))) (q (q (w 0x154e59b87c2886f 0x22d22adc4370b49 0x17a63a3898f0f9e 0x140c28789650fb5) (w 0x11c42f484928be7 0x289a2f4c6550be6 0xf0c3ee81130a6a 0x19542f985e90fe2)) (q (w 0x17cc48a88f28be7 0x1a842d2855b0fe6 0xe8e1d187e48ab7 0x1fcc48a85e91279) (w 0x191432183a3086e 0x14ea1d1c6a10ab6 0x161453f8271077e 0x23ac4c7837910aa))))) (q (q (q (q (w 0xf0c49c88e711da 0x15bc35e86bb1492 0x14c4155881b0ae2 0x73c3648313162a) (w 0x216432a84710632 0x212c3f088530216 0x1a842ae83a310ae 0x9c60508a6b0ac2)) (q (w 0xce41d1c4e90c89 0x9c60508271086f 0x27ea29dc3811785 0x15b4128455b8b4e) (w 0x16fc238827c84a3 0x1f94364881f039e 0x106213ec3310676 0x1f444028be500fa))) (q (q (w 0x1a641ab80af03e2 0x140c4a384790706 0x8d417582c70bbe 0x9f429985311492) (w 0x19542ae847115c2 0x207c0e785bf1102 0xcec3f2887b0d92 0xfec4cf407d8662)) (q (w 0x8d40fb85e50ad6 0x1f443e8a490726 0x1b242df881f0c82 0x217c35087e510f6) (w 0x2d24128833b0662 0x21b4377407d84e2 0x16642aa879513e6 0x7c61dd83030aba)))) (q (q (q (w 0x7c401d82271025 0x88c1de86990a06 0x14cc2b6823308e2 0xaac1eb83190a62) (w 0x2c5435e896b039e 0x5b443441f18216 0x98c0f7416d8216 0x9c40f8816c83ef)) (q (w 0x29dc2e1416d80fa 0x8842fe80af05d6 0x203441489bb1492 0x219c0c283ab0caa) (w 0x82c18941858c76 0xaac2a683d70b12 0x1f40c281cf02da 0x5420b6c2710b52))) (q (q (w 0xb442598655042e 0x11c40b687e30fde 0x546138833b00fa 0x18ec23882d103ed) (w 0xc4c2b7808082db 0xaac35d816d10d6 0x5b608581cf162a 0x29241bc839302fd)) (q (w 0x219c1d586551052 0x5b631d847102da 0xb4425982170629 0x5440b687e30fde) (w 0x1f413884710676 0x1f613885bf0c86 0x54623185fb0c1d 0x1f61388b4b00f9))))))))) (q (q (q (q (q (q (q (q (w 0x23ca0b6c5c70e11 0x1f603e817f8982 0x6164c7869d04e5 0x15e20f8c71d074d) (w 0x1c443c6830b0952 0x2b0c0be41f78c6e 0x3a42bc417d8616 0xd5c1ba81628417)) (q (w 0x7bc4418597007e 0x230c03e84c711aa 0x290a0b1c07d0ff2 0x58c43741ef841a) (w 0x189c193416380fa 0x78c035899c8443 0xb3c17282f31132 0x9dc49b869b036e))) (q (q (w 0x275c1b087510722 0x11c446181c7102a 0x2354003858f10de 0x484050832f00fa) (w 0x2bc54b406b82c6 0x6de29c82b10032 0x17dc4ed80530cf1 0x14c54d80b280a7)) (q (w 0x2354003858f038f 0x12cc40a80a100fa 0x21bc03588831186 0x165a035c07d08e2) (w 0x12342a242238bd6 0x24e407c87770336 0x205428789d7144e 0x1d4136870d0446)))) (q (q (q (w 0x1c2c7886f08e2 0x230c0df853511aa 0x1f4441806b1062 0x58e050816312da) (w 0xb441c08113084d 0x230c29a81630337 0x1f4437806b1062 0x58e2d7893e80d7)) (q (w 0x15e2113c0650811 0x13dc51342519586 0x129c53e865504c7 0x1ac55488830226) (w 0x140c5e5426d80fa 0x1c44491807f1272 0x84c2c989991196 0x9ec4188b2711a2))) (q (q (w 0x1ac55488830caa 0x6dc40a427180fa 0xa6a0d7c1af0392 0xa440ad821b06aa) (w 0x1e8c20c85ef0df6 0x56e32a842b04f2 0x2f8c0f3842d0abd 0x26420dbc97f160e)) (q (w 0x56c0db88cb0b5e 0x186430e85770bda 0x225c46a865f059e 0x84c13884a714fa) (w 0x2aa44418115021e 0x263c3a886eb0e2e 0x23ac46f874d0f0a 0x29ac46884710e8e))))) (q (q (q (q (w 0x24e43bb854508ba 0x3e40d7865509ee 0x1f4035826d1062 0x232c48d881482b7) (w 0x1bc404f81e70316 0x8fc00d86890b6a 0xe641bd839d0476 0x15140ad830d11ae)) (q (w 0x1c5c37586cf0eee 0x11c424987511272 0x129c53e889711aa 0xc6432a84f704e2) (w 0x43c53588d10426 0x6bc5548883022a 0x1ac136883101f2 0x195427b8a2700fa))) (q (q (w 0x129c0358aa914fa 0x1f4461410f80fa 0x25f4465410f821e 0x12ac41884f70786) (w 0x220c23881131186 0x129c0358aa914fa 0x1f432a8b2711a2 0x17b40f68678822b)) (q (w 0x13dc29a85171062 0x29f44418a9908e2 0x2344253806b1552 0x230c03e8655164e) (w 0x2c9c4688213022a 0x220c32a8271021e 0x43e03e806b1552 0x36655480d91105)))) (q (q (q (w 0x29f432a82631185 0x1ac06c84a71552 0xc4278411580fa 0x230c029884d1536) (w 0x2aa444184710786 0x216c003858f01b2 0x1f4035810f11aa 0x20c429a88c280d7)) (q (w 0x1ae03e811500d6 0xbe44a3894903e5 0x43e1958a3b0482 0x104c22782a30455) (w 0xb7408741158b46 0x1f4333806a821f 0x2408a800c80d7 0x11e023840480fb))) (q (q (w 0x18ec22a861d0b01 0x2a54020415b8216 0x27ec1c6834d0c9a 0x208a020c6550b72) (w 0x340098011046a 0x6be4dd85f70bf2 0x42c08982810fb9 0x6ba0dbca990caa)) (q (w 0x2c24341af8a6a 0xb3c17f862f040e 0x29241bc81af084e 0x129c1b9864d1596) (w 0x2a6426186550912 0x2a3453f84608017 0x15242c98a4d0e8a 0x204c4078811012a)))))) (q (q (q (q (q (w 0x73c06389a706fe 0x1fca0d7c3030aba 0x1dd44cc81af0426 0x1b0c49c88e70f1e) (w 0x1d543ab88eb0e2e 0x85c29a88fb0eb6 0x6dc005827b06e2 0x2ec2388a6b0a9e)) (q (w 0x1a2a020c4c30082 0x190414d856b0bf2 0x2bf42d6836b05ee 0x6be32a85d7145a) (w 0x102092c55b0249 0x130c050806b035e 0x6de1b589488083 0x43c32a85530535))) (q (q (w 0xc020f9c339036e 0x86c00c8947051a 0xce457e81f28457 0x10626180a10082) (w 0x212c0058a6b0a9d 0x31c0858801035e 0x2ec09287e11096 0x10426180a100d6)) (q (w 0xce422586448017 0x284020800b0272 0x85c418400b8986 0x2924167822b0726) (w 0x220c1a185cb036e 0x299454c8aa9040e 0x130c050824906e6 0x246c005806b0176)))) (q (q (q (w 0x130c050806b0492 0x43c05040418016 0x15a40b5410f8986 0x1f41cd88d0824b) (w 0x1d540f1820711ce 0x44c16788fb05fe 0x49441882170a6a 0x251c54d85cf0bee)) (q (w 0x2a644b789250c9a 0x220c465806b0176 0x130c050837310b6 0x1f60058041021e) (w 0x3a429d82811061 0x164c2a4857b0776 0x13b459388d10426 0x251c2e784450a52))) (q (q (w 0x19542388489124a 0x30406788d50986 0x2a6440a850f00d6 0xeec22681608183) (w 0x68c24785450576 0x24e43ba83a7033e 0x1d5447587210da6 0xe0408988fb0eb6)) (q (w 0xda441882170a6a 0x3041ab821b0522 0x72444b88d508e2 0x1f440a850f0986) (w 0x284465810f1106 0x104005885b0986 0x2e7c15481108017 0x284284800a8083))))) (q (q (q (q (w 0x2a54460400b8986 0xd2c3268acb00fb 0x2c461806b086e 0x2c461817f0142) (w 0x1ac169808a8017 0x17c04d84f28143 0x1a0c362869f02ca 0x20fc0cf80390d12)) (q (w 0x1c5c3698b1b1332 0xb5c3ad86bb0eea 0xe0410b84b11726 0x11c40ee84150c76) (w 0x26e404581790466 0x2fc065854b0a6a 0x21840508451020a 0x33400580810b1e))) (q (q (w 0x77420a403980d6 0x1f8c01d819b0b1e 0x114429a800b0fea 0xe4035854b0142) (w 0x2c439800b09fe 0xf3c03383b08073 0xee0f287bb0a26 0x16ec00589870071)) (q (w 0x71c41840398016 0x88c44182d1042e 0x235400580070b1e 0x1ac06888151186) (w 0x17e01c886f0072 0x494125841105fd 0x2a6454d85f713b6 0x249c1248373124a)))) (q (q (q (w 0x163c119806b0176 0xe446a800b000e 0x3bc1ea408180be 0x9242758373029e) (w 0xc2045c35d0912 0xca4441808b0a56 0xec46184a701b2 0x2354003858f0102)) (q (w 0x2ec005805f0072 0x86c0fa400780d6 0xc632a86168017 0x1e01c8667000d) (w 0x290442a859110ad 0x214c2ca88bc8073 0x17e54c85748077 0xe2035c681000d))) (q (q (w 0xe6003800114d6 0x42c7840d0f81 0xe42a685d7000e 0xea01cc0390a12) (w 0x1c00080390d02 0xee4a588bc8073 0x29ac00380010d02 0x28c021880c8103)) (q (w 0x21ec49182d10a06 0x2042388a6f00d6 0x2672021c007098a 0x1fbc106832f00ea) (w 0x78c36181b11492 0x34424984790ea2 0x251c2f58503101a 0x1ac41486551246))))))) (q (q (q (q (q (q (w 0x175c000858f08e2 0x1c26280390102 0xd44524406b8086 0x10c03589470f86) (w 0x219a021c0810bae 0x1c021806b8d02 0x42c7895a8087 0xdac14e821b0bae)) (q (w 0x7ec2868623145a 0xe40408043000e 0x86c52c80188003 0x4c00683b6800f) (w 0x41447c40398022 0x239c1d24043854e 0xbc2040c1eb12d6 0x22e16a80ff06b6))) (q (q (w 0xd1a04dc4b5027d 0x2862a68b410bae 0x28e06f847f12cd 0xf4c500802f0949) (w 0x1a3c1ac8aa08183 0x15342cf89b2819f 0x2eac146820881b3 0x147c3cf40e984a6)) (q (w 0xa9400c40ef8a32 0x43e291830681ff 0xf4400880130761 0x17ac4b7411187a6) (w 0x36c0758014824b 0x23e04780a481b7 0x39c5a983611019 0x2f7c46540a58176)))) (q (q (q (w 0xb445ef414f90b6 0xf84113811482c3 0x45628c80ef156a 0xd5c1b088e10cdd) (w 0x3bc5b2889882cb 0xacc12a89db009a 0xbb41d3813703c6 0x2ec4b5871d02a6)) (q (w 0x23fc446871111da 0x16f425381930702 0x5e644182d100ea 0x46400c8353034d) (w 0x2eec14b866f05d6 0x14c07741198caa 0x16f41b4811900a7 0x4640bc88308233))) (q (q (w 0x53423e849e8233 0x8242ee825b0f3e 0x248c5dd82971202 0x1d42de89db01de) (w 0x5e63028678829b 0xe2c0bc80531201 0xb0c14e810f03b2 0x16f432a814d0596)) (q (w 0x19540b282e90232 0x7ac0b68bde80a7 0x248c48088cb0b9e 0x15240f58b34821f) (w 0x173c2eb88cb0b26 0x17dc4ed86090566 0x7dc1ce823a8233 0x2f7c384896b0d3a))))) (q (q (q (q (w 0x16bc465854903d6 0x3bc55a81190b1e 0x216c109810f0a32 0x130444182d100a6) (w 0x4c208cc65502ca 0xa1418241318caa 0x19a455a85f70c1a 0x4c42cb851901de)) (q (w 0x4c62cb85eb1766 0x1fe417485430232 0x29ac26488d10996 0x127c0268b5e8233) (w 0x544077414d82aa 0x4dc026814d0462 0x5fc08c404d82aa 0x20e402682588233))) (q (q (w 0x16f403a83690586 0x2aa44a2885b0016 0x2dec599400b90de 0x1362eb83cb0b5e) (w 0x17bc0af82bb17b1 0xd5c54a8a5e826f 0x67c09b83a6829b 0x1b4438e88b5149a)) (q (w 0x1c4c38a88ed0f1e 0x20c408983811332 0x84c46a829106d2 0x5b654a80ee826f) (w 0x20540a68137000e 0x2aa44418a99049e 0x4de260804d1196 0x127c15486290b0d)))) (q (q (q (w 0x17c42d18115000e 0x8cc09b88d1173e 0x25445548a990016 0x425387f910de) (w 0x150c26484cb0982 0x130447981190a82 0x146423e849c8017 0x4661098694822b)) (q (w 0x2ec40a846f12cd 0x1e0c15381b10962 0x209c5c987150d76 0xb4408585350702) (w 0x3144b88b6c826f 0x2ca0a6c2d10216 0x20c40a688150a46 0x2ce32a8165026e))) (q (q (w 0x10c35e896b1211 0x2054021c0c50362 0xfc53785eb1062 0x1c3405988830b2e) (w 0x13413988ca807f 0x14c05d801f10b6 0x1a743c782ef05da 0x1ea4388871312d6)) (q (w 0xc0c32a8165037e 0x2ad4306401f85a2 0x146407785df0bee 0xe2c175829d0032) (w 0x20c432a8a490726 0x234401f87f9003e 0x11943eb40538016 0xe9c14282bf0c1a)))))) (q (q (q (q (q (w 0x23b42ef871d128e 0xe4c1c585a10032 0x3bc2fb867906f2 0x724029885b021e) (w 0x20c4168865502ca 0x234401f87f9003e 0x17e447b401f8016 0x20542918b55022e)) (q (w 0x2c01f87f9003e 0x19540b682ea803f 0x220a029ca49007f 0x7e174801f0262) (w 0xfe441838f007d 0x7e3408a6b003d 0x25ac47588fb05dd 0x2ce09f86bd0d76))) (q (q (w 0x2742087c1130231 0x27843d441198566 0x53a098c2d10226 0x1c4402081df12d6) (w 0x4c447f839507ae 0xde4418830305a2 0x2e7c1a8803f173e 0xb0201fc65502ca)) (q (w 0x60437e883f0132 0x1a1c36883a71636 0x1c5438e86bb0e06 0x23fc0e08b9307b6) (w 0x173c16883810262 0x240444182911196 0x148c2f581171246 0x10c05e80c9102a)))) (q (q (q (w 0x1c3448981050166 0x225c000803f11a2 0xfe418865502ca 0x148c40a80431225) (w 0xfc2cb866f14fa 0x129c4188535037e 0x14a01fc6550002 0x7c340803f06d2)) (q (w 0xfec307401f8016 0x1065d1863e807f 0xf404686a91541 0x68c257815f08a6) (w 0x1b443c182bf033e 0x266438e8715074e 0xe040898213021e 0x23b447589f4807b))) (q (q (w 0xa4401e803080a7 0x14d446a83570436 0x216c1278815036a 0xc64188aa91106) (w 0xf42f7836517b1 0x67c0d1815f053e 0x1c543c786d1116a 0x44c10989990e26)) (q (w 0x112446586170702 0x216c0188a5f145a 0x20c40da853511aa 0x220c32a824f102a) (w 0x245a018c86f1552 0x16f401f403d89ca 0x116a01fc4a3093e 0xa2444c80630b7a))))) (q (q (q (q (w 0x86c01e862d08fe 0xf64378233128a 0x18e07784630959 0xfe05d88f7007d) (w 0x1fe45c986bb054e 0x220c1c08063007a 0x17e41b5829d1552 0x86c41885350062)) (q (w 0x3b4108403d90de 0xb7c5e8406390de 0x183c161829d03ea 0x151405d845d0b7a) (w 0x2e4c35d8775054e 0x6d429a80630ff2 0x220c1c0824f102a 0x140c52f85f71552))) (q (q (w 0xc401e886f124a 0x1a0400f88310016 0x1a0413d886e8017 0x1832005c00b003e) (w 0xe5200fc5df050a 0xbaa018c26704d2 0x2ea201ec6550726 0x1e24375869b0452)) (q (w 0x164c0f581c10736 0x512031c21305a2 0xd84062808d8a7a 0x3144b88b148133) (w 0x442059c2d106c2 0x2f6297813b0cae 0x1604188861b04a1 0x2a087c15b0c3e)))) (q (q (q (w 0x2b0c45a400b95a2 0x26ec1bc85ed0616 0xbd2089c2131492 0x1ea441441319672) (w 0x1c0c5cf88ed007a 0xb4403182ed117a 0x24042e7800310f6 0x4de43381eb052e)) (q (w 0x4dc09dc51900f9 0x4de0058adf06ae 0xc43d8063063d 0x4dc4a385cf0bbe) (w 0x195443388531176 0x4ec49140638016 0x2c56f8063026f 0x15243d4818280c7))) (q (q (w 0x1c5c47385570c3a 0xee431f87b90f62 0x3b448b84a30982 0x162c3ea40ed8c66) (w 0x50c1fd805b07fa 0x2ec361849f0946 0x42c31f81910f72 0x3b43f784cd0386)) (q (w 0x230c319824f101a 0x2a642fc830510f6 0x17e447b89010b9e 0xa94596414d8436) (w 0x19a446084630c1a 0x86c2fc814d0a32 0x4ec492414d95be 0x13d44298adf029a)))))))) (q (q (q (q (q (w 0x2c03188c31176 0x18c56f813680c7 0x11f444440638016 0x2cb445e88c10a92) (w 0x294414803d173e 0x1c5c34d88e70f52 0x18cc31f87b90f62 0xb4448085cf15be)) (q (w 0x82415482da807b 0x1d45dd82eb06a2 0x19bc14b803b173e 0x87c1da40a58caa) (w 0x2ecc16d8b550146 0x264a051c07504d6 0xd4c59688c108fa 0x82405182eb0032))) (q (q (w 0x29401e84c11776 0x22ec433800310f6 0x1954337829715be 0x173c47b80ec807b) (w 0xa5c00385f91202 0xec03a88388147 0x46c003887b0146 0x22ec14b803d066a)) (q (w 0x20a201ecadf0276 0x20344138117166e 0x17343dc80c50e2e 0xd5c46187ef0c7e) (w 0x219c16886550cde 0xa9415480e88147 0x163c01d8b9f05d6 0xc43d83410146)))) (q (q (q (w 0x240414b86551186 0x18cc01f81908007 0x18a41f9403f899a 0xec1a7811f07d2) (w 0x21ec085803f0b1e 0xb0c2fc81c3060a 0x93c003836b101a 0x18cc14b866f0006)) (q (w 0x230c3f784cd0caa 0x18c56f803d0276 0x2302001c00b1186 0x2f4003c5190a3e) (w 0xa745a88018807b 0x175c3118659081e 0xd4414e403f8b62 0x17dc304860b16e2))) (q (q (w 0x16c401e803f145a 0x18c00580030bae 0x2e085810e8007 0x2d407b403d8426) (w 0x28e50e8bbc80c7 0x2660e181eb0131 0x254c4a186231699 0x16b42eb852f15fa)) (q (w 0xf631b803c814b 0x2f6476835703e1 0xbaa001cad10005 0x3a64dd8a490bf2) (w 0x44a076c5f90b15 0xc451884f0216 0x10cc1e0410f8002 0x1e1439285050736))))) (q (q (q (q (w 0xbd404587090d06 0x264062805700b2 0x221c1ab85eb1012 0x165c0f580010006) (w 0x43c43b824710c6 0x228c32084c1109e 0x2292045c0010006 0x244c0e7808b1582)) (q (w 0x1a0445485b90c82 0x22e00180011142 0x29bc41285350085 0x17ac45288090c6e) (w 0x28b4431833d0142 0x2444489808b0a12 0x195432186410982 0x228434088a90b72))) (q (q (w 0x2f6a021c0030002 0xffc02982550e06 0x279430788250552 0x2bc14e85f9166e) (w 0x2024168835706da 0x42c32084c10166 0x77443b88730fd6 0x22a42dc898710c6)) (q (w 0x445080430d02 0x2a5438d40538006 0x14c53b866f0a3a 0x218c32a80b31012) (w 0x42c32084c1130e 0x77443b88730fd6 0x1a0402188a90b72 0xe00180011142)))) (q (q (q (w 0x1272021c1ed1659 0x2cca029c3cb09ca 0x164501408b89ca 0x16dc1e584048133) (w 0x43e0758b7c8143 0x12620580490801 0x44e23184670019 0x46e0ca819d027d)) (q (w 0x124a08fc0290761 0x33409f4137936a 0x43c24e413b89a2 0xe5c31f410f894a) (w 0xb54011414d86c2 0x14419340238c3e 0x218c000886480a3 0x5962be854e829f))) (q (w 0x2045d485030e1d 0x5b635e896b1272 0x1c6a0bcc05b1791 0x16320c0caa50002) (w 0x6420c1c4b70c52 0x16dc2b5419189a6 0x1958796 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,2072663),(2,129757876101316),(3,1139532216055480416),(5,2393581855892155343008282978861081),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496864),(12,12483674284),(15,1139541561568633005),(17,69288037739152244065287539842233827334),(20,1044953874766020741),(24,105015575683230),(28,124809201172684),(29,1035953266741813344),(30,257522661258232982507327135769),(31,1139548709803647145),(32,2454463749140420897131271312162838),(33,13892944031),(35,8560226107788530868359),(36,1044953874766004359),(37,65893467769506650234495111),(38,1139536614303375508),(40,7342659925882862485639),(41,1031445275242807449),(46,93096623194259816534417428),(47,139103724560565),(49,6641530511650326749316),(53,12080586804),(62,139102852317280),(63,16980418756),(64,1032518465439133596883513319444),(69,1031441426750316692),(70,217895582757038166813528195080),(71,62870046294216368882516103),(74,15089819494548301324294),(75,113260906135695),(76,84628054238694337497210885),(77,232759326963731751916120752148),(80,8449568166842102784136),(81,215420307399717210549720915988),(82,1139547610292125864),(84,7674624745369370738828),(85,7674633752569565028488),(87,139100905914525),(88,1022421581300023446),(89,29319698000338848877584406),(94,1400723392122191904),(96,70126147164368727669645445),(103,2150098844510337059828526384988164),(106,1139536613699035293),(108,127008962683044),(109,959350843269759072),(112,7969952822025031950483),(114,16980451516),(116,16980590812),(118,127557308899473),(119,9335169515514951745656),(120,8449599696438547423365),(122,959376134184804486),(125,84628054382804577703632915),(127,105015844151468),(128,8052809885671217246535492279984153),(134,1032473428635801320755160563789),(135,4706086071084070274140598082797721),(136,1031444175731146949),(137,14631444613),(138,1139531116745236676),(139,139102986289309),(140,89467041267314542250369062),(141,84628312650749450949697556),(143,70125667467945922025111686),(146,139101979730077),(149,9297983259302731743356),(152,1607818055877165076),(153,118761685508231),(155,841892317396766186440894095380),(157,84628386424209449414762518),(158,103915996954781),(164,1819512527802261548),(166,299617156656059771324511526932),(167,1139528367697461300),(168,127557241798831),(172,7969822201690503454853),(173,2109625641027444646751466701504537),(176,11363649245956488470569),(177,139103590695108),(178,128108407316679),(179,16912449657),(181,815247201609703581),(182,5699983527721795740195024449904660),(184,1126020867819806867),(186,65289927187904618030112904),(187,544759509646406076895413289100),(188,84628054184645643940839441),(189,6752283038085205377166),(190,2231322579062277784231813463719958),(191,2039897),(192,9335034403677772824780),(193,8781690629361354981542),(194,8621046651157975999391358970568708),(196,16980041909),(199,292182262238226981049451331604),(200,299617156656046248980019068948),(202,1062975420436390052),(208,14111648118372025330948272319299073711281201426707653165498388),(210,2039992),(213,257518126310462717474587705361),(214,3791296842547965806306443742599900221635870724),(230,84628386437713650757304337),(235,534850246823776878918754173062),(237,2941237),(240,16711606453),(244,1139514621788668061),(246,12819202207),(247,1499308),(257,1044961022799421573),(261,3991994021428548795083833469492981830307168260),(262,12819292332),(263,2150190453584585897409895756611588),(266,707149264137011296),(269,139100905971886),(272,1130507972356915350),(273,16980041885),(274,232759326963785807757710770198),(282,11678351519),(288,1139514621923090613),(289,9187550532977523703905),(302,828762948898226326),(303,828762948696899734),(304,626467786025566774630070681732),(306,31133086873891925379137543),(313,7261835529744121302002566739337220),(317,16980025503),(320,16778625183),(329,15503769766),(330,11363649242107861958661),(332,108203214755541699262930991),(336,1071984268622946449),(339,10330573045875393896468),(347,981902929958592644),(350,139103590449316),(381,1139548160047816861),(388,815248850004713617),(389,1396149973036613654),(398,105014636109975),(419,75264340165662031079702696),(420,981897982156251301),(421,702645111196655637),(446,860291444757594268),(450,3689691126247949647876),(451,103064911087296948547690516),(452,1139536612960837796),(461,13134568225872583925796),(464,16912425056),(465,16711614617),(469,35666558688424741988196377),(470,32039670540121858879045636),(471,2064505),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(494,93997782927703351824654358),(501,2531609),(502,972895730904801415),(503,1035945575865442438),(505,8117526774614909689990),(520,139100369084574),(523,1135026966690889852),(524,15053020595190753755202),(526,112709740839044),(527,138553297895580),(528,113809252466820),(530,120406322233476),(535,9335043405927480148125),(539,16711590041),(540,1044953874564694152),(569,1062977069368320145),(570,1139538263033618577),(571,103367511418528140332621849),(584,1387155418165714973),(587,1866192158128120523177374324523020),(615,117661972242521),(627,136903493329049),(631,227807566732857296067947053076),(636,15369609380),(637,423330872712768308652075631625568444923924),(640,1139531116677685405),(642,13134545706772720951337),(644,16980418741),(645,93997782959226897801060393),(646,1139536614974103716),(663,139105000005852),(667,13134550211474074664996),(668,842261101920100502),(670,1265544484197007380),(677,810731502253547541),(679,15436906723),(686,1491011),(691,139103791849648),(703,2040039),(705,131404995559591),(717,1409183),(718,1396163716931960851),(720,11437445230550093045801),(736,16979378272),(738,15504023750),(740,9335128966623616827420),(744,126035128849273411341033549),(746,1639378441399271468),(753,28412966877248818111520788),(755,2393581855892634949342602126073897),(757,139100905988253),(759,201218077605934),(777,8412530502476195242009),(803,136904567357624),(805,118211795656837),(818,129757943013552),(836,1787965337157812228),(839,1823994134176776196),(841,1842008532686258180),(842,124825059259460919339827222),(844,227807566732857297717214494740),(845,3547445),(846,3481897),(850,15436062822),(851,119305401204760),(853,15301845092),(854,10201571352),(855,1751958533056086060),(856,1769972931565568044),(857,1135044006637436952),(859,1135044006637436982),(860,3514653),(863,2109588490735310590562870363340808),(864,3514649),(883,257522057164172478927826354196),(884,1949759),(885,3547433),(888,1783483730447679532),(890,1819512527466643500),(899,3449141),(907,3547447),(926,14610298737421724516418),(933,2793757),(935,3514709),(937,84931392655893696445202454),(942,1134987379439861884),(943,963850593599782998),(948,684627416702812184),(958,51177427936563469212387987540404125700),(959,1031443076219535496),(961,3514711),(962,3481957),(965,31133566412661804285370376),(967,3481959),(975,1117012568181407864),(993,139100704653470),(995,127008022667411),(998,86871083065377),(1011,136903627808918),(1023,125908376821907),(1027,1576312652513779742),(1040,13208413752811003355174),(1050,84628054184646193696636945),(1053,125908511531215),(1100,1116972980930379896),(1102,9150539889658148102169),(1120,119860593524832),(1131,1396172513025081391),(1133,15503999174),(1139,3416421),(1140,11363577188362450542617),(1142,3383607),(1143,217896187293743957622208512008),(1145,2040024),(1146,84628017489329074735357972),(1147,1949907),(1150,11437512784544503603222),(1153,972895731106177177),(1155,972894631594729605),(1158,108203214782563847118823494),(1159,977380083239649332),(1161,119305065365528),(1164,136903694672025),(1167,1866130252360779871084523250941964),(1168,1391646373744869408),(1169,16980418780),(1170,16980345020),(1174,119307280056406),(1175,972878682635632680),(1177,16711606441),(1180,3416405),(1181,139102651064525),(1184,1062975421309026473),(1185,9335174023513095176360),(1187,16980476092),(1190,972894631258988692),(1196,118210855846020),(1199,3088693),(1201,1000352269719145432245032263712),(1205,3416373),(1207,139101979771037),(1208,1265544484197122068),(1211,217903139613466041255649902612),(1213,119307280253014),(1215,2109620692289638961272484285153300),(1216,972894631258988691),(1219,136904768397481),(1220,725165861937872926),(1223,3383655),(1226,12544182333623511703572),(1227,833250051756916776),(1232,36572293687334791498874900),(1234,1017935026519163058),(1236,1396146123605008406),(1237,9187433413538822389784),(1239,138552692973652),(1241,1044961022799683748),(1242,1387154318989631508),(1243,16712007893),(1244,86871619936289),(1248,10330793722806957973524),(1250,1387141674270367780),(1252,11437512784544503603238),(1256,89464348029142593159110694),(1258,1139534965237235890),(1259,102762273731957281459183645),(1262,130857454665901),(1263,136904768676053),(1266,16980492478),(1275,1949915),(1277,136904768413877),(1278,11437512780696078565398),(1279,138549740183592),(1283,972895731307806868),(1284,16712007833),(1286,11437512780696078565407),(1287,118761685950614),(1289,93998336303003415255498774),(1290,136904768659609),(1295,130857454641328),(1298,120411020517574),(1300,227807566732794247322431291400),(1302,139105000005820),(1303,7969952822025031950489),(1304,15973769406),(1307,131402915176582),(1313,1556652),(1315,136903627808952),(1316,2072766),(1317,14647012062339038109700),(1322,16980082797),(1326,118761685926095),(1328,120960709206164),(1332,1639378441399271473),(1333,2072807),(1335,16980041887),(1337,84628054382809525573066757),(1338,56494340006368608151984496294695583748),(1339,16980222140),(1342,136353804632183),(1343,7221379649562506723196548432937037),(1344,1135012121739755550),(1345,1044943978355630216),(1353,76170370389032406965518484),(1354,2072783),(1356,16980025517),(1361,1396146123605008409),(1362,981902380337037398),(1370,136354073288824),(1371,139103590383803),(1376,16711999585),(1379,26598397344524330000916488),(1380,1121517267924459668),(1382,108202698242201285109932073),(1384,2040021),(1385,8560262142083711697029),(1386,1044953874564259973),(1388,2040023),(1389,102762421323925919113617413),(1390,93699720981956379263033382),(1391,16980287693),(1392,16778649759),(1393,16711852216),(1394,1139530566855131222),(1395,9335047914476117663830),(1396,136903627571353),(1397,1044961021591658672),(1399,972895731106373785),(1400,950343643813716100),(1402,11275280424),(1404,62870636653085369849487496),(1405,1044961022799421613),(1406,16711983288),(1407,972895731307823254),(1408,103366958029716727928627222),(1413,1126026915805282482),(1414,990910679573217413),(1415,16711983320),(1419,12544222866020157857817),(1420,2039961),(1424,990910679572783237),(1425,127558852821199),(1427,2048231),(1428,118211795476633),(1430,1695934),(1431,1387155418031472669),(1432,70126147164355531113824388),(1433,1031443076219551892),(1435,16979976351),(1439,302093036513242585241462652948),(1441,136903627808903),(1443,972895731106242695),(1444,16711614633),(1445,16711590057),(1449,1387141674270367764),(1451,1139528917520195737),(1452,1044953874698895496),(1454,1031445275242569881),(1457,1693419987324829751),(1458,990910679572709523),(1459,1071986467646464175),(1461,8412679160296561352741),(1465,136903694655641),(1466,16980418748),(1467,120411020517526),(1468,1044953874564677768),(1470,70126147096801536703266948),(1471,11363649242107258052628),(1475,19948751844240868136501252),(1478,139104194724045),(1483,14905446627756126642217),(1485,125908511531156),(1488,136903627546777),(1491,118761685704851),(1492,11363649242107862130708),(1504,7932928714643804045465),(1507,93695551328666361425813529),(1513,972895730300870809),(1514,2150190453584401461496005454520324),(1519,11363649245956354228265),(1521,107598235323386772274356229),(1525,84628054391816724358004743),(1540,15973408927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ec10c83db0015 0x11b416480ac8017 0x66e26a889c815b 0x4fc0a2803714e9) (w 0x741d6419d95b6 0x51424c8493006e 0x18b425b419f827e 0x28e16880a28347)) (q (w 0x137c2008b47023d 0x219208fc3e50f8e 0x16b459841a78006 0x860108bd4835f) (w 0x1c220d8c5950c7d 0x6161688703030a 0x4ea0dac1cb1069 0x20c0c641b78376))) (q (q (w 0x3ae07584a08377 0x50a047c061011d 0x50e08589c507d6 0x6fe290851b0019) (w 0x3820e0c5490dcd 0x7ac0e040e188fe 0x124c1dc805c8383 0xf34075405d892a)) (q (w 0x70e28d849e81d7 0xe120e3c5ad13bd 0x2dc1d941dd886a 0x178433241df805e) (w 0x17642d8861083cb 0x7ce08e84ba83e3 0x7d620d84230a59 0x7de15b83df0019)))) (q (q (q (w 0x3920a9c0e302a5 0x2ca45ab803106fa 0x21c452389df0666 0x277c2dd833c8063) (w 0x12ea018c031148e 0xc5c18d862f02ca 0x291c4ef86550062 0x71c23d84d910e2)) (q (w 0x21c40d388711492 0x39626e8b0e8063 0x53a0b2c2af0031 0xc6438803115b2) (w 0x592004c00901ed 0xd44308860f051e 0x69e518824282cb 0x2e20e3c46715d5))) (q (q (w 0x176400240b985ce 0x7ee26f8aee800b 0x81e26c847b096d 0x2bc2104c1f70979) (w 0x4bc191421180da 0xf8c050412f85ca 0x2d41d940a180ce 0x81e1038b430fce)) (q (w 0x3a2004c00f0011 0x81c564400f8caa 0x3a623d84d9161a 0x275a035c06b10dd) (w 0x1dec34d80d1136a 0x3fa103c7771272 0x23a10bc351050a 0x314405408f88d2))))) (q (q (q (q (w 0x10c41c2421f8fda 0x2692113c4950926 0x19fc4564229890a 0x8fe34080148457) (w 0x20a2121c48113a9 0x158a0dec7d5037a 0x146c00441118222 0x91e23e84a1093a)) (q (w 0xc2a124c67f1185 0x11c408584c71426 0x71e2d781c6849f 0x10ba0f9c48303e5) (w 0x18c40d842518a4a 0x59610b81648363 0x702129c2d104e5 0xafc0d541c18b26))) (q (q (w 0x98e31c85e68357 0x13ea020c6390081 0x3344384267898e 0x99c18842698ff6) (w 0xf1c002426b85a2 0x9b608584ee800b 0x9c645d85051179 0x47608e81270029)) (q (w 0x2d92042c085011d 0x32c0a0408f81be 0x11dc39e405980b2 0x174436087830202) (w 0x28da080c7110e2a 0x196c32e82210096 0x4841c886790cee 0x48603681528097)))) (q (q (q (w 0x50602d81cb0d7d 0x25fa0a9c4c7054d 0x19da110c9770c3a 0x2372139c5351502) (w 0x1a0446e416782ce 0x59c56088c484ef 0x14d4150883284f3 0x1e0c3ec8b0108da)) (q (w 0xc2c477871500b6 0x42c46281cf0986 0x59c4fd88850426 0x190427487fb0dd2) (w 0x188c57d427d82ce 0x2a8a142c2350cee 0x42c261853507ba 0xfec23987d88513))) (q (q (w 0x804477856b00b6 0xa1411a83790bb6 0x9f42fc82891066 0x22140e7810b0426) (w 0x1fec46284c313f6 0x8d60b3864109d2 0x18dc085821304d5 0x188c2ed834684d7)) (q (w 0x2314139827d83de 0x9f433b427382ce 0x63c08288330722 0x9ac44281cf04e6) (w 0x1fec11a887104d2 0x164c466864109d2 0x236413c88d30c6e 0x21740b388c51136)))))) (q (q (q (q (q (w 0xefc0c242738b1e 0x8f400e822684fb 0x23b434e874f0b3a 0xbc438187090e16) (w 0xb44132821312ee 0x28240b3422788e2 0x236444d826b0ff6 0x59c0f588cd0b5a)) (q (w 0x9ac504826884d7 0x59c0f588cd0b5a 0x33a135c87110ba 0xbb4178823b01a6) (w 0x1c44389896b0d3a 0x84c139889b11b2 0x21c4168826510ba 0x9ac23888c50986))) (q (q (w 0x23641af8148819f 0x1a745cb823a850b 0x1a3c14289c50e12 0xa1644d88d901a6) (w 0x8f4113801d04a5 0x1c0c384898f0d3a 0x1684142897705e2 0x21741098273019e)) (q (w 0x130c43882d104ca 0x33e1358471118a 0x1674061850b044d 0x130c109826b019e) (w 0x21c4139885d118a 0x33e13c88d28187 0x16cc11a40c38186 0x33c42e80c302ce)))) (q (q (q (w 0x10642ce8692844f 0x239c08688ed17c6 0x84c23886bd0d76 0x1e8c2f742358a92) (w 0xc2c2bb86930532 0x18ec476898f0b3a 0x23d211ec5490426 0x106404a84930a7e)) (q (w 0x8f43a3878114fe 0x42c298823500b2 0x11c40ad83d90016 0x56e2a482130986) (w 0x79c2ac8a690475 0x1a3c14c879b0dea 0x1e3c02c830b0d26 0x1b943c08717021a))) (q (q (w 0x1d5c16c82d70d76 0x89434a875b0eaa 0x23342a4815b1602 0x2364085800b044e) (w 0x231426184711136 0x33c109863b04e6 0x10dc3fd400b90ba 0x2e0b380c30016)) (q (w 0x2c44281e10061 0x2ea4466405982ce 0x1af4469896b0b8a 0x4fc30a863707ae) (w 0x2314261818f0136 0x30e2f881a68137 0x8b2067c65b0ced 0x792023c583008e))))) (q (q (q (q (w 0xc9c17180190592 0x6ac1dc87d9008e 0x119c42e81eb0442 0x158c02380b0821b) (w 0x43446685d9078e 0x17e4067841708ce 0xe4459680c31812 0x41441980b18b72)) (q (w 0x9a40e7809b01f2 0x231426184710ff6 0xba4005888504e6 0x26e0b3885d00b2) (w 0x221404d83330745 0x111a04dc1670016 0xa1c34c83c90a06 0x7942f080f90256))) (q (q (w 0x105c0e780b108ce 0x33c3fd8269165a 0x20cc025839103de 0x11c42dc809b0a6a) (w 0x221413988c50986 0x16417481670016 0x12e0b386b30017 0x42c47a81a10bc5)) (q (w 0x33426184710c76 0x226c46c86b7039e 0x12c0058167118a 0x12c5a580308097) (w 0x2372005c1670016 0xc6462868109ce 0x22ac0058ba11171 0xc646282770062)))) (q (q (q (w 0x218c0a7867f0015 0x243c433848910ca 0x16e4320863d09ba 0xf9c03881d68097) (w 0x26e2338ad280b3 0x18a45be80271365 0x2a604180a8804f 0xbba025c04b00d5)) (q (w 0x1ae16883611242 0x2c45540b181a2 0x9f40e040c39172 0x8c2086c2d11752) (w 0x5c44ac412b8552 0xf8c200414f8cb6 0x168c1f2802882b7 0x59e0ed890c8053))) (q (q (w 0x12fa018c0310ff5 0xc456417183ee 0x68633f887a831f 0x12a0d3c2e90679) (w 0x137432441d79742 0x786309804a83b7 0xa9a0f3c9fb0095 0x261c02542258a7a)) (q (w 0x11ec26c849c844f 0x8ee5b9804a846b 0x202a0e1c47d0385 0xe4c0d4423d8a46) (w 0x4f40dd40918122 0x3740b4809102d6 0x4400683b48123 0x138c26e889e81bb))))))) (q (q (q (q (q (q (w 0x146428f8ae482d3 0x30e33f80c28353 0x6ee09f83eb16a5 0x42c1b180a3073e) (w 0x131c000800b019a 0x94e19b804a8147 0x4b6241812d0971 0x43a132c3df17a5)) (q (w 0x12a087c4e50796 0x2d9c33a40f381e6 0x7c1be42698bf2 0x214200fc6550cea) (w 0x2bd442d800315b2 0x12a135c85313fe 0xe44067427385c2 0x9e61b7804a84ef))) (q (q (w 0x12a0ffc1ff0095 0xbf4025427d8672 0xa1e196804a850b 0x3da144c2ff0095) (w 0xcd402540f785d2 0x7e60fc804a851b 0xdda147c32b0095 0x804025429185d2)) (q (w 0xa5e17483448403 0x81214cc2e9067d 0xdcc025420585d2 0x4f609e804a8537) (w 0x12a14eca2f0095 0x904025421b8436 0x97612e804a8483 0x12a0c4c1890095)))) (q (q (q (w 0x9ec025429f9532 0xa86483804a84f7 0x12a0acc1590095 0xba44a142a396ba) (w 0xa9e1748b7c854b 0x12a154c64b0095 0xfcc02542ab8612 0x3d607a804a855f)) (q (w 0x12a158c2e90a95 0x5ac02542b78822 0x986174826082d7 0x12a101c2030095) (w 0x1424025405f80be 0x6be17481ae8577 0x12a031c2e900c5 0x2bec02540e181c2))) (q (q (w 0x91e174824685a7 0x9a004c2e90011 0xc4025402785d2 0x12e048804a8063) (w 0x7a048c2e9021d 0x265414a401f85d2 0x148c44f410f877e 0x60c18e867a852b)) (q (w 0x12f459185fd0b56 0xf9425b86290c4a 0x11ec26b8a5c8307 0xb6633f88dc85af) (w 0x2c3403142db8006 0x287c4ee80fe85bb 0x12e40b883f907ee 0x19cc47b865b0cba))))) (q (q (q (q (w 0x400540ff8cf2 0x12f40a582848017 0x15cc56e41718346 0x25c409f41a387ae) (w 0x25ac49c8136850b 0xc440cb89c8826f 0x16bc2b142df85a2 0x1072170c3c70bb2)) (q (w 0x22e206bc0e301ae 0x8f61b18361047a 0xb9e2d781130815 0xba645b897b11e5) (w 0x85e4f282170c15 0x1dfa045c0e70115 0xbae3ff821109ca 0x242176c43b0a59))) (q (q (w 0x118c06e40918b5e 0xbac3ff847d0876 0x115c06e40918122 0x16dc4a08407087a) (w 0x11f431484e50796 0x24417587ff0422 0x37422c86728123 0xbac04882a30876)) (q (w 0x2463ff862508fa 0x102c20080650765 0x101c03a81ae8547 0x1ffc1d98899076e) (w 0x24407583cb053a 0x28520d7c5af09ca 0x92446e42eb8b5e 0x4428c82eb05e7)))) (q (q (q (w 0x118c029843b035e 0x24407585af0546 0x6be1e587ff09ca 0x10ec0088519075d) (w 0x1ffc07582a308c6 0x13942d7809100a6 0x9820d7c1af0796 0xedc203852d00ea)) (q (w 0x10ec0d783b3084a 0x14c07585af0546 0x1394048829d0116 0x442029c3cb0ffe) (w 0xe629680390bae 0x50a045c6030ce5 0x205444181c506ce 0x191c19187f911ba))) (q (q (w 0x6540f1824d048a 0x22e02a80530116 0x22c26588f30ff1 0x190445b408b80a6) (w 0x22c47988c28123 0x12f41d785af0122 0x3dc03b8063016e 0x146427e8b33004a)) (q (w 0x11b4231803908fa 0xf2c20384010876 0xe2045c5af00a6 0x16bc1e5893b022a) (w 0x77c58540919076 0x2de23e84fd1666 0xfbc06c80050a5a 0x1a040c7808b03ea)))))) (q (q (q (q (q (w 0x940138b3281d7 0x283a012c3cb00de 0x16bc012802780c6 0x18e07580531736) (w 0x1be5cd80b5141d 0xbc2b5860313ed 0x102c176806f084a 0x3ac5cd809100c6)) (q (w 0xbca017c5af0796 0x18e017809111e6 0x1620d800507dd 0x22c037c1f507dd) (w 0x2dc01c409180c6 0x142d7809107c2 0x22dc00180630116 0x1ba002c063005e))) (q (q (w 0xf2c00280d9057a 0x1656880630116 0x13431482e10a59 0x1400482471666) (w 0x3da002c0530796 0x1294314847f0182 0x14c1e58005093a 0x2d6400840058b5e)) (q (w 0xa9c1da82e100ce 0x3c4047862908fa 0x142d783cb093a 0xed423180a08013) (w 0xf2c23f80dd054e 0x118c0ad402f8b5e 0x1a0444c404d8022 0x1dc1268ae300c7)))) (q (q (q (w 0x101c20089b308da 0x37c1d983b7002a 0x134029802f1666 0x1400485210a36) (w 0xb9a017c3cb0b5e 0x2428d802f004a 0x162d783cb000a 0x37402682030841)) (q (w 0x253459981c30c52 0x1407085af01e6 0xe424e40098796 0x16bc20e8421076a) (w 0x241e5800501c2 0x13423380488013 0x80c31482a0804b 0xf2c0128008805f))) (q (q (w 0x162d78005005e 0x45432083af05e5 0x161e585af000a 0x135c004c18f0741) (w 0x142012c0050d02 0xb6c461402f809e 0x138c01284d7116e 0xc45b4005800a)) (q (w 0x8dc5ea82f0804b 0x12610082888073 0x344597861f00b9 0x13e134821a809b) (w 0x14624c842b033d 0x17744b78269015d 0x34c087405388ce 0x131c063826c80bb))))) (q (q (q (q (w 0x19e005851508e2 0x227a037c1851389 0xba43f680cd15a2 0x54455240778c7a) (w 0x19bc08b8657058a 0x464308408b92de 0x1bac34d85cf0072 0x11240ce8751070e)) (q (w 0x22c281851d154a 0x5140da87d308da 0x25bc260888b1166 0x1dc2bf88b10b26) (w 0x202c2dc864102d2 0x73c1ab835f06c2 0x22b431e82e90fda 0x164c03b816902da))) (q (q (w 0x1904260857f1162 0x8f444f40398b72 0x25ac49c808100ba 0xe406480990d7a) (w 0xd5c5ba88af0b26 0x22b40e7857f1162 0x16e432084c10fda 0xe6a01cc63d05d2)) (q (w 0xbd4384878514aa 0x2dac01c857f1162 0x1761198b75115e 0x1740668295043d) (w 0x249431e82e90fda 0x1bc2f5887880bb 0x148c15288af16d6 0x324066821f113e)))) (q (q (q (w 0x8cc3f6857f1162 0x17401c863d05d2 0xc9c1dc804680df 0x6440582e3162e) (w 0x3b44f281a7015e 0x3e40b284750c86 0x1f4c0b4813f08da 0x1c2c02d86c10e9e)) (q (w 0x73c2bf82f5011a 0x190426087ed115a 0x18f417482330b72 0x11e037805d0072) (w 0x17b417786150aed 0x8dc3a886090d36 0x12641fd878d0472 0x151c44f81371452))) (q (q (w 0x159428183b90936 0x2dac2eb80a50ad6 0xe4037804703c6 0x15fc45886410982) (w 0x1fb411988ad039e 0xe62dc863d05d2 0xba43f682bb03c1 0xe601c88ad0c7a)) (q (w 0x3a023cb4904d5 0x1494573405b8352 0xd5c49283611016 0xe413585bb044e) (w 0x158c1e3834880bb 0x188c32b803f0a1a 0x2d2201fc5d70b76 0x10ec1c481f10496)))))))) (q (q (q (q (q (q (q (w 0x5c0ee406f887e 0x1d3c0a2818b162e 0x1af408380fd0d72 0x23a409b80b30e16) (w 0x31c26881cf044e 0x18f417487ed115a 0x2a9203bc551113e 0x1dc40580d50a3a)) (q (w 0xfc297850300de 0x9ac49988790b76 0xfe02e805b0072 0x1c2c35e874f0339) (w 0x89c06688e9026e 0x149428e8aa50892 0x21e42dd81cf1166 0x134401c826b1266))) (q (q (w 0xba43f6805b113e 0x22bc02e88ad0c7a 0xe9a037c503007e 0x2e1c04e807b0292) (w 0x5140c58adb0d1e 0x41c07e86b90e9e 0x2cc385871f0d7a 0x31c11388e9026e)) (q (w 0x22cc281806f1016 0x21e42dd81cf1116 0x134401c826b1266 0x22b431e82e90fda) (w 0x227c01f88af00ba 0xa1201cc00f00b6 0x44c201403f819a 0x17612d826a80b7)))) (q (q (q (w 0x5aa037c8e70a6d 0x1de05582ab15f2 0x9aa020c2130081 0xa3c12e407b84ae) (w 0x68c2bb40818252 0xe04186861d159a 0x1c441098635031e 0x40c3f7892d0f1a)) (q (w 0x1c4410989a90006 0x2362ee88c08117 0x18e453e857f1161 0x6e43f7408f8606) (w 0x230a048c9b91052 0x1f340de40998012 0x1f2c0e787d48143 0x72c0e887ee814b))) (q (q (w 0x28b40f0808c8157 0xc3af40b38cda 0x2ba40a384ba816b 0x136c00a8a0700c6) (w 0x2d41da83b30762 0xc3ae40b58eba 0x127429180f6816f 0x78413540c18942)) (q (w 0x13642d685bb0182 0x2d43b4806313be 0x1d741d88015076a 0x9aa031c0b70ebe) (w 0x8fc44c40b58b7a 0x1074212818115b2 0x18e031875d0842 0xe2047c63b011d))))) (q (q (q (q (w 0x137c13240b78006 0x29605580a48183 0x212055c63511f9 0x18d44fe408583aa) (w 0x34e1e782e68193 0x16206ac63b049d 0xcec135405989be 0x9aa06ec64901b3)) (q (w 0xb1c13540df8b76 0x3b62d8826a81d7 0x9aa078c33104d5 0xb0c13540f38596) (w 0x1ce039826a81ef 0x9aa03ac07504d5 0xcbc13540fd83f2 0x43e10e826a820f))) (q (q (w 0x9aa088c1fd04d5 0x94c1354115851a 0x46612c826a822f 0x8ba09fc25504d5) (w 0x8cc11641438466 0x5261198204828f 0xa5a0a8c2330599 0x8cc0d3415b8466)) (q (w 0x5b6119829882d3 0x1094460867f00c5 0x2f02031c41d0842 0x292c37f4181820e) (w 0x27446b80170582 0x2c416885a1028a 0x9bc46887110d7a 0x2c9c09b888306f2)))) (q (q (q (w 0x19545378a490502 0x31c268889704f6 0x125a04ec8310a1e 0x7400b891f0c3e) (w 0x3dc00c40178036 0x25ec104401b81d6 0x76211841b094e 0x2c603a80b50811)) (q (w 0xe82063ca251181 0x38400a40f789aa 0x6fc59040e18552 0x3de32f80f6830b) (w 0x614512851b029d 0x24ec462414f85ae 0xb5c0a788c101ee 0x134c26688a1115a))) (q (q (w 0xb5c46040f78982 0x39c4a68009029e 0x1e2438b80c881cf 0x53e45e82710426) (w 0x3dc3f784c101cd 0xc841c7814681cf 0x18c3e382e5025e 0x554036807500ca)) (q (w 0x5bc05c40658252 0x2e400d86108173 0x110408e80630906 0xf9c20580d70792) (w 0x2d403a843908ce 0x2ddc0fb81f28173 0x2c2097c11d00c6 0x632089c1f70226)))))) (q (q (q (q (q (w 0x2840b980ab017a 0x3cc00d81150296 0xcc09f807b0566 0x27da03dc0f9005a) (w 0x122c03740a18c0e 0x268445d803b0e22 0x4540f181110156 0x102c0508119027e)) (q (w 0x22f443d838100f6 0xf9407c81291052 0x12045128b771206 0x228410a812f0226) (w 0x133c05c80b500ea 0x130407b87ef01ce 0x2c423188c080df 0x1bc09383e716ee))) (q (q (w 0x3dc3f784c10172 0x5c2037c0e7099e 0xcc43d8177029e 0x4a42d783b9005a) (w 0x100c00a821501f2 0x149c1f684bd0812 0x2a5423181f30422 0x7dc5e98a5d0306)) (q (w 0xde40be402d9182 0x84c4fb86770bda 0x4a445e887b0b2a 0x196c1eb83e501f2) (w 0x290a019ca2516ee 0xc2c064837903fe 0x84c56687930e2e 0xec45e83d70a92)))) (q (q (q (w 0xa402d80351176 0x1b41e4808901a6 0x49c08e887b01ae 0x119c01980f90252) (w 0x18044a380308053 0x5b4205867d027a 0x17e400a81550792 0x12e407f84830422)) (q (w 0x35c01484670c7a 0x5618187ef07ce 0x21ec01ac1250741 0xb401484bd002a) (w 0x1fbc260806f0066 0x5607384cf01ee 0xa605c80290979 0xf9c1f280350285))) (q (q (w 0x2302014c0b90052 0xd648180c10902 0x23040fb84630161 0x17e433d402d805a) (w 0xf9409482310256 0x28945bb865b168e 0x54014802d0902 0x1fbc26080e7099e)) (q (w 0x246443d401581ee 0x48424180628053 0x16e58788c2805b 0x240c09981230059) (w 0x9f2016c8291312 0x164c1c0864504c6 0xa4037c57f117a 0x21ea03dc47b1142))))) (q (q (q (q (w 0x1be03781550666 0x21ec1c0826303ad 0x15fc45e85930252 0x38c0c288a100de) (w 0x1b603d8a5d00da 0x98c02a827d02a9 0x1be2c983810f16 0x1bc43d833300c9)) (q (w 0x1f544c082bf1142 0xf9c02c895901ae 0x2ddc25d88c107ae 0x1ec52e806d023a) (w 0x15fc45e805b1176 0x24ba016c02d1186 0x2b64461405981b2 0x1960bf88c280b7))) (q (q (w 0x2ddc1044015802a 0x1be58788ba80db 0x36c08e83e715fd 0x2a54003849f161a) (w 0x24260847b0742 0x19f4461400980ca 0x2e32044c57f00f7 0x22446285a30be2)) (q (w 0x133c01981831182 0x24260857f1186 0x43417088ba8113 0x9ec46240a181a2) (w 0xd431480a10cfa 0x177402740359206 0x13e32a8a7708ce 0x22c4b5849100fa)))) (q (q (q (w 0xd4414867d118a 0xce01988bd0b2a 0x19f4462824114ed 0x21ec094806d051e) (w 0xf5c0b38b7e806b 0x8440b184031176 0x17b40fd86290906 0x29dc335801f087e)) (q (w 0x177440680d1117a 0x1954094806d08ce 0x231445e85950c62 0xcc43d80350cfa) (w 0x5440684c1099e 0x7e04480091142 0x2c3c45d810d0051 0x54260880d01a2))) (q (q (w 0x22445e80091142 0x230c11d801f1186 0x256200fc4c1003e 0x120c108806d0136) (w 0x133c481812317a6 0x7c26080dd1186 0xa600f80b50912 0x231433e80591185)) (q (w 0x228459488ad0006 0x20a400f84c10052 0x230c06f8a148053 0xd623580a68067) (w 0x18e402cc57f1179 0x23b4055830f1186 0x12441c082d10e06 0x1f607c812910f6))))))) (q (q (q (q (q (q (w 0x29a044c0df01b9 0x46420580970886 0x11a420d80b501e6 0x1d4036815703b2) (w 0x64c00f84c10117 0x203401488a100fa 0x159a04dc009002a 0xacc33e88c5016a)) (q (w 0x21ec1c0806b00da 0x1f404d8997020e 0x6cc00f84c101a2 0x228400a880d0052) (w 0x3cc02e406b8012 0x4740ac80fd03b2 0x130403a80b50116 0x4540148193002a))) (q (q (w 0xe8a014c06b003e 0xa426788c3132e 0x100a004c01f0012 0x24ec1e2849d05da) (w 0xb5c23d8a251182 0xf942a78228803f 0x1400382731526 0xf9c157895901ea)) (q (w 0xb5c23d82a1003e 0xf141fa80c6803f 0x11457f402985ae 0x2982022c0e107ce) (w 0x24ec003806d05ba 0x7c014804480bb 0xa64ef807a803f 0xa601485b900f5)))) (q (q (q (w 0x7c16b847b00b9 0x7c01488c4803f 0x5600480150982 0x5445684cd00c9) (w 0x19200ac0090fde 0x1fbc00a88a109a6 0xb8c00d40098012 0x5608381810232)) (q (w 0x6e1e385af16f1 0xb8c192810f0031 0x26200cc25f041a 0x2f54105401f9632) (w 0x141c3308b3f05aa 0x1d3c1cd84930ba6 0x1c24385898f0f0a 0xbd41dd83bf0e06))) (q (q (w 0x15242c981eb12fe 0xa600584710c6e 0x4241ed875317d5 0x1c00740458c6e) (w 0x19f453588c4800f 0xfc41fd84b680bb 0x1204524807f02ca 0x1965ba8a951182)) (q (w 0xe8403283c700fd 0x63c02e803b0b1e 0x64201dc67d118a 0x2b7c14d88a10696) (w 0x195400188c10166 0x21ea02ec139152a 0x27dc0f785ed0082 0xa7c004863100ba))))) (q (q (q (q (w 0x21ec31a805c8083 0x22f42f8805f13ee 0x62443d40418082 0x20a40dc80410206) (w 0x153a020c8c504f6 0x292402ec351156e 0x2c9c15b87c30486 0x1fbc040804f1182)) (q (w 0x195413d829f0082 0x106462818f152a 0x2f7c410802116fd 0x22fc44788bb04e2) (w 0x1ec447387b90d36 0x22f40d887af131e 0x2282010c3610012 0x84491804d0a32))) (q (q (w 0x21ec0f785c904de 0x1c5c34d89390b42 0x22f40d887b90f62 0x292459385ed06f2) (w 0x8632a800913ee 0x1a6c49c804d1175 0x5343dc87b103d6 0x34400486310362)) (q (w 0x230456f88a10b82 0x58202fca950042 0x21ec45d8b6312be 0x25bc09282fb06ae) (w 0x84460805f101a 0x2a5432a80090082 0x14740074021918a 0x10402988c08083)))) (q (q (q (w 0x231454a8655101a 0x1e54a800680bf 0x140c121808d0cd5 0x2cbc06882cf026e) (w 0x19542a7805f06c2 0x1a6c00388a1152a 0x18c431f87b10f72 0x23140c78a6b117a)) (q (w 0x17e4057405f8012 0x1340768217101a 0x24e402f85d716ea 0x18fc3dc87b10d36) (w 0x29ac45e86310012 0x231400388a10042 0x1f0c02e862e800f 0x12045248189056e))) (q (q (w 0x1c13d804f1182 0x63c32a8a9514d6 0x1a0401d867d118a 0x440098062800f) (w 0x41c0ba400d801a 0x4e067800c8023 0x2a5402080530019 0x2ddc00640218caa)) (q (w 0xee26f80c10246 0x1fba026c103036d 0xab40a3401f803e 0x18b4017867b064e) (w 0x12613c8048805f 0x4a40fd802f0979 0x23145ab880c805f 0x5ea029c36306c2)))))) (q (q (q (q (q (w 0x4d423280930152 0x3c4321405d83aa 0x196281800e80bf 0x4c4282406b85b2) (w 0x187c110407b83d6 0x1f62c981eb0382 0x1aa03fc4e1161d 0x3a4450406b95b2)) (q (w 0xeaa040c06b0a06 0x2e9c031408b8c72 0x1740068ad5010a 0x1762dc813516ee) (w 0x1b0404889c10815 0x1c2c02e85b908da 0xbd443d83b90faa 0x164c086807b0356))) (q (q (w 0x23141b1806f03d6 0xac42bf88bd0012 0x76a02ec4dd0fde 0x24e06f808d81e2) (w 0x75404180730159 0x13740f2806c80e7 0x1cc05281bb01f2 0x166c075809310f6)) (q (w 0x1fbc158800906c6 0x23443d406d81be 0x37c03688290116 0x22f400488c500ba) (w 0x20403287ef0afe 0x1384016405d80d6 0xb42708088805b 0x2312016c06b00ba)))) (q (q (q (w 0x2c34013405d801e 0x228423d84d91592 0x203428a805c804f 0x140c013805d8a06) (w 0x1ba013c02d00d6 0x15fc45e84e100f6 0x2ec01983b900a6 0x17445082351592)) (q (w 0x1ac281802d004e 0x9c03588c2804f 0x2a54077800e804f 0xb633f88dd001f) (w 0x1c2c35c809d0315 0x3141b08491009a 0x1df2019c1cf0276 0x9bc15c86cb0e0e))) (q (q (w 0x6640f783a7030e 0x51401b83610236 0x1d2c0c5404d818a 0x151422f809f00a2) (w 0x20c407d8b87009a 0x5c019888314de 0x1af409d8145006e 0x22a410381370e3e)) (q (w 0x31433f88dd001e 0x225c46a802706c2 0x8446e4017839e 0x5c40a80218cfe) (w 0x66a00bc8c30ff2 0x1fe400b8037805a 0xb8c12f40179186 0x16bc5ba84750522))))) (q (q (q (q (w 0x65c4b1404d88da 0x1c2c35c818702be 0x1a3c02688cb16fe 0x220c537883101f6) (w 0xcc07c87d700ae 0x29cc09d81cd028a 0x22a409b871f0d7a 0x19fc0ad88dd001e)) (q (w 0x225c46a802706c2 0x31446181c5002e 0x1fe401b87f9102a 0x5e46180211186) (w 0xe444818625005d 0x21c01a402189be 0x4400c81d901d6 0xb02008c129020e))) (q (q (w 0x1bc437e868900f2 0x8641d382750d62 0xb7c1c0815f02ba 0xb4446b863906c2) (w 0x119c56988988033 0x137c099803b025a 0x62a017c075016a 0x1ae438f81870032)) (q (w 0x1c0c385896b11da 0xb445480d10922 0xd8446a8897004e 0x1e7a00cc8150392) (w 0x745bb80970022 0x644418129002a 0x2d403a802f1062 0x230c468801709be)))) (q (q (q (w 0x4b4108801a8023 0x283441889030076 0x43438188cb11da 0x18e445480d10922) (w 0x137c40a8213005a 0xa2c0a84015802e 0x13e45ba81c700e2 0xad44e840198036)) (q (w 0x5743cb820f0d5e 0x62c13f85d502be 0x1e1435c839b030e 0x1c2438583bf0d3a) (w 0x7ac2c98b7f00f6 0x177413480191196 0x235444b865f0caa 0xb64068842906c2))) (q (q (w 0x2ad43cf802d1152 0x8400e8b771062 0x4400a88830252 0x205401388d10392) (w 0x46461801709be 0x28943148ab5023d 0x168c1f288db0526 0x4600b84df0022)) (q (w 0x140459b82510f3d 0x48c29c82d9152a 0x7a44b7401583a6 0x2a5411180410f3e) (w 0x5a00cc67f11ba 0x4400c8011002a 0x29ac16c40119186 0x2b6400840159186))))))))) (q (q (q (q (q (q (w 0x230c16c80250023 0x5c00880b6802f 0x6e17487ec8033 0x8ac00ec0391171) (w 0x26da010c0170022 0x22aa012c01701be 0x5c0088025016e 0x9e5688016804b)) (q (w 0x197c01389af1141 0x6840054025804a 0x17c01080250146 0x692012c01701be) (w 0x4e4012801702d2 0x5240348404805b 0x13e41e382c907de 0x9dc00681c7010a))) (q (q (w 0x15fc0088391165a 0x5c2dc802d004a 0x9a40a8402f88da 0xb842ec82830c46) (w 0x9401781c709f2 0xe44596800d08ce 0x30a017c02d04ee 0x6600880270032)) (q (w 0x6600c80271141 0xa0c0a4802b088d 0x71c27c83c7083e 0xa445d85d9005e) (w 0x119c45e88bf111e 0xe4413b8b2d001a 0x122401680250afe 0x19fc1b180cd0002)))) (q (q (q (w 0x5c00c80210016 0xfc01186bc8003 0x244414810502a6 0xd8c0668139111e) (w 0xa2011c00b0cfe 0x1f411283a9105e 0x164022802303d6 0x3341b1867f0002)) (q (w 0x8400c800b08e2 0x5c0bf8017004a 0x2c35388f28003 0x4008801b0032) (w 0x32000c007002e 0x18ac024401189f2 0x1da00bc00105a6 0x237200cc00103aa))) (q (q (w 0x433f801b8576 0x400d4021800e 0x7b402180128037 0x4e00082e105a6) (w 0x400282bb1155 0x2c072801c8047 0x2b82010c0210046 0x4009816b0c46)) (q (w 0x8633f80208027 0x18a005c00b0039 0x22a200ec06100d2 0x41004023800e) (w 0x9e00089aa804b 0x9ea014c00103cd 0x40f0402b8002 0xbe00082b6805b))))) (q (q (q (q (w 0xa1a018c0010061 0x402540338002 0xde0008116806b 0x230a000c001009d) (w 0x1fc4614039800e 0x1fbc010801f000e 0x244563401f8042 0xee00481391052)) (q (w 0xfe010800700b5 0x4201bc037008d 0x4c59680cf004a 0x16b41bc83811052) (w 0xee454187d48023 0xec247817900aa 0x1dcc0098511100e 0x2545808017035a))) (q (q (w 0x1e0c05d80cb017e 0xf641ed89390d82 0x1c4438a826707ae 0x84c008830b01aa) (w 0x1544033880d006e 0x16b445f80090aba 0x42c2bf88bd0c72 0x1401088a108e2)) (q (w 0x230c01f800b115a 0x8400288a1000e 0x1c00d4005803e 0x84002887a8013) (w 0x22b4033880c800b 0x4e0198afc8023 0x2600382490011 0x1600480130009)))) (q (q (q (w 0x260188007001d 0x4006802f0485 0x23742b6854f152a 0x23740158005116e) (w 0x1c46e8003000e 0x2342000c0390cfe 0x60038001002a 0x2b440044003806e)) (q (w 0x1fac01383a28013 0x19fc004400d8046 0x23ca004c039001a 0x26004863d1226) (w 0x36236801d0031 0x3e00182bf0281 0x4e00180050059 0x240098ad105b5))) (q (q (w 0x2b444614009800e 0x26ba003c0070012 0x2b644508023016e 0x32003c0070046) (w 0xf640804009806a 0x131c2c9803d178e 0x2006c003000e 0x1aac005401395b2)) (q (w 0x1400380010026 0x4c356800a800b 0x1c00088f309d2 0x20a41c0800c802b) (w 0x22006c8bf0122 0x3c3ea800d03aa 0x2c33f88ad0216 0x164c009808f0982)))))) (q (q (w 0x16e4014855d000a 0x84c00088f309d2 0xe0038003002a 0xc00380130021) (w 0x4c00580150cfe 0x15fc35280070002 0x1c00080130016 0x2c2dc80290342)) (w 0x380010026 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h58 h64 h81 h100 h111 h112 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3943,(R u1 Z3 1),(R u1 Z3 1)⟩,Z927,(R u100 Z1865 100),(R u120 Z2886 120)⟩,⟨⟨(R Z272 u5 5),Z4059,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1102,(R u121 Z2102 121),(R u64 (R u32 Z3283 32) 64)⟩,⟨Z517,(R Z1340 u122 122),(R Z2325 u111 111),Z3559⟩,⟨Z684,(R u32 Z1559 32),Z2636,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3967,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u101 Z1894 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z377,(R Z4115 u112 112),Z377,Z377⟩,Z1154,(R Z2167 u122 122),Z3352⟩,⟨Z544,(R Z1390 u123 123),Z2373,Z3619⟩,⟨Z748,(R u64 (R u32 Z1621 32) 64),(R u120 Z2678 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1015 u28 28),(R u101 Z1937 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z466,(R Z4136 u112 112),Z466,Z466⟩,(R Z1205 u56 56),Z2223,Z3437⟩,⟨(R Z589 u28 28),(R Z1443 u96 96),(R u64 Z2441 64),Z3668⟩,⟨Z788,(R Z1734 u36 36),(R u37 (R u21 Z2710 21) 37),Z3871⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4036,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1048 21),(R (R Z2034 u36 36) u56 56),Z3166⟩,⟨Z495,(R u121 Z1271 121),Z2259,Z3505⟩,⟨Z622,(R u32 Z1512 32),Z2586,Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1797 100),(R u120 Z2795 120),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),(R u100 Z1869 100),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z291,Z4082,Z291,Z291⟩,(R u85 Z1106 85),Z2117,Z3321⟩,⟨Z521,Z1358,Z2336,Z3568⟩,⟨Z695,(R u127 Z1592 127),(R Z2644 u123 123),Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3972 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,Z1905,(R u121 Z2942 121)⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,(R u85 Z1166 85),Z2179,Z3388⟩,⟨Z548,Z1422,(R Z2377 u112 112),Z3637⟩,⟨(R Z774 u111 111),(R u37 (R u1 Z1666 1) 37),Z2682,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1024,Z1958,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,(R u120 Z1224 120),Z2229,Z3449⟩,⟨Z596,(R u21 Z1449 21),(R u57 Z2490 57),Z3708⟩,⟨(R u32 Z793 32),(R u100 Z1751 100),(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4042,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1062 85),(R u100 Z2050 100),Z3204⟩,⟨Z499,Z1288,(R u100 Z2269 100),Z3512⟩,⟨Z645,Z1532,(R Z2592 u122 122),Z3747⟩,⟨Z897,(R u100 Z1801 100),Z2799,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,Z944,(R u37 Z1876 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z334,(R Z4086 u112 112),Z334,Z334⟩,Z1129,Z2139,Z3326⟩,⟨Z530,(R Z1365 u28 28),Z2346,Z3574⟩,⟨Z723,(R u127 Z1598 127),Z2649,Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z988 u81 81),(R u37 Z1910 37),(R u57 Z3001 57)⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1171 85),Z2193,Z3410⟩,⟨Z555,Z1429,Z2383,Z3644⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1036,(R u37 Z1970 37),(R u57 Z3124 57)⟩,⟨⟨Z478,Z4151,Z478,Z478⟩,(R u57 Z1239 57),Z2236,Z3465⟩,⟨Z612,(R u85 Z1475 85),Z2541,Z3715⟩,⟨(R u32 Z797 32),Z1755,Z2770,Z3902⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4048,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1077 21),(R u57 Z2067 57),(R (R Z3210 u122 122) u128 128)⟩,⟨Z503,(R (R Z1312 u28 28) u58 58),(R u37 Z2284 37),Z3521⟩,⟨Z651,Z1544,Z2610,Z3756⟩,⟨Z903,(R u100 Z1845 100),(R u127 (R u120 Z2837 120) 127),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3961,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57)⟩,⟨⟨Z359,Z4098,Z359,Z359⟩,(R u21 Z1140 21),(R Z2143 u58 58),Z3337⟩,⟨Z539,Z1372,Z2361,Z3608⟩,⟨Z737,(R u64 (R u32 Z1610 32) 64),(R (R Z2672 u36 36) u56 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3985,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1005,(R u101 Z1932 101),(R u57 Z3014 57)⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,(R u32 Z1190 32),(R (R Z2219 u111 111) u123 123),Z3428⟩,⟨Z565,Z1436,Z2400,Z3661⟩,⟨(R u32 Z783 32),Z1712,(R u120 (R u100 Z2690 100) 120),Z3864⟩⟩,⟨⟨⟨Z155,Z4028,Z155,Z155⟩,Z1040,(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z488,Z4158,Z488,Z488⟩,(R u57 Z1251 57),Z2252,Z3493⟩,⟨Z617,(R u32 Z1501 32),(R Z2563 u58 58),Z3722⟩,⟨(R (R Z827 u96 96) u112 112),Z1782,(R u120 Z2791 120),Z3916⟩⟩,⟨⟨⟨Z258,Z4055,Z258,Z258⟩,(R u21 Z1081 21),(R u57 Z2083 57),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨Z512,(R Z1336 u122 122),(R u37 Z2291 37),Z3528⟩,⟨Z671,Z1553,Z2618,Z3763⟩,⟨Z923,(R u100 Z1852 100),(R u127 (R u120 Z2841 120) 127),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,Z929,(R u100 Z1866 100),(R u120 Z2888 120)⟩,⟨⟨Z287,Z4062,Z287,Z287⟩,(R u85 Z1103 85),(R u121 Z2106 121),Z3317⟩,⟨Z518,Z1341,Z2329,Z3563⟩,⟨Z689,(R u32 Z1561 32),Z2639,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3968,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨Z400,Z4116,Z400,Z400⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3353⟩,⟨Z545,(R Z1391 u123 123),Z2374,Z3620⟩,⟨Z749,(R u64 (R u32 Z1622 32) 64),(R u120 (R u100 Z2679 100) 120),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1017,(R u101 Z1938 101),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z469,(R Z4138 u112 112),Z469,Z469⟩,(R u120 Z1215 120),Z2224,Z3439⟩,⟨(R Z590 u28 28),(R Z1445 u96 96),(R u64 Z2454 64),Z3670⟩,⟨(R u32 Z789 32),(R Z1735 u36 36),(R u37 (R u21 Z2716 21) 37),Z3872⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R u21 Z1057 21),(R u120 (R u100 Z2043 100) 120),(R u64 Z3174 64)⟩,⟨Z496,(R u121 Z1274 121),(R u100 Z2263 100),Z3506⟩,⟨(R Z642 u5 5),(R u32 Z1513 32),(R Z2588 u122 122),Z3743⟩,⟨Z883,(R u100 Z1798 100),Z2796,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u100 Z1870 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,(R u85 Z1107 85),Z2132,Z3322⟩,⟨Z522,(R Z1362 u28 28),Z2340,Z3569⟩,⟨Z697,(R u127 Z1595 127),(R Z2645 u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u81 81),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,(R u85 Z1167 85),Z2188,Z3390⟩,⟨Z550,Z1423,(R Z2378 u112 112),Z3639⟩,⟨(R Z775 u111 111),(R u37 (R u1 Z1672 1) 37),(R u100 Z2683 100),Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1026,(R u37 Z1959 37),Z3105⟩,⟨⟨Z474,Z4145,Z474,Z474⟩,(R u120 Z1227 120),Z2230,Z3454⟩,⟨Z597,(R u21 Z1456 21),Z2511,Z3710⟩,⟨(R u32 Z794 32),(R u100 Z1752 100),(R u101 (R u85 Z2745 85) 101),Z3895⟩⟩,⟨⟨⟨Z181,Z4043,Z181,Z181⟩,(R u85 Z1066 85),(R u120 Z2053 120),(R (R Z3205 u122 122) u128 128)⟩,⟨Z500,Z1294,(R Z2272 u112 112),Z3515⟩,⟨Z647,Z1533,(R Z2593 u122 122),Z3749⟩,⟨Z898,Z1808,Z2804,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u37 Z1879 37),(R u57 Z2921 57)⟩,⟨⟨Z335,Z4087,Z335,Z335⟩,(R u21 Z1130 21),(R Z2140 u58 58),Z3327⟩,⟨Z531,(R Z1366 u28 28),Z2347,Z3577⟩,⟨Z724,(R u127 Z1599 127),Z2651,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u37 Z1911 37),(R u57 Z3002 57)⟩,⟨⟨Z429,Z4127,Z429,Z429⟩,Z1182,Z2194,Z3412⟩,⟨Z556,Z1430,Z2387,Z3645⟩,⟨(R u32 Z780 32),(R u101 (R u65 Z1698 65) 101),(R u100 Z2687 100),Z3861⟩⟩,⟨⟨⟨Z139,(R Z4025 u112 112),Z139,Z139⟩,Z1037,(R u37 Z1971 37),(R Z3129 u63 63)⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,(R u57 Z1242 57),Z2239,Z3467⟩,⟨Z613,(R u85 Z1481 85),Z2551,Z3716⟩,⟨Z804,Z1758,Z2771,Z3908⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4051,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1078 21),(R u57 Z2070 57),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨Z504,(R Z1313 u58 58),(R u37 Z2285 37),Z3522⟩,⟨Z654,Z1545,Z2613,Z3757⟩,⟨Z908,(R u100 Z1846 100),(R u120 Z2838 120),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3963,(R u1 Z38 1),(R u1 Z38 1)⟩,Z962,(R u101 Z1889 101),(R u57 Z2926 57)⟩,⟨⟨Z360,Z4099,Z360,Z360⟩,(R u21 Z1141 21),Z2154,Z3339⟩,⟨Z541,Z1373,Z2362,Z3613⟩,⟨Z741,(R u32 Z1614 32),(R u120 Z2674 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3995,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1011 u28 28),(R u101 Z1933 101),(R u57 Z3015 57)⟩,⟨⟨Z459,(R Z4133 u112 112),Z459,Z459⟩,(R u32 Z1193 32),(R Z2220 u123 123),Z3432⟩,⟨Z566,Z1440,(R Z2406 u63 63),Z3663⟩,⟨Z784,Z1729,(R u120 Z2691 120),Z3866⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,Z1041,(R u101 Z1996 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z489,Z4159,Z489,Z489⟩,Z1256,Z2253,Z3495⟩,⟨Z618,(R u32 Z1503 32),(R Z2565 u58 58),Z3724⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u120 Z2792 120),Z3918⟩⟩,⟨⟨⟨Z261,(R Z4056 u112 112),Z261,Z261⟩,(R u21 Z1082 21),(R u121 Z2093 121),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨Z513,(R Z1337 u122 122),Z2299,Z3543⟩,⟨Z677,(R u32 Z1554 32),Z2619,Z3764⟩,⟨Z924,(R u100 Z1855 100),(R u120 Z2842 120),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3945,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z930 u81 81),(R u100 Z1867 100),(R u120 Z2889 120)⟩,⟨⟨Z288,Z4063,Z288,Z288⟩,(R u85 Z1104 85),(R u121 Z2109 121),Z3318⟩,⟨Z519,Z1353,Z2330,Z3564⟩,⟨Z690,(R Z1579 u63 63),(R Z2641 u123 123),Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨Z401,Z4117,Z401,Z401⟩,(R u85 Z1157 85),(R Z2169 u122 122),Z3359⟩,⟨Z546,(R Z1392 u123 123),Z2375,Z3632⟩,⟨Z764,(R u64 (R u32 Z1626 32) 64),(R u120 Z2680 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4011,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1018,(R u101 Z1939 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z471,(R Z4139 u112 112),Z471,Z471⟩,(R u120 Z1218 120),Z2226,Z3445⟩,⟨(R Z591 u28 28),(R Z1446 u96 96),Z2457,Z3696⟩,⟨Z790,(R u100 Z1749 100),(R u37 (R u21 Z2719 21) 37),Z3874⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4040,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2047 120),Z3178⟩,⟨Z497,(R u121 Z1277 121),(R u100 Z2264 100),Z3508⟩,⟨(R Z643 u5 5),(R u32 Z1514 32),(R Z2589 u122 122),Z3745⟩,⟨Z894,(R u100 Z1799 100),Z2797,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3952 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R u37 Z1873 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4084,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),Z2135,Z3323⟩,⟨Z525,(R Z1363 u28 28),Z2341,Z3570⟩,⟨Z718,Z1596,(R Z2646 u123 123),Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z985 u81 81),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨⟨Z405,(R Z4124 u112 112),Z405,Z405⟩,(R u85 Z1168 85),Z2191,Z3399⟩,⟨Z551,Z1424,(R Z2379 u112 112),Z3641⟩,⟨(R Z776 u111 111),(R u37 (R u1 Z1677 1) 37),(R u120 Z2684 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1029,(R u37 Z1962 37),(R u57 Z3111 57)⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,(R Z1229 u96 96),Z2233,Z3456⟩,⟨Z603,(R u21 Z1461 21),(R u121 Z2516 121),Z3712⟩,⟨Z795,(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101),Z3897⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4044,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 (R u100 Z2056 100) 120),(R (R Z3206 u122 122) u128 128)⟩,⟨Z501,(R (R Z1310 u28 28) u58 58),Z2276,Z3517⟩,⟨Z648,Z1536,Z2594,Z3752⟩,⟨Z899,Z1809,Z2806,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3958,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z946,(R u37 Z1880 37),(R u57 Z2922 57)⟩,⟨⟨Z343,Z4089,Z343,Z343⟩,(R u21 Z1131 21),(R Z2141 u58 58),Z3328⟩,⟨Z532,Z1367,Z2348,Z3578⟩,⟨Z734,(R Z1600 u96 96),Z2656,Z3794⟩⟩,⟨⟨⟨Z87,Z3981,Z87,Z87⟩,Z990,(R u37 Z1912 37),(R u57 Z3003 57)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1187 32),Z2195,Z3424⟩,⟨Z557,Z1434,Z2389,Z3647⟩,⟨Z781,(R u101 (R u65 Z1703 65) 101),Z2688,Z3862⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,Z1038,(R u37 Z1972 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z480,Z4156,Z480,Z480⟩,(R u57 Z1245 57),Z2242,Z3488⟩,⟨Z615,Z1496,Z2557,Z3718⟩,⟨Z805,Z1763,(R Z2777 u56 56),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4052,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1079 21),(R u57 Z2074 57),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨Z505,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3524⟩,⟨(R Z669 u69 69),Z1546,Z2615,Z3758⟩,⟨Z920,(R u100 Z1848 100),(R u120 Z2839 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3964,(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,(R u101 Z1890 101),(R u57 Z2927 57)⟩,⟨⟨Z365,Z4100,Z365,Z365⟩,(R u21 Z1144 21),(R Z2164 u122 122),Z3341⟩,⟨Z542,Z1384,Z2365,Z3614⟩,⟨Z743,(R u64 (R u32 Z1615 32) 64),Z2675,Z3821⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1013 u28 28),(R u101 Z1934 101),Z3052⟩,⟨⟨Z462,(R Z4134 u112 112),Z462,Z462⟩,Z1194,(R (R Z2221 u111 111) u123 123),Z3433⟩,⟨Z567,(R Z1441 u96 96),(R u64 Z2438 64),Z3665⟩,⟨(R u32 Z785 32),Z1730,(R u120 (R u100 Z2692 100) 120),Z3868⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4032,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1044 21),Z2011,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,(R u121 Z1265 121),(R u100 Z2257 100),Z3496⟩,⟨Z619,Z1510,(R Z2566 u58 58),Z3733⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1788 u36 36),(R u120 Z2793 120),Z3919⟩⟩,⟨⟨⟨Z262,Z4057,Z262,Z262⟩,(R u21 Z1085 21),(R u121 Z2096 121),(R u64 (R u32 Z3277 32) 64)⟩,⟨Z515,(R Z1338 u122 122),(R u101 Z2310 101),Z3546⟩,⟨Z678,(R u32 Z1556 32),Z2623,Z3773⟩,⟨Z925,(R u100 Z1858 100),(R u127 Z2849 127),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z932 u81 81),(R u100 Z1868 100),(R u120 Z2895 120)⟩,⟨⟨Z289,Z4081,Z289,Z289⟩,(R u85 Z1105 85),Z2112,Z3319⟩,⟨Z520,Z1355,Z2335,Z3566⟩,⟨Z694,Z1591,(R Z2642 u123 123),Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3971,(R u65 Z64 65),(R u65 Z64 65)⟩,Z972,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,(R u85 Z1159 85),Z2170,Z3375⟩,⟨Z547,(R Z1393 u123 123),(R Z2376 u112 112),Z3635⟩,⟨(R Z773 u111 111),(R u32 (R Z1627 u28 28) 32),(R u100 Z2681 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1020,Z1957,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z472,Z4141,Z472,Z472⟩,(R u120 Z1221 120),Z2227,Z3446⟩,⟨Z594,Z1447,Z2488,Z3707⟩,⟨(R u32 Z791 32),(R u100 Z1750 100),(R u37 (R u21 Z2720 21) 37),Z3875⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4041 u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1060 85),(R u120 (R u100 Z2049 100) 120),(R Z3183 u58 58)⟩,⟨Z498,(R u121 Z1280 121),Z2265,Z3509⟩,⟨(R Z644 u5 5),Z1519,(R Z2591 u122 122),Z3746⟩,⟨Z896,(R u100 Z1800 100),Z2798,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,(R u37 Z1875 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z331,(R Z4085 u112 112),Z331,Z331⟩,(R u85 Z1111 85),(R Z2138 u58 58),Z3325⟩,⟨Z528,(R Z1364 u28 28),Z2342,Z3572⟩,⟨Z719,(R u127 Z1597 127),Z2647,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z986 u81 81),(R u37 Z1909 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),Z2192,Z3408⟩,⟨Z554,Z1428,(R Z2381 u112 112),Z3642⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R u120 (R u100 Z2685 100) 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1030,(R u37 Z1969 37),(R u57 Z3112 57)⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,Z1235,Z2235,Z3458⟩,⟨Z604,(R u21 Z1462 21),(R Z2537 u81 81),Z3713⟩,⟨(R u32 Z796 32),(R u100 Z1754 100),Z2753,Z3898⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4047,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1076,Z2064,(R (R Z3207 u122 122) u128 128)⟩,⟨Z502,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3519⟩,⟨Z650,Z1543,Z2604,Z3754⟩,⟨Z901,Z1817,(R (R Z2830 u56 56) u63 63),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3959,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,(R u37 Z1885 37),(R u57 Z2923 57)⟩,⟨⟨(R Z352 u69 69),Z4097,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),(R Z2142 u58 58),Z3331⟩,⟨Z533,Z1368,Z2353,Z3579⟩,⟨Z736,(R u32 Z1609 32),Z2662,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3983,(R u1 Z90 1),(R u1 Z90 1)⟩,Z992,(R u37 Z1913 37),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1188,(R (R Z2217 u111 111) u123 123),Z3425⟩,⟨Z564,Z1435,Z2395,Z3651⟩,⟨Z782,(R u101 (R u65 Z1704 65) 101),(R u100 Z2689 100),Z3863⟩⟩,⟨⟨⟨Z149,Z4027,Z149,Z149⟩,Z1039,(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨Z486,Z4157,Z486,Z486⟩,(R u57 Z1248 57),(R u100 Z2251 100),Z3489⟩,⟨Z616,Z1500,(R Z2562 u58 58),Z3721⟩,⟨Z814,Z1765,(R u120 Z2790 120),Z3915⟩⟩,⟨⟨⟨Z188,Z4054,Z188,Z188⟩,(R u21 Z1080 21),(R u57 Z2076 57),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨Z506,Z1325,(R u37 Z2290 37),Z3525⟩,⟨(R Z670 u69 69),(R Z1547 u96 96),Z2616,Z3759⟩,⟨Z922,(R u100 Z1849 100),(R u127 (R u120 Z2840 120) 127),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3965,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨⟨Z366,Z4114,Z366,Z366⟩,(R u21 Z1145 21),(R Z2166 u122 122),Z3351⟩,⟨Z543,(R Z1389 u123 123),Z2372,Z3615⟩,⟨Z747,(R u64 (R u32 Z1616 32) 64),(R u100 Z2676 100),Z3822⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3999 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1014 u28 28),(R u101 Z1936 101),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z463,(R Z4135 u112 112),Z463,Z463⟩,(R u32 Z1199 32),(R (R Z2222 u111 111) u123 123),Z3436⟩,⟨(R Z588 u28 28),(R Z1442 u96 96),Z2439,Z3666⟩,⟨(R u32 Z787 32),Z1732,(R u100 Z2693 100),Z3870⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4034,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1046 21),Z2020,Z3158⟩,⟨Z492,(R u121 Z1268 121),(R u100 Z2258 100),Z3500⟩,⟨Z621,(R u32 Z1511 32),(R Z2567 u58 58),Z3735⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1796 100),(R u120 Z2794 120),Z3920⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1086 21),(R u121 Z2100 121),(R u64 (R u32 Z3280 32) 64)⟩,⟨Z516,(R Z1339 u122 122),(R u101 Z2311 101),Z3547⟩,⟨Z681,(R u32 Z1558 32),Z2630,Z3774⟩,⟨Z926,(R u100 Z1862 100),(R u127 Z2850 127),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
