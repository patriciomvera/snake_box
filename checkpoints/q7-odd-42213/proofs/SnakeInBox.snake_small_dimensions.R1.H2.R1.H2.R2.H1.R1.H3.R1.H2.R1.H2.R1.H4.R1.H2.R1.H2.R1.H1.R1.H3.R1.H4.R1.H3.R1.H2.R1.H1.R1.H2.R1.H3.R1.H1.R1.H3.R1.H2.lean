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
private def s2752568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (lf 855771900802187414) (lf 4228341791) (lf 15638257893)) (node (node (lf 11342585993) (lf 98966515908636) (lf 11342585993) (lf 11342585993)) (lf 100617059377319) (lf 118760544960648) (lf 8121147495)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 12544200349672429617172) (lf 3244301)) (node (lf 88520954929301) (lf 11437512784544503480342) (lf 14832853205) (lf 3162431))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (lf 10805829789) (lf 516157) (lf 1007723)) (node (node (lf 25840603750407) (lf 13087522846) (lf 25840603750407) (lf 25840603750407)) (lf 10920940892388331929636) (lf 1695939) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 126458199326806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719377) (lf 118761685926038) (lf 3522841)) (node (lf 50029859676187) (lf 136901614297257) (lf 52232641437727) (lf 3211591))) (node (node (node (lf 4764852231) (lf 85771570872336) (lf 4764852231) (lf 4764852231)) (lf 29139809902597) (lf 1728707) (lf 139104127393965)) (node (node (lf 82209907429036952849055752) (lf 1925155) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 483373) (lf 5436465223) (lf 14020088513050138345532)) (node (lf 47832447049751) (lf 3557187603) (lf 16711885015) (lf 3211559)) (node (lf 51131384569883) (lf 3959840795) (lf 13134568226422340206628) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565637) (lf 56630687883271) (lf 15839592624)) (node (node (lf 14161207443) (lf 13087703092) (lf 14161207443) (lf 14161207443)) (lf 7315234829) (lf 5839151123) (lf 3227907)) (node (lf 118208171532423) (lf 1387141674136010772) (lf 6376087635) (lf 3522863)) (node (lf 1302559) (lf 8389107757) (lf 108203214782563847118569510) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 1318945) (lf 34638576148511) (lf 15638257833)) (node (node (lf 15944059559941) (lf 116558702215196) (lf 15944059559941) (lf 15944059559941)) (lf 127005875314855) (lf 647245) (lf 7986798647)) (node (node (lf 117110136283283) (lf 15302418532) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 972894631594852500) (lf 3490067)) (node (lf 88520954912905) (lf 101717107859607) (lf 139103053766813) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 4094042145) (lf 2056427)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 97318121824421) (lf 1053962173398220994) (lf 16980599003)) (node (node (lf 17044108140563) (lf 126459138850916) (lf 17044108140563) (lf 17044108140563)) (lf 3288670225) (lf 1777753) (lf 3440925)) (node (lf 102815008792731) (lf 136901614280857) (lf 14765719712) (lf 3162443))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (lf 55528357404677) (lf 55531042021381) (lf 1958119)) (node (node (lf 792713258540826760) (lf 100066832859176) (lf 792713258540826760) (lf 792713258540826760)) (lf 10994736881380318609442) (lf 7449862223) (lf 139104999932092)) (node (lf 100615582834835) (lf 92484965266054652776169490) (lf 16711885013) (lf 3326247)) (node (lf 51131384569877) (lf 12819325083) (lf 130307766132933) (lf 3473751))) (node (node (node (lf 92918464454791) (lf 13087473688) (lf 92918464454791) (lf 92918464454791)) (lf 1368103) (lf 13893165191) (lf 1007667)) (node (node (lf 46730922074131) (lf 12080472116) (lf 46730922074131) (lf 46730922074131)) (lf 15906250925) (lf 14295916691) (lf 3318163)) (node (lf 7895918115861830975622) (lf 846777897163571348) (lf 16846135515) (lf 3391797)) (node (lf 34636696838159) (lf 95509714816837451367415836) (lf 131407143297191) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 18144022437905) (lf 12819325111) (lf 16712016101)) (node (node (lf 9887797121271134789636) (lf 10469859356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005875298439) (lf 745551) (lf 1693419988264484952)) (node (node (lf 99516071190661) (lf 1925187) (lf 99516071190661) (lf 99516071190661)) (lf 11745419407) (lf 52232641372183) (lf 3211543)) (node (lf 7969714099905612644488) (lf 855785096552530070) (lf 16980353229) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3342715) (lf 11074183301) (lf 11074183301)) (lf 725166411895472272) (lf 1441185969645944864) (lf 13429788191944845393964)) (node (node (lf 113810124955783) (lf 11274616867) (lf 113810124955783) (lf 113810124955783)) (lf 101716705222821) (lf 7315497029) (lf 16846119099)) (node (node (lf 30238650343447) (lf 138553766936676) (lf 30238650343447) (lf 30238650343447)) (lf 97318390276241) (lf 66526426865689) (lf 3490079)) (node (lf 837756402579759250) (lf 1116994424494424216) (lf 1859683) (lf 3293515))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 99517413531813) (lf 13758931077) (lf 1958063)) (node (node (lf 1204243) (lf 117659019165736) (lf 1204243) (lf 1204243)) (lf 128655344124076) (lf 16040714383) (lf 16779165886)) (node (lf 118208171548823) (lf 12550856883) (lf 136903762026649) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 4094124061) (lf 1062975421309026468) (lf 3391835))) (node (node (node (lf 11342520455) (lf 126454038577176) (lf 11342520455) (lf 11342520455)) (lf 56628540153895) (lf 127008023109831) (lf 13651140118577370775602)) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (lf 12684992653) (lf 8043744303020015894674) (lf 3514795)) (node (lf 13745439023113) (lf 1499191) (lf 1126020867820241050) (lf 3522869)) (node (lf 86441664369572614550798350) (lf 103915996946589) (lf 1071984270166769830) (lf 3391845)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (lf 2214830105) (lf 12819292319) (lf 1908905)) (node (node (lf 112710479126669) (lf 92369580261406) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 12175328519692063703106) (lf 136904768684216)) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715618958) (lf 103367511405016791359471638) (lf 3375385)) (node (lf 7969822190145161560200) (lf 101717107974313) (lf 139103053717661) (lf 3260741))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 811043) (lf 680003) (lf 16980484301)) (node (node (lf 1187857) (lf 14227767331) (lf 1187857) (lf 1187857)) (lf 8560118005452542083208) (lf 14832738501) (lf 68727732019293)) (node (node (lf 47832447000599) (lf 16643981419) (lf 47832447000599) (lf 47832447000599)) (lf 797232803100295312) (lf 119311441764505) (lf 3260709)) (node (lf 981886983952621714) (lf 8254890043) (lf 1053968771944571074) (lf 3375445))) (node (node (node (lf 1122313) (lf 138548129792016) (lf 1122313) (lf 1122313)) (lf 125906229469349) (lf 125908377182341) (lf 15973843176)) (node (node (lf 10134659219) (lf 136350717116456) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 5839167571) (lf 1024121)) (node (lf 100615985488019) (lf 33538661834773) (lf 16711884953) (lf 3260715)) (node (lf 8117288054694580748428) (lf 4094074925) (lf 56631493189671) (lf 3277149))) (node (node (node (lf 10268778629) (lf 138548666662936) (lf 10268778629) (lf 10268778629)) (lf 88858040197222780681601030) (lf 14564253893) (lf 1859795)) (node (node (lf 46731190509573) (lf 12214689846) (lf 46731190509573) (lf 46731190509573)) (lf 4228259887) (lf 12544200349672429731908) (lf 3211529)) (node (lf 10330573015638421454868) (lf 11437260579116744491030) (lf 68725718556749) (lf 3506487)) (node (lf 105014166282383) (lf 851282596235411612) (lf 57731273498665) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (lf 855771900802187406) (lf 4228309039) (lf 128108608659625)) (node (node (lf 11342651529) (lf 100066027552796) (lf 11342651529) (lf 11342651529)) (lf 96218610196615) (lf 127556637982856) (lf 8121147479)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 121510330671253) (lf 3326223)) (node (lf 88520954929289) (lf 93696104730988573316399126) (lf 16980353243) (lf 3211583))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (lf 88521357598865) (lf 4228259873) (lf 1941739)) (node (node (lf 9961593105863934074886) (lf 116558836432926) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10920940888539839889416) (lf 1794255) (lf 8255135803)) (node (node (lf 7822230220957683957892) (lf 15772336214) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288703017) (lf 972895731106496662) (lf 3244315)) (node (lf 10404369013426501156891) (lf 136901614297241) (lf 1576312102422429726) (lf 3227975))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 55528894308389) (lf 1859779) (lf 9298226494919463764140)) (node (node (lf 97317584773257) (lf 16643981347) (lf 97317584773257) (lf 97317584773257)) (lf 876589) (lf 6375989319) (lf 139104127525053)) (node (lf 47832446984199) (lf 3959873587) (lf 14564384921) (lf 3227943)) (node (lf 33537319477269) (lf 12819341499) (lf 107598382910851810972958756) (lf 3539285))) (node (node (node (lf 9739988966106397196292) (lf 98966247473176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229436549) (lf 12027736546106338197510) (lf 974931)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (lf 90673421238059478307602444) (lf 6107586579) (lf 3252619)) (node (lf 118209782210711) (lf 103916265447589) (lf 8255168603) (lf 3277107)) (node (lf 52231030448159) (lf 8389107741) (lf 108203214782563297027211302) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (lf 18144022470681) (lf 34638307647519) (lf 16712016101)) (node (node (lf 24740957921293) (lf 117658213859356) (lf 24740957921293) (lf 24740957921293)) (lf 127004935774343) (lf 745549) (lf 7986667575)) (node (node (lf 86321931657349) (lf 15435874371) (lf 86321931657349) (lf 86321931657349)) (lf 11879702671) (lf 990910679573102740) (lf 3522835)) (node (lf 101715631349909) (lf 105015642841239) (lf 14832804045) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 10805813401) (lf 499761) (lf 1941613)) (node (node (lf 113810124972175) (lf 10604077086) (lf 113810124972175) (lf 113810124972175)) (lf 101716705222823) (lf 1679437) (lf 16980598971)) (node (node (lf 30238247673875) (lf 15301697636) (lf 30238247673875) (lf 30238247673875)) (lf 97318524493969) (lf 66526426882133) (lf 3490077)) (node (lf 120407060603027) (lf 136901614182553) (lf 1802400) (lf 3195211))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (lf 55528894275589) (lf 11953868503918561476612) (lf 16040911055)) (node (node (lf 792721505079378060) (lf 11274838056) (lf 792721505079378060) (lf 792721505079378060)) (lf 1433773) (lf 6375989263) (lf 139104060407996)) (node (lf 118207768879251) (lf 12282405043) (lf 14564368537) (lf 3375401)) (node (lf 85835946946058649289785356) (lf 9224227824150620029082) (lf 1062977070778040516) (lf 3490135))) (node (node (node (lf 9731907719) (lf 116558433779736) (lf 9731907719) (lf 9731907719)) (lf 30239724216359) (lf 15503909063) (lf 811091)) (node (node (lf 46731190509587) (lf 136351522422836) (lf 46731190509587) (lf 46731190509587)) (lf 12684992677) (lf 14698602707) (lf 3326211)) (node (lf 7896026205551422750854) (lf 828761849185206420) (lf 14832853147) (lf 3424565)) (node (lf 52231030431767) (lf 103916399665309) (lf 1071984270166999238) (lf 3309923)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 2214846489) (lf 12819325087) (lf 15638241449)) (node (node (lf 86321394720901) (lf 136349911810076) (lf 86321394720901) (lf 86321394720901)) (lf 819750800968704134) (lf 876623) (lf 16712007896)) (node (node (lf 117108257235077) (lf 16643981379) (lf 117108257235077) (lf 117108257235077)) (lf 16040452263) (lf 103367511432038939215151174) (lf 3227927)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 14832738461) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 303139) (lf 1597507) (lf 16980484325)) (node (node (lf 927837190414786694) (lf 12080021539) (lf 927837190414786694) (lf 927837190414786694)) (lf 6789194545579406164104) (lf 5167947789) (lf 2072701)) (node (node (lf 47830836387863) (lf 15435915366) (lf 47830836387863) (lf 47830836387863)) (lf 11879686313) (lf 14564384981) (lf 3522847)) (node (lf 981871590655615122) (lf 1531963) (lf 6913040483) (lf 3342667))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 95119098552453) (lf 15369674949) (lf 16040714415)) (node (node (lf 1543675923) (lf 125355600674856) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 130855776862350) (lf 2048190)) (node (lf 100615582834823) (lf 12282388627) (lf 2040025) (lf 3162411)) (node (lf 103914654638235) (lf 8389107771) (lf 1062977070777794724) (lf 3178845))) (node (node (node (lf 84122371432581) (lf 10201423896) (lf 84122371432581) (lf 84122371432581)) (lf 56627600613383) (lf 118211393151111) (lf 2056419)) (node (node (lf 46731190542357) (lf 117659958689846) (lf 46731190542357) (lf 46731190542357)) (lf 15906349229) (lf 1744981) (lf 3547567)) (node (lf 18143619751945) (lf 34638307680279) (lf 1810525) (lf 3359031)) (node (lf 86441664369572614550765582) (lf 139100905971885) (lf 1071983720075411622) (lf 3457381)))) (node (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (lf 2214830097) (lf 12819226783) (lf 893035)) (node (node (lf 112710479093893) (lf 98966650126366) (lf 112710479093893) (lf 112710479093893)) (lf 26940786663461) (lf 1695949) (lf 136904768684216)) (node (node (lf 117110136348821) (lf 15772319828) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 103367511432038939215052822) (lf 3408153)) (node (lf 1269787) (lf 101717107974297) (lf 139103053652125) (lf 3293509))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (lf 1351717) (lf 811075) (lf 16980484269)) (node (node (lf 82209907356971112272592904) (lf 14362001443) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 8560118009301034123400) (lf 15906480325) (lf 8389501021)) (node (node (lf 47830836371475) (lf 16644923512) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 1777879) (lf 3309861)) (node (lf 1286173) (lf 4228341811) (lf 1876069) (lf 3391829))) (node (node (node (lf 22541666164743) (lf 85772107743256) (lf 22541666164743) (lf 22541666164743)) (lf 125905424130181) (lf 8412670172895966150788) (lf 130857723297968)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 6107603027) (lf 3162371)) (node (lf 118208171532435) (lf 1387141674136125476) (lf 1794139) (lf 3309867)) (node (lf 8117414157133615939732) (lf 4094074909) (lf 108203214782563847118798918) (lf 3293533))) (node (node (node (lf 11342520453) (lf 86871887822876) (lf 11342520453) (lf 11342520453)) (lf 88859811084653856798556166) (lf 15637995717) (lf 1859763)) (node (node (lf 46732801187861) (lf 136351656640566) (lf 46732801187861) (lf 46732801187861)) (lf 7449485359) (lf 12544200349672429731860) (lf 3227913)) (node (lf 10330573011789929414664) (lf 11437512784544503578662) (lf 51132995575837) (lf 3522871)) (node (lf 105014032031887) (lf 1135011022429847708) (lf 66527500754985) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (lf 855771900802154638) (lf 4228309023) (lf 16712016103)) (node (node (lf 6198790635083801870468) (lf 10469531676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 127557845958792) (lf 8121147447)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 91277957943850287122137102) (lf 990910679573217476) (lf 3457297)) (node (lf 101715631349911) (lf 105015777091751) (lf 14832853149) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (lf 10805829785) (lf 516145) (lf 1958123)) (node (node (lf 87420906365063) (lf 117658348077086) (lf 87420906365063) (lf 87420906365063)) (lf 10920940892388331929608) (lf 1925327) (lf 13946297033705294348346)) (node (node (lf 7822230220957885309060) (lf 136353804124246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 26941055115281) (lf 118761685827734) (lf 3326235)) (node (lf 10404369013426501148690) (lf 101716973658265) (lf 14832836769) (lf 3260743))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 55528088969221) (lf 1613893) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 16912449571) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 483375) (lf 7449731143) (lf 139105000063196)) (node (lf 84022336846697872777953286) (lf 3691405331) (lf 136903762043033) (lf 3260711)) (node (lf 51129505521685) (lf 12685107355) (lf 13134550210374361710628) (lf 3359063))) (node (node (node (lf 9740061023700435124228) (lf 100065759117336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 810742502202318980) (lf 14430101703) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686309) (lf 14430150867) (lf 3260675)) (node (lf 118209782145159) (lf 103915996881045) (lf 6376087579) (lf 3309875)) (node (lf 34636696870935) (lf 33538661785629) (lf 131407277777063) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 18144022470673) (lf 11732412989545260630046) (lf 1908965)) (node (node (lf 42333143965709) (lf 125354795368476) (lf 42333143965709) (lf 42333143965709)) (lf 100617059360903) (lf 876621) (lf 2039929)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 1761367) (lf 3178773)) (node (lf 101715631349897) (lf 105015642742935) (lf 16980353237) (lf 3473729))) (node (node (node (lf 13221568645) (lf 3244411) (lf 13221568645) (lf 13221568645)) (lf 10805813393) (lf 499745) (lf 68726792429645)) (node (node (lf 113811198713999) (lf 136350046027806) (lf 113811198713999) (lf 113811198713999)) (lf 101716168335497) (lf 5436448837) (lf 2056411)) (node (node (lf 47830433718291) (lf 15772450916) (lf 47830433718291) (lf 47830433718291)) (lf 11879702697) (lf 48934106603545) (lf 3522845)) (node (lf 120409073885339) (lf 1116994424628740248) (lf 1769632) (lf 3244363))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 16040911023)) (node (node (lf 792721505079378056) (lf 13087604776) (lf 792721505079378056) (lf 792721505079378056)) (lf 1532077) (lf 16040714439) (lf 16846282943)) (node (lf 87421443301511) (lf 12550840499) (lf 16711885013) (lf 3408169)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 1062977070778040484) (lf 3539287))) (node (node (node (lf 92919001325703) (lf 117657945423896) (lf 92919001325703) (lf 92919001325703)) (lf 56628003282983) (lf 14430036103) (lf 811059)) (node (node (lf 46732801122323) (lf 138550545711156) (lf 46732801122323) (lf 46732801122323)) (lf 11611185293) (lf 14430134419) (lf 3350935)) (node (lf 1253401) (lf 846776247694688404) (lf 14698569883) (lf 3473717)) (node (lf 86440483642843358226989070) (lf 139100906021045) (lf 1071984270166999206) (lf 3342691)))) (node (node (node (node (lf 106662426886276) (lf 3391859) (lf 106662426886276) (lf 106662426886276)) (lf 2214846481) (lf 105015642808479) (lf 2040041)) (node (node (lf 95117487743109) (lf 138548935098396) (lf 95117487743109) (lf 95117487743109)) (lf 1035923583082487942) (lf 745539) (lf 16712007864)) (node (node (lf 117110136316053) (lf 16644595832) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 103366625961301253300994070) (lf 3277079)) (node (lf 7969822186296669536392) (lf 855785096552431766) (lf 16980353181) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 319523) (lf 565315) (lf 15906676941)) (node (node (lf 927837191354318991) (lf 12214255651) (lf 927837191354318991) (lf 927837191354318991)) (lf 8560118009301034123428) (lf 7315628109) (lf 8389615709)) (node (node (lf 30238247673863) (lf 136354877866086) (lf 30238247673863) (lf 30238247673863)) (lf 11879686289) (lf 14564384981) (lf 3178789)) (node (lf 981886983952629915) (lf 4228358203) (lf 106993846205060452603936802) (lf 3178833))) (node (node (node (lf 13356032135) (lf 15771762704) (lf 13356032135) (lf 13356032135)) (lf 125905692598437) (lf 14295801989) (lf 16040911055)) (node (node (lf 3422740499) (lf 126455112319016) (lf 3422740499) (lf 3422740499)) (lf 3288703013) (lf 184723389923404) (lf 1949886)) (node (lf 118207768879239) (lf 12550824083) (lf 1777817) (lf 3195179)) (node (lf 86322065875085) (lf 33539064504349) (lf 1892455) (lf 3195229))) (node (node (node (lf 9731907717) (lf 15771828248) (lf 9731907717) (lf 9731907717)) (lf 56628540203047) (lf 127008023044231) (lf 2056403)) (node (node (lf 46730922074117) (lf 125356540198966) (lf 46730922074117) (lf 46730922074117)) (lf 15906218125) (lf 51133264076869) (lf 3383707)) (node (lf 10330320810210796666888) (lf 30239992635415) (lf 68725718605909) (lf 3408183)) (node (lf 105014166282395) (lf 139100905971869) (lf 1908841) (lf 3539301)))) (node (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (lf 2214797329) (lf 860289795624386718) (lf 909419)) (node (node (lf 17043571204103) (lf 100066161770526) (lf 17043571204103) (lf 17043571204103)) (lf 22542605918217) (lf 1679555) (lf 2056315)) (node (node (lf 117110136283269) (lf 136353669906516) (lf 117110136283269) (lf 117110136283269)) (lf 3288719401) (lf 103367511432038389123694614) (lf 3473689)) (node (lf 17044376608787) (lf 136901614297269) (lf 9298154428528259072156) (lf 3342661))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (lf 29140078370853) (lf 1614019) (lf 15906480301)) (node (node (lf 82209907429036952849072140) (lf 15301640227) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8560118009301034107016) (lf 15906480269) (lf 8389369917)) (node (node (lf 47832446984211) (lf 16912449643) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 16711885015) (lf 3326245)) (node (lf 33537051025429) (lf 4228341787) (lf 55531981545509) (lf 3424597))) (node (node (node (lf 13745036271621) (lf 86871619387416) (lf 13745036271621) (lf 13745036271621)) (lf 99517413499013) (lf 1630279) (lf 15973843120)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (lf 3020201997) (lf 5704933395) (lf 3187075)) (node (lf 118209782145171) (lf 1387141674136125460) (lf 6376104027) (lf 3391789)) (node (lf 8117414155484147122316) (lf 8389107765) (lf 108203214782563847118798886) (lf 3342685))) (node (node (node (lf 92919001391241) (lf 10469269532) (lf 92919001391241) (lf 92919001391241)) (lf 88859811120682653817520134) (lf 15638143113) (lf 1728691)) (node (node (lf 46732801122309) (lf 138550679928886) (lf 46732801122309) (lf 46732801122309)) (lf 4228243495) (lf 12544182333624451366932) (lf 3326217)) (node (lf 10330573015638421454856) (lf 11437512784544503578646) (lf 68725718556701) (lf 3244349)) (node (lf 105014031999119) (lf 1564735) (lf 66527500738601) (lf 3506535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 855771350710796430) (lf 4228243487) (lf 1908967)) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 100616656707719) (lf 127557845942408) (lf 7986798679)) (node (node (lf 117108525670547) (lf 15301640259) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 990910679573217428) (lf 3522833)) (node (lf 119307280507017) (lf 105015777091735) (lf 139103053766869) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3162491) (lf 4630814725) (lf 4630814725)) (lf 10805829777) (lf 516129) (lf 1925347)) (node (node (lf 113809185431687) (lf 125354929586206) (lf 113809185431687) (lf 113809185431687)) (lf 10920940892388331913224) (lf 1794243) (lf 2072827)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 3288702993) (lf 118211594469526) (lf 3391773)) (node (lf 87421711769747) (lf 136901614280873) (lf 1802456) (lf 3342663))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 55528894341157) (lf 55531042086981) (lf 1648378493627121710)) (node (node (lf 720655664502898824) (lf 98967321215016) (lf 720655664502898824) (lf 720655664502898824)) (lf 876603) (lf 5302181903) (lf 139105000063164)) (node (lf 87421443301523) (lf 3959840787) (lf 1777877) (lf 3309863)) (node (lf 51129237020685) (lf 16845873339) (lf 13134568226422339960868) (lf 3408215))) (node (node (node (lf 9740061028098481635332) (lf 10201096216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1026915284316102788) (lf 15503843527) (lf 1007715)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 14698586323) (lf 3293443)) (node (lf 6715326495144419672198) (lf 846777897163571364) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 52228882915351) (lf 68723570810909) (lf 128108608413863) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 2214846493) (lf 105015911309471) (lf 15638241449)) (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 647235) (lf 8121032793)) (node (node (lf 117108525703317) (lf 876611) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 52232775721031) (lf 3227925)) (node (lf 6789122479188201341064) (lf 855785096552530086) (lf 14832803997) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3309947) (lf 11074117765) (lf 11074117765)) (lf 10805780625) (lf 401441) (lf 68726792429613)) (node (node (lf 96217938911367) (lf 138549069316126) (lf 96217938911367) (lf 96217938911367)) (lf 128105521160359) (lf 6241755205) (lf 2056379)) (node (node (lf 17044108140551) (lf 136354743648356) (lf 17044108140551) (lf 17044108140551)) (lf 11879702673) (lf 66526426882073) (lf 3359007)) (node (lf 102815008776339) (lf 1116994424628641944) (lf 14765719712) (lf 3260747))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (lf 88255274414894044026257412) (lf 15369609413) (lf 1958095)) (node (node (lf 792721505079361672) (lf 116559507521576) (lf 792721505079361672) (lf 792721505079361672)) (lf 1532079) (lf 13893165199) (lf 2048238)) (node (lf 100615985504407) (lf 12148170899) (lf 14564368537) (lf 3457321)) (node (lf 85837127663781805736280076) (lf 4094124085) (lf 1044961022799544484) (lf 3359067))) (node (node (node (lf 10268778631) (lf 125354526933016) (lf 10268778631) (lf 10268778631)) (lf 30239321546759) (lf 15503777927) (lf 679987)) (node (node (lf 15944596496389) (lf 12214362166) (lf 15944596496389) (lf 15944596496389)) (lf 15906218149) (lf 14698569875) (lf 3416479)) (node (lf 18143619768341) (lf 846777897163456660) (lf 16846119067) (lf 3506485)) (node (lf 86441664369572614550798358) (lf 139100906021021) (lf 1044962122311188646) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (lf 18143888220177) (lf 12819292335) (lf 16712016041)) (node (node (lf 95118293082253) (lf 10603487262) (lf 95118293082253) (lf 95118293082253)) (lf 1035927981531652230) (lf 876635) (lf 16711876792)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 16040452239) (lf 103367511432038939215151126) (lf 3293463)) (node (lf 7969822190145161576584) (lf 855784546461073558) (lf 139103053717709) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 417827) (lf 581699) (lf 15906676909)) (node (node (lf 927837191354310790) (lf 1597475) (lf 927837191354310790) (lf 927837191354310790)) (lf 8560081976655523119240) (lf 7315496973) (lf 8389615677)) (node (node (lf 47830433718279) (lf 138553901154406) (lf 47830433718279) (lf 47830433718279)) (lf 11879653521) (lf 136903762043093) (lf 3195173)) (node (lf 981886983818403986) (lf 4094124083) (lf 15504023779) (lf 3211601))) (node (node (node (lf 7305658333200028598407) (lf 136349106503696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517145063557) (lf 15369543813) (lf 16040911023)) (node (node (lf 82814444134824463330082835) (lf 11275165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094042157) (lf 1728595) (lf 16779165886)) (node (lf 118209782161559) (lf 1482805) (lf 16711884953) (lf 3244331)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 57731273252903) (lf 3244381))) (node (node (node (lf 92919001325701) (lf 136349643374616) (lf 92919001325701) (lf 92919001325701)) (lf 56628540137479) (lf 8486466157489704943750) (lf 2056371)) (node (node (lf 46732801155093) (lf 126456051843126) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 51132995510293) (lf 3178761)) (node (lf 84628054144109948558278664) (lf 34638307581975) (lf 51133398294557) (lf 3473719)) (node (lf 105014166282391) (lf 139100905906333) (lf 66527500755045) (lf 3359079)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 88521357631633) (lf 4228358177) (lf 876643)) (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (lf 26940786647049) (lf 1794253) (lf 8389615707)) (node (node (lf 6641530511650192507012) (lf 138552693194836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 26941189333009) (lf 118761685926086) (lf 3490073)) (node (lf 32437673631771) (lf 101717107875993) (lf 52232909938719) (lf 3162439))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 55528357437477) (lf 1630403) (lf 139104127590573)) (node (node (lf 82209907429036952849072136) (lf 15435874339) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 385069) (lf 1695823) (lf 68726792364093)) (node (node (lf 47830836371463) (lf 138555109113976) (lf 47830836371463) (lf 47830836371463)) (lf 3959857203) (lf 14564384921) (lf 3162407)) (node (lf 51129237069845) (lf 8254906427) (lf 13134568226422340206660) (lf 3473749))) (node (node (node (lf 22541666164741) (lf 10200834072) (lf 22541666164741) (lf 22541666164741)) (lf 125906229502117) (lf 56630687948871) (lf 15973810352)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 6107619411) (lf 3195139)) (node (lf 100615985488007) (lf 1387137825643986964) (lf 8255152219) (lf 3457325)) (node (lf 8117414157133615890572) (lf 4094009373) (lf 108203214755541699262988326) (lf 3162463))) (node (node (node (lf 10268844169) (lf 92369446043676) (lf 10268844169) (lf 10268844169)) (lf 88859811120685952352403462) (lf 127557845958852) (lf 137454121795762)) (node (node (lf 83417800140907063963435012) (lf 14227767363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3154436111) (lf 12544200348022960848916) (lf 3178765)) (node (lf 10330573015638421438472) (lf 11437512780695877238806) (lf 12839492372788972978204) (lf 3309885)) (node (lf 720663361889681550) (lf 4228341815) (lf 15638257893) (lf 3539303))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdba352c6210d49 0x250608b825d07e2 0xdba4a1c34b0721 0x145a4a2c11704ae) (w 0xbb40eb494789b2 0x20dc3f8494985d6 0x146c33185149297 0x146e07b835c8a2b)) (q (w 0x20f43e2494d867a 0x254641e8772929f 0x5e41be89538e32 0x20d24aac0f7067a) (w 0x19ec2f64957906e 0x4e4296817892b3 0x257633a86ce92b7 0x7640ef83c50371))) (q (q (w 0x25864a7871892bf 0x258e332866f0a2d 0x259636286750a0d 0x259e0a0833d06f9) (w 0x14624b4c6a70d89 0x1194292496b8282 0x47422a850892db 0x1d16406874492df)) (q (w 0x25c6476863311c9 0x176a4b9c225032d 0x154c43b49758b66 0x20dc39349778aaa) (w 0x25e608a85068e4f 0x1f163e2883d0f71 0x25a24bdc8370f11 0x1a9c364497d8c66)))) (q (q (q (w 0x26063e284fc92ff 0x204c33849838a26 0xea446c48138dea 0xfcc3644985874a) (w 0x106c16849878d4e 0x1dae40f876a9313 0x1f2202bc46d00ad 0x1d9a3e4c7fb1022)) (q (w 0x26361bd898b92a2 0xe424c7c4190729 0x20dc3dd49918832 0x265623585229327) (w 0x1ca43dec81f0f79 0x207e0e884ff0e53 0x261446383ab11d5 0x266635386c6932f))) (q (q (w 0x169a4cdc46d0a49 0x1c440a2499d8b1a 0x267e4a887868e23 0x10c43c5876b06c1) (w 0x1e2e30a869a8ed7 0x22224d0c25105a1 0xdea4d1c881022a 0xcf41af47738ee6)) (q (w 0x269e31986ca934b 0x1caa374c6e90e2d 0x1f943d846f18de2 0x1c5e16484990eb6) (w 0xda2395c65105a1 0x524d4c109069e 0x9441b749ab88da 0x26be1e686c8935b))))) (q (q (q (q (w 0x20724c6c98d1349 0x26324d8c769106e 0xae24c6c33d0d0a 0x19b42e249b380aa) (w 0x26de1fa86c8936b 0x238a389c8190e25 0x268e4d1810d021e 0x26e6463839f11b9)) (q (w 0x26e41d2839b1191 0x21fc1cf88829373 0x26f617282d09377 0x524dfc8370ed1) (w 0xeac47d4915922a 0x18e436549c1873e 0x1fa43b749c38b36 0x156449249c58f82))) (q (q (w 0x20443df49c78a86 0x171427e89c98fe6 0x273635389b69397 0x1f024e7c41105a1) (w 0x10fc4d547c18fd2 0x274631586ca9357 0x274e27e89931039 0x2756112858d0b51)) (q (w 0x1fbc4ebc83d0fed 0x276e33e839293b3 0x13f24eec5910b4d 0x1d6c16449df8cde) (w 0x278611285ac8eb7 0x19624f1c595136d 0x6ac2b849e58976 0xccc15e41ab89de)))) (q (q (q (w 0x18ec19986608ae3 0x2286450801493cf 0x238a03fc07f0321 0x2192471c86b0752) (w 0x23724f4c863073a 0x27a64f483a30752 0x66241ac97b1069 0x114c2e7410b8216)) (q (w 0x27ae358867e92f7 0xa824f6c66f06b9 0x1a9c36749ef8476 0x27ce40c86e093e3) (w 0xb424fac0070eae 0x1eb24fbc3ed07e6 0x27ce24c800713e6 0xd6a4d0c9a106d5))) (q (q (w 0x20643d649f9867a 0x27f61a5836a93f7 0x31a4ffc33d06f5 0xfdc1684a018132) (w 0x90c2e243ef87de 0x1bae37686ea9407 0x16fa376c34f01c9 0x1eec3f884f90cd6)) (q (w 0xd4433f46ef8dde 0x1fc63f487ca8f77 0x90c1504a058ef2 0x28261a882d0940f) (w 0x219443189e91285 0x282e354867e93d3 0x283632f82e90cb1 0x259a29bc5370d25)))))) (q (q (q (q (q (w 0x283432149678d16 0xaac1494a0f8cb2 0x1abc16842ab860e 0x284e502837e9423) (w 0x2202390c6f30e41 0x1ef441c4a1581e6 0x1b8c37080068f7b 0x1b8e37a87728dc3)) (q (w 0x1d4237ac34b06cd 0x1bcc3bd47518de6 0x1dee14282d08ee7 0x1dc241cc0f71349) (w 0x27d416446f38de6 0x27d61ce89fc8ee3 0x12623abc7570591 0xfac16847ad8f5a))) (q (q (w 0xf1c4d04a1787e2 0xdb24d0c6290cee 0x28661fa89b70cee 0x1da63b488370e35) (w 0xd7a50dc2eb06d1 0x3dc50a4a1d81ee 0x287e1ce86f4942b 0x1c6a510c63f0b99)) (q (w 0x289627e8a239326 0x1b6e36e86db000d 0x1c7436ec8110e9d 0x289e1fe86d48e9f) (w 0x256c514c9610a31 0x28ae26c868b0272 0x2842509ca130a31 0x288c0bc4a118c52)))) (q (q (q (w 0x13ea517c4fb145b 0x8dc50e4a319446 0x111427c4a1d8466 0x4d609a817c9467) (w 0x28d634584050701 0xde251bc6a70da1 0xff41bcc3810cca 0x28e619e837e8703)) (q (w 0x146251dc4590b9d 0xcd40654a3d8cde 0x290622c850a947f 0x290e27483530cfd) (w 0x1b52522c4130dad 0x20f43a54a47870a 0x284e3458a129493 0x2912525c3110189))) (q (q (w 0xc440594a458d5e 0x293604181988167 0x1462527c1270a31 0x1a2c1c18a05940a) (w 0x294617583fa8707 0xd72529c30f0da9 0x154c3494a559316 0x154155865e94af)) (q (w 0x1a4a155c5e70bd2 0x291c1554a598a7a 0xaae2f386950bd2 0x81a2f3c7510541) (w 0x81e2078159035e 0x291e1af866d0b81 0x28aa52dc311016d 0x19ac2ed4a2b8a5a))))) (q (q (q (q (w 0x152434b4a5d8a32 0x297e2be84fa8a93 0x29860cf81a10e2d 0x148a531c4eb0a3d) (w 0x2452532c15d09da 0x1f1427d4a6782ba 0x28c40bb4a69928e 0x1a66308869882ef)) (q (w 0xb341a6826706cd 0x14c02a83929463 0x29b601a826694d7 0x6da537c5b70bd9) (w 0x12c0cb4a718ad6 0x29d63e2851894e7 0x4440cc802b06d5 0x1fa43fe85de94ef))) (q (q (w 0x14641c187cb0cda 0x16442d743838d0e 0x1ef63de86c08b5f 0x1b1a3e5c9c90b7d) (w 0x20443fd47fd8c56 0x1fde52487f68ff7 0x1dc2524c0790215 0x67c0ce809d013e)) (q (w 0x27610681ef03e6 0x13fa0f9c7b909f1 0x20443f94a79938a 0xda41e18a508fe7) (w 0x19dc1b44a5186d6 0x15cc07386c914f7 0x171a53ec4f909fa 0xda411d86770ffa)))) (q (q (q (w 0xa3c1c747fd86de 0x2a064a7881a94ff 0xa4a541c1a90795 0x2a16187838d00a2) (w 0x65a543c6330d8d 0xc244de4a898a7e 0x2a2e08a8508937b 0xd9a546c6730da1)) (q (w 0x19ec1b54a8f8cf6 0x2a4e2728a8a9523 0x1a54ac60d0cbd 0x22c53046eb8dd6) (w 0x2a5e10681cd03a2 0x81254cc2910725 0x2940664a9b8152 0x19443248294953b))) (q (q (w 0x13e254fc6d1071e 0x105c4e74aa18a1e 0x2a8e16783fa939f 0xe3a552c26306d5) (w 0x105c3688aa78626 0xc3c1c94aa98d4e 0xb42187c34b1286 0x2aae1f983ed1552)) (q (w 0x2ab6355830f05a1 0xdaa557c5b30bb9 0x240b54a1b9436 0x1e4c3c84ab18016) (w 0x2ace4e789428f23 0x134a55ac5b30bbd 0xd2c5554ab78156 0x2ae650886d09557))))))) (q (q (q (q (q (q (w 0x12124ecc9d90b89 0x13c0624abb8c0e 0x136452f40c58096 0x155c34b4abd8a56) (w 0x2b062c68506957f 0x17aa561c0fb14bd 0x13645344ac58b6e 0x2b1e016850894d3)) (q (w 0x1e2a399c7930e65 0x11bc55d478b8aa6 0x2b2636c88ae9577 0x1b5436986511421) (w 0x12644fd87969597 0x29b41b549fb889a 0x259433e863b0c66 0x152c2c689790a16))) (q (q (w 0x53c4c84a6d822a 0x26245654acd8696 0x23f24c4c649148a 0x1742522c8af0282) (w 0x1b4a2e8c6c50ce6 0x2b3e50882d10826 0x5ae1a5834f02d5 0xbe01782ed04cd)) (q (w 0x2ca176c04f14b5 0x10fc23b40b3809e 0x16e622185b888ef 0x116a278c44109e1) (w 0x14ec4b6445b887a 0x190e311864292db 0x2a4a52dc39b1599 0x186c31845398a72)))) (q (q (q (w 0x9f611a827c8c63 0x9fa13cc23504f1 0x8d413d427f846a 0xd2611b834884f7) (w 0x118a226c4350899 0x18743234463886e 0x112e21a844a8c8f 0x9322dac61f0b69)) (q (w 0x8cc127424d8466 0x2a4e29d899a849f 0x28d2566c1611335 0x1b9c0034a358282) (w 0x1b7e36f80068dcf 0x35a003c6e5000d 0x1c2c06b46e58e12 0x1c263a982c881af))) (q (q (w 0xb22385c7550591 0x1d7417142c98eb2 0xb8e3af82e28ea7 0xd22182c7610609) (w 0x1d941a447558ec6 0x1d663d484988693 0x12623aec7ab0931 0x1ec424c475f8f5e)) (q (w 0x12663d984988ec3 0x159a3b1c7cf0acd 0x1fb42da45678fa2 0x16d63f585b48ecb) (w 0x19c23d4c8150ce1 0x20c43524671902e 0x1ebe41786a48f57 0x1a923d8c82d0d49))))) (q (q (q (q (w 0x20f439746a5904e 0x1d8e41e87628e5f 0x159a3a9c8370ea5 0x20dc3d44567906e) (w 0x1c1640887048f53 0x1c7a171c81105c5 0x1fa4398471f8fd2 0x1b963f486e48e63)) (q (w 0x1c1a396c7930e59 0x1e4c06b47078f26 0xc163c9830481af 0x1cfa3c0c8290f01) (w 0x20a43cf473f9052 0x1e7e41487de8f27 0x1d62384c8290e11 0x20a435247599052))) (q (q (w 0x1cde41587368d4b 0x1b7a3d9c82b0fa9 0x20ac38546df9056 0x1d76415875c8e17) (w 0x1c3a37dc8190df5 0x20643a1470f9032 0x1e5e40c87968e87 0x1ce23d1c8190f45)) (q (w 0x20344054739901a 0x1e6640687988f9f 0x1a3d2c80d0f49 0x20341644007901a) (w 0x1d7e406875e8593 0x1f6a3cdc7e50f35 0x1f9437347d18fca 0x1d863f287608dcf)))) (q (q (q (w 0x1cf2381c7850e05 0x1e14392473d8f0a 0x1d263c287488e4b 0x5237ec7850df9) (w 0x110400a44a18942 0x10f621e80148883 0x523c2c8b70029 0x10fc00a44338866)) (q (w 0x110e2218014887f 0x5224ec49d0029 0x233400a44a7894e 0x1f6e48480148fab) (w 0x523efc9010029 0x241400a47e59232 0x1fae47880148fd3 0x523f6c90d0029))) (q (q (w 0x238400a480b90d2 0x20464258014901b 0x12a200ac8870029 0x3425440138026) (w 0x4600884a8801b 0x16d2254c2390ec9 0x90c52345b58472 0x4400684408ecb)) (q (w 0x2056274895d0c9e 0x10144b3899f0861 0x206612185c6902f 0x209e12189b506b5) (w 0x139c31186391029 0x188e2c6850712ca 0x110240ac06f1575 0x141c28584e908aa)))))) (q (q (q (q (q (w 0xf7444a48298b1a 0xcfc3b8482b87b6 0x114c243482d8682 0x252c413482f8c1a) (w 0x4c48a4827937e 0x20c649d800d0022 0x183441bc457090d 0x54c0a4843c907b)) (q (w 0x54c0a489149097 0x10140a0837c90d3 0x22de3b9837c910f 0x1984355833307f1) (w 0x183c31986cb0d8a 0xd3431b83fa919b 0x2a441b7836b0b9a 0x1962470c60f04b2))) (q (q (w 0xfec1b448f18c6a 0x240633b86af1436 0xe42482c9b106b9 0x11142844909939e) (w 0x3ec4e98690921b 0x267e30c84849233 0x186c16c84b10e2d 0x196a4d8c5c10b8a)) (q (w 0x26d6304865b8c92 0x27c436983150839 0x167c3b049d38d4e 0x95c1b54a478b42) (w 0x251a569c34b15a3 0x207a56ac6830a56 0x26f256bc4490112 0xaec15c838f0822)))) (q (q (q (w 0xa24324860912b2 0x205e1ed88168823 0x256619e8a5512cd 0x3141c94ad9880a) (w 0x2b76018836695b7 0x112a518ca31069a 0x136c4f94adf8f2a 0x277c1ae4ae189ba)) (q (w 0x1dc24efc9bf1326 0x1b4a571c26d04e6 0x28c41b44ae58d4e 0x3bc0bf4a31869a) (w 0x2b9e1388aae81df 0x1dc2541c34d1505 0x8cc1504ae98686 0x3cc27d4aeb846a))) (q (q (w 0x2bbe1a2837c95db 0x9fc150412b8256 0x2bce2b989d095e3 0x241c2df862b1331) (w 0x5e257ac4350876 0xdf2094c0e90252 0x254427d866f0cc6 0x5e438d87191326)) (q (w 0x17942414af78262 0x2be613885de8bcb 0x4742194afb8b66 0x11a42404afd8212) (w 0x2c0608d850695ff 0x33a581c4650a3d 0x2a72582c09300ea 0x4bc0be4a9d80d6))))) (q (q (q (q (w 0x170445e412f80b6 0x2452583c2330472 0x245254ecb05153a 0x299a582c15b02c2) (w 0x10d427c4a6782ca 0xd2c1d74b098872 0x18c2585c36f06da 0x2c3630d87591002)) (q (w 0x11ac28f4b0f85b2 0x2c4e16c86309623 0x9422586eb0f39 0x19244f84b15886a) (w 0x2b9258cc8f7162f 0x187c2e04b1b8832 0x189418989f6963b 0x8d411982a2963f))) (q (q (w 0x18b422386ee9643 0x2c8e02285de8ddf 0xbee17d82f7155d 0x2c9602f80f502fd) (w 0x1a442e087f31041 0x2b82593c6810b66 0x2c2427d8501088e 0x2cae26485da9653)) (q (w 0x2092591c0431645 0x10643694b2d8e42 0x2cc61fe837a965f 0x16fa599c6490cbd) (w 0x12d42e34b358b66 0x19dc3644b37895e 0x13dc58a4b3986da 0x12d625a85be9677)))) (q (q (q (w 0x1924303846b0bd5 0x1a042d98b22967b 0x2d061e881ca967f 0x2c7255ac6811569) (w 0xd421e4b1d8c36 0x4d602d81349687 0x1f6a5a2c0230545 0x2d1e00680130022)) (q (w 0xa9a5a4c6490dad 0x17c25a5c17f0e9e 0x23c0e74b4d8c92 0x186c30f85be969f) (w 0x2d4e32789f096a3 0x2d561f9863b1331 0x10fa5abc269072d 0xc8c3ad4b598026))) (q (q (w 0x443f44b5b863a 0x248e4918013001a 0x17aa10fc21f1539 0x11ac32485270cf2) (w 0x2a145464a9d8c0e 0x19245a68a9d0bd6 0x273c3694a8588d6 0x2b925aec6a716aa)) (q (w 0x24ec5ae4b5f939e 0x2d8626d84f89277 0x166e2cd85891061 0xa925b1c68915cd) (w 0x181c5424b658fee 0x2b9c26285de950b 0x9c434485b30bf2 0x14d42728b1095cf)))))))) (q (q (q (q (q (q (q (w 0x49c22e85249623 0x2da657b88ac96cf 0x181c5b5c46b0909 0x2dbe35586c696db) (w 0x2b944f88315159d 0x18ec3634b7196aa 0x1b825b9c2d113ee 0x4be0978129164a)) (q (w 0x2b2a5bac7730ffd 0x254c1bc4b778836 0x264c27e495382fa 0x1b8e371874a96f3) (w 0x254e202813112a5 0x1a241388b650bbd 0x5d25b2c5f90b66 0x1d3c0be4b7b8e3e))) (q (q (w 0x18a4367474f854a 0x117429346258c4a 0x47400a4629824e 0x11b45ac4b7d8236) (w 0x1a2457c4b5988ca 0xdb401781d696ff 0x32e19780ca9703 0x12125c1c34d06d9)) (q (w 0x4245be4b8580d6 0x17ac189829296fb 0x189c2dc42938bde 0x1214016847e8b73) (w 0x2e1e22d847e8c4f 0xda25c4c1090a11 0x18543494add95ba 0x14925c6c5411717)))) (q (q (q (w 0x283a5c7c46d02ca 0x106c3684b918c9e 0x285c1b44b938ca2 0x14a434b4b958236) (w 0x2e661fe8ae4972f 0x297a5cdcb93159d 0x2c2447f4b9d81e6 0x4c4202837c973f)) (q (w 0x100c13a837a9743 0xa041c74ba38d12 0x4c42028378974b 0x112407a8500974f) (w 0x2ea632285dc8a03 0xaae2f582ab0bd9 0x1a5a5d5c0df0371 0x4440cc45458a8a))) (q (q (w 0x1b6446d4bad80f2 0x2ec61778998975f 0x1b125d9c58d0a15 0x15cc2d44bb58c66) (w 0xe4c0258194976f 0x2eee31585be9773 0xa525dec1570a41 0x2efe02a83130bd2)) (q (w 0x1102039c0730331 0x13b42904bc180de 0x2f160a08ad49787 0x2f1e36d87950899) (w 0x2f2631b825f0b99 0x1a525e5c5b70b99 0xc545534bcd8c16 0x2f3e08287d4954f))))) (q (q (q (q (w 0xa525e8c687128d 0x9a41ca4bd380a2 0x1f263e485de97ab 0x1b543698aa71421) (w 0x114c2824bd7939e 0x275c52e4bd98a8e 0x19dc3694a5d929e 0x2f3e08b8bce97b7)) (q (w 0xdf4095827515d1 0x14ec2d64ae986f2 0x15742b084fa97bb 0x8d411b837a8ac3) (w 0x2f8609c851897bf 0x14125f1c9511035 0x18443494be588aa 0x42e03b810a97cf))) (q (q (w 0xdbc1b4834f1685 0x15ac2a985a697d3 0x2fb62ac8b8a97d7 0x10e421b852d17c1) (w 0x27141ae4bef8d16 0x2fce32886d497e3 0x2fd636a83170409 0x169a4bcc54b12f1)) (q (w 0x26bc4a64bf78a76 0x3dc27e87c30de6 0x26be21a84390a62 0x2fe62998be11205) (w 0x2fee08c84550a15 0xcf41ae83db1109 0x2bf421988df0232 0x1b3a5fec0e701b6)))) (q (q (q (w 0xbcc1688bff8ca2 0x244436486c5078a 0x245c600c56b0ade 0x301636c89129807) (w 0x25ae21c843712d5 0x2fac48986d91805 0x300e131836c97d7 0x1a9c4888bf316e5)) (q (w 0x195423385ea980f 0x302e2fe85c49813 0x30361d2825906dd 0x245a607c6490d9d) (w 0x26c4af4c118db2 0x8ac11281b28137 0x1b644bf891692bf 0x8ac11281b5078a))) (q (q (w 0x30562aa85a89827 0x304e5f58c130b55 0xf2460bc64f0da9 0x30660d981b50026) (w 0x245c2ca859113c2 0x306260dc9110db2 0x2c2260cc5950b22 0x1a14295896b0f8a)) (q (w 0x4c00684328f8b 0xf6c53c835c983b 0x10d421c833d01f6 0x306e2aa8c1a94f3) (w 0x23fa609cbeb1826 0x3ec1ae4c1f8b1a 0x10d41218c0a9843 0x16dc1494c0b8876)))))) (q (q (q (q (q (w 0xbbc1324c2388d6 0x309e0418194984b 0x2be621d843715f1 0x23fc614c4530a11) (w 0xa4a615c5290a62 0x139448142938c02 0x14c42978c2b11fe 0x2e1e3138b869857)) (q (w 0x278a54ec1271539 0xf144bf4c2d8d4e 0x301a60cc1b51832 0x30640d78b730836) (w 0x1f320d7c9110d4e 0x30b40d748b7916e 0x141a0d7cc1117d6 0x1de447f87f117f2))) (q (q (w 0x84c0988ba112aa 0x69c2ca889f080a 0x38c06d8439086e 0x14cc2834bf9867a) (w 0x13f4481857311fe 0x1bc43e08be1039a 0xd743b3876f129e 0x221410c83db01e2)) (q (w 0x10d421c843717f2 0xcf407180db0336 0x14c456088fe8337 0x6bc46f819b0a52) (w 0x219c34280db01c6 0x36e60888ef1826 0x240c272858d17c9 0x14a4298852f11fe)))) (q (q (q (w 0x6be2a38be48337 0x1bcc5fe85471051 0x13944818be10f9a 0x10e421b858d035e) (w 0x6be219819b0d0a 0x22125f2c64f0019 0x3dc07988df13c6 0x2f843e3899309fa)) (q (w 0x10dc353853b1206 0x66c34284350872 0x2fe61e48ae48337 0x16542d34bfd836e) (w 0x6bc47f819b17fa 0x23bc609886717d6 0x36e06d84331822 0x25fa0cdc5e70fe9))) (q (q (w 0x1a9c5c941af879a 0x304e37987f497d7 0x28aa03fc22300fd 0x1d9c1ae422381e6) (w 0x154434b4c199026 0x30be32285da8aa3 0x295a618c6931225 0x184452b4c338c2a)) (q (w 0x14f629e8be68c23 0x36e06d8c331225 0x148261ac2270b59 0x266a61bc51f00a6) (w 0x11cc292499b82aa 0x6cc008816108e7 0x30e600785950b22 0x30ee2db86490bd5))))) (q (q (q (q (w 0x13f261ec6330b99 0x30fe21a843901ee 0xe9c620c6170d29 0x311630b86929887) (w 0x6da623c33d06b9 0x1b222b7c6ab0ade 0x30040db4c498cea 0x16342b786c9078a)) (q (w 0x2fba600c0db001e 0x10d421c80f31302 0x306e2b58c1a9303 0x8940a6841b0409) (w 0xf144fb81b1015e 0x3ec46f800f1222 0x15bc364888511fe 0x26044338c1b001e))) (q (q (w 0x2be47f852b110a 0x227c625c2250b55 0x13f43dc894f12d6 0x26044338c1b015e) (w 0x221460088ff0a56 0x1a1406d84350872 0x2be4778c331226 0x1a9c4bf8bff07dd)) (q (w 0x2be05785951222 0x23fc5ffc5470b4d 0x1a9c4f188df187e 0x2f843e389930b2a) (w 0x14bc34284370872 0x306e4d788de9803 0x5841e480b10409 0x16440d981b70022)))) (q (q (q (w 0x3c2b58c390b4a 0xf260078bfc8367 0xf242d2c56d0a41 0x3c5fc81b102c2) (w 0x26bc5b888de82c3 0x6c40b0853311fe 0x24442b781b317f2 0x306a0b0c867001e)) (q (w 0x23fc2ca86a713c6 0x240c0b088670a66 0x36c6198913015e 0x19d461b41b191de) (w 0x16a40e986c88367 0x5840d881b30b2a 0x30cc48980af1206 0x16a20b0c8ef01b6))) (q (q (w 0x3c488895f1872 0x14fc0aa85a50a7e 0x36c057890302c2 0x2be61989131822) (w 0x221436c8c01122d 0x151c48188ff1302 0x36e29488ef0a76 0x219a0b0c25906d5)) (q (w 0x5e206dc0db0aaa 0x6c621a8439144a 0x10cc037846d0909 0xc2454685ec8367) (w 0x283432f8339060e 0x3920e9c22f0c92 0x52c080834f09da 0xae419682968793))))))) (q (q (q (q (q (q (w 0x16965a1856f857a 0x227a4afc0db0b4d 0x2f844b58867044a 0x1a424b5c439086e) (w 0x1a1434849818bfa 0x141e2748506935f 0x2e7c512c58d1821 0x1a14348881d1326)) (q (w 0x2a744814a8d8ae6 0x23fc07982230362 0x10dc2ca858d110a 0x6c660888ef0412) (w 0x240c48b87c5183d 0x20c44f8b6d0db2 0x232c0d88867044a 0x2a342fb85fd1216))) (q (q (w 0x23bc4af857301b6 0xc344fb89988363 0x244431986610cb2 0x6c44838a8d0bea) (w 0x6c660888ef12be 0x2dba3e2c0111839 0x36c2d64a8d8c66 0x192432c41b18362)) (q (w 0x26063428980953b 0x19723e2c9110f89 0x193c6038b6f8612 0x2bd43e289f707da) (w 0x18ac36c89170b06 0x24443fc894b0b7e 0x1fe6483843b086a 0x14bc47f8b111205)))) (q (q (q (w 0x181c0e988670a62 0x1a143fc8af91216 0x16b448388cb0bfa 0x74c2c88c1083a7) (w 0x6c44af80db11de 0x1fe632787c483a7 0x16342c0858b141e 0x11b42d24af59222)) (q (w 0xf244cf848716da 0x219c4818083074a 0x6c405785310a56 0x16960e9861901b6) (w 0x18642d28af511fd 0x11ca0e9c95f03a6 0x1e4220447382aa 0x30ac614886709d2))) (q (q (w 0x114c23f804d15fa 0x20f22d2c60d105e 0xf240d98af580f2 0x14c429588671206) (w 0x74c30685a511fe 0x6c606d80af0362 0x30a20d9c52b0d21 0x207434841d389d2)) (q (w 0x240c4b585ac8793 0x232c485808316da 0x2a1c4838c0b0bee 0x270c22d45a58d0a) (w 0x11ac014847f024a 0x2f84485890316da 0x169448388670bee 0x17d435b8917150e))))) (q (q (q (q (w 0xd7434e8691079a 0x253c40987f3103a 0x1ee43df89930de6 0x10dc07384fd0f86) (w 0x1a1421d84350872 0x49647f88df067a 0x5fc22d82090b5d 0x11ac02c807b08fe)) (q (w 0x219c5f0890316da 0x1efc39087f30b4a 0x10e421b84fd0f86 0x17d447f8685086a) (w 0x17f446585f71216 0x76a2d2ca87120e 0x22142d7c22b0b2a 0x25ae07b80fb10ce))) (q (q (w 0x207434886a70b49 0x13f43dc8993129e 0x2bc21a843912d6 0x49447f88df0d0a) (w 0x2be47780db0362 0x10d421c8bf109f9 0x16962ca85a8824b 0x219c442896b8456)) (q (w 0xf3409280f701f6 0x23bc19e80db015e 0x304447f81b111be 0x2bc512895e815f) (w 0x496233847e815f 0x2212233c7a90ee9 0x240a4afc22b14f2 0x219c4af852b17ba)))) (q (q (q (w 0x289447f85730a62 0x6c446f80af0b4e 0x30c4057c8ef01b6 0x36e05789130c2a) (w 0x10ca0d8c4eb186d 0x154c06d48ef8206 0x2652057c0af1226 0x44c47740db89da)) (q (w 0x257e3538a8691df 0x2a1a4e1ca2302f5 0x16fa512c6a707ea 0x29e621d84350bee) (w 0x10ca57cc4eb0a41 0x2be43e244339786 0x2c46324895c95fb 0x19e42e78c250b95))) (q (q (w 0x2fc614482b8973f 0x2ee2081c10303a5 0x2a0428c41d382a6 0x1a0c21c84370d22) (w 0x160c3fc86ce9773 0x1a9c31986c50b22 0x26423fcc6d9122e 0x2f325edc41917b6)) (q (w 0x2bc3fc89130746 0x2ff62ab869a97f3 0x300605783a3157d 0x17f44658083090d) (w 0x30044898bf9120e 0x306e6008c04980f 0x19062c886410d89 0x13ac57287c5139e)))))) (q (q (q (q (q (w 0x1a9c290852508e2 0x240c48581570a7e 0x2bc48886830d02 0x1f1260ecc011226) (w 0x27c44e784cd0c82 0x19d4057891115ca 0x190660d891709d6 0x14923e2c5f5180d)) (q (w 0x148405781570c82 0x1412320c0af02ae 0x2eec4b44c078b1a 0x2074442894b0b2a) (w 0x10e429581b31232 0x23fa48cc43b086a 0x2fe44838919133a 0x245c60e8c011226))) (q (q (w 0x190448187c51836 0x2d7448b46418aaa 0x190446f89111836 0xa241c94641815e) (w 0x246608a836a8f8b 0x652549c1571525 0x30425ddc02d0066 0x10ca414c8ef1052)) (q (w 0x55c4b68afd08a2 0x23fa219c641015e 0x10cc481852b1052 0x2a4c05744338a52) (w 0x1b644ce89169053 0x20a4481852b11fe 0x2e5a219c4330a52 0x2bc21989130746)))) (q (q (q (w 0x15462a889128867 0x20a605783a31809 0x154641486d90aa1 0x1b1431d89cf1595) (w 0x2bc48886a70b1a 0x244a2a8c551122e 0x10c23fccabf0ff2 0x4041b548ef8652)) (q (w 0x20c0cb491184b2 0x11ac2924a938aaa 0x240c48581570a86 0x244c05786830d02) (w 0x27f446f4afd957e 0x264c44284fd01f6 0x14640cc87c70456 0x240c5a1802d0066))) (q (q (w 0x55c0a981491096 0x10d421c8437024e 0x23fc2198641015e 0xb62aa8afd0aa2) (w 0x10e622d84b90b4d 0x15442aa802d1776 0xf22016c6410ff2 0x242a1e4cc0b1296)) (q (w 0xf2448b8681162e 0xe8c48984331052 0xe6c46f839f1196 0x241a1e4c0af005a) (w 0xf261e4843397f2 0x232c1e485fd0865 0xb41d1839f1226 0x10641cb402d815e))))) (q (q (q (q (w 0x10ce1cc83688793 0x15461cc825913f9 0x2e42320c0f712b5 0x258c1bf47f98936) (w 0x3400987de9053 0x2a0a47fc91b0022 0x284450b89038826 0x241e19a832f05a2)) (q (w 0x246e19989cf1571 0x7662c9809903b1 0xdfc1ff80d30ee1 0xd9a4fec37b1746) (w 0xaea541c259069a 0x11da55cc285065a 0x11fc24384cd009a 0xcc281845a95fb))) (q (q (w 0x2e4601a82648a07 0xd9415e83070571 0xc0413c4b9793ee 0x1baa13cc5db0bbe) (w 0x202a180c0ed01fa 0x21d400680110026 0x13a408486ec90eb 0x2fe64e78a369747)) (q (w 0x4e4345896306f9 0xb42600c94f12a2 0x1b2436282f30786 0x20b6416835c980b) (w 0x302e0ab853f0a49 0x253c1bf80470a31 0x50c412881b0ee6 0x306e26084629823)))) (q (q (q (w 0x22f260ec7610f5d 0x2cb43484c1f84b2 0xe7434b4b2d82f2 0x30ae17382b2984b) (w 0x2b42618c39d0f15 0x83c5964ad1823a 0x313636c88c29873 0x1e125d4cba9117d)) (q (w 0xae2627c1010222 0x29ba628c2570052 0x8bc0664a6f851e 0x11ac55a88be819b) (w 0x11144ec823508ba 0x8e41198487090a 0x314e030817e93b3 0x231262ac00d0f09))) (q (q (w 0x230c46086d916ba 0x18e44cc4c319862 0x13341f6801118af 0x14944e989f10362) (w 0x230a62ccc311182 0x2dc462c4c5b8a8a 0x315262cc8c102aa 0x149429084cd09da)) (q (w 0x6142d64c559182 0x16442c18c5518bb 0x27c45728315180a 0x22f262ac8c10d4e) (w 0x17ec2fe88bf1846 0x315662c8c549847 0x308e2fa8c231161 0x2fa462fc3ed13a5))))))))) (q (q (q (q (q (q (q (q (w 0x20c0ca848702a2 0x316462785f51846 0x1e12611cc3118aa 0x27640a588bd15ea) (w 0x1e1630c8083032a 0x1a144eccb9917bd 0x1e145428ba89733 0x2e643bb87fb13e2)) (q (w 0x313c11c82351846 0x22d43428c5518b2 0x1e1662a8c5b1862 0x49c0a08973112d) (w 0x1a445f1837e9753 0x2c825efc237046a 0x20945d4875100b2 0x22e429581b317be))) (q (q (w 0x1864536c8b114da 0x1e1445d868b0bea 0x1a5c4618c31116a 0x22ec3458a6c9643) (w 0x230c61888b50f0a 0x313c0c94a6d8d2e 0x2ea444b806d044a 0x30c445a81270282)) (q (w 0x24642e18c1e9753 0x259433e84450c56 0x4542c68ac11766 0x252c40d81b31172) (w 0x8d41bf877512a2 0x1a2c11c8233046e 0x1a5c4618c31116a 0x1e1445d8a6d1752)))) (q (q (q (w 0x27dc6278be88b87 0x20c55c8815090e 0x230c46085f7117e 0x25962e18b210d2e) (w 0x2a445478083172d 0x96446086330b9a 0x25965908965117a 0x172c32689f717d1)) (q (w 0x20543198659189e 0x17f445f88bd0b6e 0x170c4b288b10bf6 0x1a5c46188c11642) (w 0x225c4ea88b88b87 0x25444108a350366 0x1a2c11a874b0dba 0x259611785ac9043))) (q (q (w 0x20845758329108a 0x193454682d09043 0x173432c836304be 0x22fc45e85b70c66) (w 0x20842fa85fb0bfa 0xea41d288c31162 0x23043c288bb0b86 0x170e2aa8c31116a)) (q (w 0x5e40988b71112d 0x278c43e821901e6 0x1c7c46085310d4e 0x170c42f8b990ef2) (w 0x26722e1cc31116a 0x208645c87858a8e 0x295c46145c38b86 0x185446148458b86))))) (q (q (q (q (w 0xdfa2e1c8450b86 0x150445d48458272 0xebe14c83ae8a83 0x15124cec649146d) (w 0x191436a45458752 0x8dc11a884494db 0x19242f188be908b 0x30cc62645e38c8a)) (q (w 0x170e2e188c5151b 0x2e2a55cc64f0cbd 0x1b64461854d8a9a 0x155c3494b219172) (w 0x2e5e2aa89e08d27 0x13ea5cccbed1899 0x1dbc40987c10d6a 0x8e411b8a1d0ece))) (q (q (w 0x13642e188b301ee 0x2c845cc885f0a5a 0x105c48d865e9643 0x22fc460899d0c92) (w 0x22d459088c50bee 0x1a442fa8951108a 0x22cc50e89bf103a 0x22f248dc52b0b86)) (q (w 0x2e6634e88c5176a 0x2e6448d85fd1161 0x15cc4df881d0d22 0x2c8407b84fb143a) (w 0x8e411b88130a56 0x246e26c85c31166 0x1b142e585731465 0x22f445f86330b6e)))) (q (q (q (w 0x2e662fa85fd0bf6 0x1bcc575842b06b5 0x2e640d988250ea2 0x14ac59088c50466) (w 0x8e411b88130d3a 0x2bae26c85c31166 0xe7c45a842113fd 0x2e662e188b3046a)) (q (w 0x2a1c2ca89d1160d 0xd7c1e680fb10fa 0x2074379894b06b6 0x8cc11b81b3104a) (w 0x170c4598b21118a 0x20c2aa848693a3 0x2c1e2fa84fd088a 0x2ea611585951829))) (q (q (w 0x274458380fb10fa 0x2c844628aeb1162 0x8dc409869d0a56 0x13642e188b30472) (w 0x21f248dc91b10be 0x15cc2ca84fb01f6 0x29324e8c5c31166 0x246c4614a4d8aaa)) (q (w 0x2bae1158c149237 0x217c07d887d13a2 0x246c3b38a1d06be 0x2c844628233046e) (w 0x14ac2e188b309b2 0x2a1c45e491b9186 0x8ac52648bd8bfa 0x22f44588b9913a3)))))) (q (q (q (q (q (w 0x39c07d83cd10fa 0xd7c1ad869110be 0x22cc1198237143a 0x204c40e869d0b86) (w 0x1ee44c987730de6 0x230c295891b0f86 0x2c844628239046e 0x165436448b189b2)) (q (w 0xd6c07d83cd10fa 0x22cc119823706be 0x30cc45848bd8b86 0x16662cc86c89163) (w 0x2c84462854b13a9 0x50444b88b11172 0x225e11b823506fe 0x217a0c8c0830321))) (q (q (w 0x31245604897912e 0xf3448dc54b0b1a 0x26fc4d2835b01ce 0x8cc11b88970eea) (w 0x2c8446288b11172 0x225e42f85c31166 0x246c08783db10f9 0x246e2e188b3079a)) (q (w 0x25fc4b482f316bd 0x23144eac58d1182 0x22d445888b91642 0x10541024897912e) (w 0x21144ea88b4960f 0xf341ad876712a2 0x8cc11b858d12fe 0x2c8446288b11172)))) (q (q (q (w 0x163644b85c31166 0x1b3a422c9c509f5 0x192415588978ce6 0x1a1c45f82ab8c0a) (w 0x16362c686831186 0x2bca2a0cb8b0a82 0x52c06d4605879a 0x22d4342837e81b7)) (q (w 0x8dc11a812702ae 0x1504461858d1176 0x22f433a85209163 0x163445d891b1172) (w 0x170c459823306b6 0x2c5c45f49d5846e 0x22fe2a088c30d02 0x117436789d70bc5))) (q (q (w 0x1a9c4ea85250ece 0x22ec11c8235117e 0x2eac2d742398b1a 0x3ec35586a910fa) (w 0xf3448d88b9117a 0x26fc1af835b01ce 0x8e40a888b10eea 0x163445d8233046e)) (q (w 0x22ec29f85c31166 0x166445c41518b1a 0x8dc1ad8a1d079a 0x8e62e188b30466) (w 0xfbc2ccc63b0d95 0x16545728417139e 0x262c11c45af9182 0x22d434286a713b2))))) (q (q (q (q (w 0x230c0a8885f0b5e 0x18ec33042398a82 0xf6c10c876b0636 0xff44c688b5139e) (w 0x3c4460823515ca 0x54442f823910fa 0x170c45985411186 0x14cc56042358466)) (q (w 0x287407388b909ca 0x22ec119823706be 0x217c2e188b30b1a 0x14c4410423382a2) (w 0x8cc4df881d0d22 0x230c0a8885f117e 0x231411a85f50a82 0xb44334151951a))) (q (q (w 0x8ce21d85b4805b 0x140a11ac43b0951 0x2fbc01642378972 0x10ee61f802c8473) (w 0x36a081c54f0205 0x151c41740db8a86 0x140e1cc8ad28953 0x2ad22a0c5551029)) (q (w 0x17dc59f458d8bee 0x6ce34181b28b5f 0x7622dac55515e9 0xe9448841d9845a) (w 0x178e34588868b87 0x240240ac20f102d 0x17dc59348178d4e 0x217e3458be09043)))) (q (q (q (w 0x1fe2433c5431335 0x1a1c52e44a5894a 0x21f63458c108ff3 0x20a2443c0f915ad) (w 0xd3c2e148298d16 0x22c62fc8b628b87 0x24a2377c5790ddd 0x215a459c5fb0bfa)) (q (w 0x211a45ac8d90102 0x245245ccbcf00d6 0x280a45dc8d900e2 0x241434848bd8b66) (w 0x34c5918770917f 0xd7c1ad82f9076a 0x1bcc4ff837f0542 0x1a2419e87730ea2))) (q (q (w 0xd6a1dac15104e2 0x1bcc1da82a105ae 0xb5e138833d0ea2 0xbec18186e30541) (w 0x22c413886890bf2 0x2c8c06986e68607 0xd7c2e2837f004a 0x1d2c4df894b12a2)) (q (w 0xdc4057833d0e9a 0x17e412186890b66 0xd7a1dac15104e2 0xcf437982d70036) (w 0x19c216bc371015e 0x1b9c225869f09ba 0x26c400f84b11626 0xb5c3fa85c50b82))))))) (q (q (q (q (q (q (w 0xed415182a1007e 0x1d6c384879b1002 0x177c5738371015e 0x16cc34482710bf2) (w 0x1874121833d0606 0x19c2181c1511162 0x19c21dac6a309c6 0x1e5c350844b15c2)) (q (w 0x54425887ad161a 0x1b6c26d8ade8897 0x112c35183b50ce2 0x170425882d90606) (w 0x2bc16b87f50b8a 0x22c430e8ae706e2 0x177c151803f0542 0x16cc34482710bf2))) (q (q (w 0x202432342d982a2 0x92e125835e876b 0x1982225c151178d 0x27141b044db866a) (w 0x1b1c2b983cd09f6 0x8840dc44e38d8a 0x99c0ee81df0016 0x16244db41dd805e)) (q (w 0x16e433f45898d52 0x25444a788288ce3 0xd7c60985c48d3f 0x5e44b089468dc7) (w 0x1a0c34389348ee3 0x202609c817a8f2f 0x160c2c8892d168d 0xbcc6028aca9053)))) (q (q (q (w 0x25fc36289f10ca2 0x1a9c4968b531052 0x230629f89649053 0x21e447e8a5b115d) (w 0x19b41af48c391da 0x1b414382b8918b 0x3c00481229203 0x4b422f89f28247)) (q (w 0x24160a88bd10a26 0x1d74488c7e10b45 0x4f41a2837e9237 0x1b6c38680fe925b) (w 0xb54127470d82a2 0x1ce088807285ab 0x4e44c0869f1035 0x2a040d9498d8a5e))) (q (q (w 0x23ca4eacad51337 0x2492479c6830d0a 0x23ce47988fb0d16 0x4400680131021) (w 0x50c386485590aa 0x16aa4ecc139027a 0x14cc60349f38b26 0x1bcc4a587649407)) (q (w 0x3dc3488825103a 0xd2c2194a1d8a62 0x29762358a628867 0x298e099859f0a2d) (w 0x146a540c7a708c5 0x84c0be451b867e 0x54404e4a8d8266 0x29860a88a60813b))))) (q (q (q (q (w 0x2b8a54bc151152d 0x5444d84ab582a2 0x1b6e0a886da9363 0x1b7a003c151000d) (w 0x54437546df82a2 0x1b860a886e08dd7 0x1d6a373c1510dcd 0x5443ab475b82a2)) (q (w 0x1c260a887088eaf 0xb22385c1510e15 0x54459442c982a2 0x1c5e0a887169583) (w 0x4ba569c15116b5 0x54459d412f82a2 0x2b5e0a88b1495ab 0x27f256fc15115d1))) (q (q (w 0x54441649fd82a2 0x5460a88300905b 0xc0647a85f711ed 0x2b8643c839f11f9) (w 0x16dc14486030bd9 0x1704258863095c7 0x2ba612185b3117a 0x19437bc6db0ded)) (q (w 0x934373873a95eb 0x2b042af8c1c962b 0x1dc2560c9930f52 0x3cc590c68b0272) (w 0x2c9e37584989647 0x275c1bf866d0bb9 0x13b40ae85209653 0x2cfe121835e9677)))) (q (q (q (w 0x251a5a3c39b061d 0x9842e94b5b8a5a 0x1c4636f871084c3 0x1dc610981330ee1) (w 0xfe616582cf07f1 0x1c325afc3990de9 0xa04504470d81a6 0x2a92504c3951212)) (q (w 0x1b5a5b1c1110736 0xf6c6104b99939e 0x2b461cc8ad09767 0xcf4345813906f9) (w 0x2f7e2ff85ec978f 0x2f863d687a308c5 0x179e4c085e71049 0xde24ffc27113fd))) (q (q (w 0x5f25f1c2710262 0x9c44c64bed8422 0x2fbe13882a4931b 0xe461c78bd30721) (w 0x2a020cdc19b0b81 0x19bc42f4a818dd6 0x2e442e54bd386fe 0x1445394b918b9a)) (q (w 0x301e1e6836c94e7 0x280a608c58f0b55 0x276c2904a0389ca 0x304e1a5838e93b7) (w 0x30762c6851106f1 0x307e19f83411569 0x18a611c3dd06c1 0x30744c646f78dee)))))) (q (q (q (q (q (w 0x275c412877304e2 0x2ad4150498d9036 0x30fe11d835a9863 0x2b4a624c24306b5) (w 0xc8c1534c4d8dce 0x4e413c4c4f847e 0x16cc34085af0a22 0x4b4074817a84f3)) (q (w 0x91422485c498ab 0x9cc230858c98b3 0x1d5c13786e084e7 0x4b409b86ea98b7) (w 0x318e1cc894298c3 0x4e401f803d17a5 0x2f4e02386ea807b 0x29020d1c3bd0345))) (q (q (w 0x20c4cf41198232 0x199e33385dc877b 0xd6c150833b16ad 0x309a520c6f30ea2) (w 0xb5c1514c278a86 0x5ea16bc2430b66 0xa92632c05b026e 0x118c01f8c67808e)) (q (w 0x144c022870c98d3 0x14ac26c868313aa 0xb40d9881b129e 0x1ac420783ca98d7) (w 0x285c1688013034e 0x29405480ab0faa 0x2cb2207c6250696 0x1ac634182130266)))) (q (q (q (w 0x1462636c44b09f1 0x31be63086eb08c2 0x1264226855d16c1 0xc4414a4b618f3a) (w 0x1064188c205009e 0x24da638c2210792 0x1d8a639c88f185a 0x16fc4098ad50782)) (q (w 0x16cc48286310d46 0x3a407a8c6f100a 0x13e2351c4d9129e 0x2ad225ac447096a) (w 0x5c462782a50d46 0x3a407a894f17a2 0x23f463888ae8d47 0x21ea56ac6d9112a))) (q (q (w 0x165463ac8830792 0x16ac152826915aa 0x10c4104821302e6 0xcec1a483bb076e) (w 0x1fe20b9c7510f22 0x10c422f84c902de 0x1ec41df83b90f5a 0x5cc40947b18ac6)) (q (w 0x1e4434186a30f62 0x12d41ab88250ea2 0x20744c9894b0b66 0x1b8437384d90a56) (w 0x206c4eb827301ea 0x3cc36c8c730366 0x1d54409417381d2 0x5cc163c621058e))))) (q (q (q (q (w 0xd5c26c8683000e 0x9cc2d980e901ea 0x31cc0d9881b13ae 0x24c20b9c0f30db2) (w 0x131432347559052 0x208414d8aaf0b1a 0xbec402880f1626 0x18ac1fa86ca85f7)) (q (w 0x29e444289170ae6 0x31bc17d47b19612 0x253c3d887f98d06 0x3d4079881b13ae) (w 0x252c2d984b501d2 0x14ac0d9881d1326 0x165450c4a7989b2 0x2b5632385dc9433))) (q (q (w 0x10c4584c2090b55 0x204c1a483bb076e 0x1b9c3ee857f0abe 0xd5c4a7868318de) (w 0x1f4a63bc5b30ae6 0x130c2bf85a30f3e 0x4b45ad85190ac2 0x20943c8868318ee)) (q (w 0x10d4358881b129e 0x13f422484fb095e 0x6cc40e899309b2 0xa745574c778a56) (w 0x31da63cc61d163a 0x6cc40d89d704e6 0x241422f8b2a98ef 0x1c16384991657)))) (q (q (q (w 0x15dc596812d18c2 0x9cc36c8c770432 0x275c4a786830b66 0x12bc21a83571036) (w 0x136427e844909f6 0x14ac0d9881d1326 0x31ee11085aa98ef 0x89c2d54c7d8ae6)) (q (w 0x5fc030885318ff 0x22a463e888f0432 0x1ac4412872118ee 0x264c26c84fb0ae6) (w 0x31de29581b3103a 0x226263ec21d00c9 0xd2c29586b118e2 0x1d0413c4c819192))) (q (q (w 0x16bc09689050dbe 0x21fc10c8577165a 0x31dc46b88d51902 0x206c4eb894f0d06) (w 0x112427d84af086a 0x20744c984d909fa 0x208213cc52b0366 0xa7c2b084c3161e)) (q (w 0x4b462a8b5b0a32 0x209439086830ff2 0x10d440d89d7129e 0x13f422484fb095e) (w 0x6cc40e899309b2 0x2cac3d645af8a56 0x136400386e1058e 0x204a3fcc9d7129e)))))))) (q (q (q (q (q (q (q (w 0x20844d886b9068e 0x2d6c28c829f0986 0x15d43fc812d18aa 0x1a0c2d982730b5e) (w 0x253c4a588250e42 0x12bc21a881b13ae 0x136427e844909f6 0x14ac0d9881d1326)) (q (w 0x1f642bf429f863a 0x31fc45443478ebe 0x9e4194829f10a6 0x13ec2b986b106ae) (w 0x6cc40e899309b2 0x1f742bf42798a56 0x14642898c610ac2 0x12bc21a881b129e))) (q (q (w 0x264c26c84fb09fa 0x2c5c42c429f903a 0x89c58b88ae8b5f 0x184113c5ab0b5e) (w 0x117414f821902fe 0x209439086830906 0x111427d85730d62 0x20744c984d909fa)) (q (w 0x16be303852b0366 0x31a4429c4910afd 0x1e9c3ee829f1363 0x5ec0bf8c610432) (w 0x1c8434185af00b2 0x12bc21a88250ea2 0x136429584fb09fa 0x17540d9881d1326)))) (q (q (q (w 0x136427e84490db2 0x14ac0d9881d1326 0x1e9c3ee89b08b5f 0x15cc35882269363) (w 0x20744c984d909f6 0x1b64194852b0366 0x168a113c2790b5e 0x15fa13cc4c30f3e)) (q (w 0x1e7e3e985af8db2 0x13ec25786b104f2 0x264c2b084d909fa 0x9e629581b3103a) (w 0x2d6c28c8b2d0432 0x253c3418227024e 0x14ac0d984d91036 0x126437e8064844f))) (q (q (w 0x18945ae88da961f 0x89e11388c90db2 0x2f943f2417382e6 0x5640af84190daa) (w 0x1b644f98a1911fa 0x2c6c44a4b2b8c4a 0x1b64595888317cb 0x21ec50c88ae9657)) (q (w 0x8ec0b986d91656 0x18c421888210412 0xd241dd82c1076e 0x1e4435185631026) (w 0x175407388250ea2 0x125c63788050dce 0x1ec43fc8a630ab6 0x9cc07480f30db2))))) (q (q (q (q (w 0x12d411380f513ae 0x16cc40e89931296 0x206c4a7852b06ae 0x5ce26c86830366) (w 0x89c0b986d914f1 0x146402d8c6682e7 0x10c2351cc610dd6 0x9fc16282fd07d2)) (q (w 0x5bc0b88c4f054a 0x1464261846285fb 0x1d0417e8b5b0f63 0x3cc37086df0efa) (w 0x3d407486a30f4e 0x130c63442fd89b2 0x1df626c8b5b0a32 0x1df409b86d905f9))) (q (q (w 0x136434186a30f4e 0x20943a887910a56 0x3d40d9881b129e 0x9a41e442fd81d2) (w 0x5c409982a5113e 0x2bc5dc834b024e 0x6cc41287510a56 0x24da17ec35705fa)) (q (w 0x1b523bec88f1432 0x22bc3fcc6490832 0x10644ce4a7991fa 0x29e450c888310f6) (w 0x4cc151823b0efa 0x1d444ea877d82e2 0x3cc07381b3104a 0x2cae30f82c69433)))) (q (q (q (w 0x28643d880e70ef9 0x1b7c3d3874104fe 0x14ac26c86830dd6 0x206c4a788250ea2) (w 0x3a407a80f30366 0x10bc0be477d863a 0x14ac3be813700b6 0xbf40d988250e42)) (q (w 0x181c599477d8db2 0xc6c3be890b0f63 0x5ce113817305fa 0x3cc43f8c2d175d) (w 0x5ce0b9822705fb 0x22c4496861d164d 0x2c743ae422784e2 0x118c49687a1053a))) (q (q (w 0x112401e82271502 0x13f44048561095e 0x2094390877309f6 0x275c40e894b1326) (w 0x136442f84c30472 0x253c09c8b5b0a56 0xa7634181b31036 0x22c437084030769)) (q (w 0x206c4eb8273131a 0x3d42618a80876b 0x108c152477d81d2 0x4d4137805b06f2) (w 0x3d407483b50efa 0x1d443908773053a 0x217c2618239104a 0x4e45ad852b09b2)))))) (q (q (q (q (q (w 0x1a0c0d9881b129e 0x87401e8b0e876b 0x20242b084af0892 0x8e427d84fd12b6) (w 0x14ac26c885f0986 0xbf4341813916b6 0x264c40d894f11ae 0x20943b98721103a)) (q (w 0x5ce0b983b50366 0x9fa11cc3bb0691 0xbf615182a705ee 0xa7c3e984c30eb1) (w 0x13f425785610afe 0x20744c984d909f6 0x1bac02d817a853f 0x11c15143bb98c2))) (q (q (w 0x4dc02d85190847 0x8440d186e49217 0x1940958345042e 0x126439286fd0dd6) (w 0x15842578449007a 0x13ec27e895b1012 0x14ac26c885f0986 0x85e341813916b6)) (q (w 0x263612782c10691 0x4dc50cc12d0895 0x12bc4a78513086e 0x23d45128882961f) (w 0x315621782a6944b 0x319e00f8027164a 0x23f4457834b0791 0x13f46338b0e98ef)))) (q (q (q (w 0x20943a8872109f6 0x1a0c295881d1326 0x27540d9881b09b2 0xa9415f827e9903) (w 0x320e17e82d5049e 0xafc16d840d0861 0x103616a824f0582 0x28941a58c2d18e9)) (q (w 0x321436c8c76990b 0x1cec20682a304d2 0x5c436f86e70f06 0x320407980f502de) (w 0x1d443c8817306ae 0x4b409c8127104a 0x10dc4ea8133026e 0x1364341852b0a26))) (q (q (w 0x5be0d9881b129e 0x112a3a4c74905f9 0x31523c1c12d086a 0x2c9400f8751004e) (w 0x13f463284af0f06 0x13ec412872102e6 0x20744c984d90a56 0x10bc5924c558366)) (q (w 0x31545848b2c98ef 0x136434184fb0ae6 0x6cc40e89930a56 0x1f4c07985ae98ab) (w 0x4dc07a80e90db6 0x12242d145af8aba 0x4cc0b7855d0b5e 0x3d407486df0fc2))))) (q (q (q (q (w 0x1e0a2d7c13718aa 0x4cc2d14c81826e 0x122c09b86df0fc2 0x16bc27c8c810912) (w 0x264c0b9852b09b2 0x3d40b781b3103a 0x320a2d7cc5501d2 0x1f8c2ea87370e8a)) (q (w 0xd5c2d18c710fc2 0xd2c44f8495091e 0x5c42d78885015e 0x49c09c81370266) (w 0x6cc412875102e6 0x315407a80f302de 0x1bac16a890a82e3 0x242a247c73d0d46))) (q (q (w 0x2cac39c8007049e 0x168a161c94f0586 0x3a45dc848f0fce 0x5cc412875101ea) (w 0x5c428c84c306ae 0x1364341881b129e 0x6cc62a816f0aba 0x8b42d544958a56)) (q (w 0x25f444a88590b5f 0x15e454680610eaa 0x3cc39082c30932 0x3d40748bb9091e) (w 0x20943a8881b129e 0x136429583570366 0x2a02161c5730d06 0x84c202813517c6)))) (q (q (q (w 0x1dcc2ae84950586 0x5bc28c84c30e42 0x3d407481711772 0x209440d894f18aa) (w 0x136429581730366 0x122c5b041358d06 0x146426185a3092e 0x2ee424787e702de)) (q (w 0x315407a80e902e2 0x20943a8881b129e 0x264c341835702e6 0x14ac26c81b3103a) (w 0x2fbc16a82a282df 0x1b9c540873b04e2 0x123e30684828587 0x111422e86d90eaa))) (q (q (w 0x20744c984f900b2 0x1a0c40d894f0a32 0x20943908a8d09b2 0x4d40b7852b0366) (w 0xa9209ac17102e6 0x31a0b7c2a305aa 0x22e405281ff03aa 0x2c1a052c847179e)) (q (w 0x6a404c82d1081e 0xdb40ed81df04be 0x285c60187d48133 0xa4414781a7179e) (w 0x10641e48c710402 0x5cc469887f0442 0x49c29586b11132 0x275409c88c90696))))))) (q (q (q (q (q (q (w 0x112a0b8c625026a 0x8640b841a7803e 0x4b409b81a702fe 0x1c84465817313aa) (w 0x13ec27e84af104a 0x20744c984d90a56 0x112a0b8c1350366 0x13f425788cb02e6)) (q (w 0x20744c984d909f6 0x4dc096852b0366 0xd2c04c41a9826a 0x105454d40998c4a) (w 0x211c0528099142e 0x5c00f817f043a 0x49c09c88c90352 0x2094390817311a6))) (q (q (w 0x136427d857309fa 0x8840d9881d1326 0x4d429586b11132 0x7c4fd40178c4a) (w 0x26628c817b0986 0x21fc52f8b1b11b5 0x26409c88c9002e 0x1ac444c81710ac2)) (q (w 0x235c46581730d06 0x206c4a788250e42 0x14ac27d84fd095e 0x6cc40e899309b2) (w 0x158404c4017826a 0x13ec27e84af16b6 0x2c6c5d740a589b2 0x122c2d141719192)))) (q (q (q (w 0x5c444c41a98912 0x75609a81390266 0x118446a85b70525 0x232c22581db8072) (w 0x5c41b8845d11a6 0x103c10387d482e3 0xa3c177826305a2 0x17bc2e585cf108e)) (q (w 0x5f42db8601043a 0x31bc01c803f11aa 0x6a43f087e70dbe 0x1a0c28c845d1196) (w 0x18942558899088a 0x130c36f89108353 0x122c0d481db03ff 0x234c465889902e2))) (q (q (w 0x14ac28c845d16b6 0x5c626c8683129e 0x5c45468059091d 0x1c840b988d3088a) (w 0x21fc07480f5104a 0x146422e801701e6 0x206c4a7852b03aa 0x4d426c86830366)) (q (w 0x232c3ac879e82e3 0x253c28c84c311ae 0x236a0b9c55d0d06 0x15cc0b98579139a) (w 0x20744c9817109f2 0x2d6c00b80f310fe 0x206c4a7852b03aa 0x4d426c86830366))))) (q (q (q (q (w 0xd841ec8ae8802f 0x264444d41358486 0xcec09a88dd02e3 0x157c54085b31026) (w 0x10dc341857f0922 0x90c35f8360826b 0x1b6409a4173943a 0x4e4093894b0de6)) (q (w 0x13f42578133026e 0x1f7440e899309f6 0x144c21b83bb100a 0x206c4a784d90d06) (w 0x209439089d5025a 0x6a60dd852b0366 0x264c27e8b0f09f5 0x27540d9881b103a))) (q (q (w 0x6a434184d90a56 0x2a0463c84988353 0x206c4eb881d1296 0x2c6c47641d5886e) (w 0xd820edc8dd1136 0x81e121820187b6 0x252c379813503b6 0x12bc0998139024e)) (q (w 0x20143ee813709f6 0x1a0c28984370776 0x2754096881b129e 0x136427e88250e42) (w 0x14ac0d9881d1326 0x2af40b98880826b 0x20943798683026a 0x264c26c852b09f6)))) (q (q (q (w 0x4d60d481b3103a 0x6a64418be510f5 0x4dc09681350895 0x1a0c289843713aa) (w 0x13f4257881b129e 0x264c26c852b09f6 0x13f463381b3103a 0x1d44390852b09b2)) (q (w 0x6cc40e8993104a 0xa4e36c81da826b 0x4e41d8813501ee 0x5b400b89d50266) (w 0x4c40641358d1a 0x103e24b857e8777 0xa7a20ac29d03b5 0x90c1b0861b07b6))) (q (q (w 0x20943798683143a 0x136429584fd086a 0x12560d9881d1326 0x14ac24a86b10829) (w 0x23a43c18098882b 0x26621a8c65129e 0x1c8424acc651431 0x13f42578435104a)) (q (w 0x20744c984d909f6 0x187c1a088128957 0x5ec05281a70c42 0x105404c84ab034f) (w 0x319440d894f0d06 0x10d42b088250e42 0x14ac27d84fd095e 0x6cc40e899309b2)))))) (q (q (q (q (w 0xa5403a85e4882b 0x13c0598bbf101a 0xd4c36b82050626 0x5c420c898f0cee) (w 0x49c6308499097e 0x1462059c89b11d2 0x226c11080b304f2 0xa7444088dd0d62)) (q (w 0x2094379868302e6 0x11142b0881b129e 0x13ec27e84af086a 0x105455e84d90a56) (w 0x20744c981350762 0x1a340b680170366 0x69c21a84948167 0x1584632894f0132))) (q (q (w 0x13ec27e84af086a 0x14ac34180b309b2 0x20744c988250e42 0x4d400b81b31036) (w 0x3dc09981da8133 0x298c0ed40b3876a 0x16c54681da82e3 0x23a446f84990dd6)) (q (w 0x5f20b8c68302e2 0x16cc3be805b1612 0x14642618171096a 0x1a0c47685950166) (w 0x2094390852b09b2 0x253c40e894b1326 0x3a450a81b31036 0x1b641da80f711be)))) (q (q (q (w 0x1a9c4b886c48167 0x2cc50a88ed0b2a 0x5c09a86d901ee 0x441dd40998132) (w 0x1c8463b40b3801a 0x3d427e8027054e 0x14ac40e899309b2 0x17c0d988250ea2)) (q (w 0x91c1b040998132 0xf7445f413587b2 0x2c6c4c888db0676 0x231c07b83b102e3) (w 0x232409386830a56 0x275409988990272 0x264346816d002e 0x69e303848282e7))) (q (q (w 0x2cb4123c03f18f9 0x1bf4630851902f6 0x49c0b842798d06 0x9e424c84c30a32) (w 0x1a0c22482171192 0x209439087731046 0x235c465881b129e 0x136427d84fd095e)) (w 0x20744c981730ac2 0x1ac444c83b10366 0x3dc346816d0a56 0x5ce04c8017118e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(11,54710091988563471920439321),(22,548888),(23,125355601207437),(30,6937351642939786918192336760545287),(43,7932847631706153353351),(57,65288783476248604302254213),(63,7969709596305985274001),(76,50779349004302458756079641),(77,4462669916623847844076646281920645),(78,389300641935207681905832873525591345864708),(82,31243389005767659297109763554034080070630761480212),(87,1491011),(89,8634058124478226268212),(98,6494006103054195196039),(101,788217905452007564),(102,792717656788680840),(107,130869245464505973024653331),(109,127008022667411),(119,84628054144112147782762501),(129,125908376821907),(133,65288783422205409042309253),(140,8449599696438547423365),(145,954862087519248519),(146,1044962121640173764),(148,84628054382804577703632915),(149,11437512784544503373843),(151,8052809885671217246535492279984153),(154,1387164214124453908),(168,15089819494550180372486),(176,8449437547608159887508),(181,7896021713497137275014),(183,6004316231099598000573751083728900),(184,2051917672874416642005341363431094332764258324),(185,50779349004310155472052249),(187,1866199586675566982899421140910088),(200,7969754636150751019156),(205,267426484283635801780595769380),(209,10404369016175280226331),(211,127006882168968),(212,702629715214843932),(213,1126020867819806867),(215,16980344893),(216,120411020517511),(217,1693419987324821589),(233,65288783485265699161669767),(234,305336283980091446362362053680889561478677446761955332),(236,923324245609709713),(237,810716106271916062),(238,37887460549781589250162963966414004372),(249,15200531496286605164612),(255,235235810914898493923309699076),(256,1387137824704405524),(259,11363649242107258052628),(267,2630018293968935261291329570106953346507667367636290969620),(271,74959894786179616807723128),(273,26297272838392927807053849),(275,267915722026312647370910082562787217868614371035365380),(281,222108194734179),(282,224307217989731),(283,125359158239381),(284,14905252968024146075666),(291,79791723712386121001410564),(293,11363649242107861958661),(294,10773348923201055662084),(295,10773348927599370608644),(304,8707908163811694452869),(313,108203325431501441642864647),(317,10847144907794660253702),(318,10847144912192706764806),(319,10847144912193109417990),(329,810714457004474398),(335,34438015136442600293483020066534850567456130498564),(341,2040039),(353,27038940065497935760720324146815004708817416011780),(355,8377625554006827912571315661733906),(356,1806001728584532012),(362,10773348927599706152964),(363,589428548463732511108972005697780283940902),(364,59488956659663841706005026728650768388),(369,128452353101016640017170444),(374,113260906135695),(381,4549839325455166303166489105332331455929786409),(382,6004321182859828938078344638955526),(384,8486529194685113376822),(385,886396201694690895436865437737),(386,130870278536229392593764366),(391,828762948898250902),(392,69520245147285744533102742),(419,307041169708493860410606764060),(420,14905230450026009223186),(444,1396149973036613654),(448,1396220891536605206),(449,17282053251296826546188019068156821526),(456,69520245219352135872135336),(471,1116994424628510761),(478,118760544739481),(484,824256599485046934),(503,1139539361270186141),(508,103915929854108),(518,53175570360637804227982111391946620932),(519,12839492380485755699228),(520,8634116659177344802952),(529,89464347894028006462652423),(537,846777347407683732),(540,1026939476524966020),(541,1531272257522393141),(542,108311694327940),(543,109411205955716),(544,116008275722372),(545,124804368744580),(549,30225949706249592599789572),(550,1459221259950268420),(557,1026937276964839556),(561,1468229558850871302),(563,11474424317879643684914),(569,972895730904801415),(571,1035945575865442438),(583,125907370541192),(588,15053020595190753755202),(590,112709740839044),(592,113809252466820),(594,138554036224207),(595,120406322233476),(596,15369674888),(602,7221379649562506723196548432937037),(621,129757942751377),(625,5132068671073385674467250186518548),(632,981902380739747986),(640,102762421323925919113617413),(641,824258248953725061),(643,990910679572709523),(650,12617996333166656798742),(653,11363577188362718978073),(667,136904768676053),(668,968391031027835033),(670,16711983319),(672,15503401095),(674,136903627546777),(676,16711852216),(678,2040021),(680,1031424932129874068),(688,12544213862120780636180),(691,126035018123768025208995866),(695,574473698252265855907775185030),(696,8560118007651766665352),(708,139102919237789),(710,13208413748962578186278),(716,139102986404013),(717,9335169515514481582200),(722,139102717739165),(727,14765236369),(730,15369183365),(732,15436906723),(737,1031423831812808851),(744,9335115476717939490980),(753,1396163716932059167),(755,2454429084098647300345526502080548),(770,139095536541757),(776,2040037),(785,139102718173332),(786,235),(787,127557845958789),(788,118211593429015),(792,1639378441399271468),(800,84628017489329076144701465),(801,1135037413527748780),(803,201218077605934),(813,129757943226544),(819,108203399286036679835312166),(824,1126026365982359730),(841,16712007833),(844,136904567357624),(847,124825059259460919339827222),(850,1751968433023172666),(856,36573843362474462166589460),(877,1751936540138848260),(878,3481897),(879,1769950938648330244),(880,1787965337157812228),(881,257522057164172478927826354196),(882,129660319644891343849947155),(883,1823994134176776196),(884,3318039),(885,1842008532686258180),(886,7748447747163028619411),(887,126035128849273411341033549),(888,3514653),(889,3547445),(890,846777897297813668),(891,19948161548430509430849540),(893,3252489),(894,3350793),(897,3350799),(898,3481873),(899,3547409),(900,1751958533056086060),(901,1769972931565568044),(902,163423802254450953630540414980),(903,3252501),(904,163424406791147737239764647940),(905,3252503),(907,262470492037476332793191841836),(911,3514649),(912,3547417),(914,3350811),(915,3416349),(916,2793757),(917,131407344517292),(918,3547421),(919,3383583),(920,3514655),(921,3547423),(923,3219749),(926,3350821),(927,3186983),(929,3252519),(930,3285287),(932,8296238419832624837505483630772230),(935,2109588490735310590562870363340808),(936,3547433),(937,126034501461787381667758092),(938,15301836900),(939,1783483730447679532),(940,14352044320389790793794),(941,1819512527466643500),(942,14499618272979467206722),(943,14794766178158820032578),(944,14942340130748496445506),(945,124826092304153396034289690),(946,881506399244266231986032812052),(948,2531609),(949,18740564052032768300023828),(952,292182262275129505533585989652),(953,3547447),(957,8634116660276118233255),(960,3187007),(962,2072789),(965,2039992),(968,3547457),(969,3187015),(971,136354877857879),(972,3285317),(973,3318085),(977,3252551),(978,3285319),(980,15385134061506068627506),(981,1837536825943212090),(982,14610298737421724516418),(983,1819522427433730106),(984,1892528),(985,3219805),(989,1126024165750956215),(990,12581242475300793319484),(992,3514709),(994,8523224525002509721750),(996,103669742931986839857840166),(997,12581165904211053658180),(999,3285359),(1000,3318109),(1002,756685010740740136),(1005,1026900988382969956),(1007,954843394345042004),(1010,1134987379439861884),(1012,963850593599782998),(1013,819735405523927094),(1014,1035908187637710950),(1016,3514711),(1017,3481957),(1019,2941225),(1020,15503646879),(1021,3481959),(1022,7221164273386175812283920135528516),(1028,84628054391824420939399176),(1029,684627416702812184),(1030,810728206269186100),(1032,657604719426961424),(1033,15237560108916392214578),(1034,3209981195945246973981),(1035,1130504673687732372),(1036,107598382910851808959569961),(1039,1866192158128120523177374324523020),(1040,4464598511229095051300),(1043,126034354072493372836585513),(1044,16980410468),(1045,138548934582325),(1046,51177427936563469212387987540404125700),(1047,125908578640008),(1048,1117012568181407864),(1050,3121473),(1051,1044961022127964293),(1052,11363577185613537116185),(1054,125908578009221),(1058,11400502217102437531668),(1061,887309742174822532),(1065,12839492372788234780700),(1066,981897982155816976),(1071,103366404595866019574505497),(1075,14429659271),(1076,9150409303414520447096),(1082,981897982155882520),(1086,113944505517494023846510599),(1091,2048751176628746425861783922286597),(1099,1949923),(1104,711649014467035166),(1112,13208364209366676987945),(1113,1035953266741813289),(1114,1116968032187777040),(1115,12654997893409333985302),(1117,9150242661430939549736),(1118,107598235332395619655786537),(1120,14429659281),(1121,9297717489193711812632),(1122,1387163114612752404),(1126,9335083946570060996764),(1136,76170776073269245562290324),(1137,9187433413538822389784),(1143,11806195463339110563857),(1144,130857454837965),(1145,136353804632183),(1151,981901280825409620),(1152,70124486763719268796407943),(1153,9224218816401206665373),(1154,2096542207671053905721006649448592403062715895584928088068),(1155,8633891475346074869905),(1156,8633904989444767056022),(1158,972894631594459205),(1162,1116972980930379896),(1164,7859141737249454194841),(1165,32040039506528530462162974),(1169,981902380337037398),(1174,11437512798288398827539),(1181,1139547057448984696),(1184,828761848849604741),(1185,855785096552554646),(1186,6936804533563372576901),(1187,103367511432038939215175702),(1188,6383316631413488566420),(1189,3416421),(1190,11363577188362450542617),(1191,3383639),(1192,3383607),(1193,26598397344524330000916488),(1194,2393542236369772647757286555721750),(1195,3416445),(1196,26296424243129542303277076),(1197,84628017489329074735357972),(1198,1949907),(1199,16980418748),(1200,2810137),(1201,12617996333166656643094),(1202,14496768145),(1203,11437373172956055117855),(1204,16980476124),(1205,139102717714585),(1206,14430101654),(1207,972894631594729605),(1209,7969822189595405762696),(1210,108203214782563847118823494),(1211,14563606552),(1212,990909030104211609),(1213,1044961022799683748),(1214,16980418780),(1215,16980345020),(1216,13872496534515737878569),(1217,2393557092557860909359176994029588),(1218,833265447134494760),(1219,139102986346669),(1220,128658364006559),(1221,2548021),(1222,8194816467083355486296141260275716),(1223,828762947891486870),(1224,828762948696793238),(1225,3416405),(1226,1040450275608510614),(1227,833250051756556328),(1228,16980476092),(1229,1544801199621595221),(1230,16980435134),(1231,118760544739464),(1232,75867068878839691840135316),(1233,689132662241525788),(1234,1387138925356941332),(1235,139103590645948),(1236,959370087072440467),(1237,118210855846020),(1238,6936804533563641110676),(1239,1693419987324829751),(1240,555390006766091927471543128739875767263260),(1241,70125040170545079710187655),(1242,129757875667113),(1243,1139548159443640477),(1244,833250047327371304),(1245,6825997952930667626524),(1246,1053947328648847525),(1247,3416373),(1248,833258850064728118),(1249,12581075788782494711816),(1250,2793781),(1251,119307280253014),(1252,2924885),(1253,2109620692289638961272484285153300),(1254,139102986346653),(1255,128655679742124),(1256,828755250706063508),(1257,139100704653470),(1258,4464580491881843695638),(1259,3383655),(1260,215421516141055859897210675204),(1261,7969961814929762992278),(1262,16980312269),(1263,126033763704625420093005844),(1264,14496817305),(1265,139104999612573),(1266,130857454641349),(1267,139103791587497),(1268,75262642718388286111776792),(1269,1017933926403367090),(1270,1387154318989631508),(1271,10921215642752396894246),(1272,2072814),(1273,13758627997),(1274,1121496924677243028),(1275,1139539361270243502),(1276,1387141674270367780),(1277,262473514794756239832709087236),(1278,3456776136663793465656812243666798028146130948),(1279,93696104915640006664953897),(1280,7563885732482690171016),(1281,139102651064516),(1282,93998336303003415255498774),(1283,89464348029142593159110694),(1284,70729171038966764644147350),(1285,1139534965237235890),(1286,15973810349),(1287,9298230998519359766732),(1288,16845750444),(1289,217903744076384856869003640854),(1290,810733700538114069),(1291,1053946228801650845),(1293,828761849185280148),(1295,1121499673590669476),(1296,9335097462319832473764),(1297,2793753),(1298,9334872255941728190492),(1299,1949759),(1300,84931392655893696445202454),(1301,26297272838392927807021076),(1302,12581075792630986752020),(1303,227807566732857297717214494740),(1304,8412562077158187901096),(1305,12544673229832528240722),(1306,1396163716931960863),(1307,16980492478),(1308,11437512780696078565398),(1309,8560320698775009263749),(1310,103367511405016790554009622),(1311,779210706197266572),(1312,71948319382814658372176848772057604132),(1313,1126024165952250003),(1314,9297978755151536250903),(1315,122407650373614628820762655),(1316,7969822190145430036613),(1317,53199193175658590463164552),(1318,828755250907390100),(1319,103368729025234195102449734),(1320,76169374120719644240347284),(1321,15973343399),(1322,1400652473018236948),(1323,2040040),(1324,16712007895),(1325,100617461948569),(1326,127008291619031),(1327,102763306749625409193877524),(1328,2150128559605231334346751075393563),(1329,846786653540582525608260788249),(1330,972895730301067411),(1331,9150553435095270719608),(1332,292182262422707962826025254932),(1333,896317493198864519),(1334,1556591),(1335,8781695141208258961583),(1336,995397782700515474),(1337,7969822193993922060423),(1338,103065279950113134065795094),(1339,65288783476258500376731781),(1340,1135034108012314654),(1341,1130506872912519316),(1342,6896645719727749085467777490894916),(1343,8523251547150365376687),(1344,30830486412040401280090116),(1345,8449455565305607004329),(1346,15503909032),(1347,139105000005820),(1348,7932928701997742473352),(1349,7969952822025031950489),(1350,10330573045875393896456),(1351,1022420481855627428),(1352,1022418282630906004),(1353,828755250907390102),(1354,15973785776),(1355,3166850113202627131669033295454382120826470417),(1356,8523224525002509566087),(1358,15839592679),(1359,75564874317425281745617030),(1360,841827942096867203839190163524),(1361,1135011021691650204),(1362,8449437547608159715461),(1363,1076461478293684399),(1364,1139511873076871343),(1365,9335106447526036168885),(1366,626473528607488226524638052502),(1367,108203214782563847118823462),(1368,963870386419851397),(1369,8633904989444968382614),(1370,2150190453584585897409895756611588),(1371,1071970524056510609),(1372,15570952368),(1373,127008089636999),(1375,16711614617),(1376,171550077709074456614355968252598698018700844874648557318087688196),(1377,102763306749625409194074141),(1378,1071984270167023814),(1379,7969952822021810364549),(1380,138549069291550),(1381,1556652),(1382,118761685508231),(1383,128654538801311),(1384,7859137233649826865285),(1385,1819512527466668073),(1386,7424248315671788772765056907984934),(1387,3099395315889445421062),(1388,3210003715043230998548),(1389,3732416506929978754610264835981447),(1390,846777897163571333),(1391,3456776136663793465658928048318557219538911236),(1392,9297992271997732044824),(1393,1071983720276615337),(1394,2072766),(1395,13208332683068297371689),(1396,7383678546517717019819654160678953),(1397,14765236377),(1398,102762089264516544363470873),(1399,11437512784544503349267),(1400,49187399129987718660769329979488239622),(1401,139100838273117),(1402,19948751844240868136501252),(1403,1866199586674829216723113083084820),(1404,120411020517526),(1405,886400735277397602011667947561),(1406,8818588628805050089668),(1407,972891332119953543),(1408,8117540287063797440669),(1409,118761685926095),(1410,9150553421901131186296),(1413,74960337607122626161082516),(1414,37480722203628425615786028),(1416,1892563),(1417,1639378441399271473),(1418,247607956756593339174915981316),(1419,2072807),(1420,139100435562550),(1421,16980041887),(1422,1603340298196131876),(1423,1139542110049312935),(1424,232759326963799318555384815636),(1425,232759326963799318555384848409),(1426,84628054382809525573066757),(1427,262470492037476332790507159556),(1428,8377402724799867251619418779992086),(1429,1022659369385599101623331094546),(1430,299617156656059759778901180436),(1431,16778715295),(1432,11437841578103627202598),(1433,15571148976),(1434,13134568226422474448964),(1435,13134550210374026240036),(1436,9335043396581295685780),(1437,118761685704851),(1438,15503999191),(1439,11363649242107862130708),(1440,85835910052570501870682124),(1441,108312969494662),(1442,89464347758918367367462917),(1443,824258249356419222),(1444,16779108542),(1445,2109588490735310581555671108583432),(1446,127558852591782),(1447,386605299826214757733571640212996665507844),(1448,1603340298196131908),(1449,2072783),(1450,16980025517),(1451,855784546460942375),(1452,8634058129426028748932),(1453,103367511432038389324652566),(1454,139103925887157),(1455,846777347407683748),(1456,555397317154975466006995137775366258049028),(1457,8449433044008532385925),(1458,31133566412661804285370376),(1459,118761684787223),(1460,337586362672604667849090678873794277482516),(1461,1044962121640239240),(1462,127008090284168),(1463,130857722962095),(1464,139103925870751),(1465,9335178529859219923118),(1466,2941239),(1467,11745460383),(1468,15384980920975722315796),(1469,15827450544176243048456),(1470,959366236432547868),(1471,108202698242201285109932073),(1472,4624854909797813294788254985568404),(1473,846779546430898324),(1474,1044953874094497927),(1475,8560316189677756973254),(1476,7969952822025031950483),(1477,2040024),(1478,2040023),(1479,118761685704839),(1480,71335183677961894102401192),(1481,16778649759),(1482,70730019589193056174588061),(1483,1302681),(1484,1126030764431302828),(1485,137454658355359),(1486,102763306749625409193877529),(1487,70126147096801536703266948),(1488,11437512780695877181465),(1489,959366236768223379),(1490,7010591510958326538409),(1491,1396146123605008409),(1492,16979828889),(1493,981886983952621719),(1494,7969822201690503454853),(1496,139100838797477),(1497,1387155418031472669),(1498,139105000005852),(1499,14496825437),(1500,4464580488583308664854),(1501,7969880750134456926341),(1502,972895731106373785),(1503,131404995559591),(1504,950343643813716100),(1505,118761685434515),(1506,103367622112502831582208031),(1507,11437373172956055117849),(1508,1044961022799421613),(1509,1062977070912282788),(1510,16711983288),(1512,103366958029716727928627222),(1513,15089756444154457636868),(1514,855785096552300583),(1515,1053943480156831916),(1516,125908847075538),(1517,101167351980182),(1518,1761440),(1519,1071983720276967590),(1520,262474119257666047147430658054),(1521,93695551328666361425813529),(1523,16711983320),(1524,7268863942938726662278),(1525,16979976351),(1526,84628054139606348930883592),(1527,89464348038150891925479432),(1528,70126220762173494038659208),(1529,1556655),(1530,855780147206545558),(1531,1802455),(1532,1139541563313414316),(1533,990910679572783237),(1534,136904768422041),(1535,1802453),(1536,124825059259460919809728537),(1538,9335178529861501706414),(1539,815249400095998013),(1540,127558852821199),(1541,118210789040281),(1542,8449455562006065258644),(1543,2048231),(1544,14295498909),(1545,855785096552554662),(1546,14765260953),(1547,1695934),(1548,302093036513242585241462652948),(1549,1468229559052197894),(1550,59489240657964740403864085509127462950),(1551,2150190453584401461496005454520324),(1552,11363577188362316300317),(1553,1387177408263913492),(1554,136903694672053),(1555,7932928706945544798356),(1556,1031443076219551892),(1557,57128534157826009028919432),(1558,16980025501),(1559,108207678930658481849253958),(1560,3300654586388159899674493626128887334977028100),(1561,249),(1562,14496817297),(1563,118761685926023),(1564,2454463747326441547607358067359764),(1565,127558852845766),(1566,1139538264443338916),(1567,1387199398966370354),(1568,16711614633),(1569,16711590057),(1570,16711876777),(1571,1387141674270367764),(1572,11363649245956354228265),(1573,14765252761),(1574,262463237744567271133242507268),(1575,10920940921525658525704),(1576,70124486754712069675851909),(1577,84628054184646193696636945),(1579,16980222140),(1580,107598235323386772274356229),(1581,17613609726801645310645872814238875652),(1582,118759672193175),(1583,1139514621788856478),(1585,855784546662424726),(1586,84628054391816724358004743),(1588,807226369962101599172454383657),(1589,20106683039604657009802977272479784964),(1590,462800636228623208434167944775802736918532),(1591,556758779173054506858215528194726961496068),(1592,69519986937905258561773718),(1593,1035927428419862556),(1594,53803323994527478711566364),(1597,14765252765),(1599,14765252753),(1601,3300910509964962717898521519793856967237222404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752568,get4 s2752568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c09c81711191 0x1ac444c8173014a 0x209439086830762 0x235c465881b129e) (w 0x264c04c88c701ee 0x5b400b81b3103a 0x21e200bc52b0d1a 0x5c6431885b185a)) (q (w 0x5ce21882091829 0x8e41a482fb076e 0x204c06a86e70dd6 0x6a211cc9d70b66) (w 0x31cc09d8a79139a 0x15cc01682391502 0x253c2898045095e 0x5ca0d4c1710d06))) (q (q (w 0x2b4c150823f07d2 0x9c440983730686 0x1b9c540877f0b66 0x15cc01681a9027a) (w 0x1a0c4a78513008a 0x2bac440417382e2 0x15dc2ba817102e6 0x14ac26c84910abe)) (q (w 0x1e4440d89d5002e 0x15cc0d988250ea2 0x2c6c42e41738892 0x4f409d81a990ca) (w 0x21945e2885c8473 0x195c51b8bf90836 0x1bac24c845f10e2 0x261c4bf89f70472)))) (q (q (q (w 0x14ac2898045005a 0x8e631284d90d06 0x8e413cc6d910f1 0x15cc4ea801710c6) (w 0x112440d894f095e 0x264c27d84fd02e6 0x136429581b3103a 0x82414d8430853b)) (q (w 0x18c460a8aaf1042 0xb141e883bf0c8e 0x16cc4098ac10582 0x201c06a84630afe) (w 0x1bac3d187d31002 0x12643d687590eba 0x20943c8802d0d06 0x12bc2b9881b13ae))) (q (q (w 0x13f4224804509f6 0x13640d9881d1326 0xe6c55943b58a56 0x181c23f43bb8c4a) (w 0x23dc20ac55507d3 0x125622289870776 0x261c4f183bb1105 0xeee2b981270d4e)) (q (w 0x67c0e08ad30861 0x1f4c2bf820f03e2 0x250c37386db07fa 0x23f4461839b0276) (w 0x49c00b802d092a 0x15cc41287330f22 0x144c022845d095e 0x14ac0d9881b129e))))) (q (q (q (q (w 0x11244ea84d90d06 0x181c454449582e6 0x155460a822508fe 0x12545e284450957) (w 0x117c263845d0ae6 0x13f40b9829d076a 0x275440e899309f6 0x206c4a78513002e)) (q (w 0x1364341852b0366 0x1b245c989f6876b 0x239a24ac6250d4e 0x179622e845f07d2) (w 0x1bac09e813b03b5 0xed42aa85e50932 0x12bc2228017005a 0x206c4a78513008a))) (q (q (w 0x5cc22489d50d06 0x20744c984fb09fa 0xa7426c852b0366 0x89c54041738db2) (w 0x204c06a8007058e 0x188424984970c3e 0x5c016844902e6 0x12bc4eb88250ee6)) (q (w 0x20744c984fb09fa 0x206c4a78513008a 0x1364341852b0366 0x1834330417393aa) (w 0x21e2163c633053b 0x1b64437857312fa 0x6cc40e899309f6 0x25ca1dac4d90a56)))) (q (q (q (w 0x164441887b0736 0x17644bf816f07ea 0x27ec2af85771026 0x1cf42b984d908be) (w 0x1554257844d0f3a 0x10341628af08bcb 0xeec194821b0d4a 0x8cc24880631026)) (q (w 0x13642f284631906 0x76c3cd80d5024e 0x112c09e813b1186 0x1cfc3c0802d008a) (w 0x1bf439e87950f26 0xb16257844d0f3a 0x23f21ddc39b0725 0x2392206c3bb144a))) (q (q (w 0x10322f2c8ed12fa 0x157c2bb88130676 0x298420081f0881b 0x15fc0a280a3041e) (w 0x1c5c3e987130e06 0xb43ac87ad0932 0x17643a482348147 0x67c0f846a38546)) (q (w 0x15fc0a2820f0802 0x1d1c3d9870b0dd2 0x131c22f82fd0e82 0x1364351840d0146) (w 0x9a417b8045024e 0xa9c19183290546 0x2f1413884aa8147 0x9c15185e50146)))))) (q (q (q (q (q (w 0x27541628003003e 0x209439987510f22 0x117425784450ae6 0x6cc40d894f0a26) (w 0x28e26c86830a56 0x28a03fc55500fd 0x264c27d84fd0db2 0x136429581b3103a)) (q (w 0x28e00b8173076a 0x15cc4be86d91279 0x14ac40e899309f6 0x28c49584d90366) (w 0x26dc44640a382e6 0x12020b9c6a712fa 0x189455642c58312 0x103614885ee876b))) (q (q (w 0x3e42bb857b164d 0x17be00d8b448957 0x1a8e00d8023054d 0x1a9643c839b11f9) (w 0x1afe35389e31105 0x1afc374c34b0775 0x20fa381c6b302e2 0x23f2389c85b0b5e)) (q (w 0x1d2636c87398dd2 0xca413487030e26 0x6c01186a30546 0x2754093857318d6) (w 0x1c0e0d988250ea2 0x2b4c15280bd00c5 0x7c4203840104fe 0x12ac26084c708be)))) (q (q (q (w 0x1c37c87411656 0x6fc38886df0dce 0x1c0c07c81c5038e 0x1ccc3a880d3005a) (w 0x144c02288250e0e 0x14ac0d9881b129e 0x18e4ea84d90d06 0x27340e3cc4b10f5)) (q (w 0x22ba381c6b302e2 0x187c409477d9896 0x2bac0e3477f8c42 0x1a8c1948713038f) (w 0x20943a8857318d6 0x206c4a78063178a 0x21cc11c47818366 0x89411788428f07))) (q (q (w 0x1e7e2b98c148f3b 0x8d23d9c3290f3a 0x12ac3ab823f08be 0x1ebc3bf82a11026) (w 0xffc201837306ee 0x7240e284d90862 0x1b84375857d0aee 0x11406980f90dce)) (q (w 0x15cc3d98782838b 0x3e42bd8577178a 0x14ac4a78513038a 0x20943c8875109b2) (w 0xb44ea81b31036 0x1df443c41c98d06 0x1e042be81c90f07 0x28c00b8063178a))))) (q (q (q (q (w 0x6cc40d894f0ae6 0x72618f875680c7 0xc7e11e83d906c1 0x1ebe2aa860d08fd) (w 0xd8416fc2df0c61 0x209a3d9c2430eca 0x181627c88190c0a 0x112a400c5ff1875)) (q (w 0x112a40cc4af0486 0x20641b086bd0f66 0x1bcc01686eb100a 0x13f4257894b104a) (w 0x11440e899309f6 0x6cc40d894f0a26 0x275426c86830a56 0x23d458d88a68f67))) (q (q (w 0x1af43c189a71033 0xd7c1ae8243079a 0x22162b983410276 0x7c1b0842b054d) (w 0x13f444287b30482 0x14ac40e899309f6 0x20943a886f309b2 0x11323d9c9d50366)) (q (w 0x12bc2bf87d90f32 0x5c3d980a28f33 0x1bdc10a84308f67 0x2b4c3ab82a5080e) (w 0x2ad401686e70dc2 0x30544374885805a 0x25f4437888d0456 0x21e45758894913f)))) (q (q (q (w 0x15cc07d8243113e 0x290447e48b98db2 0x85421883fd113e 0xd6456982a70dee) (w 0x1b9c3a88791067e 0x26c245fc6d9005a 0xa8455a8a810912 0xd6c21583d9079e)) (q (w 0x3b407e80fb117e 0x6cc41286f30ea2 0x1b642b9802d02a2 0x171c16f8826917f) (w 0x49c45c88bf166e 0x1c440d9881d1296 0x54440280ed01fa 0x1b6427b802d008a))) (q (q (w 0xb7c246840e85bf 0x5443ee80fb0db2 0x1eb216fc02d008a 0x722207c5790aea) (w 0x165444641c9864a 0x18cc30685d2864b 0x8ec44f83251173 0x21e43d78930917f)) (q (w 0x117407d88bf0f5f 0x264c16f84f9088a 0x14ac26c81b3103a 0x1d4c44248bf8db2) (w 0x1b9c19f835915a6 0xf3c6184753805a 0x1d4c1ad842b07b2 0x122425884b31502))))))) (q (q (q (q (q (q (w 0x1d443c888bf0896 0x11438888250de6 0x13e401680ed01fa 0x6cc40e899305be) (w 0x25f23a9c52b09b2 0x24ac49e88858b2a 0x1b6407d87531122 0x7540f285668ea7)) (q (w 0x9fc10a845f0862 0xa9c15082bf0dee 0xd642e08ad30c62 0x1e44334866d067e) (w 0x1b9c38888250ea2 0x11436f8741100a 0x252c1218b1d005a 0xbfc05e41d5903a))) (q (q (w 0x2443ab86f71836 0xf3c15382a115d2 0xd6c215842d07b2 0x90c2238b1d03aa) (w 0x1d4407d86d90ea6 0x252c41287070de6 0x1c040a888050f4e 0x3f407680450dc2)) (q (w 0x144c16f84f9005a 0x2754341881b129e 0x13640d9881d1326 0x1bdc15141d58a56) (w 0x1b843ab81c905ee 0x1bdc17e427f805a 0x1ecc00b81d485bf 0x15cc03185e483ab)))) (q (q (q (w 0x10c40f281ce85ef 0xb541ef82dd03cb 0x2ad21acc20f049e 0x7a421883df07a2) (w 0xa9c15086f7017a 0x73a05ec20f005a 0x2f42158ad3033e 0x122425684b31502)) (q (w 0x1cec59583590896 0x1c443738007041e 0xbdc27c80250e1a 0x1b640ea8017005a) (w 0x1d443c887b301a6 0x264c41287070e5a 0x253c2898045103a 0x1a0c29581b31036))) (q (q (w 0x267205ec9d509b2 0x117c0f888e707fa 0x6fc25588ed098e 0x34c00b802d00c6) (w 0x144c02288250e66 0x14ac0d9881b129e 0x6fe4ea84d90d06 0x7a620084070ead)) (q (w 0x27c17f86f70549 0xf440de875703e2 0x1b840f4820f0862 0x67c5a7409f805a) (w 0x27c2158ad30652 0x2cac0df84f9088e 0x1b9c003820f0e02 0x8fc38687110dc2))))) (q (q (q (q (w 0x75400b802d0046 0x1e443d980d30db2 0x209439687330ea2 0x144c022881d1326) (w 0x14ac0d9881b129e 0x2f44ea84d90d06 0xca40668848800f 0xa8c15080590636)) (q (w 0x19242f9826905da 0x16c42d98b5311ce 0x237447685c51636 0x5c03184f710c6) (w 0x1d4436c81d50f66 0x117440e894b104a 0x6cc40d894f0a26 0x2f426c86830a56))) (q (q (w 0x22c0f24063800e 0xa9c04f86f707be 0x27e10780d3005a 0x27c19482fb05bd) (w 0x1c4437586df0e82 0x13e401284470e1a 0x2f40038b1d00c6 0x253c4eb8513008a)) (q (w 0x1ccc39689931296 0x206c06987910ea2 0x6cc4ea8825103a 0x14ac26c86830db2) (w 0x7543d98017005a 0x1a841eb86c0800f 0x111420a88e680c7 0x2f62448852813f)))) (q (q (q (w 0xb455a827f0541 0xa841358756837f 0x10ac1ec83cf03ab 0x112a0f2c33d06b6) (w 0x7a627d84fd095e 0x31b20f8c27113f9 0x2a0413fc489017a 0x90c11e81e903e2)) (q (w 0x14ac36c8bb303ca 0x209437987510ee6 0xcf43bf881d1326 0x1a0c26c81b31036) (w 0x79637587dd0dc2 0xb7e2af83b90f55 0x4f400b802d03c9 0x9044d241e58286))) (q (q (w 0x2b4c0ea42fb81fa 0xcf41ad83d9079e 0x1bac3ee827e83ab 0x1bcc17d81e484ff) (w 0x229a0f2c1b3104a 0xbfe31289291312 0x122422581c509f1 0x93c15082711502)) (q (w 0x4f4373873b09b2 0x86c0e743598286 0x122c16181a50dee 0x71427c844b0912) (w 0x206c29584d90d06 0x1cb43a887910282 0x6cc40e8993104a 0x50c09e86e10e46)))))) (q (q (q (q (q (w 0xb0416d82dd005a 0x253c2898c6b06b2 0x1d4440e899309b2 0x6cc40d88250f22) (w 0x1a0c295802d13aa 0x12443d58812839f 0x9c41ba8a810466 0xd6416081cf0542)) (q (w 0x264c41287510f22 0x206c4a78513103a 0x1364341852b0366 0x4f437386eb18d6) (w 0x73e4ea8143005a 0x253c28981e505ed 0x1a0c29581b31036 0x13e400389d509b2))) (q (q (w 0x1bdc16184890896 0x20943a881cf0652 0x794051881d1326 0x6cc40d894f0a26) (w 0x4f426c86830a56 0x27540a18017005a 0x191c33341cf800e 0x93c16d82bf0d82)) (q (w 0x9c437b81c90542 0x12c454082c300c6 0x13e42258489091a 0x20943a881cf0afa) (w 0x275c40e89571326 0x144c0f280a318d6 0x14ac0d9881b129e 0x203c37084d90d06)))) (q (q (q (w 0x4f4373873b0dd6 0x27540a18017005a 0x6f42184063800e 0x86c33483730ec6) (w 0x8fc255849903e2 0x179c30e84b50dee 0x9c445885b317de 0xb437589d71502)) (q (w 0xdd418287568393 0x21e20e7c34306e6 0x122460a88630472 0xc62119c4930922) (w 0x106c32880a9065e 0x4404f8b731142 0x21d4006801310aa 0x27e31285830b22))) (q (q (w 0x291443c807f10b1 0x27c119407f824e 0x144c22f84bf08ba 0x1fc26c86830a56) (w 0x10c413482090436 0xefc1dc83b306f6 0x5041b8869d0f56 0x4f401681430dd6)) (q (w 0x10c215fc6830922 0xddc10d875707a2 0xa9c15086f704d6 0x73c15f88130b7a) (w 0x131424986e101ce 0x252c03181c9098e 0x13e409e81430ee6 0x20943c88751038a))))) (q (q (q (q (w 0x144c0f280a318d6 0xb44ea881b129e 0x20744c98683002e 0x14ac26c80070366) (w 0xddc10d8430838b 0xf7c62782a10dee 0x4f401681c5047e 0x20943a887910286)) (q (w 0x794051801718d6 0x6cc40d894f0a26 0x275426c86830a56 0x22c20e2c063000e) (w 0x1bac4078a810c8e 0x1e7411c88628393 0x124c24884890466 0x117403f86a7013e))) (q (q (w 0x14ac289845f097e 0xa6c2e384d90d06 0xecc1a1837b04d2 0x12242498b1315a6) (w 0xdc4212831d0392 0x252c41287730282 0x28c07389d7103a 0x206c4a7851303ca)) (q (w 0x1364341852b0366 0xca403188050dce 0xb40a186eb038a 0x1c4ea813d002e) (w 0x312c44d40638db2 0x1c4c2b9878100ff 0x3e427c85730652 0x28c03180250d46)))) (q (q (q (w 0x264c4a7851303ca 0x207440d81410ea2 0x1c0d989d5104a 0x5c29584d90d06) (w 0x904100857e800f 0x12643af86eb0fb2 0x20642d0813b027e 0x18e2b9897d1256)) (q (w 0x20ac42c81eb11dd 0x8ac11782251592 0x18c43c8c150412 0x2b4a031c573005a) (w 0x2ecc1078431067e 0x2b942bf83fd07b6 0x20643b0875f0fb2 0x1ebc2b9897d1256))) (q (q (w 0x18c28c845d0986 0x1bcc3c8802d0d06 0x158440d894f104a 0x13f422284fb095e) (w 0x6cc40e899309b2 0x25f440c40638a56 0x28e0278294813f 0x71607d8573113d)) (q (w 0x21bc446832515d5 0x27c41e1872a8393 0x2a1c45c82eb1596 0x11140e7c6250d4e) (w 0x71427c80fb0392 0x15542d641c589b2 0x22540f2c22b0393 0x7140f5c87901f6)))))))) (q (q (q (q (q (q (q (w 0x6cc40e89930a56 0x18e00b800700c6 0xf6c40187d10179 0xd8459b8631161a) (w 0x13ec3b28561063e 0x21ea0e2c24309b2 0x7245d48201844a 0x8e601f84228467)) (q (w 0x12640a8813f0a32 0xa6e26c85a10b3e 0x111c14d82330351 0x8ce07d8243005a) (w 0x8cc4a589930c09 0x252c1218b1d09b2 0xa6e58b88a88467 0x207429586830465))) (q (q (w 0x206c4a788250ea2 0xec15142338366 0x71411981ea857f 0x1bcc40e89931296) (w 0xb400381b3104a 0xafa0e2c52b002e 0x8ce11c85190086 0x1b92031c1c500c5)) (q (w 0x7040f481c5827a 0xd7443e82fb1046 0x136429584fb067a 0x2094379881d1326) (w 0x13f42b087990366 0xbec40e899309f6 0x14ac0d988250de6 0x9fc2d1423989b2)))) (q (q (q (w 0x8d440985630fce 0x178c0ea823d03e2 0x20744c987510ee6 0x3ec341881b0efe) (w 0x3b437086e702a2 0x14ac19e887d0472 0x1bcc17d802d09b2 0x18c00381b3104a)) (q (w 0x1b840ea41f1802e 0x90c4d280ed0dce 0xbec3bf887d03e2 0x13643418063067a) (w 0x206c00b802d0a56 0x6cc41286f30ea2 0x16dc3248bde80c7 0x18e36c806283ab))) (q (q (w 0x72a0f8c2710bc1 0x1d7c3ec857f085e 0xf041db802d054e 0x9c00f80210692) (w 0x1d643ca844d0006 0x1cb43a8802d0ec2 0x13f42578561104a 0x6cc40e899309f6)) (q (w 0xbf2001c4d90a56 0x1c54013801f0e8a 0x176c06a81450e22 0x130c26485a10a32) (w 0x19b401686830006 0x20943a889d7129e 0x6cc40e899309fa 0x2632001c52b09b2))))) (q (q (q (q (w 0x1e6c22640d58e76 0x14000823301aa 0x13ec27e84af0006 0x209440e87511326) (w 0x14ac26c86830366 0x18c0038017129e 0x3563128b5c8007 0x8e649e814591f2)) (q (w 0x6ca11ec06311d2 0xe11e80031036 0x8f60ce813b0dc9 0xc8c5698a611681) (w 0xbf415182a704da 0x1bac013801f0042 0x1f842d1820f047a 0x1d7424c83470e8e))) (q (q (w 0x230a11ec4af0ec2 0xb411e85a1013e 0x208c03180170ae6 0x1dfc412872d0ea2) (w 0x158434180031036 0x264c27d84fd000e 0x136429581b3103a 0x11343cd873a847b)) (q (w 0x146401d804302de 0x27ec01dc0010986 0x1584257823d0002 0x253c3bf84fb09fa) (w 0x207440d87511326 0x136434181b3104a 0x1c00b802d0a56 0x1792001c00300c6)))) (q (q (q (w 0x118463440438ae6 0x8cc09f82d50a32 0x1e8407580f90956 0x1d843ae83470e76) (w 0x227c2bd814509b2 0x16842ae8573005a 0x10c40d894f0ea2 0x1a0c29581b3104a)) (q (w 0x1f92021c573013e 0x286c559814902a6 0x23f4352834b154a 0x189447688791262) (w 0x16445a980b2813f 0x2ce31285e50b06 0x196211ec1cf0ea9 0x8f404f427f899a))) (q (q (w 0x10c27c844501ce 0x20744c980e7013e 0x10e29584d90366 0x12aa04fcb9710f5) (w 0x5c021423d81d6 0xe0018063000e 0x28d428c827117c1 0x10e26c81410b42)) (q (w 0xa9e49981d51255 0x9a413782710086 0x20943b98683146a 0x12bc2b0881b129e) (w 0x136429584fb09fa 0xafe0d9881d1326 0xbfa160c65713e1 0x1b2436282f3176a)))))) (q (q (q (q (q (w 0x17fc2e542c38d4e 0x13240f882c285ab 0x24aa17bc4c305b7 0xbde17b891b12fa) (w 0xbda17dc13d15dd 0xbde40d89d70d06 0x1bac013801f0545 0x158417b42a3925a)) (q (w 0x13ec27e84af0ae6 0x20744c984d90a56 0x1e0c01682bf0366 0x136427d8573057e) (w 0x20744c9802d0a56 0x75447342bf8366 0x9454042f791ca 0x15cc11e817285ff))) (q (q (w 0xbdc15382ff09f2 0xbec134826f04e2 0x1dcc0168405146a 0x146440e8993104a) (w 0x206c4a7852b0282 0xafc26c86830366 0x75449b423d8b42 0x24c451a826904e2)) (q (w 0x6cc4128773047a 0x5be01f816e847b 0x5bc28c42a784de 0x1cdc36f814304de) (w 0xbde03180b282df 0x1e4c17fc27108c5 0x1cf43ca82a70546 0x122c24b8b61089a)))) (q (q (q (w 0xb429586830547 0x264c41287510ee6 0xa9e01281b3103a 0x19143368b310da9) (w 0xc6613881f10bbe 0xb4c1f68b9b13a5 0xa8411d824f06da 0xcec1a1837515a6)) (q (w 0xdc418c82351026 0x1b9c37580e713ae 0xb406986db0e6a 0x1dcc31286a7004a) (w 0x50c03188250ea2 0x206c4a7852b0a32 0x5c26c86830366 0x5c24b8563054e))) (q (q (w 0x1462127c063000e 0x1409e892d05fe 0x1f843f1816f0f4a 0x1364341824f0b46) (w 0x1c00b802d0a56 0x20943a8877300c6 0x940d9881b129e 0x1464069844a800b)) (q (w 0x1424484c30076 0x14ac26c8683004a 0x253c4128751005a 0x8f415f81b31036) (w 0x5c00380630006 0x100c56a400585ee 0x9c41bf83790cda 0x168c3f187cf0586))))) (q (q (q (q (w 0x1dcc34184c30a22 0x6cc40d89d7104a 0x1c0a127c55d0ae6 0x168c3f0816f01f2) (w 0x15742b988250ea2 0x13e4127851901a6 0xb411e881d1326 0x6cc40d894f0a56)) (q (w 0xb6c15f84d90d06 0x1427c8573049e 0x264c29584d90d06 0x6cc40d89d7103a) (w 0x1c0318003047a 0x752002c2f7002e 0xa8c2d1424f84d2 0x1364341816f0fc2))) (q (q (w 0x20943a887730a56 0x206c4a7881d1326 0x93c49642a78366 0x20943b98683054e) (w 0x7fa127c9310366 0x9c4230892d0546 0x14ac341824f126e 0x264c41287510ee6)) (q (w 0x173a127c1b3103a 0x2b4c150823b0bfe 0x16dc409834306ea 0x24c449e8937046a) (w 0x168c2b18319046b 0x5bc37586e70fc2 0x93c28c80d30286 0xb429584d90d06)))) (q (q (q (w 0x253c41287510ee6 0x8f40d9881b13ae 0xafc0128445000a 0x5c00380630006) (w 0x8d434e86ce8287 0x24dc37586e70c92 0xec28c81f101a6 0x50c24484c30992)) (q (w 0x13643418445004a 0x20943a8802d0a56 0x6cc40d89d7129e 0x18c0018005057e) (w 0x1df201dc017000e 0x21e401d84f90ae6 0x264c29584d9000a 0xc11e81b3103a))) (q (q (w 0xe00b800700c6 0xb42002c5b705a9 0x18941f7403b8c4a 0x50e3128a1681a7) (w 0x26220b7c625141d 0x18944de42358c4a 0x93e31289ce847b 0x2b3a151c62513ed)) (q (w 0x189455542a78c4a 0xb0e3128ab2857f 0x1042168c6251211 0x189400642d58c4a) (w 0x463128010801b 0x2dc2009c6250025 0x18945ca42db8c4a 0xbfe3128b5885ef))))))) (q (q (q (q (q (q (w 0x301218cc62517ad 0x18945fc431f8c4a 0xd263128906865f 0x1dea1acc6251731) (w 0x1894504435b8c4a 0xdd61a1881286e7 0x7b21bbcb171265 0x1f920dec1bd0386)) (q (w 0x1a841ba41c3828e 0xdd6006880c83db 0xece4418a5b10f5 0xe14c86d90005) (w 0x6f428c82f918d1 0x1b840508273027e 0x1eb448d87170f46 0x16cc17e40a18d06))) (q (q (w 0x400d802318b2 0x8e387874301fe 0x3fe42e823510e1 0x9cc25a8c59044d) (w 0x1a0c26c85b315ce 0x1dcc14c8099005a 0x20744a58993104a 0x14ac4c0881b13ae)) (q (w 0x29243f241bd8006 0x8c44a80d10456 0x21e42aa88ed0d4a 0x146422e83e88047) (w 0x1bac139813f126e 0x12640e9802301d6 0x167c1a585550f5a 0x230c47e86a50b42)))) (q (q (q (w 0x1c34188ed10f2 0x1b6404c802d00c6 0x253c4a588250ea2 0x13ec073881b13ae) (w 0x13e42238449088a 0xa640d9881d1326 0x8e001852b09b2 0x34600680130fd5)) (q (w 0x4fe2aa89e11139 0xd2c1cd82bf06d1 0x219209fc1a9027e 0x9cc58c40d581aa) (w 0x275c35f80eb0dc2 0x1eb422484fb1036 0x264c27c84470b42 0x14ac26c81b3103a))) (q (q (w 0xb4003859f0006 0xc62113c2990132 0xd2c1cd82359436 0x14ac27d80e7044e) (w 0x6cc40e899309b2 0x39c04c813f01aa 0x6cc40e899309f6 0x8c29584d90532)) (q (w 0xf7c1e880a081ab 0x220419480eb0862 0x824117822b1092 0x155457283fd0b5a) (w 0x218c0ed85a10b3e 0xb4031802301aa 0x1e4436c80070132 0x253c41287330ea2))))) (q (q (q (q (w 0x112427d881b13ae 0x20744c984f9088e 0x14ac26c82990366 0x93c36940238006) (w 0x21e443286a7130e 0x15542d340a190c6 0x4fe2bd891a81ab 0x76e1a589870631)) (q (w 0x35405042278736 0x15cc36c809900c6 0x28d2011c2990046 0x6f448d8be104de) (w 0x20943b98099005a 0x264c27c84470046 0x14ac26c81b3103a 0xa6400384c30006))) (q (q (w 0xbf600987e485f3 0xbe42cf89e1115d 0x26443c8555000e 0x29121dbc6d90532) (w 0x13641db8519172e 0x206c4a7852b0d06 0x21e401183710366 0xede36c82990132)) (q (w 0x100c1ff82c90fc5 0x27642f1837d0b46 0x91411f84fd0cda 0xd1c59b8447096a) (w 0x18c295868309b2 0x1b640018099005a 0x252c4c988250ee6 0x157401181b3103a)))) (q (q (q (w 0x1df2122c299000e 0x316437042c98b42 0x178c17d826f0cda 0x1df43d68405146a) (w 0x157416482450af6 0x1a0c43c83b70ae6 0xc04c802d000e 0x252c41287730db2)) (q (w 0x8c14c81b3103a 0x6f458b88708593 0xa6404c82c90046 0xec5d88b0a876f) (w 0x2b9420d84130546 0x218c1db859f10ba 0x1c03180990d1a 0x14ac27d80e70592))) (q (q (w 0x6cc40e899309b2 0x19544f843b78532 0x4c00887ec8773 0x164458b83bf801a) (w 0x289c60e43c18b06 0xf4645882710c8a 0x1c1e88b970535 0x206c4eb88250ee6)) (q (w 0xedc00182c90046 0x146214dc2990366 0xa6c0a0859f05f2 0x1c295868309b2) (w 0xa640d9881b129e 0x15ec021429b8046 0x168451a824504de 0x264016852b0d06)))))) (q (q (q (q (q (w 0x206c4a788250ee6 0xa6c2ae80230366 0xa9a021c299000e 0xbe657282458836) (w 0x218c1dbc49510b9 0xfb462589d287a3 0x10c1e8837112fe 0x8c164829b0ae6)) (q (w 0x10e14c809900c6 0x6f40218b1711cd 0x18c164829b0aba 0x1e0118299000e) (w 0x275c1bb88b10289 0x187400181b31036 0x24f414c806311d2 0x2182001c6d9000e))) (q (q (w 0x35a003c003002e 0x18245a64017833a 0x10e19e887c8047 0x1864243406382a2) (w 0x117452740998106 0x1554041899f032a 0x121c11b85a681af 0x194454a41458c32)) (q (w 0x4c0088374837b 0x95431b85d28537 0x53c5ed42558c1e 0x3400987d4829f) (w 0xdd65c982a68593 0x17021bbc41b17e5 0xafc21943d18b66 0xfbe1a689d287af)))) (q (q (q (w 0xdbc1f7825105f1 0x219217cc3d706d2 0x226a201c8dd01ee 0x18a208c85d01ee) (w 0x1462031c52b09b2 0x15c220ac6eb007e 0x108e30c831904a2 0x10961cd8399000d)) (q (w 0x3a409984151519 0x1056295868309b2 0x28d417d8bd30a31 0x246c24c84050282) (w 0x3400882fc8857 0x1f9403d848285fb 0x7f40fd86ed0c32 0x134c36a895d0162))) (q (q (w 0x8844f982fd0c9e 0x10ac2ad859f115e 0x217c44a845d0986 0x1a0c26c887901e6) (w 0x35a058c0e70a56 0x14ac34184d9074a 0x2a341ba88ae83f7 0x123c2e780590ce6)) (q (w 0x24c412c860f04aa 0x2c442f844708ba 0x111401281fb10f2 0x253c27d84f901ce) (w 0x206c3b987211326 0x23f40d98825103a 0x14ac26c86d911b6 0x642058c0af0006))))) (q (q (q (q (w 0x176413d41918aaa 0x23b407b81ea83f7 0x20744c984fb0db2 0x1a0c26c80b10d22) (w 0x105424c40b18a56 0x50c4a241eb9236 0x57c0ac82810fca 0xd2c20c8991071e)) (q (w 0x16842cf81ea83fb 0x111c44a81fd115e 0x13ec27c850101e6 0x206c3908993129e) (w 0x13640d98825103a 0x245c00188db0a56 0x9ee05884250db2 0xdc1b782f10631))) (q (q (w 0x6540a487e504ae 0x20c2aa834b03a6 0x11142aa8083028a 0xde212800311b6) (w 0x1f14134858d126d 0x1a0c28c81270e92 0xef2178c34b06e2 0x105622e83758aaa)) (q (w 0x1ee44a789d705e2 0x9ec43c803709f2 0x236c29584d90b76 0x2c421286d90006) (w 0x264c40e81b2806f 0xbc607384fb04f7 0x136401b89310aa2 0x1b6446d80b10a56)))) (q (q (q (w 0x274444a40378006 0x3dc07d887915c2 0x20744c984fb01ce 0x236c01b869111da) (w 0x136405883710db2 0xde001852b0d06 0x13242d0897501fd 0xb6c42e40b18986)) (q (w 0x2d54058842b0b3e 0x13ec27c8025088e 0x1dcc4c9894f13ae 0x6cc412881d1036) (w 0x14ac34184d910ca 0x1b4a058c0af006e 0x2a0402380ff8702 0x10b610e88408703))) (q (q (w 0x120c02c808102fa 0x4e422e89e30c32 0x1c35386bf10be 0x206c4a788250e42) (w 0x13e422284fb01e6 0x13640d9881d1326 0x2c601b80b10a56 0x10be30786330ba5)) (q (w 0x20744c984f9088a 0x136443782590366 0x2c400380370a56 0xe066378380889b) (w 0xdc0b981cf0649 0x13e422284fb01e6 0x13640d9881d1326 0x2c6058844d0a56))))))))) (q (q (q (q (q (q (q (q (w 0x264c27d80e70469 0x109411ac1b3103a 0x14ac26c80b10696 0x16842cf842a8163) (w 0x253c5cb8899064b 0x6cc412881b0ee6 0x14ac34184d91192 0x2c40b6802d0006)) (q (w 0x2662aa8098889b 0x11242268463888a 0x1712226c0b1088e 0x15540a244898b66) (w 0x246c0ce86e08917 0x13e2247c5650f5a 0x14ac26c844d04f6 0xa8c5f583ee84f7))) (q (q (w 0x113612c8c0d06d6 0x2fd2248c2830571 0x106c36a44938836 0x11361d2844c8957) (w 0x20a20e7c1cf11a5 0x39c22281cf089a 0x20744c984fb09f2 0x14ac26c827b0366)) (q (w 0x2c605880370006 0xd2c29584d90469 0x2c605881cf884a 0x285442d80fb10c5) (w 0x239407b886e846b 0x1044223832484f7 0x16ac4be822104f6 0x1a0c20182350b2a)))) (q (q (q (w 0x20943b980af006e 0x13e4012881b129e 0x6cc40e899309f6 0x9ee26c852b0162) (w 0x237407d8ba91105 0x6cc40e899309f6 0x9ec26c852b0162 0x2ea401b4411806e)) (q (w 0x278444d444d84f6 0x23942aa8447064a 0x178c04f44ad89b2 0x1134256833d01f6) (w 0x20943b980af0d06 0x13e4012881b129e 0x6cc40e899309f6 0x9ec26c852b0162))) (q (q (w 0x1acc059409f8822 0x27c05880370b76 0x80611582008167 0x9ee001888510fd) (w 0x2a1c21783cd187d 0x2cc19e80fb04f6 0xdc3538411013e 0x13e422288250de6)) (q (w 0x6cc40e899309f6 0x166204fc4d90a56 0x1654059c24f01a6 0x20744c984fb046a) (w 0x136457284170366 0x1864330427b8a56 0x231c127863b0666 0x35c43f44118006))))) (q (q (q (q (w 0x1a0c26c822b1376 0x3ec07383710a56 0x264c4a784fb0392 0x10440d9881d1036) (w 0xc29584d915ca 0xdc058809f04f6 0x22bc0fe8894806f 0x13644cd885e813f)) (q (w 0x253c0f540b18a56 0x209440d80f50e42 0x157429581b30d62 0x35e2d080af006e) (w 0x4a407a803d0dd5 0x14ac341895b02fa 0x85c05241298282 0xde402386e101ea))) (q (q (w 0x253c09481e305f6 0x208c3b987211326 0x6cc412881d1036 0xc29586830162) (w 0x31ec45741298282 0x301a0f1c8950ae6 0xc9c498843104b2 0xcec3368adf096a)) (q (w 0xf420285e31502 0x824116817d10b2 0x2c4295868309b2 0x1c843b987910272) (w 0x20744a58993104a 0x16ac0d9881b129e 0x39c07a80e903c6 0x2074257899309fa)))) (q (q (q (w 0x2c426181b3068e 0x1b6447e8879112a 0x15742b9852b09b2 0x78e00380af006e) (w 0x2cb4261820b1235 0x21e407980b10272 0x78c2be857b11fa 0xdc2ae852b0d06)) (q (w 0x125444e41e3815e 0x7ae01b857303c6 0x13f407a80e90701 0x1f9c3b98993129e) (w 0x209440e881b095e 0x130c0d983470b46 0x13640b880b10272 0xdc2ae852b0d06))) (q (q (w 0xeda0fec6a70d66 0x15ec48d84c30162 0x15742b981eb03fa 0x7ae0f180af006e) (w 0x219435f857b01ad 0x5ca06bc03703c6 0x252c2f1866d096a 0x209440e87731326)) (q (w 0x13641a381738366 0x15cc359855d0a56 0x13f20fec5a1006e 0x3e4437827b8892) (w 0x264c4a7832512fa 0x209440e881b0ee6 0x1eb424c81290366 0x168406b81fd0af6)))))) (q (q (q (q (q (w 0x1a0c26c81e303d6 0xdc2ae85730a56 0xe9452640d7815e 0x71a0f5c8db03c7) (w 0x71e06b80370ae6 0x22bc0fecc5f12fd 0x125444c4381844a 0xc0f183b791b6)) (q (w 0x10462aa897283c7 0xe9445787e500da 0x130c28c8127076e 0x44408080030d06) (w 0x136440d894f03c6 0x274a0f1c52b0366 0x1b241f682a30926 0x146409381e30d4e))) (q (q (w 0xe040d9881b129e 0x15f42bd891b0986 0x14ac34184d9038e 0x2bc01b855d0ae6) (w 0x7f447e41c781ae 0x71c0f080370ae6 0x5cc44a41e38db2 0x15cc29584d9068e)) (q (w 0x21644be885082e7 0x1c5c1ef8431064e 0x13f42248be104ea 0x1464023834301f2) (w 0x253c51a85e3064a 0x206c3c887731326 0x10140d98825103a 0x8ac11781730af6)))) (q (q (q (w 0x14ac34184d90412 0x168401b855d0ae6 0x78c60a80af0282 0x15cc06b81c70db2) (w 0x93c5d240d7806e 0xd2c21983f10286 0x93c0a189ac82e7 0x30ac1b741c7882e)) (q (w 0xe3c0c1824f04a2 0xeea0f1c34b0776 0xc960a981fd850e 0xc46d8227000d) (w 0x1ac407381728703 0x27e0dd89cd013e 0x26421ddc1db1129 0x1ac44578b2d024e))) (q (q (w 0x3cc0ed82190d06 0x14ac050809f0776 0xe04212834b06e2 0x2861c686d2813f) (w 0x20c1ddc5550329 0x205c0f180a107bf 0x1f92050c22b084a 0x404088818103fa)) (q (w 0x89c1c0834b0142 0xdc2b986d9013e 0xc0f540a181ae 0x44419287e483c7) (w 0x89c05081e30202 0xd2c36c8381013e 0x27e01b857301ae 0x103c24c81291235))))) (q (q (q (q (w 0x130c01b855d0af2 0x12d42f240a18162 0x88444d8ba10cda 0x256c0798235068e) (w 0x14ac34184d90412 0x2c4261855d0ae6 0x264c41287210ee6 0x2840d9881d1296)) (q (w 0x16ac01b88df10c6 0x28604f80370ae6 0x206c4a784150a31 0x89444d81410366) (w 0x231c295868309b2 0x34c4bf40d78006 0x28406b8c148253 0x28604f80370ae6))) (q (q (w 0x1a9c3698417063d 0x237436c88ed01af 0xdc2b9809f0142 0x112401f8064813f) (w 0x29428c817b0422 0x246c37d813302f2 0x13f42bc855d081e 0xccc01d406589b2)) (q (w 0x68c0e240a1865a 0x13f401386e105f6 0x10c19e806306be 0x208c295868309b2) (w 0x264c41286f30ee6 0x2920d1c725103a 0x14ac34182170272 0xd741e78ac083c7)))) (q (q (q (w 0x11242d986e10682 0x13f20f5c99309fa 0x168c25787e702a2 0x1f5a0a8c55d1236) (w 0x54405e87dd0346 0x136429580430aba 0x21e205ec81d1326 0x9f418241518352)) (q (w 0x107c1ec873f0e12 0x1f4c19f85db0852 0xd8426184cb0992 0x15fc0bf835f118a) (w 0x7c0138001068e 0x10ec27e829f095e 0x1c84379899313ae 0x1a44412881d1036))) (q (q (w 0x136436c815101ee 0x1574001852b0d06 0xa7a000c09f006e 0x253c052806504f6) (w 0x206c5dc87211326 0x1a440998825103a 0x14ac34184d901ee 0x168404f80370006)) (q (w 0x2b9420b80b280cb 0x216c43286d910f2 0xdc2b9800100ca 0x23dc58d89368003) (w 0x16ac36a82310c92 0xc8405c843107fa 0x72c16e882d011e 0x1b843808723034a))))))) (q (q (q (q (q (q (w 0xd8433680270bb6 0xf6c5d982190a36 0x132428c8137025a 0x10ec27e891b0986) (w 0x1cb44c9894f13ae 0x207440d87910de6 0x13640a88691104a 0x15742b9852b0d06)) (q (w 0x15f404f80fb0376 0x19601b80010af6 0x2ce34181331871 0x21c40f5846112e9) (w 0x1bcc4eb8c0f10de 0x209440e881b12fa 0x1a9c4f886450366 0x2cc01688790f5a))) (q (q (w 0x15f42bd80650b42 0x1a0c26c800101f6 0xdc2ae85730a56 0x15cc06a4001813e) (w 0x2262000c0370002 0x19646d88c91636 0x1eac3a081fb1025 0x3f407680630dbe)) (q (w 0x102c20484af09fa 0x259c1a3837f0a32 0x1b6405e85a10282 0xdc2ae80030d06) (w 0x2bc19e84d90086 0x264c412877306e2 0x26bc40d894f103a 0x18e04f852b0002)))) (q (q (q (w 0x1cd440985bd0499 0x71437586db0f56 0x9c1ea81c107ca 0x15f44d2835d09fa) (w 0x1bcc4c9806301f6 0x209440e881b1046 0x26bc021833d015e 0x136404f800106e2)) (q (w 0x1574001852b0d06 0x9645af4001806e 0x20c24583de806f 0x18e19e85e28087) (w 0x1b3a04fc13913a9 0x2e623b80b3899a 0x25a205ec24f06e5 0x17a423b40d58c76))) (q (q (w 0xb7c40940ed80aa 0x2ae207ec6eb0b7a 0x194432e41518142 0x1b1c1f682a30142) (w 0x3f20d1c6a70c72 0x13f41af835d0496 0x6961288b5e81fb 0x3400980110029)) (q (w 0x2abc1a88b568353 0x191432888d50076 0x234c127832f133a 0x1b2a0e0c97d01aa) (w 0xccc31d82bd05d6 0x8ec2e041c58c32 0x4cc16d889c8397 0x21e20f5c86511fa))))) (q (q (q (q (w 0xf5c0fdc8af0266 0x49c0f5834b1322 0x136436c89d505e2 0x7ae00080070a56) (w 0x216c08281171015 0x4cc63d889c8423 0x23da10bc8651106 0xa8c00f82c1120a)) (q (w 0x86436484fd02fe 0x1afc2bd857701e6 0x15cc43288fd0d4e 0x14ac2898045086e) (w 0x7ea113c4d90d06 0xd2c05e8991130e 0x1c844c9894f044e 0x209440e881b024e))) (q (q (w 0x15cc36c81b313aa 0x7ae003800103d6 0x27540fdc1330525 0x7ae00081eb10c6) (w 0x23f41138aed0d7d 0x1b64432852b09b2 0x209439089d5084a 0x206c4a7881d1326)) (q (w 0x7ec43142278366 0x40f589d5044e 0x1b6416d887883d7 0x27540a0885d10c6) (w 0x7ae00081eb013e 0x23220fdc34b03f9 0xf7a0e7c003039e 0x89e09380031372)))) (q (q (q (w 0x1ee44a784150a25 0x73c11380e709f6 0x2754295868309b2 0x89e5cb8898839f) (w 0x89c125c3a507bd 0x20744c984fb01ce 0x49c0e781410366 0xc29584d913aa)) (q (w 0x13e20e7c00103d6 0x251c3e3899308c6 0x231c295868309b2 0x11744cf42278006) (w 0x13ec3dc894f0a26 0x20c1ef855501ce 0x13644dc8227024e 0xc463852b0d06))) (q (q (w 0x8940738190844f 0x5044c9889b09f6 0x6cc4ea881d024e 0x13640e788c7044e) (w 0x40f580030a56 0xc3c18f8942839f 0x236c4ea86a7024e 0x197a113c0031192)) (q (w 0xa1c3f2424d8c32 0x15cc1ef822684f7 0x1b640e789d5024e 0xc0f589b90002) (w 0x23f413d873884fb 0xa0c19682b284f7 0xd9415187eb00da 0x44413d897f057e)))))) (q (q (q (q (q (w 0x2754093827d0202 0x15cc00189b9044e 0x40f586d9039e 0x9ee23184fc844f) (w 0x264c1db824b01ce 0x275440e81270282 0x14ac26c82270366 0x40f586d90006)) (q (w 0x712113c1cf0ae6 0x26e446e80bd0106 0x49c4768003118e 0x73c2b9822713aa) (w 0x71600081eb0db2 0x27540e2814100fd 0x7ac0e78573044e 0x9c0f4407f8002))) (q (q (w 0x5a0e2c35f01fa 0x71427d40178682 0x165406a41c589fa 0x7ae1278ae4839f) (w 0x8d443c81cf839e 0x1b641ab80f70806 0x1774438422780fe 0xe5c32282690512)) (q (w 0x19b419d824f065e 0x6bc1ae40d581aa 0x21e427d8573035f 0x1c432887901aa) (w 0x275c41286f3024e 0x2754341881b0db2 0x89c27d85730002 0x6cc40e899309b2)))) (q (q (q (w 0x23da06ac52b00fe 0x9c02c8905034e 0x15dc10c836102fe 0x1bcc390821707b6) (w 0x11422e843b104a 0x1a0c40d894f0a26 0x111427d84af0ae6 0x20744c984d909fa)) (q (w 0x69e4ea852b0366 0xf2415782ad0905 0x10ec0e2833b1322 0x1a0c45784fd088a) (w 0x85e29584d908ba 0x9a414485dd1151 0x93c19783970c8a 0x71431d866d0676))) (q (q (w 0x2c6c4b4843b13ae 0x1bcc0938007042e 0x144c36c8045104a 0x15cc341881b129e) (w 0x264c26c852b09f6 0x4b409981b3103a 0x89c06a81a713aa 0x4a2003c00100fe)) (q (w 0x21e406ac5950926 0x216c11081270db2 0x2094379833d1766 0x27540a0885d0366) (w 0x4003809f00fe 0x21fc2ca81c0800f 0x69e34188c911b6 0x64411589bb07bd))))) (q (q (q (q (w 0x275c0938003034e 0x39c36c81b31036 0x35443f41a781f6 0x8040c888db1132) (w 0x39c07d81a70282 0x275436c81270006 0x35603f80070002 0x131c3ad8321017d)) (q (w 0x1eb409a80670982 0x1b9c37081e90df2 0xcfc1b080270dbe 0x4ec5d983db0aee) (w 0xb4032887f108e 0x13f427d84af008a 0x9ea032c52b09b2 0x6cc40e899309b2))) (q (q (w 0x8ac11780650a56 0x1bcc0b680030412 0x264c36c88250e0e 0xb22032c1b3103a) (w 0x4406840678022 0x13643cf84fa817f 0x206c4a7851300ca 0x1c00089d50d06)) (q (w 0x20744c984d901aa 0x196295807f0366 0x3f401383d91629 0xcf409e89a506ba) (w 0x35427d84fd00ca 0x253c28980450db2 0x207440d86f31326 0xb40d989d5104a)))) (q (q (q (w 0x136403f800702da 0x4001852b0d06 0x1e1a587c48003 0x1baa016c62b0b81) (w 0x1042022c0e901ea 0xbbc01d40658106 0x346115819080ff 0x447486d90471)) (q (w 0x3f608689d081ab 0x13f449580e702c1 0x72c225413d96a2 0x96073802506d6) (w 0x120c43980591011 0x111430c8099004a 0x176c09e845d08c2 0x275c499833b068a))) (q (q (w 0x1c844c9894b0f52 0x209440e881b181e 0x14ac34184d90366 0x187424686210c36) (w 0xc46b890f0c3e 0x1b6449e86a701aa 0x7fa012c00111d2 0x5ec358803d003e)) (q (w 0x2c74495403d89fa 0x224209ec23b04b2 0x39c079836d07ea 0x4f436c893d007a) (w 0x1ea44a7833b068a 0x1dcc39089931296 0x207440d81390162 0xe940d98873104a)))))))) (q (q (w 0x14ac34184d9004a 0x243c30f84970c42 0x4474800311ae 0xe94012403d81aa) (w 0x21cc474800311ae 0x406a803d013e 0x1b640e7893c804b 0x26bc3bf881a807b)) (w 0xf4448409f867a 0x3d81f6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544993836008136789),(1,544992735355641897),(2,129757876101316),(3,8523224525002711048342),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1072080858955935917306779172883),(17,127006881947814),(18,544992735355641908),(22,13135149190774271000612),(23,125355601207437),(27,1031427681043259561),(29,12483674284),(30,6752053325362184495125),(33,1026921881452880022),(34,15089819494548301324294),(43,7932847631706153353351),(49,1396163716932083743),(50,828755250840281238),(51,981897982156013608),(57,65288783476248604302254213),(63,130304611565733),(76,13154721945),(77,4462669916623847844076646281920645),(78,389300641935207681905832873525591345864708),(79,299617156766812312605347471413),(80,12483698857),(81,1035923583082487951),(82,31243389005767659297109763554034080070630761480212),(87,1491011),(89,16778911943),(92,1126026365042745478),(94,828762948294221974),(95,981897982156128310),(98,6494006103054195196039),(101,788217905452007564),(102,792717656788680840),(104,761194658957279380),(105,139100905914525),(107,16980345015),(109,127008022667411),(118,1076477972511776935),(119,84628054144112147782762501),(126,828761848581169305),(127,1396253327129624598),(129,125908376821907),(133,65288783422205409042309253),(140,8449599696438547423365),(145,954862087519248519),(146,1044962121640173764),(148,139102986289309),(149,11437512784544503373843),(151,8052809885671217246535492279984153),(154,1387164214124453908),(159,2150170654705387390012889210535965),(161,103915996954781),(162,1026939473638891656),(167,101167351980185),(168,127557241880745),(181,7896021713497137275014),(183,1135037963552194764),(184,684615316571127832),(185,6789226077374068793492),(187,1866199586675566982899421140910088),(205,267426484283635801780595769380),(209,139101979713705),(210,846777347407716521),(212,981897982155915292),(213,1126020867819806867),(215,11364333881060644765716),(216,120411020517511),(217,1693419987324821589),(222,15369371823),(223,3300654586388159879863221498903696558469988356),(225,76168193389470842753155196),(227,57732997112675917161013396),(228,1310873),(231,16980041885),(233,65288783485265699161669767),(234,15504023718),(236,923324245609709713),(237,1139531664353321141),(238,37887460549781589250162963966414004372),(241,321047155025504792638101754159215139189909801022988308),(242,1286297),(244,56494218279722429378911210699348819972),(245,16980041900),(246,124826203092707527279206455),(248,886400735498763035595321565225),(249,15200531496286605164612),(253,6752323575429251383431),(254,55315034770457620273873031),(255,235235810914898493923309699076),(259,11363649242107258052628),(264,6678405983748827086872),(271,74959894786179616807723128),(273,26297272838392927807053849),(281,56830500705233119050761780671291883527),(282,810733705034899477),(283,125359158239381),(286,105015844151461),(290,12819202207),(291,79791723712386121001410564),(294,15973351593),(295,12819292332),(298,125907236135081),(304,8707908163811694452869),(313,108203325431501441642864647),(316,138548666638360),(319,129757943029959),(333,981897982156111924),(334,15839568048),(337,139100905971886),(339,11678351519),(341,2040039),(351,1139514621923090613),(352,16980435119),(353,828762948898226326),(354,7969885260331690958997),(355,16980418736),(360,828762948696899734),(362,1040432681274646664),(363,589428548463732511108972005697780283940902),(364,59488956659663841706005026728650768388),(365,16980025503),(369,128452353101016640017170444),(374,113260906135695),(379,7859141737249454276765),(380,9334899279194196615316),(382,1135026966690889852),(383,981902929958592644),(384,8486529194685113376822),(385,886396201694690895436865437737),(392,69520245147285744533102742),(396,101167352135852),(399,1139548159443722414),(419,307041169708493860410606764060),(420,815248850004713617),(428,137454926880940),(429,1040433780048076967),(442,13288939673),(443,1433759),(444,1396149973036613654),(449,17282053251296826546188019068156821526),(456,69520245219352135872135336),(471,1116994424628510761),(473,6678424000340991131676),(474,76473819184913246393303190),(476,16980435151),(477,828746454143238280),(478,118760544739481),(479,1035947774888738918),(480,139103053660262),(484,824256599485046934),(488,13134568226422474448932),(491,9334881264245931319444),(495,828755250437603476),(500,127008090144964),(503,1139510773431034014),(508,103915929854108),(518,8560329705973257527431),(519,119688268305299409180672066),(529,6789226077374672871560),(533,255943100613301973056467553314650466268903949686202372),(534,702640708921819161),(537,846777347407683732),(540,1026939476524966020),(541,1531272257522393141),(542,108311694327940),(543,109411205955716),(544,116008275722372),(545,124804368744580),(557,1026937276964839556),(561,11342651461),(563,11474424317879643684914),(569,972895730904801415),(571,1035945575865442438),(580,13134550211474074664996),(581,1026913634041897096),(583,2150170650171398972028632365580292),(584,70124486727690471777304711),(585,96218006151318),(586,139102986346655),(588,15053020595190753755202),(590,112709740839044),(592,113809252466820),(594,138554036224207),(595,120406322233476),(596,15369674888),(597,15973343391),(621,129757942751377),(625,5132068671073385674467250186518548),(632,981902380739747986),(641,824258248953725061),(643,990910679572709523),(650,12617996333166656798742),(667,136904768676053),(668,968391031027835033),(670,16711983319),(672,15503401095),(674,136903627546777),(676,16711852216),(678,2040021),(688,12544213862120780636180),(695,574473698252265855907775185030),(708,139102919237789),(717,9335169515514481582200),(722,139102717739165),(727,14765236369),(730,15369183365),(732,15436906723),(737,1031423831812808851),(744,9335115476717939490980),(753,1396163716932059167),(759,10920940888539839766533),(776,2040037),(785,139102718173332),(787,127557845958789),(788,118211593429015),(800,84628017489329076144701465),(801,1135037413527748780),(803,201218077605934),(813,129757943226544),(824,1126026365982359730),(841,16712007833),(844,136904567357624),(847,124825059259460919339827222),(850,9297992278594801811480),(856,36573843362474462166589460),(878,3481897),(880,1787965337157812228),(881,257522057164172478927826354196),(883,1823994134176776196),(884,824258248752439446),(885,1842008532686258180),(886,7748447747163028619411),(887,126035128849273411341033549),(888,3514653),(889,3547445),(890,846777897297813668),(893,3252489),(894,3350793),(898,3481873),(901,1769972931565568044),(907,262470492037476332793191841836),(911,3514649),(912,3547417),(915,3416349),(916,2793757),(918,3547421),(919,3383583),(920,3514655),(935,2109588490735310590562870363340808),(936,3547433),(940,14352044320389790793794),(941,1819512527466643500),(942,14499618272979467206722),(946,881506399244266231986032812052),(948,2531609),(949,18740564052032768300023828),(952,292182262275129505533585989652),(953,3547447),(959,1860051524471373874),(962,2072789),(965,2039992),(968,3547457),(971,136354877857879),(972,37480390175752494325661700),(982,14610298737421724516418),(984,1892528),(989,1126024165750956215),(990,12581242475300793319484),(992,3514709),(996,103669742931986839857840166),(997,12581165904211053658180),(1005,1026900988382969956),(1007,954843394345042004),(1010,1134987379439861884),(1012,963850593599782998),(1013,819735405523927094),(1014,1035908187637710950),(1016,3514711),(1017,3481957),(1019,2941225),(1020,15503646879),(1021,3481959),(1022,7221164273386175812283920135528516),(1024,15504023750),(1029,684627416702812184),(1032,657604719426961424),(1033,15237560108916392214578),(1034,3209981195945246973981),(1035,1130504673687732372),(1039,1866192158128120523177374324523020),(1040,4464598511229095051300),(1043,126034354072493372836585513),(1045,138548934582325),(1047,125908578640008),(1048,1117012568181407864),(1050,3121473),(1051,1044961022127964293),(1052,11363577185613537116185),(1054,125908578009221),(1058,11400502217102437531668),(1061,887309742174822532),(1071,103366404595866019574505497),(1075,14429659271),(1076,9150409303414520447096),(1082,981897982155882520),(1090,16980418717),(1091,2048751176628746425861783922286597),(1099,1949923),(1104,711649014467035166),(1112,13208364209366676987945),(1113,1035953266741813289),(1114,1116968032187777040),(1115,12654997893409333985302),(1117,9150242661430939549736),(1118,107598235332395619655786537),(1120,14429659281),(1126,9335083946570060996764),(1136,76170776073269245562290324),(1137,9187433413538822389784),(1144,130857454837965),(1145,136353804632183),(1151,981901280825409620),(1152,70124486763719268796407943),(1153,9224218816401206665373),(1158,972894631594459205),(1162,1116972980930379896),(1164,7859141737249454194841),(1169,981902380337037398),(1174,11437512798288398827539),(1181,1139547057448984696),(1184,828761848849604741),(1185,855785096552554646),(1186,6936804533563372576901),(1187,103367511432038939215175702),(1188,6383316631413488566420),(1189,3416421),(1190,11363577188362450542617),(1191,3383639),(1192,3383607),(1193,26598397344524330000916488),(1194,2393542236369772647757286555721750),(1196,26296424243129542303277076),(1197,84628017489329074735357972),(1198,1949907),(1199,16980418748),(1200,2810137),(1201,12617996333166656643094),(1202,14496768145),(1203,11437373172956055117855),(1205,139102717714585),(1206,14430101654),(1207,972894631594729605),(1210,108203214782563847118823494),(1211,14563606552),(1212,990909030104211609),(1213,1044961022799683748),(1214,16980418780),(1215,16980345020),(1216,13872496534515737878569),(1217,2393557092557860909359176994029588),(1218,833265447134494760),(1221,2548021),(1223,828762947891486870),(1224,828762948696793238),(1225,3416405),(1226,1040450275608510614),(1227,833250051756556328),(1228,16980476092),(1231,118760544739464),(1232,75867068878839691840135316),(1233,689132662241525788),(1236,959370087072440467),(1237,118210855846020),(1241,70125040170545079710187655),(1242,129757875667113),(1247,3416373),(1248,833258850064728118),(1249,12581075788782494711816),(1250,2793781),(1251,119307280253014),(1252,2924885),(1253,2109620692289638961272484285153300),(1259,3383655),(1261,7969961814929762992278),(1262,16980312269),(1263,126033763704625420093005844),(1264,14496817305),(1265,139104999612573),(1266,130857454641349),(1267,139103791587497),(1268,75262642718388286111776792),(1269,1017933926403367090),(1270,1387154318989631508),(1271,10921215642752396894246),(1272,2072814),(1273,13758627997),(1274,1121496924677243028),(1276,1387141674270367780),(1277,262473514794756239832709087236),(1279,93696104915640006664953897),(1280,7563885732482690171016),(1281,139102651064516),(1282,93998336303003415255498774),(1283,89464348029142593159110694),(1285,1139534965237235890),(1286,15973810349),(1288,16845750444),(1289,217903744076384856869003640854),(1293,828761849185280148),(1295,1121499673590669476),(1296,9335097462319832473764),(1297,2793753),(1300,84931392655893696445202454),(1301,26297272838392927807021076),(1302,12581075792630986752020),(1303,227807566732857297717214494740),(1304,8412562077158187901096),(1305,12544673229832528240722),(1306,1396163716931960863),(1307,16980492478),(1308,11437512780696078565398),(1309,8560320698775009263749),(1310,103367511405016790554009622),(1311,779210706197266572),(1313,1126024165952250003),(1314,9297978755151536250903),(1315,122407650373614628820762655),(1316,7969822190145430036613),(1317,53199193175658590463164552),(1318,828755250907390100),(1320,76169374120719644240347284),(1321,15973343399),(1322,1400652473018236948),(1323,2040040),(1324,16712007895),(1325,100617461948569),(1326,127008291619031),(1327,102763306749625409193877524),(1329,846786653540582525608260788249),(1330,972895730301067411),(1331,9150553435095270719608),(1332,292182262422707962826025254932),(1333,896317493198864519),(1334,1556591),(1335,8781695141208258961583),(1336,995397782700515474),(1337,7969822193993922060423),(1338,103065279950113134065795094),(1339,65288783476258500376731781),(1341,1130506872912519316),(1342,6896645719727749085467777490894916),(1343,8523251547150365376687),(1344,30830486412040401280090116),(1345,8449455565305607004329),(1346,15503909032),(1347,139105000005820),(1348,7932928701997742473352),(1349,7969952822025031950489),(1351,1022420481855627428),(1352,1022418282630906004),(1353,828755250907390102),(1354,15973785776),(1355,3166850113202627131669033295454382120826470417),(1356,8523224525002509566087),(1358,15839592679),(1359,75564874317425281745617030),(1360,841827942096867203839190163524),(1361,1135011021691650204),(1363,1076461478293684399),(1364,1139511873076871343),(1368,963870386419851397),(1371,1071970524056510609),(1372,15570952368),(1373,127008089636999),(1375,16711614617),(1377,102763306749625409194074141),(1378,1071984270167023814),(1379,7969952822021810364549),(1381,1556652),(1382,118761685508231),(1384,7859137233649826865285),(1387,3099395315889445421062),(1388,3210003715043230998548),(1389,3732416506929978754610264835981447),(1390,846777897163571333),(1391,3456776136663793465658928048318557219538911236),(1393,1071983720276615337),(1394,2072766),(1395,13208332683068297371689),(1401,139100838273117),(1402,19948751844240868136501252),(1403,1866199586674829216723113083084820),(1404,120411020517526),(1405,886400735277397602011667947561),(1406,8818588628805050089668),(1407,972891332119953543),(1408,8117540287063797440669),(1409,118761685926095),(1410,9150553421901131186296),(1416,1892563),(1419,2072807),(1421,16980041887),(1423,1139542110049312935),(1424,232759326963799318555384815636),(1425,232759326963799318555384848409),(1426,84628054382809525573066757),(1427,262470492037476332790507159556),(1428,8377402724799867251619418779992086),(1430,299617156656059759778901180436),(1431,16778715295),(1433,15571148976),(1434,13134568226422474448964),(1436,9335043396581295685780),(1437,118761685704851),(1438,15503999191),(1439,11363649242107862130708),(1441,108312969494662),(1443,824258249356419222),(1444,16779108542),(1445,2109588490735310581555671108583432),(1449,2072783),(1450,16980025517),(1453,103367511432038389324652566),(1455,846777347407683748),(1457,8449433044008532385925),(1458,31133566412661804285370376),(1459,118761684787223),(1460,337586362672604667849090678873794277482516),(1461,1044962121640239240),(1462,127008090284168),(1463,130857722962095),(1466,2941239),(1467,11745460383),(1468,15384980920975722315796),(1469,15827450544176243048456),(1470,959366236432547868),(1471,108202698242201285109932073),(1472,4624854909797813294788254985568404),(1473,846779546430898324),(1474,1044953874094497927),(1475,8560316189677756973254),(1476,7969952822025031950483),(1477,2040024),(1478,2040023),(1479,118761685704839),(1480,71335183677961894102401192),(1483,1302681),(1486,102763306749625409193877529),(1487,70126147096801536703266948),(1488,11437512780695877181465),(1489,959366236768223379),(1491,1396146123605008409),(1492,16979828889),(1493,981886983952621719),(1494,7969822201690503454853),(1497,1387155418031472669),(1498,139105000005852),(1499,14496825437),(1501,7969880750134456926341),(1502,972895731106373785),(1503,131404995559591),(1504,950343643813716100),(1505,118761685434515),(1507,11437373172956055117849),(1508,1044961022799421613),(1509,1062977070912282788),(1510,16711983288),(1512,103366958029716727928627222),(1514,855785096552300583),(1516,125908847075538),(1518,1761440),(1521,93695551328666361425813529),(1523,16711983320),(1524,7268863942938726662278),(1526,84628054139606348930883592),(1528,70126220762173494038659208),(1531,1802455),(1533,990910679572783237),(1534,136904768422041),(1535,1802453),(1536,124825059259460919809728537),(1540,127558852821199),(1541,118210789040281),(1543,2048231),(1544,14295498909),(1545,855785096552554662),(1547,1695934),(1548,302093036513242585241462652948),(1551,2150190453584401461496005454520324),(1552,11363577188362316300317),(1553,1387177408263913492),(1554,136903694672053),(1555,7932928706945544798356),(1556,1031443076219551892),(1558,16980025501),(1559,108207678930658481849253958),(1561,249),(1562,14496817297),(1563,118761685926023),(1566,1139538264443338916),(1568,16711614633),(1569,16711590057),(1570,16711876777),(1571,1387141674270367764),(1572,11363649245956354228265),(1574,262463237744567271133242507268),(1576,70124486754712069675851909),(1577,84628054184646193696636945),(1579,16980222140),(1580,107598235323386772274356229),(1581,17613609726801645310645872814238875652),(1582,118759672193175),(1585,855784546662424726),(1586,84628054391816724358004743),(1592,69519986937905258561773718),(1593,1035927428419862556),(1594,53803323994527478711566364),(1597,14765252765),(1599,14765252753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac427e846310e5 0x2c6c40e88ab1326 0x235c36c81b3127a 0x9404f88f90006) (w 0x426c86830a56 0x9404f88f9007a 0x426c86830a56 0x15f41f387bc8003)) (q (w 0x3cc43b40039586 0x111424140259126 0xacc173824e807b 0x21a4161409f871e) (w 0x35625783468163 0x207a09ec1430349 0x5862bd8447011a 0x2c612882570161))) (q (q (w 0x40443481fd1229 0x24520c8c34b0222 0x17b20a3c147029a 0x161441841a58c9a) (w 0x1944196865e834f 0x12940d341b38c32 0x18640e0c5ab13e6 0xec5088902838b)) (q (w 0x13f4511895a8397 0x1f2442f41fd89b2 0x8945d681468403 0x297a10bc87712ee) (w 0x5e2113c219145a 0x8643e187210272 0x1364012887714be 0x85c03242399126)))) (q (q (q (w 0x864517406582da 0x21dc4498025042f 0x93458f82ba8497 0xa8c19680830c32) (w 0xad41898a5284f7 0x245213ec143065a 0x41415e82b50096 0x2a0c1b789450142)) (q (w 0x9f612c860f04fa 0x264c38f87f10149 0x1732141c7750ef2 0x1212149c6330c1e) (w 0x18fc01d429f8c26 0xabe510803a855b 0x11dc25d85e90cb1 0x129422d80530572))) (q (q (w 0x2ac404c83750c32 0x16ec359808307be 0xdd430c89b2856b 0x444164c9150106) (w 0x143427982b50202 0xad6296887700ca 0x14c23b84bb1539 0xdd430c84a508b6)) (q (w 0x16ec35983df0132 0x516041814485bb 0xc2416fc30d146d 0xa8c0b580510566) (w 0x14341b783df06d6 0x68c22d42eb8106 0x2a3c15741a38132 0xaf418382a31506))))) (q (q (q (q (w 0x96404186130572 0xec45d8490855f 0x28841a78033087a 0xdbc54783670b9e) (w 0x184c12c82991506 0x1dc03687e48067 0x4340a1836e85e3 0x126c22d848685f7)) (q (w 0x1ff44e48a7c860b 0x5ec123885e861b 0x4e438f87f102f2 0x3cc10c81fc82f7) (w 0x278c1fa8a7a848f 0x118413b8382861f 0xd34128803a8643 0xc960a1836906de))) (q (q (w 0x1bac0bd87790255 0xcbe3e584f88257 0x272c27e801d1385 0x1bec022812b0892) (w 0x16cc2bc840f0932 0x136429681390642 0x20c4329824c803b 0x1aa431c80a10076)) (q (w 0x279c36486cb0d56 0x1de41bc433f8c32 0x88c0bd812b008e 0x12641a386fd0432) (w 0x1364223844909ee 0x303a023c1390a5a 0x934506832d1422 0x2b7a0bdc6190c92)))) (q (q (q (w 0x13f42df80f50c5e 0x1f1c3b989931296 0x7422f885f0f9a 0x4e429684d90642) (w 0x7121a3c5b30aea 0x13dc51541c58442 0x101400e834708be 0x24d40e288ad0426)) (q (w 0x1acc11c857502f6 0x24bc43b852d0532 0x93200ec001074e 0xfb415180a10ca2) (w 0x15cc00e893f12fe 0x20c200ec001074e 0x27cc36a85850c9e 0x2ddc153424d8b56))) (q (q (w 0xe640c883d6868f 0x644058836a86cb 0x21dc1cc834b0002 0xdce621800111f6) (w 0xe3c20b813d049d 0x41408b8915050e 0x15f4449813d82e6 0x5ce1cc834b0002)) (q (w 0x49c09989911159 0xe641a5813c8703 0x164211413d8002 0x224c012821902ee) (w 0x13640b98381027a 0xe641a5800102da 0x24fc1cc81da827b 0x16cc01641738002)))))) (q (q (q (q (q (w 0x1efc49a86c70fe6 0x36427d8007076a 0x24bc11d82510242 0xdc2198b5f15ba) (w 0x941cc834b09e6 0x5cc2b98595057e 0x23ec1cc813d127e 0x310c0b6800109b2)) (q (w 0x205c05c402d86e6 0xb540c880b11202 0x3f4041861906ea 0xde47d88770732) (w 0x14b401b83a70d2d 0x4286802d0a52 0xde53a84f8805b 0x1174456857d0282))) (q (q (w 0xdd40328893088a 0x1a2c26c80fd0132 0x22ec22e803c8163 0x41408b8a2b03fa) (w 0x84c0d9832501ce 0x8e413e81c5115a 0xa6430c80b110ee 0x2c600086b3005a)) (q (w 0x51415a825705b9 0x14a428684f3125e 0xb2207ec52d10ee 0x3f412c85c30b6a) (w 0xdc4058852d10ee 0xc32058c001005a 0x24bc13d833f046e 0x136404c82af088a)))) (q (q (q (w 0x165419f40fd8002 0x10aa090c93f07ea 0x91c2bb857b0892 0x2bc34584d90496) (w 0x88c261813906e2 0x1c644a789511646 0x224c10c802512b6 0x284330413d90ee)) (q (w 0x24bc019863307da 0x186407e8121027a 0x2eea019c001127e 0x1940d180fd9562) (w 0x14b443b8099055e 0x143427980330a52 0xce000893f06e2 0xca090c4f5152d))) (q (q (w 0x1b02019c02d0162 0x2b7c33483e10c5e 0x1f3441987731742 0x2bc34589471802) (w 0x28bc07a840506e2 0x136429681390426 0x5162c981a68163 0x1264223862d065d)) (q (w 0x11405885a10b3e 0x84c2028a2f0642 0x740e285b3115a 0x2bc34584d9125e) (w 0x24d4359813906e2 0x21dc296823902f6 0x104c0a8401d8002 0x8842d5824d028a))))) (q (q (q (q (w 0xc9c3ad40b18c32 0x9d41a187050182 0x2e8438e801f0042 0xa0c4ad812b174e) (w 0x1edc02284d503fa 0x103c3ae84990df6 0x1a2c26c85a1148e 0x4e42968371015e)) (q (w 0x15d42bc84050426 0x10c41938ade803f 0x1f343c380f50ee6 0x7c4a38c010ee2) (w 0xdc4057868b0d7a 0x101410981390a5a 0x19441968a94803f 0xd3420e86d28043))) (q (q (w 0x28bc073836d0cee 0x16ac1168857003e 0x84c09c837109b2 0x14b411c8143115a) (w 0x113c2e9401f90ee 0x2e0c05040458c6a 0x5145178ab901ce 0x50c00f86190ae6)) (q (w 0x84c20283210042 0x16ec12c80b1115a 0x8e40bd8935003a 0x4e4296829909b2) (w 0x2a1a00ec00110ee 0x1a9c010801f8546 0x278c09e892f0183 0x14b400e893f0d4e)))) (q (q (q (w 0xa64019899710ee 0xaea00ec001005a 0xa8c050865114a6 0xb61d282f907da) (w 0x20c2019c4130141 0x310c00e412b96a6 0x54630b8a56827b 0x4f609e800111d6)) (q (w 0xa6a0b9c4690021 0x23ea0c8c5830b22 0x21a407388ad15b2 0x42c0cb8199028e) (w 0x42e2aa80830456 0x2920a3c14d0385 0x1dbc4a7871f0f82 0x29609c894d0ece))) (q (q (w 0x20c309883710d1 0x3ec0688892829b 0x29ac21f40d181ce 0x69e4e28bb2832f) (w 0x2de20d9c307052d 0x180c5f841c3888a 0x15e42ba8716838b 0xdd4252847683b7)) (q (w 0xb544bb814d0c32 0x14340a9886900ee 0x5360008877073e 0xb540fecab908ed) (w 0xe7c199861906ea 0x88e1ef81230106 0xe7c0a680bd0216 0xf741ab850d09e6))))))) (q (q (q (q (q (q (w 0x443b813d127e 0xcf40d38ac28217 0x69e4bb85ac829b 0x23ec0a688930456) (w 0x4f449f84d90216 0x2ea085c00110ee 0x10401f809109aa 0x1bfc3da813510ae)) (q (w 0x1d644fd822d0dc2 0x168428c85ab081e 0x9c4b186650682 0x253c382836106ba) (w 0x15e42ba89bf13be 0x1c6c38c871d0ae6 0x22b41098179145e 0x136411388930162))) (q (q (w 0xfe07b83dd1226 0xccc001862b0cc1 0x1b4c56588930d3a 0x23ec45684190162) (w 0x186401f81390266 0x24fc000813d09b2 0x28ba001c0010216 0x278201fc57d0416)) (q (w 0x10629688770a52 0xe42ce84a308ed 0x16842d3848f0972 0x88c05e40398a1a) (w 0x73401c851d024e 0xb54396894f0f2e 0x23404487c30f72 0x207c27f88fb1382)))) (q (q (q (w 0x215c07d857d15b2 0x8bc22e84451126 0xdd404c82090456 0x136428684f30b5a) (w 0xf74041891306ae 0x4f402088ad127e 0xc29688770a52 0x84c0bc40038002)) (q (w 0x1061fe84308073 0x292001c1510005 0x10144aa409181ee 0x117c59340a58426) (w 0x11144c140b188c2 0x9c3cc40bb88ba 0x2ecc1af84fd09f6 0xdf43ba89bf1326))) (q (q (w 0x251a013c33d09b2 0xe34565410b916e 0x21a44f380350572 0x20c30c80430132) (w 0x16a2021c39f0b76 0x4d62ca822b12ee 0x1f044bb8bb709f5 0x536456876f044a)) (q (w 0x3ec111c1351125 0x21dc001813d044f 0x164441842398002 0x10c001424d8b06) (w 0x532021c00110ee 0x224c1ed8bb315b2 0x10c47d833d026a 0xc09e84d90472))))) (q (q (q (q (w 0xdf2021c00110ee 0x164409541358842 0x1654094412b8b06 0x3ec44288928253) (w 0x10c4978003027a 0x27c4cc414d8002 0x93c1c5838d0c7e 0x21a403b825b15ca)) (q (w 0x4fa11cc8fb1382 0x14642b084fb0986 0x1d9c3b7894f0f82 0x221409fc8931766) (w 0x1a2c48984d903c2 0x9a13dc239067a 0x9e345859f080a 0x8e4013827b1159))) (q (q (w 0x2a4a11cc92f0d66 0x2c213dc0011382 0x74428c8089011a 0x5c4a78797126a) (w 0x1f0c3dc86550e5a 0x160c2c884fb1062 0x2b94165831f0ae6 0x167c35380bd13e2)) (q (w 0x224c42b88ad07b6 0x824115822f044a 0x136447d89c104f6 0x443b8913027a) (w 0x4a409f40178006 0x9c45682250926 0x8e400b868b067a 0x1acc09e84d9029a)))) (q (q (q (w 0xc02188771226 0x73c44940178002 0x1ca427d408981f6 0x83c0f38573039a) (w 0x224c456831f07b6 0x73c0a78ae50596 0x22409386a7017a 0x426c88fb1382)) (q (w 0x21dc11281a68253 0x5040a6c8ad027f 0x21dc09e80170252 0x23ea00bc0010006) (w 0x7aa044c0010112 0x15cc22285d10c7e 0x264c26c8a6909fa 0x1e5c04489470f8e))) (q (q (w 0x21a403b825b038a 0x443b89c111f6 0x1e5c32a8ae28113 0x160c2c88a691062) (w 0x224c36280fb0ae6 0x1a9c05e81cf0c7e 0x21dc4e088fb0112 0x20c14f40898002)) (q (w 0x20c44f884cd12ee 0x18fc36285830b22 0x22409386a7017a 0x443b88fb1382) (w 0x198435580a08113 0x4a63078633176a 0x224c07d88451765 0x4a40a7c5730b2a)))))) (q (q (q (q (q (w 0x136400b8089067a 0xc021892f027a 0x2c6c00140178002 0x167c2d080d48087) (w 0x2244b181ae8113 0x26fc4c9894f09fa 0x5e4517871b0e32 0x10c45681330426)) (q (w 0x1acc26c81bb0b2a 0x5c07b89130006 0x35a044c001027a 0x22b4099824b0ae6) (w 0xc26c80890086 0x23ec00b816d0002 0xc7c36940438002 0x22b2044c97f07f2))) (q (q (w 0x1da432040d59636 0x35e19e82191766 0xcf426c814f18f5 0x4e434580a5115a) (w 0x10c094c0d71126 0x4f400b80010006 0x160c2c880be8007 0xe200bc97d16a6)) (q (w 0x54400140398266 0x1d444eb82d88087 0x90c2e087f50fde 0x20e205fc33d0b66) (w 0x1dd414189bf0486 0x3dc09c833d06fe 0x6be0378914829f 0x71622b82630b9d)))) (q (q (q (w 0x1b743fd8c5905b1 0x16cc3ba87771296 0x2a5a0e7c33d0486 0x1d92046c1d1011a) (w 0x264c4a584fb15e6 0x9c40a741e7937e 0xd040f4414f8d0e 0x24447241e98876)) (q (w 0x2461b880af1256 0x78a11cc76906c1 0x253c3bf871f0f82 0x25343b3876f12a2) (w 0x2bc34184d9067a 0x6ba0f1c0f706e2 0xfdc0f541af80f2 0xf4212dc23503d7))) (q (q (w 0x18ac3f9827b8bf2 0x90c1b084e30eda 0xa6e329865884fb 0xf3c0df813b01a9) (w 0x13ea06ac93907b2 0x1fcc3e0827b15e6 0x3541b0876d0ede 0x1f1c224823317a2)) (q (w 0x13640f389cb0e9a 0x3562d985f90486 0x3dc01c81e70e35 0x15cc0e6413b89b2) (w 0x8cc2d386f1091e 0x112422385a10ede 0x3541b0874d0f8e 0xf6c10781e71396))))) (q (q (q (q (w 0x25dc5d4889301f6 0x24e426c813b10ee 0x16cc2fc82431226 0x9f206acb1b115a) (w 0xf340f5889301f6 0x1e5c26c86a701aa 0x24bc58b893511d6 0x178c0a640d59866)) (q (w 0x23ec0a7833d039e 0x24bc49a85f901aa 0x30cc49c891311d6 0x4ee30880d5962e) (w 0x1732095c12b12f9 0x4aa0a7cb9105ca 0x236206ac0d50276 0x2f2a06ac0d51866))) (q (q (w 0x8745a5412b8bfe 0x1aac156413b80c2 0x73e02d817c837f 0x34c36481bf0d95) (w 0x25845ad40d38b2a 0x79e32b8a6e837f 0x4fc58d812911f5 0x25dc2d2889283d7)) (q (w 0x8ce1048213041e 0x222020c7910081 0x15b427840898d4e 0xd443dd83cb01c6) (w 0x9f629d8a5c81c7 0x2d8a14fc34b15a1 0xe6400342ad8696 0x1163068044800f)))) (q (q (q (w 0x24b215ac5f91179 0x181c60442c98d16 0xbe626f8a6285bb 0x2a02186c68913fd) (w 0x1a240f84321886e 0x72e0a181ca83e3 0x2c82157c3a5055d 0x10d44fd43258a5a)) (q (w 0xcfe1a583ee865f 0x71a032c3a500c9 0x10dc05841c78732 0x29609880a48163) (w 0x122a1afc52d0ee1 0x17e405f43738106 0x42e345810a817f 0x7fa16cc24305b1))) (q (q (w 0x15cc51741ff886e 0x27c4328801e8703 0x1b7416c401f8d4e 0x2c42ef42d993ae) (w 0xe2e1278aca8707 0xc1dbc5f513ce 0x35449c812911f6 0x30cc47588770a5a)) (q (w 0x2ae401986d48253 0x7ac47540338c9e 0x2ec04c41eb9866 0x42a05dc4d906ea) (w 0x42e19e84050282 0x279c23b80530179 0x2d4c041837505aa 0x270447d85f5017b)))))))) (q (q (q (q (q (q (q (w 0x2b641ed822285ab 0xc0b688ad05aa 0x23ac06a812903d6 0x4a661989390a1a) (w 0x5320f5cb750bbd 0x23ec0a6c1410272 0x30cc09482239276 0x125410c838085ab)) (q (w 0x1a9c4f18893027e 0x169c2b984fa8703 0x264c38f895b12ee 0x8cc51a87750ef2) (w 0x9c416a8381115a 0x1a9c26c8c0f126a 0x30cc094893b11f6 0x88c26c83808467))) (q (q (w 0x21da16acc330252 0xb54456835f0176 0x2364286893b11e6 0x2ee61981290466) (w 0x30404183730059 0x92c0238246805b 0x224c497802d10ee 0x168420289e30182)) (q (w 0x2ec16a88ad0b3e 0x244c26c86b30446 0x24ec47988fb0d4e 0xc2fa850d0252) (w 0x30cc49c823311b2 0x2664518807e805b 0xe6c55482bf06ce 0xd9c12f82c2808f)))) (q (q (q (w 0xe6c15682bf10d2 0x68c07e809880ff 0x4a64b288568177 0x48415a41a38652) (w 0x1e5c2fc897508be 0x19244898939126a 0x1fcc37886d10c8a 0x1dbc1fe840713ae)) (q (w 0xd843b587670eda 0x215c1ed832902c2 0x824115822f1126 0x1a9c43b84d9034e) (w 0xb4296813f115a 0x48661988d90486 0x13fc25981a1065d 0x1c9c4c981d1039a))) (q (q (w 0x1dac21882410f12 0x93425f8ae507fa 0x4841ed80890ae6 0x22b449c84d911d6) (w 0x8ac4498209027e 0x16b411788570652 0xb429688770a52 0x11a044cc3311b2)) (q (w 0x62c1b640478696 0x17e40cd823b06ce 0xee449a82710b66 0x25fc19f862b049a) (w 0x8bc42b83291332 0x9c416089348243 0x10c43c38951146a 0x4841e682a302c3))))) (q (q (q (q (w 0x16ec02388fb080a 0xca4104813f115a 0x14a42d6822f10ae 0x2364016852d10ee) (w 0x1fa0cdc0891866 0x18040d2407f8696 0x9a413889350b6e 0x10c43c38951146a)) (q (w 0x10144af83cd0546 0x66c497807f11f6 0x8bc42b83290112 0x4fc45685ad0412) (w 0x14b443b852911b2 0x11da03fcc33005a 0x184c4cf863304fe 0x270430c80bc8113))) (q (q (w 0x23ac1ed8ad911f6 0x4fc456807f0a1a 0x14a42d6822b1126 0x30cc016852d10ee) (w 0xe9415780ba8337 0x4fc0cd83650177 0x14a4296887700fe 0x13cc2868c33005a)) (q (w 0x8043368a12805b 0x120a03fc1390d16 0x1914458419b80b2 0x69e25581ca8343) (w 0x772100c3090da9 0x1b2c59c86ab05de 0x16544f183f50b12 0x239407d888c83bb)))) (q (q (q (w 0x14a44b588768447 0x3ec07b889301aa 0x356619802d11d6 0x35401680e703b9) (w 0x9c42d0832083bb 0x28d428b851904de 0x10c43c38951129e 0x8240908405079a)) (q (w 0x5340d185ad115a 0x236426c8555027e 0x3ac07c80f3125e 0x11c47988fb1126) (w 0xb40ee802501aa 0x582075cc330a1a 0xf341518329080a 0x824117812110ae))) (q (q (w 0x236402385ad11f6 0x14a409f88ad125e 0x3cc01280d501d6 0xb461981dd1126) (w 0x193c100865c808f 0x25f44cc824d0546 0x35461980470c66 0xdb206ac151008f)) (q (w 0x2ae40d382b1067e 0x25fc5aa859b0c9e 0x39c4c2802507ea 0xc2fa8299005a) (w 0x3ae06a8939008e 0xa8c05082810575 0x21da07cc43307da 0x35401680f7044e)))))) (q (q (q (q (q (w 0x3ac090c0d511d6 0xb4073830e81d7 0x2ea09fc0eb0242 0x1944bb808301f2) (w 0x17d407384f30a1a 0x48449c80470006 0x224c079802501d6 0xe01680d5027e)) (q (w 0xd6c15d823d05bd 0x5ac1b483ed0546 0x265c62e80d080cb 0x21dc2948299005a) (w 0x11c06a80030a5a 0x14c032847681a3 0x95c1288305090a 0x7415782eb0bea))) (q (q (w 0x89444980fb11d6 0x34452683df0456 0x14a429688770106 0x11c06a89390006) (w 0x13cc286802d01ce 0x234c2fb88d48007 0xc0008b171166 0x17d40a7865a803b)) (q (w 0x16dc31980030002 0x19a016c01f003a 0x164432783bf0bf6 0x17d44be86590b06) (w 0xc000802d0c66 0x17dc473401d803a 0xedc000402d91ca 0x223a023c01d0006)))) (q (q (q (w 0x894110887101ae 0x23dc01983c10b56 0xc00085f50bee 0x4d2032cb1b003a) (w 0x3dc09c80910506 0x21ba048c33d1256 0x19447a8091172e 0xb43418b1b015e)) (q (w 0xc2958001162e 0x26fc5d9888e80cb 0x259c43887751752 0x22a4202833d014a) (w 0x434185f711ee 0x88a048c0030a56 0x42c43780271752 0x229c47a8141014a))) (q (q (w 0xb403280470122 0x434186b3162e 0x26d2013c0030a56 0x18cc09581d50552) (w 0xa4a016c01d004e 0x3400880130886 0x160c2c88b530476 0x1364353897d09c6)) (q (w 0x14ac0138633003a 0xe7c05e40658006 0x1434032899904b6 0x18cc00180010bea) (w 0x5a032c01d004e 0x13ec3e186f3188e 0x26641e6897d0ae6 0x5cc04440178c66))))) (q (q (q (q (w 0x8d42aa83750106 0x160c2c88595002e 0x1364286806512fa 0x14ac0168027003a) (w 0x193c0c840178006 0x196419680d3119a 0x9c3198017058e 0x7400180010bea)) (q (w 0x21bc2fb8870802f 0xb62fb888c804f 0x17aa032c0131141 0xb46394089887e) (w 0x12540408230805b 0x11742b985ab0906 0x91c5158a2f088a 0x1a9c4f1802d0432))) (q (q (w 0x742fa84d90d66 0xc0409c852b002e 0x458b8027008e 0x30b401640918006) (w 0x9c04880f30d66 0x5c0018001162e 0x15545cb80ba8007 0x13cc28680470006)) (q (w 0x5c0608017003a 0xc42854003803a 0x23fa00bc4591476 0x25ea00ec5830b22) (w 0x20c2013c5b70c02 0xea016c5870b2e 0x4dc0e740318612 0x24619e8ba0808f)))) (q (q (q (w 0xb205dc33d1891 0xd0456b402d96a6 0xb418f40bd86c2 0x2cd2016c4170d4e) (w 0x1072060c62b088a 0x2cfa068c2cb059a 0x1fd43a886f30bde 0x17e412180bf04f6)) (q (w 0x2a1a05fc271067a 0x8e40bf40d38ce6 0x35e1ed80f101ab 0x284c1bf866b03d5) (w 0x24d203fc07f0cde 0x1fa075c95117c6 0x29b203fc2710272 0x29545e340f987fa))) (q (q (w 0x86412180d68217 0x1fe343807e81af 0x27c45728651063d 0x1a9c5a9801d0243) (w 0x1d4413882d6803b 0x1e14001801c8257 0x4fe1228c16826b 0x80a0a6c62b04f5)) (q (w 0x2f441340ab8156 0x3ba05ec2431892 0x12c4410405f80be 0xce30c803281df) (w 0x145202ec05d0161 0x53e4a7869f0bae 0x136243804d08fd 0x54614483991825))))))) (q (q (q (q (q (q (w 0xaca0b0c81511f5 0x95c17d832b1496 0xe9403e82290126 0x5ce29d851e82d7) (w 0x69e27285330a3d 0x13ea0e7c64b1589 0x9ac62d41dd93da 0x23e25b808e83d7)) (q (w 0x2cb2100c5830b4d 0x84c42142238262 0x1541cb4227843a 0x8ce0308bec8453) (w 0xefc21e82ff07d1 0x14ec0088013001a 0x248c00188fe846b 0x91e33c851e8473))) (q (q (w 0x1a42125c5311659 0x57421e424d8a62 0x6c0bc425b82ca 0x9242e0401b82fa) (w 0x9ae19a80ce8493 0x42a137c0d902d1 0x25740b9410b867a 0xa4e2fd869084ff)) (q (w 0xcf43b382d90ed9 0xabe2c7850a8553 0x314a158c1630791 0x3d437342bf843a) (w 0x152c15742c181d2 0xb1e09a893e855f 0xb561cc82870565 0x7ea16bc1130a11)))) (q (q (q (w 0x4541b441fb82a6 0x73e23881ce85b3 0x2e7a16fc2711471 0x1492175cc2908a6) (w 0xe946134301899a 0xc3e2d986e2860b 0xc7e06c80df03ad 0x2e220dcc56b0371)) (q (w 0x90c187432189d2 0xcae23583e8861f 0xaba16bc45505ad 0x18f4330410f821e) (w 0xcbe36c88ec855f 0xbfe17f84650019 0x26a1adc60b0d25 0x2da04dc49f0b26))) (q (q (w 0x257428f4317862e 0xd9644b85f286bf 0xd1416484e108cd 0xe0618a803a86e7) (w 0xe021dbc009023d 0xf0c330865f05e6 0x7ae1a181ea8703 0x121dcc0d90a41)) (q (w 0x134418b40058c6a 0xefe2a18bbc862f 0x149201ec03d09f1 0x1e45e043c185fe) (w 0x73e2ff81ce80f3 0xf261a9815d0725 0xeda089c113158d 0x1ab40d5400f801e))))) (q (q (q (q (w 0x48635381208357 0x12942d384a90b39 0x121423b849b0946 0x1b6400e891e876f) (w 0x1b3c35780a0803b 0x5243ef40a18cbe 0xb9c01843cf82a6 0x13bc4f540318786)) (q (w 0xf0c12780e287a3 0xb341a585b7072e 0x38427684e90cea 0xf0c1c2836887ab) (w 0xb7400943d78696 0xd8c2e785cd0976 0x19d42db80e31286 0x13bc07084ed09d2))) (q (q (w 0x3841eb83d481c3 0x284433f40e181ba 0xb3c2db834b01c2 0x1ab400940e1859a) (w 0xdb406e867f1812 0x173c2e684bb05e6 0x16dc147803b04be 0x19fa071c0e10696)) (q (w 0x36406e83970d9a 0x16dc07185ed0696 0x1734179836c81c7 0x79c01d428f84be) (w 0x16dc07080e3051e 0x71421f40e18696 0x16dc2f685eb0522 0x1032070c64901c2)))) (q (q (q (w 0x13ac50540e388ea 0xa3e109887a83cf 0x382148c1531531 0x286c16840e18bfe) (w 0xc49243638696 0xd4411e43d5923a 0x17c02386e0847b 0x17e2eb8378808f)) (q (w 0xf5e2c0858b1061 0x4e42968a0506f1 0xb8404743d989b2 0xb862c58bfe811f) (w 0xa4a195c53b0655 0x2c04d42938d02 0x26e01883808017 0xc3a1b9c68b06e5))) (q (q (w 0xca409d430f8bf2 0x4ae2fc812a8277 0x2f2046c20d0119 0x14b414140bd937e) (w 0x24dc2fb89308507 0x21e407b88ec8703 0x2254010814287bf 0x16227800487cb)) (q (w 0x44006843f1001 0x42fa8c090026 0x303a1f4c0050b6e 0xfa61f483ed8d5a) (w 0x31ea10bc139042d 0x17ec49b43ef8b0a 0x2f2401d43f591b6 0xfde1b6867b069a)))))) (q (q (q (q (q (w 0x11145228573006d 0x2645cb85a708ba 0x1364001855506ea 0x109c00d81fe806f) (w 0x11841bc82c9146a 0x253c0a7885f0bae 0x1f0c3dc87730e42 0x9641fb401b8272)) (q (w 0x39c07983df07ca 0x175c515414f90f2 0x15cc2d5820901fe 0x6c0a7828309f6) (w 0x8401b88790272 0x24f449b85fb11b6 0x136400186830db2 0x16ec00085f50a56))) (q (q (w 0x1ab4057855b07d2 0xc36c88fc8037 0x1b641fa401b8036 0x93c31b86610666) (w 0xc00d86ad0da6 0x6e1f480010bea 0xbf422782550715 0x6c2fa80a10c9e)) (q (w 0xfa449b85fb11b6 0x28aa07fc0030002 0xcc11383fd00be 0x2ae432783370daa) (w 0x2f1a019c1390bea 0x96447681e30842 0xa0c01982fd008a 0xdc43c814f0272)))) (q (q (q (w 0x236c07f88fd0042 0x24f448b89370bf6 0x17d429580030d06 0x6c1f485bb0002) (w 0x11140cd401b8db2 0x436c83808043 0x236a019c01b0006 0x1b6401bc9310bfa)) (q (w 0x3fe4f2816e80bf 0x17d402f80990c92 0x6c000800304f2 0x5ec02f414f8066) (w 0xcc00d80010006 0x284418385ec8037 0x113c11a40338ce6 0x175419581cf04fa))) (q (q (w 0x5ee1658aa280bf 0x66e30084570b9d 0x1eb2083c1070a0d 0x1c7c3f8812f05f2) (w 0x4be3ba87790dde 0x14fc48f801b124d 0x2dec3b741cf8a96 0x7fe1fe8af683c7)) (q (w 0x2e1a045c08b05c5 0x1d3a11ac47f0972 0x16a212ac061043a 0x154c61a42798b1e) (w 0xb262c78bfa84fb 0xb8e273858117b1 0xb9c1fd834d06d5 0x44412b836f0566))))) (q (q (q (q (w 0xc6c30482bc85f3 0xa5c4a887870862 0x9a41e6817b06f2 0x2412b82f906de) (w 0xbe647e84050222 0xde41388b3d126d 0xf34218878712a2 0x236c2028a9106de)) (q (w 0x22c43fb82a0860f 0x1b3c49b864504e2 0x24c401b8817181e 0xca4183823b04c6) (w 0x55c47e82f911b6 0x824093801b124e 0x894457822f10b2 0x73c08881990456))) (q (q (w 0x73c112819884c7 0x9ae04b826a8543 0xbe6619801b127d 0xc1e08881010fc9) (w 0x1b4a154c4490551 0x70c38d432b8d5a 0xf361d28c408387 0x3fc0298649076d)) (q (w 0x20c30c809906ea 0x24fc1d288e1039e 0xea04cc50d079a 0x26a450d83c502f6) (w 0xdd6274834f0dda 0xdd417881cf0329 0xe9404c83cd127e 0x29da04cc2f9123e)))) (q (q (q (w 0x51c089c1130cfa 0xbc659e8926828f 0xb8c2a3812505f9 0xbe448f8453000a) (w 0x17ec49b80370bea 0x24dc2db82f111b6 0xde46d80370bf6 0x4960aa814b0fc9)) (q (w 0xea449f81cf13c1 0x139c2c08978839f 0xdd62a585a685e3 0xc2419c43b78b16) (w 0x197c2e486428613 0x34428483090cba 0x193c4b286d512ba 0xe940e783098a96))) (q (q (w 0xedc17e81150736 0xdc418441cf85e2 0xbc41db82fd022a 0x294454f430983c2) (w 0x23f41b1834b02a6 0x163c08a88170612 0x64a184c1cf06ea 0x45411282a1028e)) (q (w 0x73c619893f0a96 0x51c18488ae828f 0x2684059851e828f 0x2fa404c892702f6) (w 0x249c29c84e508e6 0x163c0e781470132 0xbc41db82fd06ea 0x65a04cc1150a96))))))))) (q (q (q (q (q (q (q (q (w 0x2ce1a581110202 0x15ba0a3c6190c4d 0x95c30c814708d6 0xc140ab8155024a) (w 0xbe44938543074a 0x51e0418099123e 0x4043f2846d0779 0xbe449381110a86)) (q (w 0x51e0a38099123e 0xe4a0aac545127d 0x52c5e141938696 0x55449341cf8a7e) (w 0x55604c891f05f2 0x249c092818304c5 0x72404c891f05f2 0x62402b412582aa))) (q (q (w 0xc5452880b5060e 0x25743698bbf0602 0x148429286750cfa 0x724117822b024a) (w 0x247c17c8927028e 0x1d444f740578132 0x7c41e187ff06da 0x1914328841d04e2)) (q (w 0x303c4ae86d3126e 0x19d433e845d0652 0x8bc290852510b2 0x51c46d81c9006e) (w 0x26448f82f9124e 0x61409240b582aa 0x62c02b41258392 0x14fc0928371016a)))) (q (q (q (w 0x72411282f9124e 0xd8a02bc099123e 0x15c47e86a50166 0x5b429f81250a4a) (w 0x26448f82f9124e 0xbd425e864280af 0x2d636c88ea8133 0xdf2092c46f1709)) (q (w 0x1a2c4a8894f147a 0x5565538390828f 0x1d6a0b7c4cd02dd 0x1ec24342258582) (w 0xac4bd422f88ae 0x136a131c679173e 0x25c51f42a18c6e 0x2d661980b48583))) (q (q (w 0x177a0c8c1910241 0x135c335837f0c52 0x64447642f58cde 0xcba05ac0b50c9e) (w 0x30cc47580b513e2 0x160c2c88922816b 0x1b644938b530242 0x16dc2ff8bc88323)) (q (w 0xc161cd83628603 0x2d2183c3c70075 0x60c0894309902e 0xd140f54113830e) (w 0x249c17c891e830f 0x2cfc154830e83d7 0x11ac31342a9867a 0x167218ac607061f))))) (q (q (q (q (w 0x247a0d3cbf7034e 0x69a197c8790a62 0x69e24d84a308ca 0x53e435814f10d9) (w 0xdd6445801b1111 0x96c1bfc43f08fd 0x21e212dc16502ba 0xf44009439180ae)) (q (w 0xf1620b8a7e877b 0x321e6c1b903ad 0x11fa1e8c5930b0a 0x96c4ca43e59466) (w 0xdf40c3837884b7 0x80a0c3c371015e 0xef2101c0a90836 0x1da4623435586aa))) (q (q (w 0xe9c05a417982f2 0x16b4115859c874f 0xef6251849b0b4e 0x14821f4c58f020d) (w 0x10b20adc4ed02b6 0xba413043f58432 0xfde56e80b484c3 0x88a1fcc6750a11)) (q (w 0x9dc11242238d0a 0x6c467422584ea 0xfee2a9854711b2 0x2e2a08dc11b0169) (w 0xfee5c688d107f6 0x8045a989dd00cd 0xfec46c86d911b6 0x236c09a88d10a76)))) (q (q (q (w 0x19e1fd88d90db2 0xfee3288b6f0da1 0x2d2086c10d0169 0x1064195434f869e) (w 0x10264f988fe8807 0x2d206ec0dd0771 0x97405a43b987e2 0x94612880b484bb)) (q (w 0x2d21d4c3a90169 0xdac05a436786ce 0xfc64a080b486d7 0x2d2205c9430169) (w 0xe7405a436986d2 0x45608a80b4873b 0x2d21b6c36d0169 0x251405a436f86de))) (q (q (w 0x47e1ab811e881b 0x2d208bc1170169 0x40405a4105820a 0x42608480b48203) (w 0x2d2088c1110169 0xe9405a411d823a 0x95e12b80b4874b 0x2d21ccc3990169)) (q (w 0xd2c05a439b8736 0xd361a680b48697 0x2d21f5c3eb0169 0x97c05a425984b2) (w 0xec61ab83b084bf 0x9921d6c3570759 0xfcc05a426586ae 0x104637a80b487e7)))))) (q (q (q (q (q (w 0x2d2209ca1f0169 0x27d405a41438286 0x106e52d80b4882b 0x2d220eca8b0169) (w 0x294405a441f9436 0xa8e15180b48843 0x2d2161c2c30169 0xb6c05a44238a06)) (q (w 0x10964b780b485b7 0x2d217bc2f70169 0x2e0405a442996fa 0x10b662880b48857) (w 0x2d2217c9190169 0xd5c5cf44339746 0xd261a480b4886b 0x48a039c0730169))) (q (q (w 0xa7c05a412386ae 0x10de5af80b4853f 0x2d221dcb470169 0x318c05a42ad855a) (w 0xed61da80b48897 0x2d2226c6e90169 0x84405a433f867e 0x1e00380b48423)) (q (w 0x2d20e5c1cb0169 0xecc05a41c7838e 0xbee17d80b48767 0x2d222ac93b0169) (w 0x7c05a41c5838a 0x5460a880b4803f 0x2d20b5c16b0169 0xb6405a4459984a)))) (q (q (q (w 0x7ee0fd80b485b3 0x2d216ac2d50169 0xd5c1ef43218642 0xd8e1b180b487bf) (w 0x3a22dcbc90169 0x38405a400f86ae 0xbc617880b481c3 0x2d20c9c1930169)) (q (w 0xd5c131405780ae 0x2ce05980b484c7 0x2d21c8c3910169 0x44c05a4305860a) (w 0xbae1ab82ea8227 0x2d2180c3010169 0xcf461040b59602 0x66e2db819a867b))) (q (q (w 0x196008800d00c9 0x2daa0a8c1c702a1 0x13645ce43578a76 0xfac1b644638a5a) (w 0x15ac0da43eb869a 0x3ec1f38958836b 0x139429a8b0288cb 0x2be417f852288e3)) (q (w 0x11ce29d8c3702ce 0x162c2c084710025 0x10fc0b9447597fe 0x11d42388011001a) (w 0x13945ff85810b16 0xe04117803688e3 0x2be400640378bea 0x14ec41e802b008a))))) (q (q (q (q (w 0x11d611089f2845f 0x275c1bd866d16fd 0xdee412881b0ee6 0x120e08883a506dd) (w 0x25721f7c3ef0811 0x1494290845d185e 0xd3c23944098a76 0xc17c44738cfa)) (q (w 0x122e0ab830485f3 0xdee138868906f5 0x275c1fe8a6d03e1 0x224a0f8c81b06f6) (w 0xf340ef437586ea 0x26fc4c981dc86f7 0x18d430685ca83bb 0x183424343cd889e))) (q (q (w 0x24944e38b8a891b 0x662248c191091f 0x163c4154493821a 0x1e42a7882e892b) (w 0x1bc21f40798206 0xb5c306848708fe 0x114c081854f00f2 0x1834229847e80f3)) (q (w 0xac009843e8207 0x9e2db802705ba 0x30e2d680c30cbd 0x2bf403c80a1010a) (w 0x162c01384530c1a 0x9e08184a905c6 0x1ec01482631851 0x1834254802708a6)))) (q (q (q (w 0x1c4254402788e2 0x9c004800f05d6 0x47a004c60d00f2 0x142c33c84e9002e) (w 0x1e422980090a0a 0x1c424340098c1a 0x46408384350882 0x2430684530a0a)) (q (w 0xdfa004c0090b1e 0x114c00483210c1a 0x71433c8424801f 0x114c026800e802f) (w 0x151c3068009002e 0x3e09c81788013 0x174a00bc0530451 0x24d2013c63704be))) (q (q (w 0xa6134827103aa 0x2492026c29b0545 0x97c1b64079826a 0x24c08b81de8143) (w 0x41e07d81dc8207 0xa8a08cc32715e9 0x193c1af411f87f6 0x39c1b6417985fe)) (q (w 0x14b4079821683ab 0x77e17c857d09b2 0x1782047c701011d 0x644492421796ce) (w 0xd2c0e3838e8453 0x9a6622806684c7 0x19a0eec1dd1039 0x964033429b857a))))))) (q (q (q (q (q (q (w 0x4041a7836a84b3 0xb765ba8b7e85af 0xf2a171c07310ad 0x252c24442eb869a) (w 0xd7e33b83688643 0x4aa036c06d00cd 0xae4033412b93ae 0x2cf423582468573)) (q (w 0x55c1cd82c2848f 0x23cc155892086d3 0x50a1bfc3710d12 0xe641a5838f0502) (w 0x21c420d88a88797 0x10d636c887687f7 0x552164c5470591 0x1b5429485f50086))) (q (q (w 0x21dc1ce86970d2a 0x1064439834b0036 0x114e1ce85488087 0x21b4021886b086a) (w 0x10e58d839102c6 0x10c2258311072d 0x10e104834b0832 0xc461b889e90869)) (q (w 0xa5443b839d0725 0xd2c18884170db2 0xe741728ada8623 0xee404b88770826) (w 0xb961a5824f0db2 0x31604b83350189 0x6b460b8a010021 0x314508803b05d6)))) (q (q (q (w 0x12c027828d0286 0xd2c18882e5072e 0x163c2d7404f90b6 0xb961ce878a835b) (w 0x21ac00d831190ee 0x216c0b2886d035a 0x5c410a883f009e 0x824021885d041e)) (q (w 0x25c18f837a835b 0xc6218fc2cd0772 0xfa218cc34b073a 0x6c435837b8a8e) (w 0x574436831910ee 0x31e06380931016 0x5741bd814f0621 0x32c0a1414f9016))) (q (q (w 0x53c049802b06da 0xae18f834b018e 0x1ab450880ad10e9 0x2e00580ad86b2) (w 0x202c06f81d90159 0xc7c01583170016 0x82402781ad0422 0x20fc107885b02e2)) (q (w 0x2e021885d042a 0xec40580df05d5 0xa0418f840d06be 0x71c131840b0796) (w 0xae1cc885b0422 0x93c198825105a9 0xac1438069071e 0x85441f800b0732))))) (q (q (q (q (w 0xd2c021885d041e 0x55c544400b8412 0x224409e888b0057 0x2292021c39b1112) (w 0x22ac451813d0056 0xbec2fa8043041e 0xcc412882bd085e 0xe6c104834b0596)) (q (w 0x1554039402b80fa 0x7ec104820f1142 0x106c01582c30292 0xdd2021c00b0736) (w 0x13e0b58257082a 0x128419b82ed0199 0xa7c027406980fa 0x52402180690222))) (q (q (w 0x93c1b482c3071e 0xe6c20d834b0056 0xdd2015c00b03f6 0x27c0ab838d0796) (w 0x1dc241818f082a 0xd2c0888257053e 0x2282021c39b0412 0xc12027c811042a)) (q (w 0x10c02781490202 0x210a021c1fb0836 0xac021821b041e 0x22b2015c00b0836) (w 0x155c45288a30036 0x1545398c0b0a96 0x106c21d844d052a 0x445640438736)))) (q (q (q (w 0x152c2ab85f91146 0x22841568073114e 0x55c0a98149114a 0x83c1fd88430086) (w 0xe6c20d82090436 0x601580670016 0x52445085551491 0x106c43d804302a6)) (q (w 0xb8c48a40438736 0x212c08783ce809f 0x1a60a48153002a 0x1a403981131099) (w 0x1a61cd89a30332 0x6c42780730fd1 0xe6c22c804f00d2 0x13e0a4815302ae))) (q (q (w 0x402182150aaa 0x10e00582090056 0x454605855706e9 0x154539818f021a) (w 0x10ec22682950096 0xe6c01580010086 0x28a000c2090016 0x1064102844b0152)) (q (w 0xdc41fa887b18ea 0x86410982090696 0xc4c36a400b8002 0x149a015c295082e) (w 0xb0426884cf12ba 0x194451801b114a 0x16bc2c285930b1e 0xe5c1ce824f115a)))))) (q (q (q (q (q (w 0x89c104802b0726 0x84c1a5800b18e2 0x29c51f402b8002 0x25c2c285930022) (w 0x1b4a021c24f0b5e 0xe5c14680c51422 0x31c4113802b0086 0x2c00082090696)) (q (w 0xfc408288a08057 0xe4c16181c7050e 0xac1cc844b1322 0x4109834b0016) (w 0x72c12884368017 0xe641e5838f0502 0x87a015c4190696 0x5541a4801b073a))) (q (q (w 0x31fc36a858f07de 0xd2c40887e9182e 0x32015c02b0832 0xac60b84750656) (w 0x2c0b1815f02b2 0x10641048001043a 0x6c17288ac8057 0x22942d5858f1146)) (q (w 0x16bc60b83d08087 0x228408b831f049e 0x89c021815d02ca 0x4109800b0056) (w 0x6dc055402b8412 0xdd42c585810352 0x10e166825d082a 0x12e1678a710405)))) (q (q (q (w 0x10c214827d06e9 0x5420c804b054e 0x58c0af815918fe 0x2c01583f510f6) (w 0x82400082130432 0xd62005c7f90003 0x75c1af8bab059a 0xf1417d8143005e)) (q (w 0x3841a5839b021a 0x14402983648057 0x19241f6802b02d2 0xae00580010412) (w 0x18240cb842d0845 0xa241cc834b0046 0xdba011c0010056 0x105c12781431292))) (q (q (w 0x195c36a402b870e 0xac215802f8286 0x8c06c80df02a2 0x407082090696) (w 0x864107885c8047 0xac147885a8057 0xdd42a5804e8087 0xaac104820f042a)) (q (w 0x2c01180430002 0x228c2a580728097 0x228410d801b1086 0x8241d988ad114a) (w 0xa440a4804b0086 0xdc401180430736 0x2c00082ab0696 0x195435786d68047))))) (q (q (q (q (w 0x40c0eb83d10372 0x5c2017c02f0126 0x84c43b804b8db2 0x55c01580010556) (w 0xba015c00b0046 0x89c08b831f049e 0x10c015885d1142 0x8c0ab815d02ca)) (q (w 0x2e00082090016 0x8e00087f90085 0x229400d8c111145 0xaac10988ad150a) (w 0x400587f9000e 0x6ec02540078412 0x400382ab10ee 0x4341b140078046))) (q (q (w 0x83c45040238736 0xd8c0888101002a 0x106c1cd82910046 0xd2c000800b000e) (w 0x215c00d884c8003 0x84c43b4007909e 0x86443b400b915a 0x4d43f240159126)) (q (w 0x1f9421e8a028047 0x19a011c0230fd2 0x11040b9402b8c32 0x12742538239087e) (w 0x8e01187e50942 0xbe2017c68b06fd 0xe6c059404388c6 0x13e34583d88097)))) (q (q (q (w 0x28ba028c46505f1 0x1b0c026405381ee 0x19633182f4809b 0x19dc20f830706bd) (w 0x1ce1d5806680d3 0x19a03ec61700cd 0x94c03340938666 0x27e1288066812f)) (q (w 0x19a051c60f00cd 0xe8403340a78c12 0x2ae19b80668153 0x19a056c32d00cd) (w 0x20c03340818102 0x1de03b80668107 0x19a038c07100cd 0xe7c03340b384ae))) (q (q (w 0x31e1cc8066818b 0x19a065c28100cd 0xa2c03340cd850a 0x386144806681b3) (w 0x19a03dc07b00cd 0xe940334103850e 0x43e1d38066821b 0x19a089c2b300cd)) (q (w 0xadc033413d8576 0x52614c829480cf 0x9920a7c29904cd 0xa6419c41518532) (w 0x21614c808482ab 0x8a0b4c2990761 0x5c648a816b8db2 0x24520b9c53b08fd)))))))) (q (q (q (q (q (q (q (w 0xbbc0a8418f8a7a 0x63a0a8c5cb0b9e 0xac0b9418f82d6 0xb620b9c43d087e) (w 0x2ff20cbc34b0736 0x5ac48a807300fa 0x5ac2ac891480e7 0xc0c1ff830c80fb)) (q (w 0x1d9c317895113ae 0xf743ed80bb017e 0xe8c1d487eb02a2 0x1fb4221843d0046) (w 0x1cc0b589150556 0x1f40b589150d36 0x1ce0b589150c2a 0x2e3448a86810499))) (q (q (w 0x1cc40589bf103a 0x8c2fc82431846 0x1f6039880b01ee 0x1f6a05dc60b02a1) (w 0x2cf203ec07d031e 0x5cc03e87ed0886 0x110c324808880fb 0x1f429b87de8113)) (q (w 0x29c044407d8c2a 0x1f603e81708113 0x8c36c854d1229 0x87413e8810817f) (w 0x3dc052800f1142 0xaac3f686870a5a 0x1f7c1ee807d0fd2 0x8c039880b017e)))) (q (q (q (w 0x1fac054878a8047 0x6c3f440238046 0x2a605f87df00fa 0x154c2438afd0185) (w 0x17e430a813b1022 0x1fb405d87db0486 0x2a448a82ab0046 0x2fc3ef80f70a5a)) (q (w 0x110c21e807d0fd2 0x212011c0731016 0x43c2438afd0186 0x10f430a878b0aa6) (w 0x1434155802300e6 0x2e343f44073922a 0x1482039c91500e6 0x5ac039407d8a76))) (q (q (w 0x22c407c8378810b 0x33a054c13904e2 0x7a205dc0ab045a 0x15cc2d740bf8cde) (w 0x149c23c85208187 0x174c22b8b050ba6 0x24c056803a819f 0x3e61ee8c46815b)) (q (w 0x4ee041802b0909 0x5463b389510121 0x10840bd8149071d 0xe6c1a5819703a6) (w 0x18e408f416b822a 0x17c208fc6a718ae 0x123206cc46f01b2 0x6cc15c4171889e))))) (q (q (q (q (w 0x8f409e41738536 0xea09ec3950726 0x93c1a883950196 0x40c039417b85a2) (w 0x1ce4c8898f06a6 0x1c409ec13d0571 0x307c1c140718206 0x15d435c8c190682)) (q (w 0x1f0413d84fb0c5e 0x1db43b789d70fe6 0xd8422384490ece 0x16cc2fc82431396) (w 0x63e17c84d90d0e 0x4dc2308a2918c9 0x77414941378d0e 0x25e04b8066832f))) (q (q (w 0x1a420ccc4eb077d 0x4ac40d41a983ba 0x192406c412b904a 0x2a41c840d98056) (w 0x206c095877313ae 0x2a649e8981104a 0x692095c0090701 0x212066c0a7019a)) (q (w 0x3600680110026 0x484008c5910b06 0x12c245401396a6 0x34e0698c3c8243) (w 0x28c31b80930cc1 0x22544158106834b 0x1a4401b89aa820f 0x41c0cb881d0276)))) (q (q (q (w 0x3ec41589370d02 0x21201bc057112a 0x5ca083c5b510ce 0x16740cc8af9030a) (w 0x26ac2438b4308a2 0xac09d808308da 0x61611581cf0a76 0x23f44eb81570811)) (q (w 0x16cc10382a90ece 0x3ec01b868f1262 0x24dc02b88950d02 0x8ac2b986d9003a) (w 0x14ec0c281cf020e 0xde0098bdd17ee 0x49c2c985850781 0x14ec0d4824b1056))) (q (q (w 0x2fdc2b98bdd0412 0x29445741978026 0x2961c5834711fa 0x17ec05281a50701) (w 0x1a0443c83df032e 0x29600986d9126e 0x22bc04d81d50445 0xd1c565847311fa)) (q (w 0x9640d280450716 0x183443c8bdd0412 0x11741f241978026 0x1dcc13881f100ca) (w 0x275c40e8993104a 0x115c04240659036 0xe2c5c78b3b004e 0x18340cb806511fa)))))) (q (q (q (q (q (w 0x4c5fb85730a76 0x9fa032c6810d22 0x161417e82ff0c9e 0x10220cbcbf70b26) (w 0x24c409389d70b66 0x1a44032824b1036 0x3cc3408bdd0412 0x4c43c8197112a)) (q (w 0x23f40ff88ae80cb 0x6941c583471596 0x3cc03285fb0702 0xcbc0528197112a) (w 0x1b6400e893710f2 0x2fdc2b98bdd0412 0x7aa00ec0370026 0x76009801d0db2))) (q (q (w 0x3bc05e403788e2 0x4c24a8243056a 0x1972032c94b09e6 0x39c19a85090182) (w 0xe4402b80390462 0x275c457827300ca 0xe2c20c87211296 0x23f4412881d1036)) (q (w 0xdc0c880a90526 0x16b4498812b126e 0x257460b858f0a8e 0xbf4252802b0c9e) (w 0xb8436c8bff0b02 0x15e009801d0012 0x1e24073890d104d 0x216419484310ed6)))) (q (q (q (w 0xe444b284950486 0xac02b852f10f2 0x193c25283fd12ba 0x160410482fd182e) (w 0x6445ff82e10b5a 0x24c40958547006e 0x7400980090db2 0xde1858154803b)) (q (w 0x1ec450680330d9d 0x7402bc6490c0e 0x1962ff88f0803b 0x2ccc019ca0d0065) (w 0xf9c19e40a58c92 0x2f62a385ac8153 0x8e03680770045 0x30617482ef0535))) (q (q (w 0x1042011c3530045 0x5940c940ef813e 0x3ba079c0c70206 0x32077c0c707e6) (w 0xcac006412b93ba 0x320b2cc1702ab 0x2d4c008419195f2 0x14ec0c285ac8327)) (q (w 0x302a0c2cbf70326 0x5e400641218242 0x2fdc29d85930b0a 0x434115849282f3) (w 0x44a0c9c5550106 0x5ca018c38d0062 0x303a02ac2b900aa 0xd5404440a5814a))))) (q (q (q (q (w 0x66c0668c090076 0x16dc1808259000a 0x522002c0d9014e 0x5c36b83970626) (w 0x2261dc80a0802f 0x14842928675002d 0xd1426e8812802f 0x1ec430380328143)) (q (w 0x4aa019c6491692 0x41a066cb530402 0x18dc14e40d9839e 0x44e11685ac820f) (w 0x19241f680650019 0x4ae05380a480cb 0x25a0cbc57317ed 0x78c623409780f6))) (q (q (w 0x6420ccc3e701e2 0x6620c8c53b12da 0x2d0c24341998262 0xac042807b0536) (w 0x1a244c582de8337 0x24d2054c1310152 0x664054805916da 0x14ec06640a98416)) (q (w 0x3e434481508333 0xe2c1a388fb115a 0x24fc02f8935034a 0x11c448e80f70332) (w 0x24c0cd415190ee 0x22b41bb82a702b6 0x1a243b389510122 0x24fc47d83ad01f2)))) (q (q (q (w 0x8d4236812b126a 0xac29d81510b4e 0x11c448e80f70332 0xe2404b409190ee) (w 0xabc042819b0322 0x2441c58b3b0126 0x5442d3823508da 0x246238853b0056)) (q (w 0xb7c0428127045d 0x22b44a88acd02b6 0x3e434480a90ece 0x11c448e80f70a76) (w 0x24fc449809110ee 0x17c49a8199034e 0x21422b82608153 0xe2c5c78b3b020e))) (q (q (w 0x14ec30680a911f6 0x3e619a80c88153 0x5d411880b700b2 0x21c4ed812702c6) (w 0x2e3c0e882cb0292 0x23ec38f86f10716 0x24d410382a90ede 0x69c0548247125e)) (q (w 0x541ed819917ba 0x3dc29d81971126 0x5a443b8471123a 0x5a043c1790122) (w 0x55c1df83fd0cfa 0xaa412188fb0ed6 0x24bc1ee82090652 0x36449f8bdd10ae))))))) (q (q (q (w 0x24d406688c1030a 0x247407d80870a86 0x245200bc89308e2 0x5c06d8541062a) (w 0x16b200bc0870a86 0x21c00b822b0a7e 0x21e2c5800c802f 0x5a048c081090d)) (q (w 0xb1c4924017971a 0x33600b80788153 0x36e20c847502c9 0xf5c06b802b0949) (w 0x24740048bff125e 0x5fc38d89930086 0x21dc0788017124a 0x1ab41c286d28087))) (q (q (w 0xbbc060883100ce 0x69433082af094a 0x3061c5802b0126 0x1c7c61a80391159) (w 0x81c48e876f0a8e 0x41c49a892f031e 0x18442b83350f62 0xe2c02180590182)) (w 0x24e4489800f11f6 0x3c41ed8017124a 0x4390ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12281348129),(1,16979255381),(2,127008961364008),(3,1117010369560313872),(4,1876181),(5,1116979579208007713),(6,14631420108),(7,217903743264660562530653118484),(8,16980353230),(9,253),(10,1116978479696379937),(11,14429388853),(13,8120885333),(14,121),(15,16980418612),(16,127556636942345),(17,6752314559432829083688),(18,9150287705672744869909),(19,1044961020786090036),(20,9150616450848994435111),(21,1908776),(22,9335169511115428651128),(23,14362271799),(24,472950223541218124266982146088),(25,1892542),(27,797231701709414441),(28,10330573045875393896468),(29,12483674284),(30,841869351717119428745283412050),(31,2535519103596072102388280030576660),(32,1950163646038802464),(33,623996738808998444303047196701),(34,15369609380),(35,65968618583419216146528560072083316754),(37,896316941429547060),(38,9335097457920511025204),(39,26297272838396777641328665),(40,26297272802364132197392413),(41,227807566732857309262556373014),(42,574473698805677192465142054952),(43,231),(46,17614360255194815450199046304487841801),(47,15504023767),(49,1396163716932083743),(50,15504023758),(51,8560081975006121230376),(52,1130504673217904692),(54,84121834545192),(56,8560118013148049498152),(57,55617339926758732715720744),(59,84121834528808),(60,139104865665144),(61,9195003944),(62,14430126230),(63,257522661258232982507327135769),(64,9731907624),(65,10268778536),(66,9798992004),(67,121510666346702),(68,8449410521610939695156),(69,1052281676603528315020660416529),(70,386578382959305066761281567924922548912145),(71,1783485376896278532),(72,1044953873960280104),(73,11879686184),(75,8560081978854546120744),(76,138554371768461),(77,15570821309),(78,389300641935207681905832873525591345864708),(79,95118829191208),(80,124826092412243085223190547),(81,15638241320),(82,1900775),(83,15638257704),(84,136353804157048),(85,11879456808),(86,12483698728),(87,1491011),(88,262474421489161483201370275844),(89,90718635196456),(90,8117540287063797243956),(92,1126026365042745478),(93,707144865486536744),(94,1745056),(95,6896266879848929236930236868771844),(96,9298276006471643627560),(97,10537279581),(98,101717107744808),(99,101717106917416),(101,100617059360808),(102,139104864895029),(103,5030621959530304079452301425893496),(104,105015575683230),(105,1139538264443027620),(106,217895582757038166813528195080),(108,15369691289),(109,12282224797),(110,118761685426323),(112,127005875298344),(113,8560329705974398378119),(117,8377249254085287559378848803184665),(118,1076477972511776935),(119,1139511322648936488),(121,968374534258720808),(124,779202459658715272),(126,534854781771479588856430534789),(127,1135037963552194757),(128,84122639949876),(129,100616522227752),(130,86321663205428),(131,15369371821),(132,117107988783156),(133,26296424243129542303227924),(134,101715093651496),(135,136901613223976),(136,84122639835188),(137,14496800913),(138,117108257234996),(139,86321663090740),(140,163422896187347596009237692420),(141,117108525670452),(142,117107988668468),(143,16980222004),(144,118209782161460),(145,954848892909838389),(146,1044962121639665799),(148,1117011465112322064),(149,1892392),(151,1906517999721711573969727810007613245279563958229842255897),(154,2072663),(155,255042247670922645007635742727),(157,118760544608296),(158,70124486763717618589302824),(159,13892944031),(161,103915527053364),(162,1117014217448464504),(163,124824837894019089818902550),(164,1035923583015108649),(166,13135149190224514719780),(167,1026915284114505769),(170,13826097342),(173,118761685508243),(176,614073270037951501975567982621),(178,1671358),(181,5111736737828145618171040608190505),(183,9298203973621382742215),(184,125908578574472),(185,574473698252265853157117050920),(187,1866199586675566982899421140910088),(188,1761437),(189,828762948294066216),(195,6287839163020111044943508718927876),(200,14430077078),(201,86321930862632),(208,13208945173718607781929),(209,9150557922200142618665),(210,15369347112),(211,138552895201436),(213,120960977182867),(215,1116976830026424440),(216,120411020517511),(218,995397782834741403),(222,15369371823),(223,84931392682915294410383382),(224,76171477265742666558316664),(225,10367957426935576543252),(226,1044961022799028276),(228,1310873),(229,783720903834050612),(233,65288783485265699161669767),(237,2535563671855448907461402672087084),(239,391859900516638745),(242,1286297),(243,1139534965237276850),(245,138552828133500),(246,124826203092707527279206455),(249,15200531496286605164612),(254,8560325195776627441798),(259,11363649242107258052628),(267,7261637493188386027392726504620055),(274,17614360242809067532637432951517421589),(276,16644751446),(281,84628054184645643940839441),(282,8560316192426804543686),(283,125359158239381),(290,12819202207),(291,15503917271),(292,107598382910851810972770309),(295,12819292332),(298,257518126310462718574099349521),(300,125905154768936),(301,70126220906306277052178564),(303,125905692565556),(308,16711876648),(309,779210707002597512),(311,7895918115861831000198),(316,118761551298717),(319,15973671110),(321,51676131922945350140352820331382226964),(333,8560118009300698333224),(336,127558718169233),(337,139100905914420),(341,2040039),(342,1031424930250530868),(343,127557107581101),(344,968374537145335967),(348,8560118003803140194344),(351,10330573020586223763473),(353,828762948294066228),(354,7969885260331690958997),(356,14295474309),(363,828752501658509364),(365,16979845172),(366,93997819861729392307134505),(368,1745101),(373,9224227824150619832372),(376,120410818682932),(379,7859141735599918260276),(380,8322211925),(388,1130504672009945140),(391,1044962121640239237),(395,131402243891334),(400,15385052988466639962148),(402,28412966877248818111520788),(415,139100234694708),(419,1409183),(421,12282388532),(422,12550823988),(423,12013690932),(427,127558852731016),(429,16711983257),(435,846777896962129972),(437,828760198978109492),(438,846774597487591476),(439,846777896022474804),(441,4501446954581060010003),(442,1117010369560412188),(443,1433759),(444,1396149973036613654),(453,1499308),(456,138546787024920),(461,101717107744820),(462,136901614297140),(468,136901614051380),(471,1116994424628510761),(474,76473819184913245789143092),(475,14295867545),(477,828746454143238280),(478,1135025867581939865),(484,968375087236694163),(486,15369781453),(490,1139547059529613432),(491,1117014217918627960),(501,842263300809064500),(507,846777896961876020),(508,1130522268021588116),(513,14698340511),(519,119688268305299409180672066),(520,846777897297674292),(525,100615985504308),(526,7969952822025031721012),(527,828760199582089268),(528,76169374120717993496444980),(530,972894631594336308),(537,959351393092788276),(540,1026939476524966020),(550,824250001542791220),(553,136903493345332),(554,1139547057448484916),(557,1044961022799355956),(563,11474424317879643684914),(568,1761493),(569,64987289895621940714078260),(571,1035945575865442438),(583,117658012811350),(584,14362550358),(594,138554036224207),(670,16711983319),(678,2040021),(727,14765236369),(732,15436906723),(753,1396163716932059167),(776,2040037),(785,139102718173332),(801,1135037413527748780),(803,201218077605934),(824,1126026365982359730),(844,136904567357624),(878,3481897),(880,1787965337157812228),(887,126035128849273411341033549),(888,3514653),(901,1769972931565568044),(907,262470492037476332793191841836),(911,3514649),(912,3547417),(915,3416349),(918,3547421),(919,3383583),(920,3514655),(949,18740564052032768300023828),(971,136354877857879),(984,1892528),(992,3514709),(1017,3481957),(1021,3481959),(1024,15504023750),(1034,3209981195945246973981),(1048,1117012568181407864),(1050,3121473),(1076,9150409303414520447096),(1091,2048751176628746425861783922286597),(1112,13208364209366676987945),(1114,1116968032187777040),(1117,9150242661430939549736),(1120,14429659281),(1137,9187433413538822389784),(1145,136353804632183),(1189,3416421),(1191,3383639),(1192,3383607),(1193,26598397344524330000916488),(1197,84628017489329074735357972),(1198,1949907),(1202,14496768145),(1210,108203214782563847118823494),(1211,14563606552),(1225,3416405),(1237,118210855846020),(1247,3416373),(1259,3383655),(1276,1387141674270367780),(1283,89464348029142593159110694),(1286,15973810349),(1301,26297272838392927807021076),(1303,227807566732857297717214494740),(1306,1396163716931960863),(1313,1126024165952250003),(1323,2040040),(1324,16712007895),(1330,972895730301067411),(1331,9150553435095270719608),(1360,841827942096867203839190163524),(1371,1071970524056510609),(1373,127008089636999),(1375,16711614617),(1382,118761685508231),(1394,2072766),(1395,13208332683068297371689),(1403,1866199586674829216723113083084820),(1405,886400735277397602011667947561),(1407,972891332119953543),(1416,1892563),(1426,84628054382809525573066757),(1428,8377402724799867251619418779992086),(1431,16778715295),(1437,118761685704851),(1449,2072783),(1458,31133566412661804285370376),(1460,337586362672604667849090678873794277482516),(1477,2040024),(1479,118761685704839),(1483,1302681),(1486,102763306749625409193877529),(1491,1396146123605008409),(1498,139105000005852),(1510,16711983288),(1514,855785096552300583),(1518,1761440),(1521,93695551328666361425813529),(1523,16711983320),(1531,1802455),(1535,1802453),(1544,14295498909),(1547,1695934),(1561,249),(1562,14496817297),(1566,1139538264443338916),(1574,262463237744567271133242507268),(1597,14765252765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc6c3f9814d0cb9 0x81c3b589350eda 0xff4303802b0486 0x193c60b84a5125e) (w 0x169c48e83d70012 0x33402185290a5a 0x224c00a83db01e2 0x10e43b8017124a)) (q (w 0x51441881ab1175 0x24c25282af00f6 0xe2c01580c1034a 0x24d409b80be819b) (w 0x24bc0048801123a 0x117406682430482 0x4cc332866f0a32 0x264c4a788ad06ba))) (q (q (w 0x1c6c38c80db137e 0x3c0bf80d511f6 0xf743598877124a 0x2fe00b80430152) (w 0x14a06ac58f17fd 0x18409988570186 0x23ec06d80cd115a 0xf74359800f017e)) (q (w 0x136443b80f70152 0x249402180d5123a 0x109c085400f802e 0x249400580db11f6) (w 0x3dc00b80a907ba 0x21dc02180d5123a 0x14c296800e80a7 0x249402180d5123a)))) (q (q (q (w 0x242007c877002e 0x8c09e40438056 0x31405380e10726 0xb60168ae48047) (w 0x3a029c22b04f1 0x13340764091972e 0xc6c11d80ff00ce 0xf6c40a89f9026a)) (q (w 0x18e0318775137e 0x18c449822b1821 0x20c243813b0012 0x22b400785550056) (w 0x5c49288fb0122 0x224c11585ac80c7 0x1014031891d00a2 0x23ec2aa8091115a))) (q (q (w 0x1460078017124a 0x5ec038809303f9 0x14406280170046 0x3c2aa813b0056) (w 0xe3460b84768047 0x54c01a82b901c2 0x121c09d802310d2 0x3142aa80830056)) (q (w 0x8e007801700a2 0x2592016c02d07a9 0x58449240358a96 0x19423b4051802e) (w 0x18341de8123090a 0x281a031c5550012 0x17d41fe86dd17aa 0x81c243876b0eda))))) (q (q (q (q (w 0x18c49782370486 0x8c07381810316 0x5c016889307b6 0x18e00785550b4e) (w 0x13fc36980410f85 0x136407d84450ad2 0x5c448e84870b3a 0x5c49280090c1a)) (q (w 0x169c2b9889307b6 0xc82020c00f0aaa 0xfe449a8789088a 0x1b3c2fa86070862) (w 0x305c32784a507fa 0x19649785a707ae 0x191422f85f912e9 0x1b5404689350f2e))) (q (q (w 0x101c4eb86f10066 0x1dac3b3876f07fa 0x19448e80fb040e 0x18c020892f0486) (w 0x83449289391226 0xca4028802d07b6 0x224c5cb88ad0046 0x15542d38573002e)) (q (w 0x2c440a44017801e 0x6241a9839301ca 0x1bc0d7818d0306 0xb2c16681b5002e) (w 0x1442aa838b0b4e 0x2e5c45680230652 0x3c0e48893001e 0x79400785550252)))) (q (q (q (w 0x123c436400f801e 0x1cc0ac8084802f 0x3a011c07302be 0x19cc61e400f9866) (w 0x154c134402d976a 0x146506824e8083 0xe3a007c01d001d 0x28c06940638196)) (q (w 0x19e071808480cb 0x2ffc2528581010d 0x32037c02b0012 0x100c20c82e1182e) (w 0x29c041835680e3 0x964051802c80e7 0x43c5e6402d801e 0x12444364087801e))) (q (q (w 0x24600e8876811b 0x29e007858f0169 0x5ca054c9511651 0x22205ac08500ee) (w 0x2fe007845b0cf6 0x33a061c01f127d 0x3c06140c58cf2 0x3c00f83908187)) (q (w 0x7145668084803f 0x4fc0aa40cb801e 0x3c1e6845b048a 0x33e32786ce819b) (w 0x1d603580750109 0x21ac47185570d31 0x2472069c00f0012 0x2406980d7803a)))))) (q (q (q (q (q (w 0x38e007836681a7 0xdb2072c00f06d5 0x3c1b740ed801e 0x3de007811a81e3) (w 0x42207dc00f0201 0x3c0884101801e 0x42e007811c8213 0xd2a088c00f069d)) (q (w 0x3c1a6411b801e 0x48e007825e823b 0x238a094c00f0821 0x3c0a14137801e) (w 0x4fe007841a827b 0x107a0a1c00f0839 0x3c210414d801e 0x54e00782a282a3))) (q (q (w 0xb6a0aac00f0611 0x3c2124157801e 0x57e00782f682b3 0x10ca0b0c00f07ed) (w 0x3c1564163801e 0x5c600783b482d3 0xcfa0b9c00f0899 0x3c0e5417b801e)) (q (w 0x606007845482ff 0xbc2025c00f0095 0x3c0824185801e 0x626007839a820b) (w 0xea20c5c00f0739 0x3c08a418d801e 0x45e0078116822b 0xfaa0c7c00f08e5)))) (q (q (q (w 0x3c0264197801e 0x9e0078026809b 0x962087c00f021d 0x3c0864199801e) (w 0x1a60078068821b 0x2ca0cdc00f05d5 0x3c00040b3801e 0x6a600784528003)) (q (w 0x31a0d5c00f0585 0x3c04f40c7801e 0x6b600782d6813f 0x64a08fc00f023d) (w 0x3c0774193801e 0x5ae007816a81df 0x222079c00f01e5 0x3c0904089801e))) (q (q (w 0x1600780048243 0x1b4a007c53d0121 0x47407183c3078e 0x2d4036829b015a) (w 0x6642ea810d035a 0x32c0c7406d8146 0x2d629d867b0222 0x1b40518a590121)) (q (w 0x6c04388768197 0x34c03680cb10da 0x21e0c6869880db 0xf8c10781a30861) (w 0x25443c381e506ea 0x2e5c4568405146a 0x9c40048555010e 0x1b406c801d002e))))) (q (q (q (q (w 0x3e0078017803e 0x25dc00d8be710ed 0x5c007886d0036 0x17fc052400f81a6) (w 0x741ad800f126a 0x21c41558090802f 0x42007c00f002e 0x6640168065009a)) (q (w 0x7449f40118146 0x3b200bc53d0022 0x6c404d816701ba 0x16740b280b503ee) (w 0x169c0228bdd0322 0x6640b680090a52 0x2da2008c0110146 0x6440b281f707fa))) (q (q (w 0x2448e804517ba 0x542be80110a7a 0x24740bc8893004a 0x3c0b68009003a) (w 0x4600b81990a7a 0x30a00bc1170109 0x31200fc53d003a 0xd1c06681230c6e)) (q (w 0x16c626402d8c1a 0x10c400c819f033a 0x1e1c0e881cd02ea 0x1de44a887270e3e) (w 0x4c42028be30eea 0x15cc1f1802d115a 0x24d44498025002a 0x5b402f817917ee)))) (q (q (q (w 0x14f449c8009123a 0x22b40058952802b 0x7400a401982da 0x3c0578011003e) (w 0x7ac61983d48023 0x28ba00fc009002b 0x11613a822503b6 0x10c2026c37702fd)) (q (w 0x1c7c3c3817d0232 0x1de44a880f501d2 0x1a841be8af7044a 0x101433486b70d6a) (w 0xc9c003405b84ee 0x1e3c2d787170862 0x15cc2bc86bd03da 0x28bc2ec87190e3e))) (q (q (w 0x4e40178a2b12b6 0x77c1ba852d09b2 0x6f401d405f84ea 0x28d2032c1a5015a) (w 0xa0c2cf85a100be 0x1940cb80e7064a 0x134456800b080a 0x77c0d2893506ea)) (q (w 0x24e44928139000a 0x242dd8041123a 0x66400f802f02da 0x22b40a28c7a800b) (w 0x17e1fe8405182e 0x103c00c802109f1 0x3a405f86e1009a 0xa0c4c980e701ea))))))) (q (q (q (q (q (q (w 0x117422f84610eea 0xdd402f804f06f2 0xa405281df126a 0x249409c84d90a5a) (w 0x242dd891d1272 0x1834002801f005e 0x4400e860d14ae 0x23ea002c00f015e)) (q (w 0x16002801d0c22 0x3e4eb82170151 0x894022845f1455 0x14b409c84d905f2) (w 0xdd4012803e8023 0x1364296801502da 0x2406b401f924a 0xa60c58bcc8043))) (q (q (w 0x18345ee82a10461 0x141c5812102f2 0x39c0448024805f 0xba01fc0050236) (w 0xb6308801d005a 0x48c09482e7020d 0x5a40c488690356 0x234010801b10ee)) (q (w 0x140148005005a 0x861c580048037 0xfc01381c30071 0x74296860d0042) (w 0x2406b822909b2 0x184400d816d005a 0x2cbc33983cc8013 0x74456841902ca)))) (q (q (q (w 0x140148009000a 0x4040858084800b 0x42c05980e48013 0x4244d584848037) (w 0xac041819501f6 0x2cc04240218a86 0x5e0828016804f 0x49c22e82dd06f1)) (q (w 0xa613885210a3e 0x32016c4690109 0x5340a7402f82de 0x11600e892e807f) (w 0x11b402a814b004d 0x4ec01580830042 0x86039810d0a7e 0xf240b880e10ce1))) (q (q (w 0x58404284ed02ba 0x46c06380f301de 0x19e40334027800a 0xc3c235825b14ca) (w 0x392026c53b0c0e 0x5f201fc005007e 0x4ea02ac52d037e 0xac0c283b7005e)) (q (w 0x21da017c0050a8e 0x112032c10f021a 0x5ec0f34045800a 0x16e45a9811f001a) (w 0x14492893f0baa 0x4d400e893f02ae 0x2492033c01d127e 0x8600e88770042))))) (q (q (q (q (w 0x2492036c4711249 0x322039c01d02f2 0x3fc33083170132 0x8c404080430156) (w 0x25a021c0050056 0xddc4d58093052e 0x11b4021815b068e 0xac2d3823517ba)) (q (w 0x1b403980050a76 0x5b403386b30baa 0x8600e89250042 0x7443b86b3005d) (w 0x3f421c402f80ce 0x20c5cb802b090e 0x842868529005e 0x1400e887700ca))) (q (q (w 0x11140a381f28087 0x121c0a0840508ba 0x2e5c01588ad0276 0x64c2aa88930afa) (w 0x20c01780d709b2 0x21dc47d802100ce 0x1ba017c043003a 0x14b406b80438d66)) (q (w 0x196010802f00ce 0x172021c04300cd 0x24e400c804f06e6 0x2c202ec40503c2) (w 0x2844a585d70492 0x10c43c38789028e 0x178a036c5b3064e 0x1be008834308ce)))) (q (q (q (w 0x15e435d805d00da 0x16cc35e85750d6a 0x101410984d90272 0x1762ea87971272) (w 0x16422e89930079 0x28d400c804f0eea 0x6620281e109b2 0x461e983e10021)) (q (w 0xc9c36088350861 0x16c008806f0c5e 0x4e42d9805d0032 0xac202821309b2) (w 0xbc032804301ae 0x17543cb893911f6 0x74057804500ce 0x26433040118042))) (q (q (w 0x215c45a80ab0176 0x224c359802b0022 0x8402180d703be 0x74017806711f6) (w 0xac0e04011800a 0x444568221000a 0x10c06b81df1126 0x23ec01780670d66)) (q (w 0x290a008c021003a 0x18a00cc08502aa 0x86063811b082e 0x4a200cc0090031) (w 0x124127809f0062 0xae0818393071e 0x46c00d815f0032 0x9a00cc021018e)))))) (q (q (q (q (q (w 0x4f4078401b82a6 0x13b403e4017802e 0x8a40798a67010a 0x302013c011003a) (w 0x8a400d802f80f6 0x4400e80270042 0x3ec04183ba8037 0x21a40b98103010a)) (q (w 0x1dc0604027818e 0x6c43b80270006 0x4400e801901ae 0x9e00285d50b72) (w 0xe4c04f8103002d 0x84063811b0356 0x31c08d802a8063 0x66c01d402b8022))) (q (q (w 0x1a406f809f049e 0xac1378085002e 0x1434010813d0062 0x44063802302da) (w 0x5e00d8027003a 0x15f40bb80590181 0x4cc00b8893004a 0x40638023115a)) (q (w 0x5b426c800305f2 0x6406b80270a5a 0x17542dc8011003a 0xba00bc0050036) (w 0x6406b80170006 0x17542dc8011003a 0x24d2001c0050036 0x10400e80030256)))) (q (q (q (w 0x151c57f83d68007 0x21ac09b8abe8023 0xdc269401781ae 0x50c321847b0cba) (w 0x193c252895d01a2 0x3401a8b97182e 0x140018185076e 0x5aa00cc1150c46)) (q (w 0x188c25280190c0e 0x61402983b7001a 0x1400181150aaa 0xebc33e803e801b) (w 0x151c07b80a70592 0x2e2c04840198006 0x3600b800d0a8e 0x5e001832904a9))) (q (q (w 0x1c2a00dc4710451 0x191c0f78807033e 0x2bec4588ae70a1e 0x1ddc3bc87fb0e62) (w 0x1ec449a85f917c6 0x24e418d8323063a 0xc2028139125e 0x240a84021800a)) (q (w 0x24d40198607024a 0x25442f18be30676 0x101401084310f0e 0x8242a388ad0462) (w 0x1e449f83e3017a 0x1534449847102da 0x56401640218006 0x7d44ae84d302c6))))) (q (q (q (q (w 0x305c32781f703f2 0x15342a38bff07ae 0x33c1eb4023817a 0x9e2a6815517fe) (w 0x1ac38c8abb01d5 0x9c07380090072 0x22b41188021080a 0x6c00e88fb0046)) (q (w 0x2f447983af0032 0x11c4006816d0a9a 0x3b200cc0030a8e 0x193c32e82ef05e6) (w 0x2ffc1c583d7066a 0x2ffa00dc1a90236 0x2ffa010c005046e 0x2403580210022))) (q (q (w 0x1c4118801d0036 0x340b680bd01aa 0x35a004c0190352 0x13cc004c0091866) (w 0x25403a80f8801b 0x5241588231016e 0xe2c0d382cb17ba 0x740c0804d02f2)) (q (w 0x2cec04281210236 0x46001853b171e 0x514135847d0949 0x8b400e85af0716) (w 0x14200cc0050226 0x6e01986490c0e 0x241148133003d 0x4c49f401f801a)))) (q (q (q (w 0x19140074013803a 0xa43c3895d001f 0x22b419484050862 0x8244608b9710ae) (w 0x24bc2d985f917ba 0x91c49a868904e2 0x14001801d0a76 0x25743fd81a08043)) (q (w 0x10145d380290eee 0xc13885b30bf2 0x1d2c007827e8047 0xca45b282a508ba) (w 0x22b461a885700c2 0x1a2401088770046 0xf8c49a85f904e2 0x44009824711f6))) (q (q (w 0x5e4449853b125e 0x3e0028003003a 0x61c317823f0115 0x10c43c3878d12a2) (w 0x15f41f18329110e 0x1a008c0090006 0x504107801112ca 0x7944568375080a)) (q (w 0x24bc49c8555172e 0x23ec11484d9002a 0x24006801d11e6 0x117c0974011800a) (w 0x14b42fc807f17c6 0x22b400580030012 0x17740a28645156e 0x1ddc00387fb0b5e)))))))) (q (q (q (q (w 0x9c422e8379002e 0x24d42fc85b300fe 0x54489893900ae 0x17c296813911e6) (w 0x8a443b81df06ea 0x4400e88fb125e 0x140048003001a 0x8dc162400b801e)) (q (w 0x176a008c0050096 0x264c222809d1542 0x1e24240872f13ae 0x10c409381830f0e) (w 0x52432283fd02e6 0x74c36786d30172 0xca4443801102aa 0x169c16582d3000e))) (q (q (w 0x24e40e4838b12ca 0x408d84d91226 0x16cc2fc82290f2e 0x624497801b126a) (w 0xf8c005813f115a 0x540f283750afa 0xc004801d001e 0x462aa8005001a)) (q (w 0x1c5c1e984010861 0x16842cf86ef0f1e 0x154136871b0e3e 0x18419480170466) (w 0xe2c00c82d3000e 0xf5400a89131272 0x24d42fc87970002 0x4cc296892f0036)))) (q (q (w 0x8a400e80db115a 0x1400680030012 0x74404786c0800b 0x1a740238b25057e) (w 0x4b4390872d1076 0x28bc3e187c1165e 0xf8c2be8b9d115a 0x141ba8025003e)) (w 0x244c00888770a5a 0x3c11484d9002a 0xc00e800b0002 0x619800d0012))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h58 h64 h81 h100 h111 h112 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z773 u111 111),(R u32 Z1556 32),(R u100 Z2676 100)⟩,⟨⟨(R u100 Z186 100),Z3944,(R u100 Z186 100),(R u100 Z186 100)⟩,Z967,(R (R u100 Z1866 100) u104 104),(R u57 Z3001 57)⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,(R u21 Z1142 21),(R Z2143 u58 58),Z3375⟩,⟨Z592,(R Z1366 u28 28),(R u112 Z2356 112),Z3606⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u112 Z807 112),(R u64 (R u32 Z1610 32) 64),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z317,Z3968,Z317,Z317⟩,(R Z1011 u28 28),(R u101 Z1894 101),(R u57 Z3112 57)⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,(R u32 Z1190 32),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨Z622,Z1429,Z2400,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3896,(R u1 Z101 1),(R u1 Z101 1)⟩,Z897,(R u101 (R u65 Z1703 65) 101),Z2799⟩,⟨⟨Z379,Z4006,Z379,Z379⟩,(R u21 Z1046 21),(R u37 Z1959 37),(R Z3183 u58 58)⟩,⟨Z531,(R u57 Z1245 57),(R u100 Z2257 100),Z3500⟩,⟨Z681,(R u21 Z1464 21),(R Z2563 u58 58),Z3713⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,Z928,Z1785,(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4037,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1086 21),(R u57 Z2080 57),Z3321⟩,⟨Z556,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3543⟩,⟨Z724,(R u32 Z1515 32),Z2619,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z777,Z1565,(R u120 Z2680 120)⟩,⟨⟨Z258,Z3950,Z258,Z258⟩,Z971,(R u37 Z1873 37),(R u57 Z3014 57)⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,(R u85 Z1157 85),(R Z2167 u122 122),Z3408⟩,⟨Z602,Z1375,Z2365,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z814,(R u32 Z1620 32),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,Z1016,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R u32 Z1199 32),Z2223,Z3454⟩,⟨Z647,Z1436,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,Z902,Z1732,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R Z402 u104 104),Z4018,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R Z3207 u122 122) u128 128)⟩,⟨Z541,Z1256,(R u112 Z2261 112),Z3506⟩,⟨Z690,(R u85 Z1487 85),Z2579,Z3721⟩⟩,⟨⟨⟨Z173,Z3927,Z173,Z173⟩,Z936,(R u100 Z1798 100),(R u57 Z2925 57)⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,(R u85 Z1106 85),(R u121 Z2100 121),Z3326⟩,⟨Z560,(R Z1337 u122 122),(R u101 Z2310 101),Z3564⟩,⟨Z741,Z1525,Z2639,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,Z782,(R u127 Z1592 127),(R u100 Z2687 100)⟩,⟨⟨(R Z272 u5 5),Z3955,(R Z272 u5 5),(R Z272 u5 5)⟩,Z982,(R u37 Z1879 37),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,(R u85 Z1167 85),Z2188,Z3424⟩,⟨Z613,(R Z1390 u123 123),(R u112 Z2369 112),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3872,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z824 u96 96),(R u32 (R Z1627 u28 28) 32),(R Z2777 u56 56)⟩,⟨⟨Z344,Z3981,Z344,Z344⟩,Z1026,(R u37 Z1911 37),(R u121 Z3150 121)⟩,⟨⟨Z518,Z4146,Z518,Z518⟩,Z1220,Z2239,Z3465⟩,⟨(R Z665 u69 69),(R Z1446 u96 96),Z2488,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,Z920,(R u100 Z1751 100),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2000 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨Z545,(R u121 Z1274 121),Z2265,Z3515⟩,⟨Z697,(R u32 Z1503 32),(R Z2592 u122 122),Z3735⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3933,(R u100 Z177 100),(R u100 Z177 100)⟩,Z945,Z1808,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,(R u85 Z1110 85),Z2112,Z3337⟩,⟨Z567,Z1341,(R Z2325 u111 111),Z3570⟩,⟨Z748,Z1543,(R Z2645 u123 123),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z789 32),(R u127 Z1598 127),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z288,Z3963,Z288,Z288⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,Z1180,Z2194,Z3432⟩,⟨Z617,Z1422,Z2374,Z3637⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),(R u120 Z2793 120)⟩,⟨⟨Z353,Z3995,Z353,Z353⟩,Z1039,(R u101 Z1936 101),Z3166⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R Z1229 u96 96),Z2253,Z3493⟩,⟨(R Z670 u69 69),(R u21 Z1456 21),(R Z2537 u81 81),Z3707⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,Z924,Z1758,(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4031,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1080 21),(R u57 Z2067 57),(R u64 (R u32 Z3277 32) 64)⟩,⟨Z550,Z1294,(R u100 Z2269 100),Z3522⟩,⟨Z719,(R u32 Z1511 32),Z2610,Z3746⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3938,(R u100 Z182 100),(R u100 Z182 100)⟩,Z957,(R u100 Z1846 100),(R u121 Z2942 121)⟩,⟨⟨Z477,Z4059,Z477,Z477⟩,(R u21 Z1131 21),(R Z2138 u58 58),Z3352⟩,⟨(R Z588 u28 28),(R Z1362 u28 28),Z2346,Z3578⟩,⟨Z758,(R Z1547 u96 96),Z2651,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z774 u111 111),(R u32 Z1558 32),Z2677⟩,⟨⟨(R u100 Z187 100),Z3945,(R u100 Z187 100),(R u100 Z187 100)⟩,Z968,(R (R u100 Z1867 100) u104 104),(R u57 Z3002 57)⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,(R u21 Z1144 21),Z2161,Z3390⟩,⟨Z596,Z1367,(R u112 Z2358 112),Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,Z808,(R u32 Z1614 32),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3970,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1013 u28 28),(R u101 Z1895 101),(R u57 Z3124 57)⟩,⟨⟨Z510,Z4128,Z510,Z510⟩,(R u32 Z1193 32),(R Z2220 u123 123),Z3445⟩,⟨(R Z642 u5 5),Z1430,(R (R Z2406 u48 48) u63 63),Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,Z898,(R u101 (R u65 Z1704 65) 101),Z2804⟩,⟨⟨Z396,Z4011,Z396,Z396⟩,(R u21 Z1048 21),(R u37 Z1969 37),Z3204⟩,⟨Z532,(R u57 Z1248 57),(R u100 Z2258 100),Z3501⟩,⟨Z683,(R u85 Z1475 85),Z2564,Z3715⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3923,(R Z163 u36 36),(R Z163 u36 36)⟩,Z929,(R Z1788 u36 36),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z450 65),Z4039,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1102,(R u57 Z2083 57),Z3322⟩,⟨Z557,Z1325,(R u37 Z2290 37),Z3559⟩,⟨Z734,(R u32 Z1516 32),Z2620,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,Z778,Z1570,(R u120 Z2684 120)⟩,⟨⟨Z261,Z3951,Z261,Z261⟩,Z972,(R u37 Z1875 37),(R u57 Z3015 57)⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,(R u85 Z1158 85),(R Z2169 u122 122),Z3410⟩,⟨Z603,Z1379,(R u112 Z2366 112),Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u112 Z816 112),(R u64 (R u32 Z1621 32) 64),Z2753⟩,⟨⟨Z335,Z3975,Z335,Z335⟩,Z1020,Z1905,(R u121 Z3138 121)⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,Z1214,Z2226,Z3456⟩,⟨Z651,Z1440,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3905,(R u65 Z117 65),(R u65 Z117 65)⟩,Z903,(R Z1734 u36 36),(R u120 Z2838 120)⟩,⟨⟨(R Z403 u104 104),Z4020,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u85 Z1060 85),(R u37 Z1973 37),(R (R Z3210 u122 122) u128 128)⟩,⟨Z542,(R u121 Z1265 121),(R u112 Z2262 112),Z3508⟩,⟨Z692,Z1496,(R Z2588 u122 122),Z3722⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3929,(R u100 Z174 100),(R u100 Z174 100)⟩,Z941,(R u100 Z1799 100),(R u57 Z2926 57)⟩,⟨⟨Z466,Z4047,Z466,Z466⟩,(R u85 Z1107 85),(R u121 Z2102 121),Z3327⟩,⟨Z564,(R Z1338 u122 122),(R u101 Z2311 101),Z3566⟩,⟨Z743,Z1532,(R Z2641 u123 123),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z783 32),(R u127 Z1595 127),(R u100 Z2689 100)⟩,⟨⟨Z284,Z3958,Z284,Z284⟩,(R Z983 u81 81),(R u37 Z1880 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z500,Z4097,Z500,Z500⟩,(R u85 Z1168 85),Z2191,Z3425⟩,⟨Z614,(R Z1391 u123 123),(R u112 Z2370 112),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z836 1) 21),Z1659,(R u120 Z2790 120)⟩,⟨⟨(R Z349 u69 69),Z3983,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1036,(R u37 Z1912 37),Z3158⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,(R u120 Z1221 120),(R u112 Z2250 112),Z3467⟩,⟨(R Z666 u69 69),Z1447,(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,Z921,(R u100 Z1752 100),(R u120 Z2842 120)⟩,⟨⟨(R u1 Z408 1),Z4026,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1076,(R (R Z2009 u104 104) u111 111),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨Z546,(R u121 Z1277 121),(R u112 (R u100 Z2266 100) 112),Z3517⟩,⟨Z700,(R u32 Z1504 32),(R Z2593 u122 122),Z3742⟩⟩,⟨⟨⟨Z178,Z3934,Z178,Z178⟩,Z946,Z1809,(R u121 Z2939 121)⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,(R u85 Z1111 85),Z2117,Z3339⟩,⟨Z576,Z1353,Z2329,Z3572⟩,⟨Z749,Z1544,(R Z2646 u123 123),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z791 32),(R u127 Z1599 127),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z291,Z3964,Z291,Z291⟩,Z990,(R u101 Z1889 101),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z504,Z4119,Z504,Z504⟩,Z1182,Z2195,Z3433⟩,⟨Z618,Z1423,Z2375,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,Z883,(R u37 (R u1 Z1678 1) 37),(R u120 Z2794 120)⟩,⟨⟨Z375,Z3997,Z375,Z375⟩,Z1040,(R u101 Z1937 101),(R u64 Z3172 64)⟩,⟨⟨Z525,Z4157,Z525,Z525⟩,Z1235,(R u112 (R u100 Z2254 100) 112),Z3495⟩,⟨Z671,(R u21 Z1458 21),Z2541,Z3708⟩⟩,⟨⟨⟨Z149,Z3918,Z149,Z149⟩,Z925,Z1763,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1081 21),(R u57 Z2070 57),Z3317⟩,⟨Z551,(R (R Z1310 u28 28) u58 58),Z2276,Z3524⟩,⟨Z720,(R u32 Z1512 32),Z2615,Z3747⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3940,(R u100 Z183 100),(R u100 Z183 100)⟩,Z959,(R u100 Z1847 100),(R u121 Z2943 121)⟩,⟨⟨Z478,Z4062,Z478,Z478⟩,(R u21 Z1133 21),(R Z2140 u58 58),Z3353⟩,⟨(R Z589 u28 28),(R Z1363 u28 28),Z2347,Z3579⟩,⟨Z764,(R Z1550 u96 96),Z2656,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z775 u111 111),(R u32 Z1559 32),(R u120 Z2678 120)⟩,⟨⟨Z188,Z3947,Z188,Z188⟩,Z969,(R (R u100 Z1869 100) u104 104),(R u57 Z3003 57)⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,Z1154,(R Z2164 u122 122),Z3395⟩,⟨Z597,Z1372,(R u112 Z2359 112),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u112 Z810 112),(R u64 (R u32 Z1615 32) 64),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z331,Z3971,Z331,Z331⟩,(R Z1014 u28 28),(R u101 Z1896 101),(R Z3129 u63 63)⟩,⟨⟨Z511,Z4130,Z511,Z511⟩,Z1194,(R (R Z2221 u111 111) u123 123),Z3449⟩,⟨(R Z644 u5 5),Z1434,(R u112 Z2474 112),Z3647⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,Z899,Z1712,Z2806⟩,⟨⟨Z400,Z4013,Z400,Z400⟩,(R u21 Z1050 21),(R u37 Z1970 37),(R (R Z3205 u122 122) u128 128)⟩,⟨Z533,(R u57 Z1251 57),Z2259,Z3503⟩,⟨Z684,(R u85 Z1481 85),(R Z2565 u58 58),Z3716⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3924,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z930 u81 81),(R u100 Z1796 100),(R u57 Z2922 57)⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,(R u85 Z1103 85),(R u121 Z2093 121),Z3323⟩,⟨Z558,Z1331,(R u37 Z2291 37),Z3560⟩,⟨Z736,Z1517,Z2627,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z779,(R Z1579 u63 63),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z262,Z3953,Z262,Z262⟩,Z979,(R u37 Z1876 37),Z3052⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,(R u85 Z1159 85),Z2170,Z3412⟩,⟨Z608,Z1384,(R u112 Z2367 112),Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3869,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u112 Z818 112),(R u64 (R u32 Z1622 32) 64),Z2770⟩,⟨⟨Z336,Z3978,Z336,Z336⟩,Z1023,(R u37 Z1906 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z516,Z4143,Z516,Z516⟩,(R u120 Z1215 120),Z2227,Z3458⟩,⟨Z654,(R Z1443 u96 96),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,Z906,(R Z1735 u36 36),(R u120 Z2839 120)⟩,⟨⟨(R Z404 u104 104),Z4021,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R u127 Z3252 127)⟩,⟨Z543,(R u121 Z1268 121),(R u100 Z2263 100),Z3509⟩,⟨Z694,Z1500,(R Z2589 u122 122),Z3724⟩⟩,⟨⟨⟨Z175,Z3930,Z175,Z175⟩,Z943,(R u100 Z1800 100),(R u57 Z2927 57)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,(R u85 Z1108 85),(R u121 Z2106 121),Z3328⟩,⟨Z565,(R Z1339 u122 122),(R u101 Z2320 101),Z3568⟩,⟨Z745,Z1533,(R Z2642 u123 123),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3835,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u32 Z785 32),Z1596,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z285,Z3959,Z285,Z285⟩,(R Z985 u81 81),(R u37 Z1882 37),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z501,Z4098,Z501,Z501⟩,(R u85 Z1170 85),Z2192,Z3427⟩,⟨Z615,(R Z1392 u123 123),(R u112 Z2371 112),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120)⟩,⟨⟨(R Z350 u69 69),Z3985,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1037,(R u37 Z1913 37),(R u64 Z3161 64)⟩,⟨⟨Z520,Z4151,Z520,Z520⟩,(R u120 Z1224 120),(R u100 Z2251 100),Z3488⟩,⟨(R Z668 u69 69),(R u21 Z1449 21),Z2511,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3913,(R u65 Z130 65),(R u65 Z130 65)⟩,Z922,(R u100 Z1753 100),(R u127 Z2849 127)⟩,⟨⟨(R u1 Z420 1),Z4027,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1077 21),(R (R (R Z2032 u36 36) u48 48) u56 56),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨Z547,(R u121 Z1280 121),(R u112 (R u100 Z2267 100) 112),Z3519⟩,⟨Z702,Z1506,Z2594,Z3743⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3935,(R u100 Z180 100),(R u100 Z180 100)⟩,Z954,Z1811,(R u121 Z2940 121)⟩,⟨⟨Z474,Z4057,Z474,Z474⟩,(R u85 Z1112 85),Z2128,Z3341⟩,⟨(R Z586 u28 28),Z1355,Z2335,Z3574⟩,⟨Z753,Z1545,Z2647,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z794 32),(R Z1600 u96 96),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z305,Z3965,Z305,Z305⟩,Z992,(R u101 Z1890 101),Z3105⟩,⟨⟨Z505,Z4121,Z505,Z505⟩,(R u32 Z1187 32),Z2196,Z3436⟩,⟨Z619,Z1424,Z2380,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,Z894,(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120)⟩,⟨⟨Z377,Z4001,Z377,Z377⟩,Z1041,(R u101 Z1941 101),(R u64 Z3174 64)⟩,⟨⟨Z528,Z4158,Z528,Z528⟩,(R u57 Z1239 57),(R u112 Z2255 112),Z3496⟩,⟨Z677,(R u21 Z1461 21),Z2551,Z3710⟩⟩,⟨⟨⟨Z152,Z3919,Z152,Z152⟩,Z926,Z1765,(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1082 21),(R u57 Z2074 57),Z3318⟩,⟨Z554,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3528⟩,⟨Z722,(R u32 Z1513 32),Z2616,Z3749⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,Z960,(R u100 Z1864 100),(R u121 Z2944 121)⟩,⟨⟨Z479,Z4063,Z479,Z479⟩,(R u21 Z1140 21),(R Z2141 u58 58),Z3359⟩,⟨(R Z590 u28 28),(R Z1364 u28 28),Z2348,Z3601⟩,⟨Z767,Z1553,Z2662,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z776 u111 111),(R u32 Z1561 32),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z247,Z3948,Z247,Z247⟩,Z970,(R (R u100 Z1870 100) u104 104),(R u57 Z3013 57)⟩,⟨⟨Z492,Z4087,Z492,Z492⟩,(R u85 Z1156 85),(R Z2166 u122 122),Z3399⟩,⟨Z600,Z1373,Z2361,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3865,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u112 Z812 112),(R u64 (R u32 Z1616 32) 64),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z3973,Z333,Z333⟩,(R Z1015 u28 28),(R u101 Z1898 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,(R u32 Z1196 32),(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨Z645,Z1435,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,Z901,Z1729,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R Z401 u104 104),Z4017,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u21 Z1057 21),(R u37 Z1971 37),(R (R Z3206 u122 122) u128 128)⟩,⟨Z539,(R u57 Z1254 57),(R u112 (R u100 Z2260 100) 112),Z3505⟩,⟨Z689,(R u85 Z1482 85),(R Z2567 u58 58),Z3718⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3926,(R Z165 u36 36),(R Z165 u36 36)⟩,(R Z932 u81 81),(R u100 Z1797 100),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u85 Z1104 85),(R u121 Z2096 121),Z3325⟩,⟨Z559,(R Z1336 u122 122),Z2299,Z3563⟩,⟨Z737,Z1519,Z2630,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z780 32),Z1591,(R u120 Z2686 120)⟩,⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,Z980,(R u37 Z1878 37),(R u64 Z3069 64)⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,(R u85 Z1166 85),Z2175,Z3415⟩,⟨Z612,(R Z1389 u123 123),(R u112 Z2368 112),Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3871,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u112 Z821 112),(R u64 (R u32 Z1626 32) 64),Z2771⟩,⟨⟨Z343,Z3979,Z343,Z343⟩,Z1024,(R u37 Z1910 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z517,Z4145,Z517,Z517⟩,(R u120 Z1218 120),Z2233,Z3460⟩,⟨Z656,(R Z1445 u96 96),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3908,(R u65 Z126 65),(R u65 Z126 65)⟩,Z908,(R u100 Z1750 100),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z405 u104 104),Z4023,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨Z544,(R u121 Z1271 121),(R u100 Z2264 100),Z3512⟩,⟨Z695,(R u32 Z1501 32),(R Z2591 u122 122),Z3733⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3932,(R u100 Z176 100),(R u100 Z176 100)⟩,Z944,(R u100 Z1801 100),(R u57 Z2928 57)⟩,⟨⟨Z470,Z4051,Z470,Z470⟩,(R u85 Z1109 85),(R u121 Z2109 121),Z3331⟩,⟨Z566,(R Z1340 u122 122),(R u101 Z2322 101),Z3569⟩,⟨Z747,Z1536,(R Z2644 u123 123),Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3841,Z35,Z35⟩,Z788,(R u127 Z1597 127),(R u120 Z2691 120)⟩,⟨⟨Z287,Z3961,Z287,Z287⟩,(R Z988 u81 81),(R u37 Z1885 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z502,Z4099,Z502,Z502⟩,(R u85 Z1171 85),Z2193,Z3428⟩,⟨Z616,(R Z1393 u123 123),Z2372,Z3635⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120)⟩,⟨⟨(R Z352 u69 69),Z3990,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1038,(R u37 Z1915 37),(R u64 Z3162 64)⟩,⟨⟨Z521,Z4152,Z521,Z521⟩,(R u120 Z1227 120),Z2252,Z3489⟩,⟨(R Z669 u69 69),(R u21 Z1452 21),(R u121 Z2516 121),Z3690⟩⟩,⟨⟨⟨Z139,Z3915,Z139,Z139⟩,Z923,(R u100 Z1754 100),(R u127 Z2850 127)⟩,⟨⟨Z429,Z4028,Z429,Z429⟩,(R u21 Z1078 21),Z2064,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨Z548,Z1288,(R u112 Z2268 112),Z3521⟩,⟨Z718,Z1510,Z2604,Z3745⟩⟩,⟨⟨⟨Z181,Z3937,Z181,Z181⟩,Z956,Z1817,(R u121 Z2941 121)⟩,⟨⟨Z475,Z4058,Z475,Z475⟩,(R u21 Z1130 21),Z2135,Z3351⟩,⟨Z587,Z1358,Z2336,Z3577⟩,⟨Z756,Z1546,Z2649,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,Z805,(R u32 Z1609 32),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z308,Z3967,Z308,Z308⟩,Z1001,(R u101 Z1891 101),(R u57 Z3111 57)⟩,⟨⟨Z506,Z4122,Z506,Z506⟩,Z1188,(R (R Z2217 u111 111) u123 123),Z3437⟩,⟨Z621,Z1428,Z2395,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z896,(R u101 (R u65 Z1698 65) 101),Z2797⟩,⟨⟨Z378,Z4003,Z378,Z378⟩,(R u21 Z1044 21),Z1958,Z3178⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,(R u57 Z1242 57),(R u112 Z2256 112),Z3498⟩,⟨Z678,(R u21 Z1462 21),(R Z2562 u58 58),Z3712⟩⟩,⟨⟨⟨Z155,Z3920,Z155,Z155⟩,Z927,Z1782,(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z3319⟩,⟨Z555,(R (R Z1312 u28 28) u58 58),(R u37 Z2284 37),Z3531⟩,⟨Z723,(R u32 Z1514 32),Z2618,Z3750⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3943,(R u100 Z185 100),(R u100 Z185 100)⟩,Z962,(R (R u100 Z1865 100) u104 104),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z480,Z4081,Z480,Z480⟩,(R u21 Z1141 21),(R Z2142 u58 58),Z3372⟩,⟨(R Z591 u28 28),(R Z1365 u28 28),(R Z2353 u48 48),Z3603⟩,⟨(R Z772 u111 111),(R u32 Z1554 32),(R u120 Z2674 120),Z3792⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
