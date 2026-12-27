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
private def s2751390 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 14564335813) (lf 3522871) (lf 9518817198302440767492)) (node (lf 87421443301511) (lf 53332287348821) (lf 1925155) (lf 87421443301511)) (node (lf 101716168335525) (lf 1062977070778040484) (lf 101716168335525) (lf 101716168335525)) (node (lf 828762948696850582) (lf 129757943038128) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 11208302727) (lf 15906513101) (lf 3219847) (lf 11208302727)) (node (lf 7969822186296669536392) (lf 15101272277) (lf 123157382692916) (lf 7969822186296669536392)) (node (lf 15906250925) (lf 57731273498665) (lf 15906250925) (lf 15906250925)) (node (lf 1548349) (lf 827445) (lf 1548349) (lf 1548349))) (node (node (lf 6198790635083801870468) (lf 15101206733) (lf 123155503644696) (lf 6198790635083801870468)) (node (lf 2214846489) (lf 139103053766869) (lf 15301640259) (lf 2214846489)) (node (lf 3288703017) (lf 909419) (lf 3288703017) (lf 3288703017)) (node (lf 12819292319) (lf 139105000063164) (lf 12819292319) (lf 12819292319))) (node (node (lf 117108525703317) (lf 990910679573217476) (lf 92369580261406) (lf 117108525703317)) (node (lf 99517145063557) (lf 1843297) (lf 15772336214) (lf 99517145063557)) (node (lf 846777897163571348) (lf 1957999) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 125908377182341) (lf 3293455) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 1204359) (lf 1044953874094915720) (lf 3359063) (lf 1204359)) (node (lf 118209782161559) (lf 53332287332377) (lf 13087604776) (lf 118209782161559)) (node (lf 101716168319113) (lf 1612349146718330918) (lf 101716168319113) (lf 101716168319113)) (node (lf 136901614297269) (lf 1859795) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13356032135) (lf 1695823) (lf 117657408552976) (lf 13356032135)) (node (lf 32437673631771) (lf 14564368537) (lf 12214362166) (lf 32437673631771)) (node (lf 1433647) (lf 15638257893) (lf 1433647) (lf 1433647)) (node (lf 139100906021045) (lf 16712007864) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10134659219) (lf 15101206673) (lf 138548666662936) (lf 10134659219)) (node (lf 6509830173) (lf 139103322218709) (lf 16644595832) (lf 6509830173)) (node (lf 11879686313) (lf 2056427) (lf 11879686313) (lf 11879686313)) (node (lf 581699) (lf 16779165886) (lf 581699) (lf 581699))) (node (node (lf 117108525670533) (lf 990910679573102740) (lf 116558836432926) (lf 117108525670533)) (node (lf 810742502202318980) (lf 123709890896033) (lf 126458870415456) (lf 810742502202318980)) (node (lf 1499191) (lf 16040911023) (lf 1499191) (lf 1499191)) (node (lf 15503843527) (lf 3391773) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 872488965) (lf 1679555) (lf 3375457) (lf 872488965)) (node (lf 1253401) (lf 136903762043093) (lf 125355600674856) (lf 1253401)) (node (lf 8560118009301034107016) (lf 127008828350631) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 136901614280873) (lf 1024121) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 9731907719) (lf 16040730831) (lf 10200834072) (lf 9731907719)) (node (lf 86441664369572614550798358) (lf 136904298930329) (lf 136351656640566) (lf 86441664369572614550798358)) (node (lf 11879702671) (lf 16712016101) (lf 11879702671) (lf 11879702671)) (node (lf 139100905906333) (lf 2072827) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 29139004497941) (lf 14698586323) (lf 100066027552796) (lf 29139004497941)) (node (lf 123705863938201) (lf 139103322218653) (lf 123159530176596) (lf 123705863938201)) (node (lf 12550840499) (lf 15906676909) (lf 12550840499) (lf 12550840499)) (node (lf 1859779) (lf 1024121) (lf 1859779) (lf 1859779))) (node (node (lf 1237015) (lf 1540279456911376406) (lf 12080021539) (lf 1237015)) (node (lf 96218610196615) (lf 1013430876934635680) (lf 136354743648356) (lf 96218610196615)) (node (lf 1396149973036613654) (lf 16040911055) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 15503777927) (lf 3309867) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 11074183301) (lf 1794243) (lf 3539303) (lf 11074183301)) (node (lf 10330573015638421438472) (lf 123709622509721) (lf 12080144436) (lf 10330573015638421438472)) (node (lf 1532079) (lf 1044962122311188646) (lf 1532079) (lf 1532079)) (node (lf 1116994424628641944) (lf 1024101) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 92919001325701) (lf 15101206735) (lf 10201096216) (lf 92919001325701)) (node (lf 105014166282383) (lf 53332555767837) (lf 14362001475) (lf 105014166282383)) (node (lf 16040452263) (lf 15638241449) (lf 16040452263) (lf 16040452263)) (node (lf 4228309023) (lf 2056379) (lf 4228309023) (lf 4228309023))) (node (node (lf 99516071190675) (lf 1744981) (lf 123155772080156) (lf 99516071190675)) (node (lf 319523) (lf 139103053652125) (lf 136353669906516) (lf 319523)) (node (lf 1387141674136010772) (lf 139104127590605) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 15369674949) (lf 3350935) (lf 15369674949) (lf 15369674949))) (node (node (lf 47832447049751) (lf 972895731106496662) (lf 14362001443) (lf 47832447049751)) (node (lf 1035923583082487942) (lf 13134568226422339960868) (lf 16643981419) (lf 1035923583082487942)) (node (lf 105015777091735) (lf 130857723297968) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564253893) (lf 3359031) (lf 14564253893) (lf 14564253893))))) (node (node (node (node (lf 1106053) (lf 1044953874766020804) (lf 3375425) (lf 1106053)) (node (lf 118208171548823) (lf 48934106603545) (lf 16643981347) (lf 118208171548823)) (node (lf 101716705222823) (lf 1044961022799544484) (lf 101716705222823) (lf 101716705222823)) (node (lf 855784546461073558) (lf 2056419) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 13355786375) (lf 14832738501) (lf 3416479) (lf 13355786375)) (node (lf 7969822190145161576584) (lf 136904298930389) (lf 125356405981236) (lf 7969822190145161576584)) (node (lf 12684992677) (lf 66527500754985) (lf 12684992677) (lf 12684992677)) (node (lf 4094074909) (lf 696373) (lf 4094074909) (lf 4094074909))) (node (node (lf 9961593105863934074886) (lf 1712333) (lf 125354526933016) (lf 9961593105863934074886)) (node (lf 2214846481) (lf 121510733455517) (lf 15302418532) (lf 2214846481)) (node (lf 3288670225) (lf 1941739) (lf 3288670225) (lf 3288670225)) (node (lf 12819226783) (lf 139104999932092) (lf 12819226783) (lf 12819226783))) (node (node (lf 99516071190661) (lf 990910679573217428) (lf 98966650126366) (lf 99516071190661)) (node (lf 125906229469349) (lf 6510338137) (lf 136353804124246) (lf 125906229469349)) (node (lf 828761849185206420) (lf 1648378493627121710) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8412670172895966150788) (lf 3375385) (lf 8412670172895966150788) (lf 8412670172895966150788)))) (node (node (node (lf 1597575) (lf 1044953874766020744) (lf 3490135) (lf 1597575)) (node (lf 118208171532435) (lf 66526426865689) (lf 116559507521576) (lf 118208171532435)) (node (lf 128105521160357) (lf 1612345848116068390) (lf 128105521160357) (lf 128105521160357)) (node (lf 136901614297257) (lf 1859763) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1122313) (lf 7449731143) (lf 136349106503696) (lf 1122313)) (node (lf 85837127663781805736280084) (lf 136903762026649) (lf 13087719478) (lf 85837127663781805736280084)) (node (lf 7449468943) (lf 16712016103) (lf 7449468943) (lf 7449468943)) (node (lf 139100906021021) (lf 16711876792) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12013707411) (lf 1712273) (lf 86871887822876) (lf 12013707411)) (node (lf 6509830169) (lf 123709890928797) (lf 16912449603) (lf 6509830169)) (node (lf 11879686289) (lf 1941613) (lf 11879686289) (lf 11879686289)) (node (lf 1614019) (lf 2048190) (lf 1614019) (lf 1614019))) (node (node (lf 117110136348821) (lf 1761367) (lf 136350046027806) (lf 117110136348821)) (node (lf 1026915284316102788) (lf 123709823844560) (lf 15772418144) (lf 1026915284316102788)) (node (lf 170428463505446) (lf 1958095) (lf 170428463505446) (lf 170428463505446)) (node (lf 13893165191) (lf 3490079) (lf 13893165191) (lf 13893165191)))) (node (node (node (lf 10000343173) (lf 1695939) (lf 3514795) (lf 10000343173)) (node (lf 10330320810210796666888) (lf 119311441764505) (lf 136350717116456) (lf 10330320810210796666888)) (node (lf 10994736881380318609442) (lf 131407143297191) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 136901614280857) (lf 991333) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 92919001325703) (lf 16040714439) (lf 92369177608216) (lf 92919001325703)) (node (lf 86441664369572614550765582) (lf 16711884953) (lf 138550679928886) (lf 86441664369572614550765582)) (node (lf 16040468655) (lf 1908965) (lf 16040468655) (lf 16040468655)) (node (lf 851282596235411612) (lf 16980599003) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 46731190542357) (lf 14295916691) (lf 10469531676) (lf 46731190542357)) (node (lf 123705863905425) (lf 139103053717709) (lf 125358553464916) (lf 123705863905425)) (node (lf 12148170899) (lf 16980484301) (lf 12148170899) (lf 12148170899)) (node (lf 1613893) (lf 1024097) (lf 1613893) (lf 1613893))) (node (node (lf 30238650343447) (lf 12617996333166656798742) (lf 12214255651) (lf 30238650343447)) (node (lf 127005338443943) (lf 15504023779) (lf 138553766936676) (lf 127005338443943)) (node (lf 1396149973036613654) (lf 16040960233) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 127008023109831) (lf 3326251) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 13221666949) (lf 1053962173398220994) (lf 3211631) (lf 13221666949)) (node (lf 101715094462613) (lf 16711885015) (lf 13087703092) (lf 101715094462613)) (node (lf 128655344124076) (lf 1071984270166769830) (lf 128655344124076) (lf 128655344124076)) (node (lf 12819341499) (lf 1024085) (lf 12819341499) (lf 12819341499))) (node (node (lf 10268778629) (lf 1712335) (lf 13087473688) (lf 10268778629)) (node (lf 1318945) (lf 123709890978005) (lf 14362894422) (lf 1318945)) (node (lf 16040583343) (lf 2040041) (lf 16040583343) (lf 16040583343)) (node (lf 12819325111) (lf 2072701) (lf 12819325111) (lf 12819325111))) (node (node (lf 117108257235091) (lf 12544200349672429617172) (lf 136349911810076) (lf 117108257235091)) (node (lf 1351717) (lf 9298167940976811278492) (lf 138552693194836) (lf 1351717)) (node (lf 103916265447589) (lf 139104127590573) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295801989) (lf 3514795) (lf 14295801989) (lf 14295801989))) (node (node (lf 87421443301523) (lf 118761685827734) (lf 15033172003) (lf 87421443301523)) (node (lf 1035927981531652230) (lf 130307766132933) (lf 16644923512) (lf 1035927981531652230)) (node (lf 105015642742935) (lf 1071986469257216176) (lf 105015642742935) (lf 105015642742935)) (node (lf 15637995717) (lf 3408183) (lf 15637995717) (lf 15637995717))))) (node (node (node (node (lf 1204357) (lf 972891882010476680) (lf 3391829) (lf 1204357)) (node (lf 100615582834823) (lf 66526963769431) (lf 16912449571) (lf 100615582834823)) (node (lf 101716705222821) (lf 1062977070777794724) (lf 101716705222821) (lf 101716705222821)) (node (lf 101717107974313) (lf 2056403) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 11208417415) (lf 15906480325) (lf 3383707) (lf 11208417415)) (node (lf 7969822190145161560200) (lf 123709622493337) (lf 136351522422836) (lf 7969822190145161560200)) (node (lf 15906218149) (lf 66527500738601) (lf 15906218149) (lf 15906218149)) (node (lf 4094009373) (lf 2039929) (lf 4094009373) (lf 4094009373))) (node (node (lf 97317584773257) (lf 15101206733) (lf 126454038577176) (lf 97317584773257)) (node (lf 2214830105) (lf 139103053766813) (lf 15436636262) (lf 2214830105)) (node (lf 11879702697) (lf 1958123) (lf 11879702697) (lf 11879702697)) (node (lf 860289795624386718) (lf 139104060407996) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 117108257235077) (lf 972894631594852500) (lf 100066161770526) (lf 117108257235077)) (node (lf 125906229502117) (lf 6510288929) (lf 138552827412566) (lf 125906229502117)) (node (lf 846776247694688404) (lf 1958119) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1630279) (lf 3408153) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1597587) (lf 1044953874766004360) (lf 3539287) (lf 1597587)) (node (lf 118208171532423) (lf 123709622509781) (lf 117659019165736) (lf 118208171532423)) (node (lf 8560118005452542083208) (lf 128108608643271) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 136901614297241) (lf 1728691) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 22541666164743) (lf 5302181903) (lf 138548129792016) (lf 22541666164743)) (node (lf 85837127663781805736230924) (lf 16711950553) (lf 116560447045686) (lf 85837127663781805736230924)) (node (lf 11879702695) (lf 1908967) (lf 11879702695) (lf 11879702695)) (node (lf 139100905971885) (lf 136904768684216) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7748434236364146507923) (lf 15101206673) (lf 10469269532) (lf 7748434236364146507923)) (node (lf 88521357631633) (lf 139103322218701) (lf 16913031292) (lf 88521357631633)) (node (lf 797232803100295312) (lf 16980484325) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1630403) (lf 1949886) (lf 1630403) (lf 1630403))) (node (node (lf 117110136283269) (lf 52232775721031) (lf 138549069316126) (lf 117110136283269)) (node (lf 1368103) (lf 123709823844512) (lf 136354475212896) (lf 1368103)) (node (lf 170428463505430) (lf 1958063) (lf 170428463505430) (lf 170428463505430)) (node (lf 15503909063) (lf 3375401) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 11074084997) (lf 1794255) (lf 3391845) (lf 11074084997)) (node (lf 10330573015638421454868) (lf 15101272279) (lf 138549740404776) (lf 10330573015638421454868)) (node (lf 1433773) (lf 1071984270166999238) (lf 1433773) (lf 1433773)) (node (lf 136901614182553) (lf 991317) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 10268778631) (lf 1071971074416623758) (lf 98966247473176) (lf 10268778631)) (node (lf 105014166282395) (lf 16846135515) (lf 14227767363) (lf 105014166282395)) (node (lf 12819226791) (lf 15638241449) (lf 12819226791) (lf 12819226791)) (node (lf 1135011022429847708) (lf 16980598971) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 46732801155093) (lf 14698602707) (lf 116558702215196) (lf 46732801155093)) (node (lf 725166411895472272) (lf 121510330736797) (lf 126458065109076) (lf 725166411895472272)) (node (lf 12550856883) (lf 16980484269) (lf 12550856883) (lf 12550856883)) (node (lf 14295867589) (lf 991329) (lf 14295867589) (lf 14295867589))) (node (node (lf 47830836387863) (lf 118761685926086) (lf 1597475) (lf 47830836387863)) (node (lf 100616656707719) (lf 1053968771944571074) (lf 136354877866086) (lf 100616656707719)) (node (lf 105015777091763) (lf 16040960209) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211393151111) (lf 3391797) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 13221798021) (lf 14027432133) (lf 3342703) (lf 13221798021)) (node (lf 101715631349911) (lf 14564384921) (lf 116560312827956) (lf 101715631349911)) (node (lf 11879686309) (lf 1908841) (lf 11879686309) (lf 11879686309)) (node (lf 12685107355) (lf 1024053) (lf 12685107355) (lf 12685107355))) (node (node (lf 11342520453) (lf 15101206735) (lf 116558433779736) (lf 11342520453)) (node (lf 2214846493) (lf 139103322218715) (lf 15033172035) (lf 2214846493)) (node (lf 1450033) (lf 16712016041) (lf 1450033) (lf 1450033)) (node (lf 12819325087) (lf 139104127525053) (lf 12819325087) (lf 12819325087))) (node (node (lf 117108525670547) (lf 121510599237829) (lf 138548935098396) (lf 117108525670547)) (node (lf 55528894308389) (lf 9298154428528259072156) (lf 123159664394326) (lf 55528894308389)) (node (lf 103915996881045) (lf 130307497500845) (lf 103915996881045) (lf 103915996881045)) (node (lf 15369543813) (lf 3547567) (lf 15369543813) (lf 15369543813))) (node (node (lf 100615582834835) (lf 118211594469526) (lf 15301640227) (lf 100615582834835)) (node (lf 1384489) (lf 130307497435301) (lf 16913358972) (lf 1384489)) (node (lf 855785096552530086) (lf 130857723101360) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564335815) (lf 3473719) (lf 14564335815) (lf 14564335815))))) (node (node (node (node (lf 1597573) (lf 1044949476048404616) (lf 3490133) (lf 1597573)) (node (lf 118207768879239) (lf 53332287348761) (lf 98967321215016) (lf 118207768879239)) (node (lf 97318121808009) (lf 1892455) (lf 97318121808009) (lf 97318121808009)) (node (lf 101717107974297) (lf 2056371) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13355901063) (lf 15906611405) (lf 9663963152) (lf 13355901063)) (node (lf 17044376608787) (lf 16711885013) (lf 138550545711156) (lf 17044376608787)) (node (lf 15906349229) (lf 15638257893) (lf 15906349229) (lf 15906349229)) (node (lf 8389107741) (lf 16712007896) (lf 8389107741) (lf 8389107741))) (node (node (lf 7674638256168252850312) (lf 1843409) (lf 136349643374616) (lf 7674638256168252850312)) (node (lf 53328528777241) (lf 123709890928845) (lf 16643981379) (lf 53328528777241)) (node (lf 11879702673) (lf 1925347) (lf 11879702673) (lf 11879702673)) (node (lf 1441185969645944864) (lf 2048238) (lf 1441185969645944864) (lf 1441185969645944864))) (node (node (lf 117110136316053) (lf 990909030104334484) (lf 13087522846) (lf 117110136316053)) (node (lf 125906229436549) (lf 106389051217826615441096736) (lf 125359358771296) (lf 125906229436549)) (node (lf 846777897163456660) (lf 16040911055) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430101703) (lf 3490073) (lf 14430101703) (lf 14430101703)))) (node (node (node (lf 106662426886276) (lf 1695949) (lf 3318163) (lf 106662426886276)) (node (lf 7896026205551422750854) (lf 14564384981) (lf 123156577386536) (lf 7896026205551422750854)) (node (lf 8560118009301034123400) (lf 128108608413863) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101716973658265) (lf 137454121795762) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 22541666230281) (lf 14027448519) (lf 86871619387416) (lf 22541666230281)) (node (lf 1302559) (lf 15101272217) (lf 123157516910646) (lf 1302559)) (node (lf 12819243183) (lf 15638257833) (lf 12819243183) (lf 12819243183)) (node (lf 139100905971869) (lf 136904768684216) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1220629) (lf 14430150867) (lf 98966515908636) (lf 1220629)) (node (lf 123705863954585) (lf 123709890863261) (lf 117661971955796) (lf 123705863954585)) (node (lf 12282405043) (lf 15906676941) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 16779165886) (lf 1728707) (lf 1728707))) (node (node (lf 6641530511650192507012) (lf 1540282755513507862) (lf 11274616867) (lf 6641530511650192507012)) (node (lf 56628540153895) (lf 123709555343520) (lf 138553498501216) (lf 56628540153895)) (node (lf 170427993604118) (lf 16040714415) (lf 170427993604118) (lf 170427993604118)) (node (lf 14430036103) (lf 3195179) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 13221568645) (lf 1925327) (lf 3457383) (lf 13221568645)) (node (lf 10330573015638421454856) (lf 136904298930391) (lf 100067638165556) (lf 10330573015638421454856)) (node (lf 1532077) (lf 1071984270166999206) (lf 1532077) (lf 1532077)) (node (lf 833265998702641304) (lf 991285) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 11342520455) (lf 1712209) (lf 100065759117336) (lf 11342520455)) (node (lf 105014166282391) (lf 1810525) (lf 14228676692) (lf 105014166282391)) (node (lf 11745419407) (lf 16712016101) (lf 11745419407) (lf 11745419407)) (node (lf 1564735) (lf 2056411) (lf 1564735) (lf 1564735))) (node (node (lf 46732801187861) (lf 14430134419) (lf 117658213859356) (lf 46732801187861)) (node (lf 303139) (lf 139103053717661) (lf 15772319828) (lf 303139)) (node (lf 1482805) (lf 15906480301) (lf 1482805) (lf 1482805)) (node (lf 15369609413) (lf 3293443) (lf 15369609413) (lf 15369609413))) (node (node (lf 47832447000599) (lf 118761685926038) (lf 14227767331) (lf 47832447000599)) (node (lf 819750800968704134) (lf 1876069) (lf 138553901154406) (lf 819750800968704134)) (node (lf 105015777091751) (lf 130857723298000) (lf 105015777091751) (lf 105015777091751)) (node (lf 8486466157489704943750) (lf 3506485) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 4764852231) (lf 14832771277) (lf 3482023) (lf 4764852231)) (node (lf 7969822190145161576596) (lf 136903762043033) (lf 117659824472116) (lf 7969822190145161576596)) (node (lf 12685025453) (lf 66527500755045) (lf 12685025453) (lf 12685025453)) (node (lf 16845873339) (lf 827477) (lf 16845873339) (lf 16845873339))) (node (node (lf 11342651529) (lf 14027448465) (lf 117657945423896) (lf 11342651529)) (node (lf 53328528793629) (lf 123709890977949) (lf 15033983072) (lf 53328528793629)) (node (lf 3288719401) (lf 1908905) (lf 3288719401) (lf 3288719401)) (node (lf 12819292335) (lf 139105000063196) (lf 12819292335) (lf 12819292335))) (node (node (lf 117110136283283) (lf 121510330671253) (lf 10603487262) (lf 117110136283283)) (node (lf 99517413531813) (lf 53332690001951) (lf 125358687682646) (lf 99517413531813)) (node (lf 846777897163571364) (lf 9298226494919463764140) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 125908377247941) (lf 3383707) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 118207768879251) (lf 1777753) (lf 15435874339) (lf 118207768879251)) (node (lf 10920940892388331929636) (lf 1062977070778040516) (lf 138555109113976) (lf 10920940892388331929636)) (node (lf 855785096552530070) (lf 130857454665904) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14027382921) (lf 3506487) (lf 14027382921) (lf 14027382921))))))
set_option maxRecDepth 65536 in
private def p2751390 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fa280c2d708b5 0x108c20a4503829e 0x14162128408882b 0xf8c212c42507f1) (w 0x1dc14180948a0f 0x142e1c283c68a13 0x9bc282c50507c5 0xefc1c282628a1b)) (q (w 0x144603c816c8a1f 0x9da289c3b1077d 0x76c13245158106 0xd34251451780da) (w 0x33c0514519894e 0x1294153849c8147 0xacc15484d88a37 0x111c153843c8a3b))) (q (q (w 0xabc276451f8a3a 0xab422045218566 0xfa2290c521088e 0x19c13143e98846) (w 0x14961a685128a47 0xf0a293c24705d5 0x64c24945298762 0xaa4268452b831e)) (q (w 0x108c202452d855e 0x110c19b8446880b 0x14c619c82fe8a5f 0x1292299c1d504c1) (w 0x121e2958487032a 0x9ea295c3b10781 0xb24175453583de 0x10942014537848e)))) (q (q (q (w 0x14ee19d83ae8a73 0x129229ec0df0235 0x754134453f8566 0x129403384d883ab) (w 0x150e1a683c48a83 0x5822a2c36d0235 0xfca2a3c05f02a6 0xf0a1ecc11307b2)) (q (w 0xb5c13143f3835e 0x152e21183f48a93 0xf12264c4c9001d 0x138a2a6c2d906a6) (w 0x46a2a7c29d0566 0x104c20341bb8376 0x15460c883a8880f 0x154e06782c905d9))) (q (q (w 0x44a2aac2cd05d5 0x33c17743f187e2 0x156616883f28aaf 0x3a2adc22506ed) (w 0xb540ea446788ce 0x9fc18783a683ab 0x10f40c9849c8abb 0x10d40c484368abf)) (q (w 0x6340c984968ac3 0xf4c26d45618ac2 0x15960ec83028ac7 0xf1a2b3c2a7074d) (w 0xf4c22485698762 0x6a40d6811a8ad7 0x14f629e81628adb 0x46a2b5c3130ad5))))) (q (q (q (q (w 0x1322b7c1ab0362 0x104c205404d82a6 0xe3a2b9c3ff0ae3 0xd5c10d45758766) (w 0x7341bf8379045e 0xdfc090837686af 0x15de14883a68243 0x15e61bb812106bd)) (q (w 0x15ee096810301ed 0x113a2bec3b90235 0x8841af457f80a6 0x57a2c0c37906fe) (w 0xf742004583829e 0xe1c0cf853c87bb 0xc4c2b444018692 0x16161db83c68a7b))) (q (q (w 0x3dc081858106ae 0xea41e6813502ee 0xc3c014853d09fa 0xd7418041038626) (w 0xee4080821b0236 0x5dc1e380f7076e 0x7341d483cd026a 0xc4c18784fd0052)) (q (w 0xf92080c1f30622 0x402188c3f50846 0xf4c18981030ad2 0x40e00c81608203) (w 0x15fa1aec12302c1 0x6242c143f580aa 0x13f61ad83008847 0x25a2bfc40507c9)))) (q (q (q (w 0x10241ef83e30196 0xea22c0c07704e2 0x92c02345878312 0x10b4029845d019a) (w 0x4dc096809508da 0x3dc06581b9005e 0x5c41d48191092a 0xf7c1ed83e307fe)) (q (w 0x1dc13884090816 0xa407681e50966 0xae015855d061e 0x1602023c30f0b0d) (w 0x79402384b30056 0x404272856b0aba 0x11e0db83cc8057 0x1dc284850504e1))) (q (q (w 0x4061d184a6819b 0xd242be402b8056 0xae1e9802a826f 0xf221edc1b902e1) (w 0x15ec1bf44098762 0x7f41d483130052 0x10220fec30f074e 0xea418981fd02ee)) (q (w 0x5c2015c30f0056 0xf4c24a41fd836e 0x11760f083028817 0xf7e1ef83f902dd) (w 0xae29e802b0ac5 0xf3a1fcc1e104d1 0x5dc1e643cf837a 0xc3c2b3802a82ef)))))) (q (q (q (q (q (w 0xc3c15983a68057 0x93c13b402b8056 0x5cc2b982708a0b 0x9c609181b482e7) (w 0xf3229ec2ab074d 0x157601480f7026a 0xd241db8357026d 0x15ae15683a686af)) (q (w 0xa42bd8357078d 0xc3c189855d01e6 0x157614b83a686af 0xea4189817706ad) (w 0x3140664177861e 0x93c13240cd80a6 0x33614180cc861f 0xeaa1abc05308a1))) (q (q (w 0x40c21142a38546 0x95413a4103829e 0xeb619b83ac88a3 0x45c0a880eb02bd) (w 0x9c01481808af7 0x160600e80ea8afb 0x18c052801502c5 0x162e12082f08b13)) (q (w 0x107c20b458d859a 0x107e11e82ee882f 0x58c0b0819b04e1 0x5ec01280f684e3) (w 0xd341e0417b826a 0x164603382648b1f 0x57a2c9c3830791 0xe2c0b145958716)))) (q (q (q (w 0x165e12785908717 0x1666199824706fd 0x5f41b6836501f1 0x6fc0dd459b8792) (w 0x167608c81b48377 0x5f22cfc0e702c5 0xec40df83c90272 0x6b40d4811b037f)) (q (w 0xd761ae81628b43 0x160028003011d 0x1682047c1bb0a05 0xcb41054503829e) (w 0xb2413145a1848e 0x169617983148b47 0x14ea2d3c01704c9 0x7c42d0453b855a))) (q (q (w 0xf2c1b6813683e3 0x16040b145a1879a 0x143c1c68355069a 0xa94164852304d2) (w 0x6f41e5458180ce 0x7da2d4c1370236 0x74417a41f7839a 0x78e0e581e285eb)) (q (w 0x165a1afc34306bd 0xd041b145978526 0x40e0c481028683 0x21b1c07907b5) (w 0xfbc089400187ae 0xf5e20983e68227 0x44a1f3c41307d5 0x103c1f041138842))))) (q (q (q (q (w 0x6207800087c3 0x3a109c213001d 0x72c00741cf839e 0xfae23a800e8397) (w 0x3a0e6c1cd001d 0x84400741d183a2 0x86610c800e8423 0x3a1f7c489001d)) (q (w 0x12dc007440f8986 0x1086266800e8827 0x3a23ac4bb001d 0x131400744898956) (w 0x10ee21d800e8957 0x3a25bc4bf001d 0x3410d400f8936 0x1e003821a801b))) (q (q (w 0x73a005c00b0435 0x142c1b5800b000e 0x14e40e3421b84a6 0xd4c10d449b8a22) (w 0x98c28782510686 0xd40f8421b8592 0xccc0ec820c8687 0x132225fc2470977)) (q (w 0x13ec003800b001a 0x91c0ee820c8987 0x1f426444c58666 0x6e4288407d810a) (w 0x14461ee816c899b 0xc040a883510369 0x38c1c5816702c6 0x9141bb4539866a)))) (q (q (q (w 0x6d40b045ab869e 0x6d61c383b906ba 0x82a2d6c1bb02fd 0x7122d7c247067e) (w 0xec42b483cb0276 0x38607081628b63 0x16ce1c8839309e5 0x57a2dac23d05d5)) (q (w 0x15ee2bd81510032 0xeaa2bfc57f04b5 0xec41e545b78522 0x5442bd81608b73) (w 0x16ee07783088af7 0x3fe06c80d701fd 0xc2a2dec3b50785 0x7ac10245bf81de))) (q (q (w 0x17060358262840b 0x130a2e1c1e704e9 0x14ac1e182270582 0xb4c29942278762) (w 0x22c04684c88a67 0x2361b285688117 0xdfa2e2c1c10b71 0xe1c1e145c786ca)) (q (w 0x740e545c982ca 0x17361b2831a8b97 0x14aa2e7c36b0ad1 0x46a0d6c1ad06aa) (w 0x340e645d18af6 0x4fc0a083f08ba7 0x1c005847487e3 0xc52270c4e1001a))))))) (q (q (q (q (q (q (w 0x7b41b2827d0712 0x5ec2c945d5865a 0xd942e685d5062a 0x6ec1e5417b83da) (w 0x13ec2c9c3b1035a 0x17422eac4ff0b9b 0xdb42b445d18ada 0x13fc27d81ad0ba2)) (q (w 0x2441e985d50332 0x5ea27dc3d501fa 0x8ac185417b865a 0x8ae07783210b76) (w 0xc2e11d82430985 0x16a22e8c3b50781 0x6b42dc85690276 0x160c08180ea8bab))) (q (q (w 0xd541e041038312 0x172a2ebc11b0ada 0xe0c18b45d98016 0x176e1958365078e) (w 0xac1e383830629 0xae19585db06ca 0x168220cc3dd0831 0x141c0b845db8386)) (q (w 0x6bc2a64097812e 0xd141a483c68a0f 0x79c0f785d2868b 0xc5409c80f683df) (w 0xd1c17a43198632 0xd1e02f826485eb 0xa6c2a6c33b074d 0x46a2eec4fb0ba7)))) (q (q (q (w 0x52c0a38137079e 0x177e1b58578879f 0x144e1a982d30a25 0x17861b681c30791) (w 0x40e0c485030205 0x108a2f1c2a70755 0x140c08183c1024a 0xdfa081c1890762)) (q (w 0x173c27043cf879e 0x17960db85b88847 0xe9c153839f099d 0xcec2ee84df09f6) (w 0x6e40b644fb89f6 0x1cc1ed45dd80e6 0x179e1b0830887b7 0x5de18a8177062d))) (q (q (w 0x9a22f4c29f0755 0xd341df45eb8592 0x60401080a08bdb 0x4e418980f88bdf) (w 0xd40e740298052 0xc4e12b82768273 0xc022f8c3d5091d 0xea22f9c35101ca)) (q (w 0x9407c45f58662 0xa840ec82608bef 0x17ee12382ee8bf3 0x3640b545fd852a) (w 0x1806179838e8bff 0x252301c337074d 0x31c15c82890afe 0x54c2e540c780a6))))) (q (q (q (q (w 0x2522bfc16702c2 0xae412d45cb8196 0xacc2a642b980a6 0x181e1cd84b48c0b) (w 0x148a304c36d0799 0xa54175460b854a 0x76c134460d848e 0x7a418a460f80d2)) (q (w 0xd941e3461186e2 0x93c14985148c27 0x12f61ea84bc8a2b 0x12d230ac36b0799) (w 0xe441ca84cb0592 0x7b417983188723 0x185e09280e88633 0x99217ec2fd04cd))) (q (q (w 0x1444206461983b2 0x186e1ca84b48a23 0x1782260c39f0981 0xa2415c461d8762) (w 0x6bc06684528513 0x3360e483a30932 0x131a0e4c2ab0755 0xcec2b542ab874e)) (q (w 0x114e19b856a8573 0x9da24cc2970c05 0x14d230fc275004e 0x7d413d4535810e) (w 0x188614d83a683eb 0xea2311c34d0601 0x189e0c88625867a 0x14ca314c15b0601)))) (q (q (q (w 0x1522299c24f051e 0x93c149854980c2 0x18b611d820c8c57 0x186a317c2a105d5) (w 0x764134461b8542 0x94c0e7463180ce 0x91c30d82ea8c67 0x18d612982628c37)) (q (w 0x17421c8c3910c35 0x4bc1be45d1869a 0x7d604381f48c37 0x1862262c03b0989) (w 0x31404a463784a6 0x34416882ec8c73 0x18f612282ea8c77 0x131c19d83910555))) (q (q (w 0x95430f42ab8722 0x131c15682aa8c3f 0xa9c30342ab8722 0x163a1c8c33b074e) (w 0x163c26046078762 0x10e425a80cd0762 0x132c2a682b3054e 0x174c25c84a90722)) (q (w 0xcf40ca83a8819b 0xec40d7858e8723 0x131c15584bc8873 0x8c41bc40cd819a) (w 0x76410142ab8702 0x12a60f3823b0666 0x18c225ac36f06f1 0xe2417f44b98552)))))) (q (q (q (q (q (w 0xc0c30b82fe897b 0x832263c3890983 0x16c31b44cb848e 0x17be04285ee80b7) (w 0x98230bc2b1075d 0x19c0b146318592 0x5c00d80a08c6f 0x18fe0c28160802f)) (q (w 0x177e107823d0bbd 0x2c003800d0825 0x5440af441389ae 0x51408744d781c6) (w 0x8c0fb40f381e6 0x1906101820d0466 0x6e00d825f03c5 0x48c12fc01d01d1))) (q (q (w 0xefc1c1830105fe 0x432321c34d0a86 0x15b40ae8111025a 0x94c02f804c82bb) (w 0x8e4120800a8c8b 0x191e0dd84088483 0x1926212807702d9 0xefc093819b0235)) (q (w 0xa6413d464b8786 0xe7c23b464d8112 0x11f2327c54d054e 0xcec1d4465181c6) (w 0x1b407046538312 0x19561e8848281c3 0xfaa2f3c5e708fd 0xfaa32bc05900c6)))) (q (q (q (w 0x164c2424659800e 0x194c241848107a2 0x196e1a9852a8ca7 0x187c11981a90016) (w 0x120413d85b10ad2 0x17a4241461f8ca6 0x21c2ea861e8cbb 0x95c32c40878902)) (q (w 0x120413d82770466 0xbbc118800684af 0x95c03f809d07d6 0x4ec32582cd057a) (w 0x12041d885690b72 0x11fc18c847c813b 0x27212bc323064a 0x95c237409d810e))) (q (q (w 0x6a42d84257863a 0x28410680830afe 0xc7412b803f048e 0x194c04e80870cae) (w 0x11f426283ea8107 0xfc050839300fe 0x9ee2f285fe84af 0x15a412b817b0bcd)) (q (w 0x20c13d83fd082e 0x274043865701b2 0xc22041c65308e6 0x1972043c3fd082e) (w 0x117a041c09d0106 0x27603880790146 0x28e2c0839508ed 0x5ee1d58483067e))))) (q (q (q (q (w 0x28e1d580a30905 0xcc0678657013d 0x1c403c809d08be 0x194204ec65308e6) (w 0x74c1a5863705f2 0x168c2f5850f071a 0xe5423b80670592 0x3640b783fb082a)) (q (w 0x120c329847301ae 0x11e4051809d0756 0x195c2bf409d8106 0x3cc1a1820d0ada) (w 0xc7c23f8247007e 0x5ec1d584830902 0xfc0ae40a3813a 0xd34180838b0b2a))) (q (q (w 0x28c23e80e30902 0x15b42bf40a382f6 0xddc32b82ff06d2 0x91c1798343069a) (w 0xc8c192847f08fa 0x5ec04e80a308de 0x2761d584830902 0xe5422f855308ed)) (q (w 0x3641f6842506c6 0x34c12682ee8147 0x3fc0a1842701af 0x174408d40a38146) (w 0xddc0ad80e506d2 0x91c179834d0602 0xc8c192847f08fa 0x120c23780a3063a)))) (q (q (q (w 0x11e404e8193031e 0x194c23984810106 0x175422f4083855e 0x314029809500e6) (w 0xa2c1d88559089a 0x9ec1ff83d70902 0x194c23980830862 0x27615085368107)) (q (w 0x120a041c08308ee 0x120a051c0830ad6 0x20e05180830676 0x28e02984390899) (w 0x28c07fc56708ed 0x5bc1ff83d7012a 0x32c06c828700ee 0x193c23e81930862))) (q (q (w 0x11cc041847b0752 0x188423c40a38ca6 0x662051c33b0146 0xa3c30c40d981fa) (w 0xf5423d415b849e 0x5ee1b2840882bb 0x28c241808302b9 0x28e0c985e88107)) (q (w 0x57604183d30909 0x7220ccc2970a99 0x57423d41c98326 0x20c24286550572) (w 0x576153854c8107 0xe9a12bc2470aad 0xabc12b427b8562 0x20c1d1847084af)))))))) (q (q (q (q (q (q (q (w 0x62e0c583a88517 0xa2c07f4297867a 0xe5c24140ff8676 0x20e041847101fe) (w 0xd940bb8383078d 0x88c00d40ff8656 0x16e154805a8037 0x13120bbc2a1097d)) (q (w 0xcbc0794223855e 0xa2e14784a881e7 0x14d20dac3b10369 0x85c2ef429d853a) (w 0xbe619085ba842f 0xbf2184c3310c85 0xf0c1e285c9070a 0xbf603581af05ae))) (q (q (w 0xdfc1b7800d0bb1 0x3ac08581050402 0x58408d801d044a 0xecc092826304ce) (w 0xd241c28387076a 0x6bc1f985c9078a 0xe0200ec2d700d6 0x6be1aa810b8296)) (q (w 0x8961d982c507e5 0x252124c24905e1 0x91c31742f18a1a 0xa3614686308633) (w 0x114218ec14f0c7d 0x20c000431f83da 0xc8e04183d88003 0xfc2089c0830225)))) (q (q (q (w 0x37424640838106 0x4741bd40dd89be 0x2c25b4325824a 0xcae275800d000e) (w 0xd0e1a9824306ed 0xbc6060807505e1 0x46608a81190365 0x167a1a4c1850b05)) (q (w 0x5ca1a5c063030e 0x3bc0b5417380f2 0x3bc039817082d7 0xe1e0e9825a86f7) (w 0x5fe0be85f702fd 0x97e180825f05fd 0x592146c24f0519 0xc8c20e4105820a))) (q (q (w 0x600080828647 0x16ba034c06907f1 0xcb42e3438b807e 0x91c10143b3848e) (w 0x61c0c043b5865a 0x91c19982028303 0xccc18243c5855e 0x66c2a243d9869a)) (q (w 0xf6409185a10ad2 0x48e1a283b10b1e 0xabc2fd43eb83a6 0xf5427743ed81a2) (w 0xfce1a2859287e3 0x3a21fcc32705fd 0xbcc1fc441586b6 0x46e1a2811a87f3))))) (q (q (q (q (w 0x15e220ec3450add 0xd140dd4427868a 0x10c61a2856c8377 0x140a226c3450b51) (w 0xd140474451868a 0x117e1a285ac811f 0x2a003c345000d 0xd14006400b868a)) (q (w 0x11be1a285d4801b 0xf3a238c3450bad 0xd1408143cf868a 0x7be1a281ee8207) (w 0x191a239c3450c95 0xd141204477868a 0x1ee03d84208483 0x1222007c007001d))) (q (q (w 0x10821a2c007001a 0x9040038479801a 0x2c25542398472 0x1132120c007001a) (w 0x11f62dc847b8386 0x11fe01f833f0995 0x3e006800b001d 0xfbe003800d07dd)) (q (w 0x1822240c5e10899 0x114418e44838386 0x12160a885b0863b 0x59c24280df08f9) (w 0x11e223ec31d02c2 0xe2a23cc0070016 0xd34182438b855e 0xabc23f4489866a)))) (q (q (q (w 0x12a61e884ee88ff 0x14a207ac0f50301 0x52408d4181883a 0x38c1a444ab828a) (w 0x12fe11983c68693 0xf041c081330861 0x4ce1a982430686 0x10c4255836d06f9)) (q (w 0xefc1e0821f0352 0x10da1a1c3b106a6 0x11bc232435786ae 0x91c19f837e8783) (w 0x13160dd85b888cb 0xd121f7c00b07dd 0xcd41bc43458016 0x46a1bcc4a30a32))) (q (q (w 0x14c22344cb824a 0x14c22044eb88b6 0x14c217445988b2 0x3d426440538896) (w 0x53c031805900fa 0xda61b4831681eb 0x3c60a280f1021d 0xef40a2836f06f9)) (q (w 0x13f408d444b8862 0x11fc1a181e289fb 0x135c2ca84fc83c7 0x434088812d0862) (w 0xd0e071803f0672 0x135e01c80330841 0x59c0a880df0235 0x176c22640df82c2)))))) (q (q (q (q (q (w 0x61407a831c82cf 0xc761cf84f081eb 0xe6c27f84510692 0x189c1ca84b1030a) (w 0xd2630984f4830b 0x5a27ec3430639 0x5142cc4017800a 0x10c42c7450386da)) (q (w 0x13c41d885030a1b 0x13b41cd84ff073e 0x63c27e4503872a 0xe5428183d309fe) (w 0x116c0e980c689fb 0xc7407184390912 0x13fc27e844700ee 0xe540c2850307a6))) (q (q (w 0x189425241858c4e 0xcf42b54439872a 0x129c1e984a109fb 0x140e0c28395094a) (w 0xe540c284fd0949 0x128e1cf84a289fb 0x1074255836d06f1 0x31a1bcc3bb0356)) (q (w 0x163c1bc844f07d6 0x12841d884a305ee 0x121c21a807709fa 0xa5c24b80fd0872) (w 0x6141ca84a50a06 0xaf4166800e818f 0x1ee040807a801f 0x824106822f03ed)))) (q (q (q (w 0x6162be81cc8103 0x31a14bc12d01f5 0x30404a40c78746 0xeee16f82f086f3) (w 0x13341f5c57304dd 0x9ba21cc07905be 0xb34261444f8a22 0xaf42614497857a)) (q (w 0x107e2c682ed083e 0x13b422380cf0a42 0x1072281c46b09fb 0x143e1d883c30bc2) (w 0x12d21adc35b0a55 0x6ae0d5841d0956 0x6ac2e884ab0555 0xf2a0d5c335069a))) (q (q (w 0x171423542ab88e6 0x1d41bc44b585be 0x10c41ad844c80eb 0xc6a1bcc5b90386) (w 0xab4257431b86ce 0x14661b3837e8a23 0x105617f84150605 0x39e0ee80e70605)) (q (w 0x562043c08702dd 0x7a418d416f8622 0xc6e11d85188623 0x13120a3c14706fd) (w 0x131228cc52b06aa 0xdbc1bb41b18362 0x118e2e28462898b 0x1292251c3a30945))))) (q (q (q (q (w 0x4741c045358746 0xbfc12f83010402 0xeec231411d8662 0x6c41fa425f8942) (w 0x4741c1858f04be 0x14fc0cb843508a6 0xcc42fa83a70746 0x47629a84a3069a)) (q (w 0x97e29583730ad1 0xb661ac82d9077d 0x9220d9c19b0365 0x148422d842b05a2) (w 0x2ec06080bd0186 0xa5418f40c189da 0x9260a7834a8187 0x1842168c32d0621))) (q (q (w 0x63c1a14301865a 0xc7e0a784848623 0x11f21a1c2810871 0xbf400e434b831e) (w 0x11441ad81ba803b 0x6240df817f0206 0x5fe046811d029e 0x153217ec3bb0781)) (q (w 0x55c2b082fd0a22 0x10940db816c86b3 0x5b62e583e30b72 0x7f21adc07709d2) (w 0x172c1f185b9084a 0xdb428641fd80ee 0x139c1b9c3b10ad2 0xd6c07781fd073e)))) (q (q (q (w 0xd6e30e85b083fb 0xefe1ac82b903f9 0x110c1bc8343085d 0x14842a643c1873e) (w 0xd661ac83bf0782 0xbf621b82fd0a21 0x14ba0fec53b03f9 0xea417e81fd073e)) (q (w 0x12420fec3590756 0xeec2308379073e 0xbf415c848e85fb 0x2340bf81fd0866) (w 0xacc1d5417f823a 0x5fc17ec19303fb 0x6e40b9417f823a 0x5fe063817e82e7))) (q (q (w 0xd6611d836f06fd 0x5fc1b7c27f0a99 0x6ee0dd85a082ff 0x82a1d5c17f0a69) (w 0xd0c25843bb806a 0xefe0bf83ab0b9a 0x48c20282b7070d 0xd8c27883fb0a4a)) (q (w 0x184c27a80ef0642 0x12c41d8846f08d6 0x48e0bf83ab0b9a 0x11ac1c3c3790639) (w 0x5fc1d583bf0783 0x1e403b8502877f 0x13c41bc846a87eb 0x10341ee839f099a))))))) (q (q (q (q (q (q (w 0x12c41df83f504de 0xde60bf83ab0b9a 0x173425880790781 0xf321dfc17f0756) (w 0x21c235836108f6 0x173425881ad05be 0xec430984f50756 0xf14278408782fe)) (q (w 0xadc12d81d3073e 0x1424223852105d6 0xffc0f2840507ae 0x3041b1817307f6) (w 0x13b4123838708d6 0x13d407783bf010e 0xec409183790c26 0x5fc1d585cd0962))) (q (q (w 0x21c0638492810f 0x15ec265408782fe 0x6fc228815f0a56 0x39404740c1830e) (w 0x924228807d02be 0xf7c1f1407d830e 0x78c00b847e811f 0xc6c09680f6802f)) (q (w 0x10aa07bc32d05a2 0x13b2091c14301ae 0x53c0604173883e 0x1f60a7807c8183) (w 0x13d4179832906d1 0x10941b180ed01de 0x68421881c70806 0x1f425881b90c0e)))) (q (q (q (w 0x50c1d5839f09e2 0x5cc05d80d30856 0x9fc24984fd08d6 0xa042768283088e) (w 0x5a03ec17f010e 0xeac07a818f0622 0x111c276807d09fa 0x21c13f82830502)) (q (w 0x5e12c826b02fe 0xd12010c021040d 0xd5c09982250b9e 0x1f61d8833b0b0e) (w 0x34005844d08cd 0x15a41b5836d000e 0x1e4240842e810f 0x34e0d683b100ee))) (q (q (w 0x6dc22782df010d 0xa0411285070b72 0xd0c0294087835a 0x1f4069808708de) (w 0x14e140811d002e 0x11c203ec1a90af5 0x1f406083b106b6 0x14c0c985f50326)) (q (w 0x14e18e8281023a 0x14a03ec12f0799 0x14e140811d06e6 0x141c043c5cf0655) (w 0x5c17e8459044a 0xdbc08e805309da 0xae4029c05309da 0x9fc31d84468183))))) (q (q (q (q (w 0x15c02a845b023a 0x3040298017094a 0x15e060831c802f 0x8f41b5807d06f9) (w 0x149429584970862 0x30402b8053069a 0x37a00bc0c7002e 0xec41a440538862)) (q (w 0x5e1ca801680af 0x46a03ec3d50941 0x742060c4310b7a 0x31e005800d000e) (w 0x78422e801904d1 0xaf4166841281a7 0xbcc194856481db 0xb0416984c281eb))) (q (q (w 0x4ce097811a823b 0x77c005800d0395 0xb14209417383c2 0x6fe1d084f082ff) (w 0xc2c0f483bb01ed 0xf0a07bc2c1023a 0x68e0d081a30a02 0x6fa0efc525037d)) (q (w 0x7861b58377069a 0xc2c0f08333037d 0x6fe0ef82c1023a 0x11da0f0c3b10555) (w 0xc2c1b5837d023e 0x1464160811d077a 0x14640d8811903c2 0x6fe14281be8233)))) (q (q (q (w 0x28413180250c65 0x3ec1ac811c83c3 0x284002802503c2 0x961b781be800b) (w 0x5140798005021d 0x14c19f803f0906 0x12942e684870926 0xccc25e8618800b)) (q (w 0xc8a029c34d03b2 0x3ce1a080a90282 0x3ee0d085cf044d 0x8ac05880f3038d) (w 0x105c1f3840305f2 0xd8c1fe83ff084a 0x120c23580790372 0x3ce07784f90252))) (q (q (w 0x304087c5cf0239 0x7422d80fb01e6 0x13c42e684b1035a 0xc5a079c27f00a6) (w 0x30413181350712 0x5ec1b2832d01ee 0x1407e80f309ea 0x12942a085cd035a)) (q (w 0x9fc00b826b088e 0xb8c1728285050e 0x1613f854d004a 0x96160825104c1) (w 0x252060c0ef07bd 0x23e03b80ef011e 0x1dc16f83eb0bb9 0x13c40ec848881e7)))))) (q (q (q (q (q (w 0x152c0ac83a101b6 0x18e404783e50926 0x143a047c07700a2 0x11ac047845b05ae) (w 0x32c1d881a301e6 0x3ce02882f0811f 0x17140d8846b08b6 0x23c2588519096a)) (q (w 0xc2c1be408f89ea 0xb0408e835506d6 0x6f423984ab0236 0x11ac1d885b90386) (w 0x10aa07bc0050872 0x47c0a1837d047e 0xd54201852b038e 0x6f40b5811b084a))) (q (q (w 0xdac1e681b70386 0x3dc24981df023a 0x11ac1d881a30192 0x32600284f50872) (w 0x15240c0836d0a15 0x111c064845b05ae 0x11ca047c005011e 0x3262dc83b1021e)) (q (w 0x55c04781190961 0x302047c3d5011a 0xb5c0ef40c180f2 0x5c28f80f308b6) (w 0x3de23582df08d6 0xf5407b84830191 0xdfa047c005011e 0xf8404140c98402)))) (q (q (q (w 0x2a4116801f0086 0x50c05880b304e6 0xffc0e383e70ae2 0x3bc06083630806) (w 0x15c00fc1b900f2 0x13e40d084310252 0x7422d80bf05be 0x11ac2e684b10926)) (q (w 0xd040d283228087 0x2cc054812b003e 0x105c1f382f90162 0x3bc1b183fd07fe) (w 0x13c41a481b900f2 0x10c113858f0452 0x2fc16f84f90926 0xec400e845b08d6))) (q (q (w 0x7e25285cd0962 0x322021c2a90a45 0x15e1338263067e 0x1324019833f01e1) (w 0x10c1c6825301c2 0x129407e84870862 0x47411d844a8087 0x13c285805680f3)) (q (w 0x111c32483e300ea 0x12c40dc80790086 0xdb40d484ab0b9a 0x1294218846b003e) (w 0x1294033834a8087 0x37c0a8810480af 0xcfc1bf81450956 0x1d4173804f046e))))) (q (q (q (q (w 0x111c32483e30822 0x116c05f82df00ae 0x173425881b9003a 0x14a415b822706d6) (w 0x1400f8043094a 0x161ea808f08d6 0x23c1ea846f0949 0x45c0e24005800a)) (q (w 0xe0c2c7401d822a 0x10e0b78098803f 0xbe2002c15d0009 0x6dc1b081710832) (w 0x15e07785b90ad2 0x1e629282c1010d 0x14273839309d9 0x20c28980788107))) (q (q (w 0xdec27a4005800a 0x2740024079884a 0x20e024806e800b 0x18a2043c2a10c79) (w 0x17d42a183090706 0x23e198834d0bda 0x11ca002c15d0009 0x2662b485b906da)) (q (w 0x2ce1d885cf01da 0x15a05fc36d028d 0x14269848b00ee 0xe8424e4057802e) (w 0x134c02b84ad0206 0x135202bc017000a 0xe9c28f80570056 0x13441ea84d90676)))) (q (q (q (w 0x3ca02bc005002e 0x11542e2846905be 0x163c24e81970362 0x147428f805706e6) (w 0xec41d483a704fe 0x13441ea84d90676 0x134a02bc005002e 0xcec2a8849d0742)) (q (w 0x13441ea805709b2 0x5b2060c005002e 0x5fa064c07700a2 0x32422a81ab05b2) (w 0x127413f80c10a4a 0x15441d3843d095a 0xcec1c8818b0762 0x134402b83d509b2))) (q (q (w 0x5c0598017000a 0x11ec30a4005800a 0x764154826080af 0x32615486188183) (w 0x37e19c81d9040d 0x80a070c065098d 0x1a011c20d0046 0x9d2076c23b0486)) (q (w 0xd9c2d240f1852a 0x9a4070826081e7 0x136c0bb84f281c3 0xaf429340f789de) (w 0x127400b849e81f7 0x41618682f48207 0x9040e581ef0769 0xa54005800d000e))))))))) (q (q (q (q (q (q (q (q (w 0x138400b8412821f 0x76419c8304822f 0xdc40f983148233 0x4ae002849e8253) (w 0xbb209ac3310981 0x19413241438576 0x5860338160828f 0x131a079c1f301e5)) (q (w 0x162a0b5c61903b2 0x94c1a3416d858e 0x5ee0f683b482df 0x98a0a3c1db028d) (w 0xcc42bb417f8586 0x6402581cc8303 0x62e1e884a68097 0x68e107821505b5))) (q (q (w 0x6960f781e7000d 0x9d20d4c33104f5 0x6cc12f41ab8a16 0x63428a862b003a) (w 0x63625385b70aee 0x16dc2bb833d032d 0x41413c418d831a 0x6340ba8179071e)) (q (w 0x129c2db85770762 0x16e40c0824f0522 0x416253812b094e 0x46a095c29b0c05) (w 0x174c081413b8276 0x1ba082c4a7020a 0x49c09d41758006 0x4ee0cd838106fe)))) (q (q (q (w 0x4e20bcc34f07f1 0xc9c079403b8076 0xdc0f580de81e7 0x19603285a681bf) (w 0x262004c00902e9 0x1f425240998762 0x16d40bb82dc80fb 0x7dc1078215042e)) (q (w 0x134209cc2470416 0xf441ea84db0166 0xf1c1dc84aa8167 0x47c099417586fe) (w 0x14422b411f8336 0xf4c26e4051887e 0x6061ea84b68267 0x117a0c6c2550ae9))) (q (q (w 0xbfa0d6c14f06ba 0x5c271417382e6 0xb0c00441b189b2 0x6ce128826504c2) (w 0x130a0dec3d309d9 0x21a0dfc2bb058e 0xa540bd4087858e 0x47e08f813a82f7)) (q (w 0x184a09dc1d702f1 0x156c2134179876e 0x4dc09683168387 0x8f411a412d8706) (w 0x30c0eb810e826f 0x30e183817b01e6 0x18d2079c1150b39 0xe5426d410f80ba))))) (q (q (q (q (w 0xbb20bdc2a5022b 0xb2c30741c58596 0x94415d85f883b7 0x5ec06780a483bf) (w 0x7861ca84fe814b 0xac27741e38572 0x11b2015c1e103c6 0x9bc12582df079e)) (q (w 0xffc0178571085a 0x32c1408171012e 0x3bc03b81e309de 0x11c0f085870966) (w 0x7841d382b30892 0xf2c1c185f2808f 0xfac1ed4171889a 0x79603b828105be))) (q (q (w 0xbc100810b0859 0xd440728097060a 0x11b40b8844d036e 0x3bc023836d03ca) (w 0x161c25980cb00ee 0x11240f184ef0502 0x11e0f083a70566 0x11a015c02b09ed)) (q (w 0x125408081e1066e 0xe7c279402b8056 0xedc1e5402b8056 0xa401080f8808f) (w 0xe8c31381048043 0x1892014c1e10056 0xd9409c402b831e 0x91c1c581c3004e)))) (q (q (q (w 0x5ec01f833f08fe 0x63c29c83d509de 0x9e135802b09fe 0xd740ce80f30235) (w 0x94c0a9804d0a8e 0x2840bd83f0809b 0xac27f804d09ae 0xa426d818f004e)) (q (w 0x1941c68588804f 0x8e42ab402b80f6 0x13fc0bd816d0286 0x182a026c0cf0326) (w 0xbaa032c2510576 0xa940338269043a 0xa942da407b858e 0x13bc032807b08f2))) (q (q (w 0x286097814c812f 0xdf41bf82fb06bd 0x142c00e82650142 0xa941b580d7079a) (w 0x63c02680a1847a 0x1ec23c8067030e 0x282026c4ef00ca 0x1ec23c806702d2)) (q (w 0x166a050c0af00ca 0x6b40a7808504e2 0x19c0da80a10966 0x13427780970596) (w 0x294015809e810b 0x13fc1528067019e 0xae02684ef0572 0xae015808508d9)))))) (q (q (q (q (q (w 0x3cc20084bf04e9 0x7d42bf802709ca 0x9c2728597049e 0x25c165804d0056) (w 0xa94032807b08f2 0x13fa013c06709de 0x9e01383d50392 0x53c03180590309)) (q (w 0x13605184fe8057 0x18e14c807f0625 0x136c014804d09c9 0x9c08a404d804e) (w 0xf4c0144027809a 0x13624f849d0206 0x13203fc3d10949 0xab428d84a104b2))) (q (q (w 0xcec1d383a50536 0x131c00a8564809b 0xd4408540858712 0x1fe026807e812f) (w 0x1f2007c00f0131 0x3c253407d809a 0x3e03f807d06d6 0x129400785690315)) (q (w 0xb34270400f809a 0x13942e78099057a 0x1361ea84dd07a2 0x3a03ec1870359) (w 0xa426d407f836a 0x7ac101409f89ca 0x28e1ca84548143 0x1372013c0270891)))) (q (q (q (w 0x55c0cb40a5800a 0x33e27d800e815f 0x5fa080c551001d 0x1c0e7410384a2) (w 0xa6c26741058016 0xb4c211410b854e 0xf4c04f41158582 0x4e60c8800e825f)) (q (w 0xa8424983950915 0x7640704143855a 0x1ac00740e18552 0x50e0a1854c80d7) (w 0xfbc0b4c2450aa9 0xf4424a80fb0b9e 0x123414a81430926 0x124c1e88495000a))) (q (q (w 0x5b62f881438286 0x5c61b6861b0791 0x124c00285d30919 0x50c247840b02da) (w 0x54e0a9800e8287 0x3a0b6c1c1008d 0x57c007417b8326 0x58e0b1800e82bf)) (q (w 0x3a0bfc189001d 0x594007406780ce 0x1be0ab806e82cb 0x3a02cc059001d) (w 0x1b4007405f80be 0x6160c7800e80db 0x3a0c3c187001d 0x544007414f829e))))) (q (q (q (q (w 0x38e071800e82a3 0x3a2072c0e5001d 0x164400740e982ae 0x62e1ae800e8313) (w 0x3a0c7c271001d 0xfcc00741918862 0x65e237800e8327 0x3a0cec517001d)) (q (w 0x55c18441ad8972 0x6de322800e836b 0x3a0e1c157098d 0x55c20a41c9863e) (w 0x39e073800e83c3 0x4d20f1c373001d 0x55c041413582ae 0x5860b0800e8107))) (q (q (w 0x3a0b7c16f001d 0x55c0d941e58be6 0x260ab80088367 0x212032c065001d) (w 0xac007408582ae 0x9e013800e8057 0x5aa03ec07d001d 0x1ec007416b82ae)) (q (w 0x3e2e0800e80f7 0x170a070c15701c1 0x13fa0abc24f051e 0x7b600281e787a6) (w 0xb1c15d81570019 0x73407841ef8632 0x7bc0ab800b000e 0x93c18c82bb058e)))) (q (q (q (w 0x5e00b802882af 0x116a014c08900f9 0xccc17f407d8146 0x832044c1d7069e) (w 0x1532051c33301da 0x322076c4e30a9e 0xaa425d406180c2 0xb6a064c05b0076)) (q (w 0xccc07041d7843e 0x87c11d810481c3 0x384064805b04a2 0x884117810481c3) (w 0x76419c85310412 0xec12883890552 0xee07080c900b6 0x87c0828231078d))) (q (q (w 0x944064803b035a 0x73201dc05b070a 0x3261068203006a 0x744104803f0269) (w 0x62402d81cd0992 0xaa401d814703b2 0xccc29e40e18666 0x6b60de84fe826b)) (q (w 0x38400582c1026a 0x8ec12380c1043e 0xec0a383330192 0x3860ec805b0552) (w 0xbdc1ea83d101ed 0x87c00582c104b2 0x16c0a380c90476 0xd4199803b0182))))))) (q (q (q (q (q (q (w 0xd607081d90552 0x82416d803f03c1 0xd40e6821903a2 0xccc064821f048e) (w 0x62403080c1028e 0x76402d82a90076 0x31c1a68172806b 0xdd41e3403b85b6)) (q (w 0x16e1ce84fe807f 0xfc08c8109075a 0x1861ea84a8807f 0x18640098041007e) (w 0xec12882c1056a 0x87c123824b0476 0xd40ec82090406 0x9401d403f8666))) (q (q (w 0xa2c19981d90a66 0x31e16480a48183 0xad430c804b0c01 0x4ec16d804b84a2) (w 0xfc0d181f701ea 0x732063c3d5018e 0x3d41808015001a 0x91c0ba401585e6)) (q (w 0xbbc022837e8193 0x3260648041008b 0xccc1238641006a 0x77c163801503b2) (w 0x5601f80c702ee 0xf400980850c31 0x5dc00a801383b2 0x141200ac333018e)))) (q (q (q (w 0x56c19980130106 0x141201ec015006a 0x1612024c15b0092 0x86400c830506ea) (w 0xf410681d70092 0x540ad81570182 0x6b200ac33303b2 0x540ab80c10a9a)) (q (w 0x83c09d81f68033 0x3a40838464807b 0x4c0d18233064a 0x76404081f703fe) (w 0x12600c803f0666 0x7a40df804b0075 0xfc01e83330092 0x138c0028019002a))) (q (q (w 0x32200ac019002a 0x7fc00981a30466 0x3d41ec808103ee 0xccc01a81d9002a) (w 0x560ae8019007e 0xdc044817705b5 0x1864029816b0712 0x5400180090366)) (q (w 0xe199803503b2 0xe2412980d300dd 0x764001826104d2 0x2a001c333006a) (w 0x73c04480370c5a 0x43c1c482510386 0xccc0ec826100d2 0x8ec06f40098006))))) (q (q (q (q (w 0x94c08281c3039e 0x28200ac33303b2 0x132200cc00b0476 0x4242f1803787aa) (w 0x80c2b2824b0082 0x7340e884b70412 0xd400a861900ba 0xb5416180190596)) (q (w 0x76419980030012 0x5400980a2802b 0x76400180090586 0x39c10940038666) (w 0x40c1c481050032 0xccc03581d50c32 0x260ec800302de 0x80c13082470075))) (q (q (w 0x7341088213039e 0x764001816f0666 0x90c01140098012 0xe240ce40138032) (w 0x4c004401581ce 0xccc001801503b2 0xe9c03081ac8007 0xccc001802503be)) (q (w 0x294254400383b2 0xa841ea828f0013 0x7b427640138006 0x4c14784e30542) (w 0x642001c003054e 0x5c40c84013898a 0x6941b581aa802b 0x8e02684e28033)))) (q (q (q (w 0x181c012c3a109bd 0x9201dc1a1006b 0x14426782d7036a 0x3b407e843f00aa) (w 0x74c0104025874a 0x115c0aa82890306 0x1024057841d0236 0x47c0d783a9017e)) (q (w 0x42c04a824b00e2 0xbc1eb84070852 0x3fc0ac804307ee 0x10fc15c84dd0196) (w 0x3f419d83a704fe 0xd401d83a501da 0xe8c2674021804a 0xd34047830504ba))) (q (q (w 0xe9c01080db01ba 0x33a010c33b01fa 0xe94076843f03c6 0x8601082b909ba) (w 0x262012c6250285 0xe8c080402f822a 0x840a1833d099e 0x4440a14021805e)) (q (w 0xd60718142805f 0xee02c815302c5 0x50a019c0330285 0xa840ed403d821a) (w 0x10e0bf82a2807f 0x111a004c00909d9 0x12da024c45b018a 0x1423a404b87a6)))))) (q (q (q (q (q (w 0x17a404d8278809b 0xa4c25b830f006e 0x73c0e681cb051a 0x136210804d0842) (w 0x1ba028c0050841 0x14e132826105ae 0xcf402980cf0285 0xdc2bb82910662)) (q (w 0x12dc0e7804d0876 0x11d421081cb051a 0x3c40c0403780a2 0x174c26481cd039e) (w 0x84c1088219022e 0x8201bc0370842 0xe6c00b404d800a 0xae0c3802a80a3))) (q (q (w 0x4a022c24d0089 0x6540a14013877a 0x15619e814280a7 0x50a02cc1490285) (w 0xcbc0a1405d866a 0x1a60a2814280c3 0x50a01cc0390285 0x4e40a1406f830a)) (q (w 0x20607e80f880e3 0x3a2041c0fd01d5 0x3f40a6408581fa 0x10607e8040811f) (w 0xcac04ac3d3006d 0x2861e880368137 0x84c10c84990135 0x21204dc4c90422)))) (q (q (q (w 0x21617f8303024a 0x58204dc0a10135 0x185a051c14f030e 0xdc025805300aa) (w 0x1322029c0a10992 0x103a057c0a10566 0x72c0bd80850742 0x14c05084c903a2)) (q (w 0x2bc05084c9075e 0x14e05084c90676 0x15404a855d096d 0x2161ce803680ab) (w 0x83432080450081 0x14ec12382ad00e2 0x21402981cb0676 0xdc025826b01fe))) (q (q (w 0x15423a40378992 0x11d2020c4c9006e 0x12da022c0370136 0x10402280cf0332) (w 0x10ec264803708ea 0xde050808500a6 0xc1413e81f904ed 0x10618281dd0116)) (q (w 0x11602c80690235 0x5f2025c5d309d9 0x17bc0c780f30102 0x19c0c3814f0146) (w 0x90c1a9801480a7 0xf200ac3b10cb6 0x2201ec02f052e 0x174417a40098c0a))))) (q (q (q (q (w 0x7242d8838f0336 0xcac12a85b90326 0x2341cb8197002a 0x13bc05283b10b9e) (w 0xda02ac3d507a2 0x1e003800b001a 0x264005c2cd057a 0xa2006c0550b9e)) (q (w 0x7c31140298056 0x88c14e8036803f 0x1561ca80b28057 0x3402a80030b65) (w 0x156098808e801b 0x4b202cc3270b55 0x1a61b285c70242 0x17ea040c23d000d))) (q (q (w 0x5a400340858542 0x11e02380068117 0x1a014c0290c99 0xa5416782bf0032) (w 0x2422040198c1a 0x4a412280068013 0x5e4309838300d2 0x173c07d808a811f)) (q (w 0xae031802a8117 0xd940bc8059000d 0x18e030808e80b3 0x262047c29f0c05) (w 0x136204ac5cf023a 0x13fc04cc0950746 0x22a04dc4ed07a6 0x22e02d809b052a)))) (q (q (q (w 0x236276808d03cd 0x6c2045c5d30115 0xb2c18c409b813a 0x16e04c805a813b) (w 0x35a04cc0d10389 0x22c02640a1854a 0x3b421f40a380b6 0x8601084e4814b)) (q (w 0x22c01082b90265 0xe0c31140af80b6 0x57402d40b38bda 0x2fc051812e817f) (w 0x15ac268408b8116 0x16c04580bf0676 0x16c02880ae80b7 0x17400f4051801a))) (q (q (w 0x16e1228080803f 0x7040438615000d 0x1a4309408182da 0x16602c823d00d3) (w 0x14401a805d0165 0x14403885f4810f 0x28e00684468117 0x3e02882cb001d)) (q (w 0xe601b80390079 0xf4c01ec1e309fd 0x102057c00d00a2 0x14401e40418712) (w 0x1440f18026807b 0x11ec02b80468167 0x11e028808903ca 0x14400181e309b5)))))))) (q (q (q (q (q (q (w 0x5c095802080af 0xf1a02bc0af00ae 0xf4c02b408986d6 0x5e00b802080af) (w 0x10f42af82b10759 0x1362010c0510006 0x134401080af801a 0x57a010c0570006)) (q (w 0x1440b140bf80a2 0x31602881648183 0x17a035c05100d5 0x144036405f80a2) (w 0x31e028814e80db 0x392064c05102a1 0x1442af40cb80a2 0x34e028818881a3))) (q (q (w 0x1fa06bc0510315 0x1440cb407f80a2 0x376028819c81b7 0x6da067c051019d) (w 0x1440e440df80a2 0x9e028802681c3 0x19203dc05100f5 0x1440bf406580a2)) (q (w 0x396028817a81c7 0x4a033c05100cd 0x144038401380a2 0xd6028803480e3) (w 0x10a037c05100dd 0x14401d404380a2 0x5602880148077 0xa2029c05100a5)))) (q (q (q (w 0x34276402980a2 0x66c0cf83ca80a3 0xbc02280c9017e 0x1bc01d80390066) (w 0xbe02e8035060e 0xbc1ca808b088d 0x23c276402f8042 0x2602b8009001a)) (q (w 0x71a019c0e50759 0x1f40d380bd0246 0xd8c212840307da 0xcc12b846b0372) (w 0x2940778003055e 0xbc004802b001a 0x180c22340098166 0x241ca8521072a))) (q (q (w 0x142004c02100ae 0x2402b84e901fe 0x13d419380588043 0x3401081a90012) (w 0x111407f80a28043 0x12a004c0090042 0x92010c057001a 0xe6c268402580e2)) (q (w 0x8400b800300ae 0xc268800d09da 0x8f4009402180ae 0xd4043801f0016) (w 0x3427f400b80ba 0x2e01084990016 0x34009c39b09b1 0x2c01084990006))))) (q (q (q (q (w 0x7e006803c8017 0xd44020402b8932 0xccc0b380470196 0x29c0168000805f) (w 0x24c0e380110152 0xf5c20180ad0156 0xfec1ff842507d2 0x11ac03981b906f6)) (q (w 0x12415b81a7005e 0x183427a845b09d6 0x136404880c30032 0x3424c84f90006) (w 0x84066800b0056 0x1340d840018012 0x4a004c003013e 0xccc2b580090006))) (q (q (w 0x60108001001a 0x12bc00684530961 0x6c2000c0570002 0x26006809f002e) (w 0x7a005c0e30be9 0x352008c00d037a 0xccc12385fd012e 0x40dd80290032)) (q (w 0x460068011005e 0x44000c00b0001 0x2bc1cd80088017 0x6000800b0006) (w 0xe02f806d006d 0x20a004c1eb006d 0x34278400b81ae 0x400580c08023)))) (q (q (q (w 0x4600080108017 0x4e013800d0129 0x5400380e10319 0x13fc18382f50b9e) (w 0x13fc06d800109c6 0x3427f8005001a 0x232002c0110732 0x138c00284f500c6)) (q (w 0x4600681ed001a 0x1840bc805b00d1 0x1400884ed09ea 0x6fa002c025001a) (w 0x4615082e9040a 0x7f2009c15d0025 0x56057843d01a2 0x14400a83d30025))) (q (q (w 0xe9428f854c8027 0x15411a40138026 0x34c1af81fb06fa 0xdac10b850b003a) (w 0x91c05082570c2a 0x14032807b000e 0x66033821b0002 0x85c00c832d00a5)) (q (w 0x26403d80070436 0xb84033852d00ca 0x1e00080050026 0xfc06c838d0015) (w 0x14150806b001e 0xa842a680a28017 0x1e00a8013000e 0x3e0028001019d)))))) (q (q (q (q (w 0x1c007815d03d9 0x574276400f801a 0x8a007c00d001e 0x2a4089401382ae) (w 0x9b41a080b10836 0xf9c2df82f90456 0xdec1fe83ff082e 0x4fc1d984f50642)) (q (w 0x13c427c813d0282 0x400281b900ee 0x2ec23581b90936 0x26c27f81a7010a) (w 0x560ae845b02ae 0x4dc06f80dd0011 0x2dc05c80b50a16 0xc640df861506d6))) (q (q (w 0x26042815d0542 0x1fc18c8089037d 0x7c403c401982ba 0xc03a803107c6) (w 0x540dc8019009e 0x12c4004846b01aa 0x3640058013001a 0x1c048815d010a)) (q (w 0x16002800f0542 0xdf409281270189 0x6ec0df814b06d6 0x91c02180c70632) (w 0x400d83188013 0x2c00883188017 0x3400480030062 0x21404e808101aa)))) (q (w 0x1402180070122 0x1342b14003801e 0x174c15684d1015e 0xe00180af0a9a) (w 0x3418e40058736 0x174c000c0010006 0x1c0028016800f 0x30002))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2751390 : (runProg 5 (evenMask 217) (s2751390,get4 s2751390 0) p2751390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h58 h64 h81 h100 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751390 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u100 Z1855 100),Z3579,(R (R u1 Z18 1) u5 5)⟩,⟨Z543,Z2224,Z4006,Z543⟩,⟨Z1017,(R Z2589 u122 122),Z1017,Z1017⟩,⟨(R Z1391 u123 123),(R (R u120 Z2911 120) u128 128),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1934 101),Z3868,(R u65 Z117 65)⟩,⟨Z615,(R u100 Z2260 100),Z4041,Z615⟩,⟨(R u85 Z1106 85),Z2651,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1500,(R u58 (R u57 Z2955 57) 58),Z1500,Z1500⟩⟩,⟨⟨Z188,(R u100 Z2048 100),Z3931,Z188⟩,⟨(R u32 Z783 32),Z2361,Z4087,(R u32 Z783 32)⟩,⟨(R u32 Z1193 32),(R u37 (R u21 Z2716 21) 37),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u127 Z1598 127),(R (R Z3206 u122 122) u128 128),(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨Z498,(R Z2164 u122 122),Z3963,Z498⟩,⟨Z923,Z2435,Z4128,Z923⟩,⟨(R Z1337 u122 122),Z2806,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z1758,Z3388,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z1868 100),Z3716,(R u65 Z25 65)⟩,⟨Z548,Z2236,Z4021,Z548⟩,⟨Z1029,(R (R Z2616 u49 49) u59 59),Z1029,Z1029⟩,⟨Z1424,(R u121 Z2942 121),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z130 65),Z1958,Z3908,(R u65 Z130 65)⟩,⟨Z621,(R u100 Z2264 100),Z4051,Z621⟩,⟨Z1129,(R u100 Z2676 100),Z1129,Z1129⟩,⟨Z1533,(R (R (R Z3100 u122 122) u123 123) u128 128),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z2055 100),Z3938,(R u65 Z434 65)⟩,⟨(R u32 Z793 32),Z2367,Z4098,(R u32 Z793 32)⟩,⟨(R u120 Z1221 120),(R u101 (R u85 Z2746 85) 101),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z503,(R Z2169 u122 122),Z3970,Z503⟩,⟨(R Z930 u81 81),Z2476,Z4134,(R Z930 u81 81)⟩,⟨Z1341,(R u120 Z2839 120),Z1341,Z1341⟩,⟨(R u100 Z1797 100),Z3452,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z1890 101),Z3758,(R u1 Z36 1)⟩,⟨Z565,Z2252,Z4026,Z565⟩,⟨Z1041,Z2636,Z1041,Z1041⟩,⟨Z1435,(R u58 (R u57 Z2947 57) 58),Z1435,Z1435⟩⟩,⟨⟨(R u100 Z174 100),(R u101 Z1987 101),Z3920,(R u100 Z174 100)⟩,⟨Z747,Z2268,Z4062,Z747⟩,⟨(R u85 Z1158 85),(R u120 Z2684 120),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1546,(R u127 (R u121 Z3132 121) 127),Z1546,Z1546⟩⟩,⟨⟨Z471,(R u121 Z2096 121),Z3945,Z471⟩,⟨Z816,Z2371,Z4115,Z816⟩,⟨(R u121 Z1268 121),(R u120 Z2792 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u64 (R u32 Z3277 32) 64),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z512,(R (R Z2194 u41 41) u59 59),Z3983,Z512⟩,⟨Z968,(R Z2487 u128 128),Z4145,Z968⟩,⟨(R (R Z1366 u28 28) u59 59),(R u127 Z2849 127),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u100 Z1801 100),Z3524,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1898 101),Z3792,(R u65 Z69 65)⟩,⟨(R Z591 u28 28),Z2256,Z4036,(R Z591 u28 28)⟩,⟨(R u85 Z1066 85),(R Z2644 u123 123),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1445 u96 96),(R u58 (R u57 Z2951 57) 58),(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨Z181,(R u100 Z2042 100),Z3926,Z181⟩,⟨Z758,Z2342,Z4083,Z758⟩,⟨(R u85 Z1168 85),(R u100 Z2689 100),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u32 Z1559 32),(R u127 (R u121 Z3144 121) 127),(R u32 Z1559 32),(R u32 Z1559 32)⟩⟩,⟨⟨Z488,Z2117,Z3952,Z488⟩,⟨(R u21 (R u1 Z842 1) 21),Z2375,Z4121,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1309 u25 25) u28 28),Z2796,(R (R Z1309 u25 25) u28 28),(R (R Z1309 u25 25) u28 28)⟩,⟨(R u100 Z1752 100),Z3328,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨Z531,(R Z2220 u123 123),Z3997,Z531⟩,⟨(R Z985 u81 81),(R Z2564 u49 49),Z4156,(R Z985 u81 81)⟩,⟨Z1373,(R (R u120 Z2907 120) u128 128),Z1373,Z1373⟩,⟨(R u100 Z1846 100),Z3572,(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u100 Z1865 100),Z3614,(R u65 Z19 65)⟩,⟨Z545,Z2227,Z4011,Z545⟩,⟨Z1020,(R Z2591 u122 122),Z1020,Z1020⟩,⟨(R Z1393 u123 123),(R u121 Z2939 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1936 101),Z3875,(R u65 Z118 65)⟩,⟨Z616,Z2261,Z4042,Z616⟩,⟨(R u85 Z1107 85),Z2656,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u32 Z1512 32),(R u58 (R u57 Z2956 57) 58),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R Z323 u5 5),(R u120 (R u100 Z2049 100) 120),Z3932,(R Z323 u5 5)⟩,⟨(R u32 Z785 32),Z2362,Z4088,(R u32 Z785 32)⟩,⟨(R u32 Z1199 32),(R u101 (R u85 Z2736 85) 101),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u127 Z1599 127),(R (R Z3207 u122 122) u128 128),(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨Z499,(R Z2166 u122 122),Z3964,Z499⟩,⟨Z924,(R u64 Z2441 64),Z4130,Z924⟩,⟨(R Z1338 u122 122),(R (R Z2830 u56 56) u63 63),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z1763,Z3432,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u100 Z1869 100),Z3722,(R u65 Z27 65)⟩,⟨Z551,Z2239,Z4023,Z551⟩,⟨Z1030,(R (R Z2618 u49 49) u59 59),Z1030,Z1030⟩,⟨Z1429,(R u121 Z2943 121),Z1429,Z1429⟩⟩,⟨⟨Z141,(R u37 Z1970 37),Z3915,Z141⟩,⟨Z694,Z2265,Z4052,Z694⟩,⟨(R u21 Z1145 21),(R u120 Z2678 120),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨Z1536,(R (R (R Z3101 u122 122) u123 123) u128 128),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z440 65),(R u120 (R u100 Z2056 100) 120),Z3940,(R u65 Z440 65)⟩,⟨(R u32 Z796 32),Z2368,Z4099,(R u32 Z796 32)⟩,⟨(R u120 Z1224 120),Z2753,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z504,Z2170,Z3978,Z504⟩,⟨(R Z932 u81 81),(R (R Z2482 u111 111) u128 128),Z4136,(R Z932 u81 81)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R u127 (R u120 Z2840 120) 127),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u100 Z1798 100),Z3465,(R u100 Z1798 100),(R u100 Z1798 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1894 101),Z3763,(R u65 Z63 65)⟩,⟨(R Z586 u28 28),Z2253,Z4031,(R Z586 u28 28)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2639,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1436,(R u58 (R u57 Z2948 57) 58),Z1436,Z1436⟩⟩,⟨⟨Z175,(R u101 Z1996 101),Z3922,Z175⟩,⟨Z749,(R u100 Z2269 100),Z4063,Z749⟩,⟨(R u85 Z1159 85),(R u120 (R u100 Z2685 100) 120),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R Z1547 u96 96),(R u121 Z3137 121),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z472,(R u121 Z2100 121),Z3947,Z472⟩,⟨Z821,Z2372,Z4116,Z821⟩,⟨(R u121 Z1271 121),(R u120 Z2793 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1712,(R u64 (R u32 Z3280 32) 64),Z1712,Z1712⟩⟩,⟨⟨Z518,(R Z2195 u59 59),Z3985,Z518⟩,⟨Z969,(R u121 Z2516 121),Z4146,Z969⟩,⟨(R (R Z1367 u25 25) u59 59),(R u120 Z2886 120),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z1808,Z3525,Z1808,Z1808⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 (R Z1904 u69 69) 101),Z3820,(R u65 Z70 65)⟩,⟨Z594,(R u100 Z2257 100),Z4037,Z594⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2645 u123 123),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u85 Z1475 85),(R u58 (R u57 Z2952 57) 58),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u120 (R u100 Z2043 100) 120),Z3927,(R u100 Z182 100)⟩,⟨Z777,Z2356,Z4084,Z777⟩,⟨(R u85 Z1170 85),(R u120 (R u100 Z2690 100) 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u127 Z1592 127),Z3158,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z489,(R Z2139 u41 41),Z3958,Z489⟩,⟨Z883,Z2379,Z4122,Z883⟩,⟨Z1325,Z2797,Z1325,Z1325⟩,⟨(R u100 Z1753 100),Z3337,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨Z539,(R (R Z2221 u111 111) u123 123),Z3999,Z539⟩,⟨(R Z988 u81 81),Z2579,Z4157,(R Z988 u81 81)⟩,⟨Z1384,(R u120 Z2908 120),Z1384,Z1384⟩,⟨(R u100 Z1847 100),Z3574,(R u100 Z1847 100),(R u100 Z1847 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z1866 100),Z3708,(R u65 Z21 65)⟩,⟨Z546,Z2229,Z4013,Z546⟩,⟨Z1026,(R Z2593 u122 122),Z1026,Z1026⟩,⟨Z1422,(R u121 Z2940 121),Z1422,Z1422⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1937 101),Z3881,(R u65 Z128 65)⟩,⟨Z617,Z2262,Z4047,Z617⟩,⟨(R u85 Z1109 85),Z2662,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u32 Z1514 32),Z3052,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z396,(R u120 Z2051 120),Z3933,Z396⟩,⟨(R u32 Z789 32),Z2365,Z4090,(R u32 Z789 32)⟩,⟨(R u120 Z1215 120),(R u101 (R u85 Z2742 85) 101),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z1600 u96 96),(R (R Z3210 u122 122) u128 128),(R Z1600 u96 96),(R Z1600 u96 96)⟩⟩,⟨⟨Z500,(R Z2167 u122 122),Z3965,Z500⟩,⟨Z927,(R u64 Z2454 64),Z4131,Z927⟩,⟨(R Z1339 u122 122),(R u127 (R u120 Z2837 120) 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1765,Z3433,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1870 100),Z3724,(R u65 Z32 65)⟩,⟨Z556,Z2250,Z4024,Z556⟩,⟨Z1039,Z2623,Z1039,Z1039⟩,⟨Z1430,(R u121 Z2944 121),Z1430,Z1430⟩⟩,⟨⟨Z149,(R u37 Z1971 37),Z3916,Z149⟩,⟨Z697,(R u100 Z2266 100),Z4054,Z697⟩,⟨(R u85 Z1156 85),(R u120 (R u100 Z2679 100) 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1544,(R (R Z3102 u122 122) u123 123),Z1544,Z1544⟩⟩,⟨⟨Z455,(R u120 Z2057 120),Z3941,Z455⟩,⟨Z805,Z2369,Z4100,Z805⟩,⟨(R Z1229 u96 96),(R u120 Z2790 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z505,Z2175,Z3979,Z505⟩,⟨Z936,(R (R Z2484 u111 111) u128 128),Z4138,Z936⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u127 (R u120 Z2841 120) 127),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u100 Z1799 100),Z3508,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1895 101),Z3776,(R u65 Z64 65)⟩,⟨(R Z588 u28 28),(R u100 Z2254 100),Z4032,(R Z588 u28 28)⟩,⟨(R u85 Z1060 85),(R Z2641 u123 123),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1440,(R u58 (R u57 Z2949 57) 58),Z1440,Z1440⟩⟩,⟨⟨(R u100 Z176 100),(R Z2009 u111 111),Z3923,(R u100 Z176 100)⟩,⟨Z753,(R u101 Z2310 101),Z4081,Z753⟩,⟨(R u85 Z1166 85),(R u120 Z2686 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R Z1550 u96 96),(R u121 Z3138 121),(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨Z475,(R u121 Z2102 121),Z3950,Z475⟩,⟨(R Z824 u96 96),Z2373,Z4117,(R Z824 u96 96)⟩,⟨(R u121 Z1274 121),(R u120 Z2794 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z1749 100),(R u64 (R u32 Z3283 32) 64),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨Z519,(R (R Z2217 u111 111) u123 123),Z3990,Z519⟩,⟨Z970,(R Z2537 u81 81),Z4151,Z970⟩,⟨Z1368,(R u120 Z2888 120),Z1368,Z1368⟩,⟨Z1809,Z3564,Z1809,Z1809⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1932 101),Z3825,(R u65 Z71 65)⟩,⟨Z597,(R u100 Z2258 100),Z4039,Z597⟩,⟨(R u85 Z1103 85),Z2647,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u85 Z1481 85),(R u58 (R u57 Z2953 57) 58),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z2045 120),Z3929,(R u100 Z183 100)⟩,⟨(R u32 Z780 32),Z2358,Z4085,(R u32 Z780 32)⟩,⟨Z1182,(R u120 Z2691 120),Z1182,Z1182⟩,⟨(R u127 Z1595 127),Z3204,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨Z492,Z2154,Z3959,Z492⟩,⟨Z898,Z2380,Z4124,Z898⟩,⟨Z1331,Z2798,Z1331,Z1331⟩,⟨(R u100 Z1754 100),Z3339,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨Z541,(R (R Z2222 u111 111) u123 123),Z4001,Z541⟩,⟨Z989,Z2586,Z4159,Z989⟩,⟨(R Z1389 u123 123),(R (R u120 Z2909 120) u128 128),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u100 Z1849 100),Z3577,(R u100 Z1849 100),(R u100 Z1849 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u100 Z1867 100),Z3713,(R u65 Z23 65)⟩,⟨Z547,Z2230,Z4017,Z547⟩,⟨Z1027,Z2594,Z1027,Z1027⟩,⟨Z1423,(R u121 Z2941 121),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1939 101),Z3898,(R u65 Z129 65)⟩,⟨Z619,(R u100 Z2263 100),Z4048,Z619⟩,⟨(R u85 Z1111 85),(R u120 Z2674 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u32 Z1516 32),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z404,(R u120 (R u100 Z2054 100) 120),Z3937,Z404⟩,⟨Z790,Z2366,Z4097,Z790⟩,⟨(R u120 Z1218 120),(R u101 (R u85 Z2745 85) 101),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u32 (R Z1627 u28 28) 32),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩⟩,⟨⟨Z501,(R Z2168 u122 122),Z3968,Z501⟩,⟨Z929,Z2457,Z4133,Z929⟩,⟨(R Z1340 u122 122),(R u120 Z2838 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u100 Z1796 100),Z3437,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u101 Z1889 101),Z3756,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z564,(R u100 Z2251 100),Z4025,Z564⟩,⟨Z1040,Z2630,Z1040,Z1040⟩,⟨Z1434,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1434,Z1434⟩⟩,⟨⟨Z158,(R u101 Z1985 101),Z3919,Z158⟩,⟨Z724,(R u100 Z2267 100),Z4056,Z724⟩,⟨(R u85 Z1157 85),(R u120 Z2680 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1545,(R (R Z3104 u122 122) u128 128),Z1545,Z1545⟩⟩,⟨⟨Z459,(R u121 Z2093 121),Z3944,Z459⟩,⟨Z810,Z2370,Z4114,Z810⟩,⟨(R u121 Z1265 121),(R u120 Z2791 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z506,(R (R Z2193 u41 41) u59 59),Z3981,Z506⟩,⟨Z945,(R (R Z2486 u111 111) u128 128),Z4139,Z945⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u120 Z2842 120),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u100 Z1800 100),Z3519,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1896 101),Z3789,(R u65 Z65 65)⟩,⟨(R Z590 u28 28),Z2255,Z4034,(R Z590 u28 28)⟩,⟨(R u85 Z1062 85),(R Z2642 u123 123),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1441 u96 96),(R u58 (R u57 Z2950 57) 58),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u100 Z177 100),Z2011,Z3924,(R u100 Z177 100)⟩,⟨Z756,Z2329,Z4082,Z756⟩,⟨(R u85 Z1167 85),(R u100 Z2687 100),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1553,(R u127 (R u121 Z3143 121) 127),Z1553,Z1553⟩⟩,⟨⟨Z478,(R u121 Z2106 121),Z3951,Z478⟩,⟨(R u21 (R u1 Z836 1) 21),Z2374,Z4119,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1288,(R u120 Z2795 120),Z1288,Z1288⟩,⟨(R u100 Z1750 100),Z3325,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨Z522,(R (R Z2219 u111 111) u123 123),Z3995,Z522⟩,⟨(R Z983 u81 81),Z2541,Z4152,(R Z983 u81 81)⟩,⟨Z1372,(R (R u120 Z2906 120) u128 128),Z1372,Z1372⟩,⟨Z1817,Z3569,Z1817,Z1817⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u101 Z1933 101),Z3830,(R u1 Z101 1)⟩,⟨Z614,Z2259,Z4040,Z614⟩,⟨(R u85 Z1104 85),Z2649,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u85 Z1482 85),(R u58 (R u57 Z2954 57) 58),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u120 Z2047 120),Z3930,(R u100 Z187 100)⟩,⟨Z781,Z2359,Z4086,Z781⟩,⟨(R u32 Z1187 32),(R u120 (R u100 Z2692 100) 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u127 Z1597 127),(R (R Z3205 u122 122) u128 128),(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨Z495,Z2161,Z3961,Z495⟩,⟨Z920,Z2389,Z4125,Z920⟩,⟨(R Z1336 u122 122),Z2804,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1755,Z3341,Z1755,Z1755⟩⟩,⟨⟨Z542,Z2223,Z4003,Z542⟩,⟨(R Z1011 u28 28),(R Z2588 u122 122),Z4165,(R Z1011 u28 28)⟩,⟨(R Z1390 u123 123),(R (R u120 Z2910 120) u128 128),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u100 Z1851 100),Z3578,(R u100 Z1851 100),(R u100 Z1851 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2751390 ok2751390)
