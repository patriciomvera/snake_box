import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2614020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064508) (lf 57349) (lf 57349)) (lf 16040452239) (lf 7449747535) (lf 16980484301)) (node (node (lf 9346855575561) (lf 139654889193596) (lf 9346855575561) (lf 9346855575561)) (lf 1107986675349635222) (lf 9003002017000365523092) (lf 17114800375)) (node (lf 51129505521685) (lf 9298010295745849426076) (lf 68725718491165) (lf 141304359002361)) (node (lf 15503581351) (lf 12027736546106405347334) (lf 9445746397715736690848) (lf 3326269))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 11879702673) (lf 53331750412361) (lf 140203773452463)) (node (lf 3422724115) (lf 8254906427) (lf 9076798001593970114710) (lf 9187586568371679461560)) (node (lf 4228079639) (lf 17114325179) (lf 139103053717709) (lf 17249018049)) (node (lf 101716168319113) (lf 40136939708425) (lf 61029808365639) (lf 3260747))) (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 123709085556881) (lf 1007699)) (node (lf 46731190509573) (lf 68723570860085) (lf 6376104027) (lf 16846119099)) (node (lf 106113677893777) (lf 106115557105825) (lf 8523620447) (lf 3244303)) (node (lf 3288703013) (lf 7969930299079227113608) (lf 66527500755017) (lf 3211625))) (node (node (node (lf 110510650499205) (lf 138552693194836) (lf 110510650499205) (lf 110510650499205)) (lf 101716973625493) (lf 14430134419) (lf 2056403)) (node (lf 5838659591) (lf 139101174472891) (lf 1810525) (lf 9445872513899808129212)) (node (lf 12148121765) (lf 14295834821) (lf 1144037465621479638) (lf 3227943)) (node (lf 3288719399) (lf 7315529805) (lf 16712016073) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 26941189333009) (lf 7449862223) (lf 1957999)) (node (lf 2951623176328392572936) (lf 12416622761) (lf 51682885648406) (lf 17114783975)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 123709890978005) (lf 17249067257)) (node (lf 26940786663461) (lf 127008023060679) (lf 1892579) (lf 3178821))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 53331750363153) (lf 17248936173)) (node (lf 12013707411) (lf 12685107379) (lf 123709622509769) (lf 8523849851)) (node (lf 423372451980984334) (lf 35738356260913) (lf 8265136760400524181660) (lf 3187075)) (node (lf 8560118005452542083208) (lf 468414498119122952) (lf 495453140528414758) (lf 3211601))) (node (node (node (lf 11208417415) (lf 139650862661696) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 14027399313) (lf 679987)) (node (lf 10182981046450943836164) (lf 68723839311925) (lf 8255168603) (lf 68726792364093)) (node (lf 105563922071696) (lf 9445602264933595545776) (lf 69825364418639) (lf 3244315)) (node (lf 7315365933) (lf 8560262142083443753096) (lf 1621353597059530792) (lf 3211631))) (node (node (node (lf 900812293645844612) (lf 136353804124246) (lf 900812293645844612) (lf 900812293645844612)) (lf 9002857885867424759956) (lf 51132995510293) (lf 1728691)) (node (lf 1269787) (lf 106115557138605) (lf 68725718605909) (lf 69827176546398)) (node (lf 1368103) (lf 117111747289221) (lf 53332690051153) (lf 3195179)) (node (lf 4228243495) (lf 7315628109) (lf 16712016041) (lf 126453501706256)))) (node (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 35737416605713) (lf 14966989007) (lf 1648386740299874350)) (node (lf 114910844559501) (lf 16711622825) (lf 122610110881991) (lf 2023655)) (node (lf 8117414157133615890572) (lf 8523341883) (lf 121510733455517) (lf 141304358772929)) (node (lf 468400752277372964) (lf 127008023044231) (lf 1099008067021586596) (lf 3342661))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 12953460905) (lf 123709085573321) (lf 17248919761)) (node (lf 14161207443) (lf 12550824091) (lf 136904298930389) (lf 8523833403)) (node (lf 6509830173) (lf 292768064666468384) (lf 53332690034775) (lf 3260675)) (node (lf 483373) (lf 119310502125765) (lf 127008828350631) (lf 3244381))) (node (node (node (lf 40134925950983) (lf 126457259802696) (lf 40134925950983) (lf 40134925950983)) (lf 33538661720085) (lf 6107603027) (lf 2007267)) (node (lf 99516339626117) (lf 33538661785629) (lf 14832853203) (lf 563017030879117372)) (node (lf 29139809902597) (lf 9445602263833815416992) (lf 123710025195735) (lf 3178789)) (node (lf 15906250925) (lf 181425459019852) (lf 15638257833) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 136354475212896) (lf 112710479126669) (lf 112710479126669)) (lf 12416606375) (lf 50583239688212) (lf 16712114389)) (node (lf 120407060603027) (lf 139101174472877) (lf 68725987057749) (lf 141304358887615)) (node (lf 1324083581899038726) (lf 1630279) (lf 53332622934048) (lf 3326251)) (node (lf 4058562945784431820814) (lf 15906513101) (lf 200119438647372) (lf 1474612)))) (node (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 106114751783081) (lf 16040845519) (lf 17114718415)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 8191327264458147414166) (lf 141303956054201)) (node (lf 4228128791) (lf 140200686117051) (lf 123709890928797) (lf 17249050849)) (node (lf 97318121824421) (lf 1035945575865442438) (lf 1099008067021340836) (lf 3342663))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 14027448465) (lf 1153052362329948336)) (node (lf 29139004465171) (lf 35738222026805) (lf 1117015867454570708) (lf 16980599003)) (node (lf 35736342732817) (lf 35738289045536) (lf 69825498701911) (lf 3178761)) (node (lf 1532077) (lf 128106595147913) (lf 9076843046387410583718) (lf 3162467))) (node (node (node (lf 9740205138888510980100) (lf 117661971955796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 270245118056103956) (lf 14430150867) (lf 2023651)) (node (lf 810733704834072708) (lf 95507501207548606221221916) (lf 16846151899) (lf 139104127525053)) (node (lf 11611218085) (lf 1459208065542299652) (lf 140202833862863) (lf 3309861)) (node (lf 15906349229) (lf 14631420108) (lf 128108608430249) (lf 3309947))) (node (node (node (lf 3154255887) (lf 138553901154406) (lf 3154255887) (lf 3154255887)) (lf 16577405095) (lf 9003002018649834406084) (lf 16980549813)) (node (lf 33537319477275) (lf 139100905971869) (lf 68725987057693) (lf 9445881521099733975230)) (node (lf 11342766215) (lf 47833655336967) (lf 9445746397716005191888) (lf 3309875)) (node (lf 12819226791) (lf 8707854109071898083468) (lf 1941677) (lf 1753174))))) (node (node (node (node (node (lf 155653) (lf 2080894) (lf 155653) (lf 155653)) (lf 8781505959783715618958) (lf 6375989319) (lf 16980484269)) (node (lf 26939175854089) (lf 1107989974287171734) (lf 9003002018649834291348) (lf 16712130791)) (node (lf 51129237020685) (lf 9298023808193998979228) (lf 105180088500219139439820828) (lf 17249067261)) (node (lf 15503515783) (lf 118211393167559) (lf 9445746396616225063072) (lf 3244351))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 53331750412305) (lf 131407143362735)) (node (lf 3422740499) (lf 8254873627) (lf 123709622509781) (lf 9445854497302006923448)) (node (lf 4228046863) (lf 17114325167) (lf 121510330736797) (lf 141303956119745)) (node (lf 6789194545579406164104) (lf 57729796874311) (lf 56631493189671) (lf 3293515))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 12148170899) (lf 14027432081) (lf 1007667)) (node (lf 46732801187861) (lf 68723570860061) (lf 8255152219) (lf 1144052860663316666)) (node (lf 123705863938193) (lf 106115288670369) (lf 69825364451415) (lf 3293455)) (node (lf 4094042157) (lf 8560226109437932765320) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 110512261111941) (lf 139652204838996) (lf 110512261111941) (lf 110512261111941)) (lf 103915996881045) (lf 14698569875) (lf 2056371)) (node (lf 14429642899) (lf 103916399665309) (lf 53332555817045) (lf 9335178535360133824700)) (node (lf 11611185285) (lf 117111478853765) (lf 1144037465621446862) (lf 3309863)) (node (lf 4228259887) (lf 6241755205) (lf 16712016041) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 35737416622097) (lf 7449731087) (lf 69826438291535)) (node (lf 2951695233922430500872) (lf 16711622837) (lf 47834259308566) (lf 17114783959)) (node (lf 8117288054694580748428) (lf 4362592303) (lf 139103322218715) (lf 141304358969569)) (node (lf 22542605918217) (lf 118210990497927) (lf 15906709701) (lf 3227973))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 12953460909) (lf 12396644407632502292552) (lf 16040960209)) (node (lf 14161191059) (lf 12685107355) (lf 136904298930391) (lf 8389615707)) (node (lf 1318945) (lf 35738356260897) (lf 9298167940976811278492) (lf 3195139)) (node (lf 8560118009301034123400) (lf 468418346611163144) (lf 468430992672604198) (lf 3293521))) (node (node (node (lf 13355901063) (lf 116561655005256) (lf 13355901063) (lf 13355901063)) (lf 33538661834789) (lf 15101206673) (lf 67076786634802)) (node (lf 99516339626131) (lf 35738221912093) (lf 8255135771) (lf 68727664902236)) (node (lf 123156108116112) (lf 9445602264933595545760) (lf 6376054863) (lf 3326235)) (node (lf 3984766962290204639244) (lf 647245) (lf 1908967) (lf 3285391))) (node (node (node (lf 9887797121271134789636) (lf 138552827412566) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 9002839869819446395028) (lf 50583239802948) (lf 9224480056518695862450)) (node (lf 3959660571) (lf 106115557138589) (lf 51133398294557) (lf 69827176546366)) (node (lf 25841275035655) (lf 13758931077) (lf 53332690051105) (lf 3244331)) (node (lf 3154436111) (lf 6241755149) (lf 15638012073) (lf 139647641436176)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 35737416572945) (lf 16040730831) (lf 17114718439)) (node (lf 6493974569610265067656) (lf 106115288703145) (lf 119311441649815) (lf 2023639)) (node (lf 2214813719) (lf 8523341871) (lf 139103053766813) (lf 17249050873)) (node (lf 468396903785332744) (lf 963883583378350214) (lf 1062977070576468132) (lf 3162439))) (node (node (node (lf 4764852231) (lf 126455917625396) (lf 4764852231) (lf 4764852231)) (lf 11879653521) (lf 14027448521) (lf 1153052362330144976)) (node (lf 14161240211) (lf 16845856923) (lf 136903762026697) (lf 8255135803)) (node (lf 4362346513) (lf 35738289143856) (lf 69825498701915) (lf 3293443)) (node (lf 483375) (lf 110514274869385) (lf 131407143297191) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 136352864600136) (lf 40134925950981) (lf 40134925950981)) (lf 32988906012708) (lf 5704933395) (lf 2007251)) (node (lf 117108525670533) (lf 68723570810925) (lf 16846135515) (lf 68726725247036)) (node (lf 1315075283132653572) (lf 1613893) (lf 140202833862875) (lf 3195173)) (node (lf 12684992677) (lf 1695949) (lf 16712016103) (lf 3187075))) (node (node (node (lf 112710479093893) (lf 138553498501216) (lf 112710479093893) (lf 112710479093893)) (lf 12819308711) (lf 121510599237843) (lf 16712114357)) (node (lf 120409073885339) (lf 139101174472861) (lf 53332555767837) (lf 140203773386943)) (node (lf 1324114368627269638) (lf 47834058006599) (lf 53332622835744) (lf 3178801)) (node (lf 11879702695) (lf 14832738501) (lf 200118431744044) (lf 1572928)))) (node (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 11879702697) (lf 16040714383) (lf 17114718383)) (node (lf 7674638256168252833928) (lf 4094124059) (lf 9076798002144061571222) (lf 9445854497302812360920)) (node (lf 6375612439) (lf 12953575599) (lf 139103322218701) (lf 17249050817)) (node (lf 101716168335525) (lf 1646665) (lf 1892455) (lf 3162443))) (node (node (node (lf 9597689991) (lf 109964048269376) (lf 9597689991) (lf 9597689991)) (lf 3557187603) (lf 123709085556937) (lf 1153052362061512880)) (node (lf 46731190509587) (lf 35738222026781) (lf 1117012018962530504) (lf 16980598971)) (node (lf 53330676293661) (lf 35738154827808) (lf 6510338135) (lf 3211529)) (node (lf 1532079) (lf 119311039013061) (lf 9076870068535266164902) (lf 3228003))) (node (node (node (lf 92918464454791) (lf 123159530176596) (lf 92918464454791) (lf 92918464454791)) (lf 32988905898004) (lf 14698586323) (lf 2023635)) (node (lf 954848892909928580) (lf 95509714830349899919622172) (lf 14698569883) (lf 9445872513900345131228)) (node (lf 99517145063557) (lf 1459212463857246212) (lf 140202699612375) (lf 3326245)) (node (lf 15906218125) (lf 1679437) (lf 2040041) (lf 3342715))) (node (node (node (lf 9961593105863934074886) (lf 139653412798566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 855785096216887446) (lf 8117540287063797563540) (lf 2007253)) (node (lf 33537051025429) (lf 139100905906333) (lf 68725718556749) (lf 9445881521099197104318)) (node (lf 15503532199) (lf 56629748359175) (lf 8302034753247350751392) (lf 3178813)) (node (lf 11745419407) (lf 1695823) (lf 16980484301) (lf 1835104))))) (node (node (node (node (node (lf 155655) (lf 92369446043676) (lf 155655) (lf 155655)) (lf 1450033) (lf 7449731143) (lf 15906480301)) (node (lf 18143082815497) (lf 1107989973884518550) (lf 1761367) (lf 16712130775)) (node (lf 51131384569877) (lf 1564735) (lf 105181121531399715726917660) (lf 141304359002337)) (node (lf 1035923583082487942) (lf 127007486189767) (lf 1859683) (lf 3277119))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 53331750395977) (lf 140203773255855)) (node (lf 3025491222364862709779) (lf 4501284810151336230938) (lf 119311441764553) (lf 9445854496202495295672)) (node (lf 6375858199) (lf 1144019871287689390) (lf 139103053717661) (lf 17248821441)) (node (lf 8560118009301034123428) (lf 44535120437257) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 1532083) (lf 15101206729) (lf 811091)) (node (lf 46732801122309) (lf 35738221977645) (lf 6241869851) (lf 2072701)) (node (lf 123708011454621) (lf 141300197695665) (lf 6376087639) (lf 3178773)) (node (lf 7315267629) (lf 8560262138234951729288) (lf 57731273269289) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 123159664394326) (lf 110512261177481) (lf 110512261177481)) (lf 6936804533563976614036) (lf 981902380739747986) (lf 1859795)) (node (lf 14429642887) (lf 139100906021045) (lf 68725987057755) (lf 9445872510601273245884)) (node (lf 12148056197) (lf 13490495621) (lf 1144036915530088654) (lf 3326247)) (node (lf 3288719375) (lf 7315497029) (lf 15638012073) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 4058707078566841466894) (lf 69826438291503)) (node (lf 2951695242168969052172) (lf 12953526441) (lf 51682885550102) (lf 2089207)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 123709890977949) (lf 17249067233)) (node (lf 26940786647049) (lf 127007083520135) (lf 15906414757) (lf 3260741))) (node (node (node (lf 1543577607) (lf 105565196386356) (lf 1543577607) (lf 1543577607)) (lf 11879686289) (lf 12396576851988690042896) (lf 17248936113)) (node (lf 10403111059) (lf 16845873339) (lf 136903762043081) (lf 8389615675)) (node (lf 2214830097) (lf 35738356162593) (lf 9298154428528259072156) (lf 3227907)) (node (lf 8560118009301034107016) (lf 468418346611146760) (lf 495453140528185382) (lf 3342673))) (node (node (node (lf 13356032135) (lf 117661166649416) (lf 13356032135) (lf 13356032135)) (lf 33538661834773) (lf 1728595) (lf 2023669)) (node (lf 117108525670547) (lf 68723839311917) (lf 4501428942933745877018) (lf 68727664902204)) (node (lf 1351717) (lf 9445602264933595480224) (lf 8523604055) (lf 3244321)) (node (lf 11879686309) (lf 745549) (lf 16712016103) (lf 3309935))) (node (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 9002857884217955877012) (lf 50583239802900) (lf 16980582645)) (node (lf 6107389979) (lf 139101174472885) (lf 68725718605853) (lf 69827176415294)) (node (lf 56628003282983) (lf 14295801989) (lf 53332622934096) (lf 3260715)) (node (lf 7449468967) (lf 14027432133) (lf 1941613) (lf 1277980)))) (node (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 11215841098488869093392) (lf 14966972615) (lf 16040911055)) (node (lf 7674566190327676371080) (lf 136902151184553) (lf 135804653068487) (lf 2039929)) (node (lf 4228128795) (lf 11732696719620923932718) (lf 123709890928845) (lf 141304224751841)) (node (lf 468400752277372936) (lf 1035941177416278150) (lf 1099005867595432100) (lf 3211591))) (node (node (node (lf 2617434119) (lf 136351522422836) (lf 2617434119) (lf 2617434119)) (lf 12953460881) (lf 15101206735) (lf 1153052362330144944)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 136904298930377) (lf 13946306041455445753914)) (node (lf 6509830161) (lf 35738289143840) (lf 6510338139) (lf 3326211)) (node (lf 163831125229612) (lf 114912455614601) (lf 9076870068535266394310) (lf 3342685))) (node (node (node (lf 40134926016521) (lf 138551887888456) (lf 40134926016521) (lf 40134926016521)) (lf 32988906012692) (lf 6107619411) (lf 2007219)) (node (lf 117110136348821) (lf 68723570810909) (lf 14832853147) (lf 139105067049149)) (node (lf 1315079681447600132) (lf 46734412161093) (lf 123710025162959) (lf 3227941)) (node (lf 11611185293) (lf 1794253) (lf 15638257865) (lf 3219847))) (node (node (node (lf 112711552966797) (lf 139653010145376) (lf 112711552966797) (lf 112711552966797)) (lf 12819308695) (lf 119311307530389) (lf 2072821)) (node (lf 119859250946194) (lf 103915996946589) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 11745435815) (lf 56630151028807) (lf 53332488618016) (lf 3211569)) (node (lf 12819243183) (lf 15906480325) (lf 2072813) (lf 1638472)))) (node (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (lf 106114751783057) (lf 8781650092566125265038) (lf 16040714415)) (node (lf 1204243) (lf 8254890043) (lf 9076770979996205891734) (lf 9445854497302812360888)) (node (lf 6375858209) (lf 17114341567) (lf 123709890863261) (lf 141304224555201)) (node (lf 101716168335497) (lf 44535120453701) (lf 61029942616135) (lf 3195211))) (node (node (node (lf 10134560903) (lf 116561118134336) (lf 10134560903) (lf 10134560903)) (lf 1378133375302656018) (lf 14027432137) (lf 1153051262549885104)) (node (lf 46732801122323) (lf 68723839311931) (lf 1117015867454570696) (lf 17114816731)) (node (lf 53330676293649) (lf 106115691421873) (lf 69825498701903) (lf 3326217)) (node (lf 12483674284) (lf 119310502109321) (lf 9076870067985174806694) (lf 3309923))) (node (node (node (lf 110512261111943) (lf 126458065109076) (lf 110512261111943) (lf 110512261111943)) (lf 103916265447589) (lf 14295916691) (lf 2023603)) (node (lf 1237015) (lf 106115557187765) (lf 16846119067) (lf 9445872513900345131196)) (node (lf 12148088997) (lf 117111747322053) (lf 140202699579599) (lf 3162407)) (node (lf 8707709976289488437388) (lf 5436448837) (lf 1908937) (lf 1179664))) (node (node (node (lf 113811198713999) (lf 138555109113976) (lf 113811198713999) (lf 113811198713999)) (lf 1107989974287270054) (lf 9003002018649834406036) (lf 2007221)) (node (lf 51129237069845) (lf 7084401006900703232156) (lf 51132995575837) (lf 9445881518900173848766)) (node (lf 127004935774343) (lf 56630687948871) (lf 9445746397716005191840) (lf 3244349)) (node (lf 16040452263) (lf 5436465223) (lf 16980484269) (lf 1884262))))) (node (node (node (node (node (lf 141838207991812) (lf 98966515908636) (lf 141838207991812) (lf 141838207991812)) (lf 35737416622121) (lf 5302181903) (lf 139104127393965)) (node (lf 26940249612297) (lf 12953526453) (lf 51682885648454) (lf 2040055)) (node (lf 103914654638229) (lf 4362592315) (lf 105181121517887267174711324) (lf 141304359002305)) (node (lf 1384489) (lf 113812943986823) (lf 23757373539) (lf 3350935))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 11879686313) (lf 53331750395921) (lf 1144045712428351662)) (node (lf 10134659219) (lf 12819341499) (lf 136903762043093) (lf 2056315)) (node (lf 279240770828025870) (lf 1581121) (lf 139103053652125) (lf 3162371)) (node (lf 8560081976655523119240) (lf 468418346611163204) (lf 495453140528414790) (lf 3178833))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 1466515) (lf 123709085524113) (lf 811059)) (node (lf 10182836931262867980292) (lf 35738221977629) (lf 6376087635) (lf 68727731888189)) (node (lf 123708011454609) (lf 7121298999747529801888) (lf 8523604059) (lf 3277077)) (node (lf 7315234853) (lf 8560262142083443769480) (lf 66527500509225) (lf 3342701))) (node (node (node (lf 756683911430455428) (lf 126458199326806) (lf 756683911430455428) (lf 756683911430455428)) (lf 9002857885867424759972) (lf 1744981) (lf 1859763)) (node (lf 117657878806662) (lf 139100906021021) (lf 53332555816989) (lf 2089087)) (node (lf 810742502202318980) (lf 14295867589) (lf 1843297) (lf 3162411)) (node (lf 7449485359) (lf 5167947789) (lf 16712016073) (lf 123154966773776)))) (node (node (node (node (lf 9798992004) (lf 117658213859356) (lf 9798992004) (lf 9798992004)) (lf 26941055115281) (lf 14027448519) (lf 1648378493358686254)) (node (lf 2951695242168969035784) (lf 16711688377) (lf 119311441748167) (lf 16577781975)) (node (lf 8117414157133615939724) (lf 8523358271) (lf 139103053766869) (lf 17249067201)) (node (lf 216195324652584968) (lf 127008023109831) (lf 1099008067021586628) (lf 3293509))) (node (node (node (lf 2617319431) (lf 109963242962996) (lf 2617319431) (lf 2617319431)) (lf 106114751733905) (lf 12396644407632502292496) (lf 17248919785)) (node (lf 12013723795) (lf 16845889723) (lf 123709622493385) (lf 8523833435)) (node (lf 4362346525) (lf 35738221944865) (lf 1826911) (lf 3252619)) (node (lf 385069) (lf 114912455614661) (lf 128108608413863) (lf 3178845))) (node (node (node (lf 22541129293831) (lf 123158724870216) (lf 22541129293831) (lf 22541129293831)) (lf 29140480991253) (lf 5839167571) (lf 2056437)) (node (lf 117110136283283) (lf 68723839311901) (lf 14967087323) (lf 68727664771132)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 8523604047) (lf 3326241)) (node (lf 12685025453) (lf 745551) (lf 15638257865) (lf 3342703))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424645268) (lf 46734747664404) (lf 2040053)) (node (lf 10404369013426366930962) (lf 106115557073053) (lf 53332555767885) (lf 69826371108926)) (node (lf 56627600613383) (lf 954875284611965060) (lf 436900847076114464) (lf 3309867)) (node (lf 7449600047) (lf 14832771277) (lf 68726792233005) (lf 1376296)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 11215908654132681342992) (lf 16040714439) (lf 16040911023)) (node (lf 7674638256168252850316) (lf 1116998273120764072) (lf 9076798002144061571270) (lf 141303956283577)) (node (lf 2214780943) (lf 12953575611) (lf 139103322218709) (lf 141304224751809)) (node (lf 468400752277356552) (lf 1035945575462789254) (lf 1099008066618687652) (lf 3227975))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 123709085573265) (lf 1071986469257216176)) (node (lf 1220629) (lf 1548349) (lf 1008925627905638600) (lf 17114833147)) (node (lf 6510092321) (lf 292768064666468384) (lf 53332690001999) (lf 3350935)) (node (lf 1433773) (lf 119310502125705) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 9740061023700435124228) (lf 139651399532616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 29140413874196) (lf 5839151123) (lf 2056439)) (node (lf 117110136283269) (lf 68723570745373) (lf 14967070931) (lf 141304224653533)) (node (lf 99517413531813) (lf 46734143692805) (lf 140202833862871) (lf 3260709)) (node (lf 15906218149) (lf 1794255) (lf 15638257833) (lf 3277179))) (node (node (node (lf 918828891648401540) (lf 136354877866086) (lf 918828891648401540) (lf 918828891648401540)) (lf 12416508055) (lf 121510599237829) (lf 16980549845)) (node (lf 1286173) (lf 139100905971885) (lf 53332555702301) (lf 9445881521099734106302)) (node (lf 127005338443943) (lf 56630687899719) (lf 123710025179345) (lf 3244337)) (node (lf 16040468655) (lf 15906611405) (lf 1941709) (lf 1736788)))) (node (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 12953460911) (lf 1712209) (lf 140203773452495)) (node (lf 1543675923) (lf 4228341811) (lf 9076798002144061472918) (lf 9445854497302812229816)) (node (lf 1812127759) (lf 140200686117039) (lf 139103322218653) (lf 17249018081)) (node (lf 101716705222821) (lf 57729259987013) (lf 57731273252903) (lf 3244363))) (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 1482931) (lf 15101206733) (lf 1007715)) (node (lf 29139004465157) (lf 33539064504349) (lf 1794139) (lf 17114816699)) (node (lf 10625756967207516209168) (lf 106115691323553) (lf 6510338127) (lf 3244301)) (node (lf 1417261) (lf 8560262142083443769540) (lf 1908841) (lf 3342691))) (node (node (node (lf 92918464454789) (lf 136353669906516) (lf 92918464454789) (lf 92918464454789)) (lf 103916265447573) (lf 14698602707) (lf 2056419)) (node (lf 5838659603) (lf 106115557187741) (lf 9224371956933029675162) (lf 9445872513900345000124)) (node (lf 11342749829) (lf 13758963909) (lf 1008928926708973774) (lf 3211559)) (node (lf 1433647) (lf 6241787981) (lf 1908905) (lf 85771570872336))) (node (node (node (lf 113261375774854) (lf 139654620758136) (lf 113261375774854) (lf 113261375774854)) (lf 1107989974287270038) (lf 9002984002601856041108) (lf 16443416757)) (node (lf 33537319477269) (lf 9298023808194401697948) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 11745419399) (lf 56630687883271) (lf 9445746397716005126304) (lf 3277117)) (node (lf 16040583343) (lf 6376005711) (lf 15906480301) (lf 2031736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121a441c377090d 0xa0a442c37d0a6e 0x9ba13dc27b0cba 0x9fa132c2650caa) (w 0x56c132426f847e 0x1aa4376428381a2 0x22262278488910f 0x222e365864108d5)) (q (w 0xc6618c831f0379 0x1b82446c6410dd9 0x125a370c6e50c9e 0xa12372c68b0aba) (w 0x6f419186f703fa 0x223e37082e705f6 0x164e2c986510b31 0x166632e86670b6d))) (q (q (w 0x1bd2448c15d04d9 0x1b6a449c65b0cc2 0x225633b86b90bea 0x42c08882ab01e9) (w 0x225e32484888557 0x9c44cc0cd001d 0x11ea44dc47908fa 0x1b6a23dc4830ca6)) (q (w 0x227633b84838d6e 0x1b3a44fc44f08d9 0x196c24f48a18d52 0x15541c184998932) (w 0x35c1b1847e893f 0x19b438084829147 0x22962fa88368907 0x1fda453c6570db5)))) (q (q (q (w 0x22a63ff87f50966 0x1ffc3fa84b50ff5 0x1adc38386de9157 0x1a9432686a2915b) (w 0x1a962fa889c8d47 0x22be41e88471092 0x208441586a51051 0x20863ea879c8d4b)) (q (w 0x22b2458c6b70dbd 0x1a6a459c2ed0cf2 0x19c434d48b58cda 0x1adc17b86de916f) (w 0xa343f948b98e0a 0x1a7a45ec7ef1177 0x190437448bf8cda 0x11e2461c4871183))) (q (q (w 0x1adc36e48c586ba 0x232638288b0918f 0x9a2465c5e70d45 0x88c0de465d8cba) (w 0x233e1ae847a919b 0x217a468c5f50dc1 0x1e8a469c66d0cee 0x6d41e8876f0f6e)) (q (w 0x235e30d81bc91ab 0xa0246cc6850d3d 0x33c00748db82f2 0x101c20588c291bb) (w 0x230e1c5800e8817 0x1b7a46fc15704c9 0x1cdc3b848e185da 0x116423e4771836a))))) (q (q (q (q (w 0x2396346827e91c7 0x239e17c86790dbd 0x11f2474c6bb0379 0xf62475c5250cee) (w 0x1b82476c5110a46 0x23c629388ef8bf6 0xd7429180cd08f5 0x23d629c857291e7)) (q (w 0x16ea47bc247001d 0xbe413448f98d22 0x23f60ba827a91f7 0x11ba47fc3210379) (w 0x1abc3764901889e 0x24162fa86329207 0x18d2483c51b0af1 0x144c1ec49098bea))) (q (q (w 0x2436324846e9217 0x1a7a3b7c76f0369 0x5f40d5490f8d02 0x147c47349118bb2) (w 0x245620b86269227 0x1a441c688f70501 0x195436d48f782f6 0x137a447c88f122f)) (q (w 0x18f2078c46301e2 0xa0248cc5fd044e 0x19e447d491b8d26 0x8c40d548fb847e) (w 0xb54367491d8bd6 0x23b444d491f89f2 0x248e06b88dc9243 0x11ea492c4f90d9d)))) (q (q (q (w 0x3c291835d01a6 0x248422d845d07b2 0x24a629188ce924f 0x1b3a495c36108fd) (w 0xa2c3f8492d89c2 0x107c2fb8636925f 0x24ce35386ce9263 0x1fb4335893589f2)) (q (w 0x200449082c904e2 0x1a5e497869708b2 0x1a82490c36708f1 0xd842ca49378cde) (w 0x19aa49dc14d1273 0x2dc12d493d8d82 0x10f41e4493f88fe 0x24e24a1c35d1283))) (q (q (w 0x12cc3388943003a 0x12cc14586a09287 0x117449f49458ce2 0xb1c49d8943001e) (w 0x1341ae828f0fe6 0x1fc433884b30d42 0x24ee324825486bb 0x1a9c35c891f1001)) (q (w 0x250e138866a927f 0xd741ec845b127e 0x249c3f689450fe2 0x1a0c1c284b30d42) (w 0x19c42d885af009a 0x249e338894286bb 0x200c49fc539090d 0x113413989458dfe)))))) (q (q (q (q (q (w 0x19c43508371124e 0x1fcc38b8800924f 0x1a6a38bc2c705aa 0x121a4a3c6710e26) (w 0x249440049498a76 0x105449386a7128e 0x1c5c02684850726 0x3a38bc6710d36)) (q (w 0x11f424d8027014e 0x116426984d908f2 0xe3c22c83d91286 0x16cc02687170ff2) (w 0x19c4350835d0b62 0x1c5e3f885af0d06 0x1fcc34b85211241 0x19c434d86a1051e))) (q (q (w 0xf4c1c9845907a6 0xd742d8804d0e2e 0x15c234bc5af0d06 0xb243674717826e) (w 0x200414787f31243 0x1a9c44d84e10a4a 0x19c4350804d0cc2 0x1fb43f885af0d06)) (q (w 0x20843e446978d2e 0x226e307882187a2 0x1fe41c984151289 0x9c4335844d08b2) (w 0x2496026837104e6 0x2492493c14d0321 0x1a0c35085b10b66 0x19c41ae86970b5e)))) (q (q (q (w 0x16bc34186a10516 0xc3c19c46978ce2 0x8144a1c137124b 0x9cc37e49458c76) (w 0x251634189451006 0x1fca4a3c6b70de9 0x1a644a2894b851e 0x251602a87dc8d33)) (q (w 0x1dac4a6c7d10e59 0xd4c2c7494f800e 0xb9417b81bc92a3 0x14e4187888692a7) (w 0x1c4a6879e92ab 0x25543fc494d87a2 0x255e2f686cc92ab 0x1c4c3f989551001))) (q (q (w 0x105434c869d0e42 0x1a5c2538393081e 0x1a0c02685b306ba 0x200a4aac6710b5e) (w 0x1a6434e89550e12 0x129c1c9840f082a 0x1a0c338835d0d2e 0xd762d985af009a)) (q (w 0x163a34bc44f127d 0x1c404a46998c02 0xb9c17d81bc92ab 0x242e293890a92b3) (w 0x2d239ac7370e69 0x32c00740b58486 0x8fc134824381a2 0xb3c3f8892f0fda))))) (q (q (q (q (w 0x19aa39bc2b70592 0x1cdc367495b848a 0xd743fb84f1009a 0x200c35487210fe6) (w 0x1cde38988010e12 0x11aa4aec1370671 0x19bc39b495192a2 0x1ca43c483588e6f)) (q (w 0x25861e8879b12bf 0x1b2a4b1c2450379 0x30c23649658d52 0x6f24b4c4f312cf) (w 0x1ae435d83d90c0e 0x242c4ac86e10dbe 0x113c1b8893e8c0f 0x1a724b5c35d0fee))) (q (q (w 0x1cdc2d78683125e 0x200430387ec92db 0x1b2a303c2c9058e 0xf6435c880109e2) (w 0x18ec31a83f10bda 0x81419d496f8d4e 0xd743fb85b312de 0x60414787f30c0e)) (q (w 0x9c4335838f12da 0x1cdc34d848f0d3a 0x25ac3fc85af0d06 0xa3c3f981370b62) (w 0x1cdc2d786830d3a 0xc5c1a542719006 0x9c63378270891f 0xb2413989330ded)))) (q (q (q (w 0x13c4147892f0fe6 0x16cc1ae87f704e2 0x1cdc2d786830d3a 0x9cc37b435d8cde) (w 0x181e33686b70d3a 0x9c4303835d1001 0x16cc2d786830e6e 0x103c2ff83d884e3)) (q (w 0x18ca1aec63b0c6a 0x1a72303c63b03a2 0x193c34d47378cde 0x24ce37e86f70922) (w 0x25ae33884a70d35 0xcea4b6c6bf0379 0x107c2ba496f8592 0x16442f686ca92e3))) (q (q (w 0x1cbc396800692e7 0x1cbe337858e8e5b 0x164a4bac64908d9 0xd224bbc5ed029a) (w 0x95a4bcc1f903e6 0x7cc1a6497592ea 0x15042b8497b83f2 0x25fe15b86ce92fb)) (q (w 0x1f3a49ec45f1279 0xf9436549818ee2 0x1ca43e185f29307 0x9fa4c2c3d10f36) (w 0x99a4c3c18112c6 0x5dc0de4267847e 0x253e4a781b482ef 0x6d24c4c16104cd))))))) (q (q (q (q (q (q (w 0x1904365476b8ed6 0x1e7c1e8498b88da 0x263616e81bc8f3f 0xb8e17a82e30379) (w 0x1904367498f9012 0x22024c9c46b1323 0x16424cac7090e26 0x243412b49978bea)) (q (w 0x266e0e982689333 0x99a4cec06f03b9 0xa2c137499f8516 0x268e30185909343) (w 0x1a724d2c35308dd 0x190c37649a78e26 0x1ca439380069353 0x1c4af87268e53))) (q (q (w 0x257e27985708e4f 0x12324d5c31d0ded 0x13c42b849ad81ba 0x26c62978570935f) (w 0xad24d9c35308d5 0x1adc37b49b5848a 0x26e6147883e936f 0x7bc30783091301)) (q (w 0x18ea4c0c6e90dda 0xc3c19a49bb881e 0x26fe29d886c937b 0x16524e0c165001d) (w 0xb244ab49c386da 0x271629d857292af 0x271e12a86430d9d 0x247a4e4c649127d)))) (q (q (q (w 0xdb423d49cb8d52 0x273e1b083c8939b 0x221a4e8c36108f1 0x14e441549d38a82) (w 0x13cc44f49d59046 0x30c12a49d78186 0x276e098857093b3 0x19aa4eec4590935)) (q (w 0x1c5a158c2b30562 0x14ec4d742b38a76 0xba44c649df826e 0x27860b2826a931b) (w 0xbfe17f81b90605 0xe4c1d886050e5d 0x25b420a869b07b2 0x1bdc37e864f0d7a))) (q (q (w 0x1a0c0c082731266 0x16cc2d885af009a 0xc0e2d786830e6e 0x200a1d8c14d04b5) (w 0x1c7c43a43038606 0xc0c384830304e2 0x16be22c847e8607 0x15342d8c30f0dd9)) (q (w 0x24ce27f889e8e6f 0xfc631d83f10c69 0x278e33884a70d41 0x279625a85e10d41) (w 0x279e24586450b4d 0x11b246cc4ab11b1 0x12c434f49e989fe 0x6e419249eb8ce2))))) (q (q (q (q (w 0xc6c0de49ed836e 0x2407349ef862e 0x155424b49f18016 0x38c230849c93e7) (w 0x155c37c49f58d26 0x6f24fbc693063a 0xa024fcc2df05de 0x23524fdc04b009a)) (q (w 0x16aa4fec60b0c1a 0x16242db49ff8c8a 0x280e10f834e9403 0xd3c1a8831b13f1) (w 0x6f44fc848e940b 0x123e502822b043e 0x281e21a85550b01 0x28262a8850d0af9))) (q (q (w 0x16f630483710b79 0x282e34185cd126d 0xc5c18d822b0379 0x9f2506c34b06a2) (w 0xddc2464a0f8302 0x284e2ee863a9423 0x284a50ac4ff1141 0xc5c0de4a17888a)) (q (w 0x1a3418e827c9433 0x277625189dc9437 0x27da50ec6090b69 0x170c42849f78e22) (w 0x17b42cb4a1f8b8e 0x288e2fa86dc9443 0x9aa512c54d110d 0x1a513c6510cce)))) (q (q (q (w 0x1a3c2dc47358e6a 0x2632514c5890b96 0x19344d54a2b843e 0x60c14049ab8c9e) (w 0xd3c18d898c945b 0x19f44f04a2f86a2 0x28c61bb85ac93c3 0x18f2519c2a70649)) (q (w 0xc8c47f4a358bba 0x28de0fe827c91ff 0x8fc13781f90501 0x195c35d81bd03f3) (w 0x283e3488a0e9473 0x28ca51dc69104dd 0x9aa519c26f03f2 0xab4335499b9336))) (q (q (w 0x28fe1678a14947b 0x9ba520c30504f9 0x8c0884a4391fe 0x291e3548736948b) (w 0x28ce11f8a3304d1 0x9ba521c68d1485 0x1bda524c31d0d1a 0x1140494a4b92da)) (q (w 0x176c34e4093807e 0x293e024827c949b 0x163a528c51708f9 0x6f2529c5f706be) (w 0x287252ac2f105c2 0x30c4f44a1d86e2 0x6dc0dd830094af 0x296633186f68377)))))) (q (q (q (q (q (w 0x1baa52dc5890b69 0x12d44654a5d8d52 0x1be430d896c9197 0x28ac5064a5f8dfa) (w 0x8ac1a84a2b945e 0x197c2cb4a2f85d2 0x1bf2531c6db14c3 0x127a37dc6fb0cae)) (q (w 0x19cc4cf449f8952 0x267e34389a08dfb 0x278a4b5c68512d5 0xa1c52449a18d0a) (w 0x22e633c88b893c7 0x24e2488c05d1221 0x19d44d149398cf6 0x270e33d89c29347))) (q (q (w 0x261a524c67514c5 0x152420549878d22 0x223e35b888e8817 0x1a399c733000d) (w 0x1cc4003472b8e56 0x1cc63b381b4800f 0x6d23b3c7690369 0x1de411e41b58eda)) (q (w 0x1da63cd83d0847b 0xf423b6c79d07a1 0x1e8c1e847798f42 0xf463d283d08f37) (w 0x161a3cec7bb0b0d 0x1ef42c347a18f7e 0x161e3dc85868f47 0x1ad23d2c7d70d69)))) (q (q (q (w 0x1f6435a47b98fb6 0x1d763e9875c8d6b 0x1cc23c9c7d30f25 0x1f4c3b447318fa6) (w 0x161e3e985868ed3 0x1caa3a9c7d50ea5 0x1f543b3472b8faa 0x1db63ea876c8ecf)) (q (w 0x1d823aac7d10ea9 0x1f443c547618fa2 0x1e5e3e887968f17 0x1d5a3cec7d10f39) (w 0x1f2c3c647578f96 0x1e3e580068f1b 0x1de20dac7cb0369 0x1edc3a147798f96))) (q (q (w 0x1e3e3db878e8e87 0x1cca3d5c7b70f55 0x1edc3cd47338f6e 0x1d6e3c3875a8f37) (w 0x1d923a5c7870e95 0x1e1c39e47658f0e 0x1e063c387808e7b 0x9ea3a7c7870e9d)) (q (w 0x1a344474787930e 0xb1c16488168f6f 0x8ec11c894e8f77 0x11142ee89ce8f7b) (w 0x11141b283c88f7f 0x1a442dc47cb8bba 0xbf23e9c17b0fa3 0x1b6c31e86bb044e))))) (q (q (q (q (w 0x177c33a85f50dc2 0x17dc21f86328fab 0x1f662ac83d88faf 0x76436f47db8aa6) (w 0x261e47f88e4911f 0x20ca4e7c2c71379 0x18d2531c82f06ee 0xde43964a658c26)) (q (w 0x115e244848d08ae 0x299e2a585450f35 0x15e2534c15b04d5 0x5ec2db4a6b886a) (w 0x1a342ef85890c26 0x29be29286e094db 0xd2c10e82291431 0xc6c1a7421d86a2))) (q (q (w 0x286604982808453 0x29c622984511299 0x23a2486c90d04a9 0x74637086df03a2) (w 0x23a60b6816f129d 0x642539c6b70df1 0xd1a53ac14d02d2 0x14cc4814a77860a)) (q (w 0x29e629a85709207 0x15c253dc4e308d5 0x29fe2718a7d8a66 0x99a540c68b14e5) (w 0x156c1ec4a83850e 0x2a1e35d86de950b 0x1b9253ec4e714f9 0x14844624a898706)))) (q (q (q (w 0x1b4030809a9517 0x2a3e3838a72951b 0x9fa548c4e108d9 0xc443764a93850e) (w 0x2a5e2788574952b 0x1b3a16cc77b05b1 0x2a6e1618a998d5a 0x228a54ec68b0dfd)) (q (w 0x79c37548a38cfe 0x79c3774a9f83c6 0x1c1c4634aa183c6 0x2a9611f826c9547) (w 0x2a9e10b87310ee5 0x10b4554c7690f4d 0x8fc14382689557 0x1164252849a955b))) (q (q (w 0x2ac63818946955f 0x297a540c7031501 0xa1c18e834905d2 0x38c0074ab38e1e) (w 0x1b4a55bc0e5156b 0xaf454c4ab98386 0x2af601b85aa9577 0x2afe17682eb102d)) (q (w 0x2b0633c82ed1559 0x18ea55ec0351579 0x3bc0944ac38c26 0x2b1e210879e958b) (w 0xa1c33c82ed04cd 0x9b433186de9593 0xc2435886ec9597 0x1c0c38d8848959b)))))))) (q (q (q (q (q (q (q (w 0x211c3878880959f 0x19e45654acf959e 0x2b4630986fa9597 0x184c2ea83890b69) (w 0x2b5622c848095a7 0x14f42b984010dd1 0x2b66184833495af 0x3a549c23f1525)) (q (w 0xc1c19a4adb8052 0x7945624add857a 0x2b7e00a8192958b 0x1bfa55cc1c51571) (w 0x1a4c5494ae18c26 0x2b96387834c95c7 0x2b9e22c80d50901 0xce2574c3050dd9))) (q (q (w 0x1ac43754aeb8616 0x2bbe30c894695db 0x19e417b85fd118d 0x2bce38188b095e3) (w 0x2bd606e81690509 0x222e1ee83e11115 0x253a57bc7cf0c1d 0xaf456c4af9859a)) (q (w 0x81c106876e95b3 0x185c0c085b695f7 0x2bfe3818af095fb 0xc74559822b14bd) (w 0x1bfa559c70f0d1a 0x23fc37c4b018cbe 0x1adc3818af11607 0x2c1656688d495e3)))) (q (q (q (w 0x1b8a583c45108d5 0xc6452f4b098d76 0xc645254b0b8e1e 0x292e387822b043e) (w 0x19fc17580d51559 0x175430983f0961b 0x2c3e38786131496 0xf62588c61507b1)) (q (w 0x1b72589c433087a 0x10045554b158d76 0x11fc1a983a8962f 0x14f4299879a9633) (w 0x29ee2288a7a8a67 0x1bfa58dc4e10ae1 0x109c2ba4b1d882e 0x2c7e27c8570884f))) (q (q (w 0x2c86115821f0379 0xf62591c3710941 0x88404b4b258706 0x2ca622c88a2964f) (w 0x2cae1e3801f077d 0x1262596c0cf08fd 0x3a1c5c38b01ca 0x1aa43744b2f88c2)) (q (w 0x2cce03881109663 0x227259ac61b0ded 0x1a6a59bc5fb0a42 0x25fa59cc6810e12) (w 0x82c575497f8d4e 0xd643c787c495d7 0x72400b8b3b8be6 0xff42d34b3d88da))))) (q (q (q (q (w 0x14fc2b94b3f8802 0x2d0e0ba827c9683 0x2b4a5a2c55b092d 0x18242d44ad38d16) (w 0x1b3c353863f0dfe 0x16d418185b6968f 0x1b32181c6810dce 0x2b407a4b498592)) (q (w 0x2d3621485729697 0x257a5a7c5f50dc5 0x10c42c04b518276 0x22fe38a88be96a7) (w 0xe62487c70b121d 0x19c423f4b55882a 0x2d6634689b696af 0x121a5adc7190db5))) (q (q (w 0x2c841144b5d8a5e 0x2d7e50682e114aa 0x292a516c6911459 0x164a525c6890c26) (w 0x17dc31e4b618bda 0x2d9638389b696c7 0xe525afc71b16bd 0xd2a5b3c49b082a)) (q (w 0x209a5b4ca2f0632 0x26a5b5c81f0b82 0x19642ca4b6d80de 0x14ec2b64b6f8c9a) (w 0x2dce177834696e3 0x16424ffc9ff1105 0x12025bac5f902c2 0x19a4371858d8b1a)))) (q (q (q (w 0x16da5bbc2690cc6 0x2712138c5b504e2 0x16242c84b79826e 0x2df63848a4c96f7) (w 0x2dfe2e685890e5d 0x28da5c0cadb0901 0x35c4f04a3783fe 0x2e1622c849c9707)) (q (w 0x2e1e259836108f5 0x8fc3438a4f133d 0x293e3898a4c933f 0x9c25c4c0490309) (w 0x2e2e34185cd0b12 0x12da205c40b0819 0x103634e86a30ce2 0x19bc2fa88a7149d))) (q (q (w 0x2e3622c8478914f 0x2e3e2f084ad0d41 0x25b25c8c66d149d 0x23fc37d86f9146e) (w 0x274625789d09727 0x612471c4a311c5 0x2e5e13d8b9583e6 0x18f25ccc5170dc1)) (q (w 0xadc4bc4b9b888a 0x2e7e05b899a973b 0x15c24c4c2f51311 0xcea5d0c4e50a62) (w 0x16025d1c2cd1572 0x11b25d2c4a9088a 0x19aa263c4c1098e 0x2ea63378ba78b12)))))) (q (q (q (q (q (w 0x2eae23c802708f9 0x2d425d6c5e10d35 0x14ec4ed4b518a72 0x11142548578975f) (w 0x34c1b1847a9763 0x2ed6225857e9767 0xe142da4bb78e32 0x2eee344861f1773)) (q (w 0x2ef634486130de9 0x1b6a039c0730555 0x1adc5dfc5f50cea 0x18642ac86fa9783) (w 0x2f1629d85709787 0x1b825e3c1d702cd 0xa4c1324bc985e6 0xbc436e4bcb82ba))) (q (q (w 0x2f3630186750d6e 0x2942489c6b71225 0x179c59c4bcf8cee 0x2f4e341869a97a3) (w 0x2df25eac2130671 0x19bc59c4b7d8cde 0x2f662e9869a97af 0x12c24d4bdb8d06)) (q (w 0x23c41b74bdd892e 0x12ac38f869a97bf 0x19bc5ec4be18d0a 0x9742c84bd98d06) (w 0x24ae33d892a97c7 0x116425286771515 0x2f9621983c89517 0x18f25f3c43b0af5)))) (q (q (q (w 0x7dc3194be98462 0x2fb622e847c97d7 0x18e258ac5f51629 0x11744954bef83ea) (w 0x238638e88e097e3 0x137a511c6751445 0x3a26fc5530d7a 0xd841df4bf397ba)) (q (w 0x2fde33086da97eb 0x26a5d4c6831751 0xbe44684bf980e2 0x1adc17c8a2297f7) (w 0x2ffe219863a97fb 0xe0c21985dd17e9 0x300630e863497eb 0x125a601c13b0669))) (q (q (w 0x4dc19a4c05872a 0x2e361b08b8c980f 0x163a604c45f0935 0x2f1c2c74c0b8cca) (w 0x194e32986650b2a 0x121a606c4450791 0x1c644684c0f8a9a 0x304e34982849823)) (q (w 0x1adc2fa87030db5 0x2ba413d4c158cea 0x269e33689a6982f 0x306628b867708f1) (w 0x306e28b87051139 0x273a60ec17b0501 0x19bc4f249cf825e 0x307e1f6863693cb))))) (q (q (q (q (w 0x308611f867d04d5 0x59a577c55915dd 0x1eac3b14c2383aa 0x5746104c25885e) (w 0x16245694c278512 0x126c1c88b2e95a7 0x42a24cc68f0932 0x2332597c51d00e2)) (q (w 0x86c31a48cd8432 0x30a637089590c2e 0x122a615c69104f9 0x1041cc4c2d889e) (w 0x30be1df83c9082e 0xf42618c6890b69 0x256a619c3e90982 0x1a242dd495b8d22))) (q (q (w 0x12c445b45bb8c26 0x30d60148166916f 0x197c2c8872f03a6 0x1c4c2fa88d10db6) (w 0x16ac0f68170986f 0x16243e941718b4e 0xbcc38d86e09873 0x6f44ac8b089877)) (q (w 0x2f406287349613 0x30fe2788992987b 0x6f25acc8ff16b1 0x1b7c36d81d9054e) (w 0x1ef63de82549883 0x2d125c6c67b1719 0x1b3a5a2c68b08be 0x4d42b94c4385a6)))) (q (q (q (w 0x18142cb4c458852 0x30e62e88c38988f 0xe02462c5151189 0x14e44444c4987fa) (w 0xc3c44684889897 0x19cc5274c4d8a9a 0xce2527c28b0d0e 0x2e7c2364c4f840a)) (q (w 0x19fc06b8a68973f 0x236e07288da94d3 0xb3c628c12f0669 0x2ca62528b2898a7) (w 0x26f262ac15d1591 0x2b40734c57856e 0x6045004c5982f2 0x316e1c48a289403))) (q (q (w 0x276a482c7191209 0x15044ed4c5d89e6 0x2306460848898bf 0x268a630c5e30d39) (w 0x12944954c6382c2 0x1a244db4c6588b2 0xf941d34c678c26 0x182429786fa98d3)) (q (w 0x31b61fa836e98d7 0x1a76340870b0d39 0x31be35485390dd1 0x1b32638c4f1113d) (w 0xe742b64c738be6 0x26c609589b098eb 0x28bc4c683191405 0x105c1c94a0396d2))))))) (q (q (q (q (q (q (w 0x19ec2404a2f8b6e 0x28bc3e94b6986c2 0x2ffe30c8bfe945f 0x6b2572c14115c9) (w 0xd846174c7782be 0xc0e309830298f3 0x293263dc24504f9 0xa443504a4d8cde)) (q (w 0x13844d94c7d8d0e 0x31fe38c8bbe9367 0x11ac2708675169d 0x32063818a22969f) (w 0xb6c1ac878d0efd 0x1a1c1488c608eff 0x320e28f86de98c3 0x1202642c47716fd))) (q (q (w 0x149436f4c878cc2 0x322e30d8a549913 0x192a646c5390ae1 0x12bc2c14c8f8d5e) (w 0x190449f4c91888a 0x280256bcad707fa 0x174c1814a018d22 0x174e2ed869a8607)) (q (w 0x31f2649c5db12d5 0xa41b74c7d8bd2 0x17ec21f863c992b 0x19dc2518a50992f) (w 0xbcc4784a5188b2 0x50c2238a8c9933 0x267e145899e951b 0x319a5e6c7071799)))) (q (q (q (w 0x12945c64c678e06 0x326638d8c98971b 0x2b9a3dfc4af0f7d 0x1a0c1384ae78cfe) (w 0x262633e898884e3 0x2c524e8c67b13a1 0x1c4c4534b158cea 0x238633c88e0914f)) (q (w 0x2ff246dc69311b5 0x50c5974bfd8e06 0x2fd62528bf4965f 0x2baa44ac50f1129) (w 0x2b3c4574aeb8266 0x28ae1438a2a915f 0x2c3a578c68d15e1 0x1c3c5014b0f8d12))) (q (q (w 0x30de3378c369407 0x2b825c9c68d1725 0x175c6144ae18d12 0x15841eb85629853) (w 0x158e3408b7c8ac3 0x222a5bec5db186d 0x13bc1e8488b89f6 0x147c5fd4c3789c6)) (q (w 0x2b2c330858c97f7 0xbe429286df0dc2 0x287c5b5458d81aa 0x25164a287f49597) (w 0x2ed25b5c705128d 0x2a4436d4bb58e1a 0x17a62f489a69523 0x325264dc3f50dc1))))) (q (q (q (q (w 0x327e2c88c9d87e6 0x15f42bf84450975 0x328e1bb85a69943 0x32962fe82f70dc1) (w 0x12bc28c81450b05 0xa92653c725088a 0x3b635980ed0246 0x11aa654c3770915)) (q (w 0x11aa655c3d109d2 0x2be2656c4fb1306 0x11b423586cf002e 0x1ca43a280c695f3) (w 0x32c60e08154995f 0x1f7a4dfc541137d 0x12823efc131026a 0x15fa659c68b0aae))) (q (q (w 0x15fa65ac43f0a3a 0x224265bc4310ab2 0x150c3744891847e 0x1e641c04cb98d5e) (w 0x194433284809977 0x15cc1ef85708ca3 0x1a1438988b4997b 0x32fe21088d4916b)) (q (w 0x33063ff84a70ff1 0x1eca661c71318c1 0xc3c6034cc58ef2 0x17862f088b4998f) (w 0x2352664c37b0b55 0x4a2665caab0422 0x33043fb4ccd80f6 0x17442db4cc18d2a)))) (q (q (q (w 0x18da667c58902f6 0x1ce2668c1d7039a 0x1ccc3ac4cd38e52 0x1d245624cd582a6) (w 0x2b16399872d0ede 0x1bba661c66d1985 0x14e43774cd78a92 0x18ca3d2c64b0f4a)) (q (w 0x2c7a66cc5fb087a 0x10641ec4cdb8276 0x1c1c5b28a73099e 0x19e455188b307ee) (w 0x5041a643f785da 0xfde34683f69167 0xfdc66ecbcd0631 0x337e2ef863487ef))) (q (q (w 0x118434980e30935 0x338e2fa863c99c3 0x1b8c4004ce5888a 0x326a673c4e109e2) (w 0x1ae42944c9b87e6 0x2d92674c6dd0dc2 0x19545104c8b9916 0x18c0074a218cce)) (q (w 0x24462ec89110356 0x44248bc663122d 0x140a0edc1db03b2 0x3352281c7690f5e) (w 0x33561298255002a 0x121a675c1630b25 0x1e82676c54906e6 0x33be1bb8379187a)))))) (q (q (q (q (q (w 0x32ba133c28904cd 0x14c43cf4cf1813e 0x79c30745318a6e 0x261c0ba89628a6f) (w 0x30c4e34cf384f6 0x23fc37f4cf589fe 0x276616389d899ef 0x307267cc3551299)) (q (w 0x13c438b4c1d8d22 0x11ec00d83c099f7 0xa2453443c186c6 0x333e3488cce94d3) (w 0x221a67ec4f108d9 0x1041c94cff937e 0x340e2e585b69a03 0x1e5e3cf87970701))) (q (q (w 0x27f2682c79d0f3d 0x341e37588870a8e 0x2e3e342866f171d 0x9fa46cc28f11b1) (w 0x1bda5c4c27d1712 0x1cd465d4d098d12 0xa141b889ac9977 0x164461a858e935b)) (q (w 0x2d963448b649a17 0x2eaa686c30f0665 0x343e28b867708b2 0x1b8a688c4e108d5) (w 0xb241994d139366 0x345e0f788d49a2b 0x346608780210219 0x65a68dc30f14b9)))) (q (q (q (w 0x1c343194d1d82a2 0x27fe1bb89fe9a3f 0x1b2a669ccd300b1 0x642690c6ab09d2) (w 0x1aa43664d2391d2 0x349e1648cc69a4b 0x27f2694c7330ec5 0x19146514d2b89ca)) (q (w 0x940b34d2d9106 0x34c611c82529a5f 0x34ce29e860b0dd1 0x16aa69ac7310f85) (w 0x16940c94d3791d2 0x34ee3998afa9a73 0x2bb2554caa9085d 0x111c2bd4aed8612))) (q (q (w 0x1aac26086ca8af7 0x1ab416086cc9a7b 0x3506144826e9a7f 0xe4a6a1c0110e59) (w 0x19ec5d54d458096 0x352627785749a8f 0x352e18683090edd 0xf426a6c44f1959)) (q (w 0x147c5e44d4f880a 0x34c4e64d518e3a 0xee41d98592939b 0xee622586388767) (w 0x16a26a9c1330669 0x100446a4d558c7e 0x35663ef85729aaf 0x3322213c4f5084d))))) (q (q (q (q (w 0x19f45564cc982de 0x356e09e8bd4955b 0x35764ec864912d1 0x1cb26afc4e10ae9) (w 0x111c5b64d61818a 0x4ac3fd81330fba 0xcec1658d4a96db 0x359601b8cf09ac7)) (q (w 0x359e2278889090e 0x335a6b4c70514e5 0xd644b0878f1a96 0x1c6417c8c829ad7) (w 0x1e441ac8caa9907 0x121c2028b309957 0x1ecc2824d6d8a92 0xf3c28247798ef2))) (q (q (w 0x312662484869adf 0x35c627486ab0d9d 0x15c41fe84e30f3d 0x113c2b98487197a) (w 0x8f614f823c9ae7 0x64c0cb81e102e5 0x35d601c8192853f 0x1ba26bbc7af0a09)) (q (w 0x338a6bcc6e30d4e 0x2fea671c5dd0e32 0x1ab46394bfb8e32 0x13a43b488d50f86) (w 0x35f635686cc9af7 0x5540ca81af02e5 0xa7a6bfc29f1962 0x10141e88d818eca)))) (q (q (q (w 0x35ec6bb4d838b4a 0x1adc40c4d778ed2 0x36164688bbf05f2 0x35fa35ac6b50c95) (w 0x1cac399875f0eb2 0x2ab655f8aac9b0f 0x2afe0c98cb10329 0x32c600983a10e4d)) (q (w 0x2b3457d8d630671 0x36262d286ee9ac7 0x362e598840511a9 0x1ae425d843107b1) (w 0x1b7c2bf857d0c02 0x147c6a882f30cea 0xa7a6c6c1450e3a 0x1d9c204875f0b4e))) (q (q (w 0x64c0cb81e111aa 0x1bbc2618d4e9b1f 0x353e3998d4b0dda 0x195c0e8897b0509) (w 0x19d438e86df069a 0x221c0f78d8a83a3 0x1c14489497b9662 0x1fec40187ed1002)) (q (w 0x11141df49138fe2 0x278c4014d8b8baa 0x192a6c9c7f11b23 0x130c65c83810b42) (w 0x4e402c4d95879e 0x14141be8d631afe 0x1cf43d88d9512c2 0x1e2c3ae87930eb6))))))))) (q (q (q (q (q (q (q (q (w 0x28c3c487910f1e 0xdc1f1872706b2 0x130c39b4139890e 0x1d443b08d7e8e7b) (w 0x1cf43aec7690f3e 0x4e41b983a106ee 0x113c243803707c6 0x17d451a41399112)) (q (w 0x1f742238ce28e7b 0x1fd40cb82050426 0x4e41ab80130032 0x5ca09cc7fb1002) (w 0x1d943c9c1910b4a 0x101436683d1038e 0x1aa40d7820d059a 0x4e4274897b1662))) (q (q (w 0x121c01b83e3159a 0x2f0209cc889089e 0x138440087b18e0a 0x28d609c88030ff6) (w 0xdc671c0df0e4d 0x365e3b28d7e9b2b 0xdcc1d083770eb9 0xf626cac0371b2a)) (q (w 0x2ed42fb8d998aa6 0x1c342ee863d196e 0x84c3ee84470286 0x643fa8197040a) (w 0x1fb46ca83570026 0x200c51a893309d2 0x138424388890272 0x113c236846f07c6)))) (q (q (q (w 0xc1454941398ff6 0x238432b86a70dda 0xe841bb8d7e91c3 0xf443b2875b12c2) (w 0x6469c87968eb7 0x10143ad83570026 0x238440084e91662 0xdc1f184e101ba)) (q (w 0x1fc4444844f090e 0x1fec09c87f31b22 0x11bc44480dd0fe2 0x365a09cc44f08da) (w 0x1d462c387a10ea2 0x1d4432584c30eb9 0x20e23a8cd870146 0x1d6e41888370f62))) (q (q (w 0x64c2d18d810f41 0x235415e8d768ebb 0xaf46be47a189d2 0xd5c1b9894c8f63) (w 0x32de39a8d4e946b 0x239c318862f077d 0xbe433c84e119ce 0x13c440084f30fda)) (q (w 0x15cc1968cd68c5f 0x81c46a83fd080a 0x5b446a432d959a 0x8341964cd786fa) (w 0x339e14e864a865b 0xd5c1b983a10ea1 0xdc1f1844f1106 0xf8c19689428ea3))))) (q (q (q (q (w 0x200a196c7f309c6 0x20043f6832d17fa 0x121c27984f10fe2 0x84c216432d889e) (w 0x4c00c8b79032e 0xf8c3b489610f4e 0xff45bc47a789c6 0x20041fb88029a73)) (q (w 0x27bc13d43f78fe2 0x338c009819302d2 0xa1c5648989029a 0x3743f888010fda) (w 0xcb43a88487006e 0xf8c22784871112 0x11bc09c84f309e2 0x16e209cc44f08da))) (q (q (w 0x2ba413f432d8306 0x9fa3a8c6570d4e 0x13f44a64ce393de 0x2b7a6a7c0c109d6) (w 0x540cb4adf8022 0xc3c6c44d778022 0x8343b58761053e 0x546bb8193040e)) (q (w 0x26f26c0c0370022 0x36046788101020a 0xdc09c87f3159a 0x3626444844f090e) (w 0x1bcc47f81db0c71 0x50c5da870d050a 0x1f7411f868d0896 0x5a43fd88030fda)))) (q (q (q (w 0x35dc0c982050426 0x2dc6b38011002a 0x76e44480dd09c2 0x2bec0ca808d00b1) (w 0x4a4185830702e6 0xff4203837306fa 0x1ccc39d875f1a9e 0x40408180fd0e56)) (q (w 0xdc04f81db0182 0x306444844f090e 0x3f609c8d890fe6 0x1adc3f6870311cd) (w 0x1fea081c8011006 0x360c59841db91c2 0x2dc55684fb09d2 0x4400a8193006e))) (q (q (w 0x121c12481391ace 0x92407e8889089e 0x200427081da8de7 0x3f406e86f309fe) (w 0x358a07ec2491112 0x1ccc3f981db825e 0x5c243803719e2 0x222404f80fd08d6)) (q (w 0x1bce22782490272 0x2a6c16b81ef0ed5 0x238650a8b31110e 0x2b02473c2090ed5) (w 0x1bcc1248139016e 0x1cb447088008de7 0x22242278487006e 0x5c01b8cf10de6)))))) (q (q (q (q (q (w 0x222404f846b090e 0x3f41248139089e 0x53c162825a81fb 0x65c19489a88de7) (w 0x4c00c825704b6 0x6440f6876a91c3 0xccc3778251058a 0x1cb43998afb061e)) (q (w 0x32da50ac0c5017a 0x11bc37983e311c2 0x33c439981da91c3 0x2b3404f80371b02) (w 0x121c07e8139105a 0x96a0edc889089e 0x2a52416c14f0386 0x2a843b54a958d62))) (q (q (w 0x1abc1e84aad905a 0x32de37786ed080a 0x1dac0a78cb1032d 0x2a545568cb70626) (w 0x358e0e28196955b 0x11b423783e31559 0x121c01b87350e5a 0x32da556c889089e)) (q (w 0x360610383290ee2 0x1bbc35784050ef1 0x5cc0ca4d838dda 0x1d841ac83a106ee) (w 0xc346a5876b0f1e 0x2b344ec8d811b06 0x222406f8aac9b03 0x364615b8c109b13)))) (q (q (q (w 0x544470825b1082 0x11b42708d890006 0x22242278487006e 0x77c4ac8c109b2b) (w 0x365e28f814f0ed6 0x1dac12983131351 0x18e26cdc77d05b6 0x1f8422587190bea)) (q (w 0x18243c98205041e 0x36441294793835e 0x366c3c986e90c86 0x121c01b8a951b2e) (w 0x147c3628889089e 0x28523c9c0c31012 0x1cb43c987e1959a 0xdc05e872b0ebe))) (q (q (w 0x314444844f090e 0x33bc64747939b2a 0x2f42278355146a 0x1e4c3f08840942b) (w 0x121c01b81db1b2a 0x361a0edc889089e 0x17741df4793802e 0x3f43f847e1888a)) (q (w 0x5446c8825a81fb 0x138444480df155a 0x742647c44f08da 0x1b7c33186a715d2) (w 0xbcc0a2871d0cea 0x323c06187ed0a3e 0xa7a0e8c88901ba 0x334a574c3a106ee))))) (q (q (q (q (w 0x7440ed4c8f811a 0x211a0e8c7fb01fa 0x222424380371b02 0x113c236846f07c6) (w 0xb044bd41db84aa 0x8ec12a81db09d2 0x121c0a8814f155a 0x113c236846f07c6)) (q (w 0x13a4169897a83b7 0x8ec11c88e1108e 0xdc0ed825704b6 0x11bc1f18889090e) (w 0xb6a0edc44f08da 0x169466b8b3109d6 0x1cc43b0877b053e 0x8e40f0882d0ed6))) (q (q (w 0x95c12d8193032e 0x121c01b81510026 0x11b423783e31112 0xc9c6c4897b889e) (w 0x13a426641db83b6 0x32b409084050f3e 0x200435488871662 0x76c06280bd0e5a)) (q (w 0x22242278487006e 0x1fc207ec1d101fa 0x10143cd41d19582 0x190c4d486e9047a) (w 0x335c3b0829e83b7 0x15ca11ec1930ed6 0x2aac3778ac18232 0x169644288830b4a)))) (q (q (q (w 0x2b0665b83fd1581 0xa7c3af87650eda 0x2a5411e820f0b4a 0x11ac53d8aa109de) (w 0x5c00a8d770326 0xdc62e8d670022 0x4e4444844f090e 0x220c4b045a581fa)) (q (w 0xa643764a7b910a 0x7b437746b18d62 0x2a8416d81951a96 0x1e6c46a87810742) (w 0x13bc2718c370f2e 0x1dfa66bc6b109e2 0x335c20283731ad6 0x8ec12a8a7b0d62))) (q (q (w 0xdc0a8814f155a 0x11bc4b48889090e 0x11b427884ef09c6 0x25ec556477f889e) (w 0x1dfc12b823b11c2 0x113c243803708da 0x2b0461b477f9112 0xf7465b48e189de)) (q (w 0x11ac2b8856d0232 0xdc3bf8c3d11c2 0x1694444844f090e 0x17d452440fd81fa) (w 0x162461845a586a6 0x1c9a3bfc5cb0c26 0xc2c199497b95d2 0x8e4125876b15f6))))))) (q (q (q (q (q (q (w 0x28d43d184c30c96 0x1cb4399872706ee 0xdc1f1844f02a2 0x2ba46698196955b) (w 0x1dac3af8afb15d6 0xdc396872b0e66 0xf3c2628ccc9583 0xca4197823d0e86)) (q (w 0x65c0f08afb0426 0x8e456080130326 0x1bcc556825704b6 0x2002194c03707c6) (w 0x28d42748acf0b4a 0x13840a681510e4e 0x1d7c4bd43cf87c6 0x11b423783e30e56))) (q (q (w 0x22242278487006e 0x13ac27482da8b4b 0x784398823d0ef6 0x4c0c98197105a) (w 0x95c12d82390b4a 0x11bc1f18329079e 0x113c243803708da 0xdcc1ac43cf9112)) (q (w 0x1ebc3d987690f1a 0x34122d2c3e30a0a 0x161a3a1c37306ee 0xd644b0878906fa) (w 0x1694363864b0e86 0x10ac046477b87c6 0x1ad23d9c19500b2 0x1ad61b987430f36)))) (q (q (q (w 0x4e444480df079d 0x4cc19843cf81fa 0x1dac0ca830b19a6 0x25ee399872d15f6) (w 0x168c4bd83070549 0x13143258cef0f46 0x2f4399844f0986 0x944127814f018a)) (q (w 0x25ee474897a955b 0x1ee266bcbc11005 0x94c32582b90986 0x360634682849ad7) (w 0x361e27d84e90f3d 0x22c2107c20f11cd 0x147c40548b18cea 0x17742c948e7909e))) (q (q (w 0x72c4bd4d898bea 0x1ccc11c824d15f6 0x365609f8ccc9b23 0x83c0f08cd30325) (w 0x34c26cbc72d0ed6 0x334c14f4d318582 0xc1c185876a9b37 0x7ac66981949b3b)) (q (w 0x3ec3b5812900f2 0x367409783310576 0xe843c940fb8e5a 0x6341d6479386ee) (w 0x3674282833307be 0x30c0a78251155a 0x367e2348c3d0f6a 0x644199830b02e5))))) (q (q (q (q (w 0x368611c824d15f6 0x30f42278d9f1ad6 0xa926b5ccef06ee 0x32ec6cfc6111aaa) (w 0x6241038afb0226 0x141419983350796 0x93c1288aad1b3a 0x314399872d029e)) (q (w 0x30f43da87cf013e 0x35ba556c0c3006e 0x93419d4d6f8796 0x334c2d181330c96) (w 0xa926d1c1970322 0x2bec6ce82b90472 0x130c2628da3041a 0x348a6d1c7330e5a))) (q (q (w 0x94c16282b915f6 0x14141f583e91b22 0x35bc65d87331b46 0x30c2278d6b155a) (w 0x30f43da87330e5a 0xdc062872b0ebe 0x35f457d4aad813e 0x348e6ce85f30666)) (q (w 0x348c0a78da104a5 0x35c427d83d106fa 0x1ccc3968aad0592 0x1cac3af8c3d0f8e) (w 0x2ab604f8037018a 0x36743598afb0665 0x93c128864b146a 0x33bc1aa8ae9029e)))) (q (q (q (w 0x1d7c399872d089e 0x367a691c0c50e56 0xcd40d981890226 0x9446ce897b0666) (w 0x27c396814f049e 0xb1415c8ac092f7 0x32ec4bd8d9104a6 0x1c9c1e583e507ce)) (q (w 0x1f3c04f80c51a46 0x2ab42358037187a 0x1546ca497b889e 0x6cc15083df075a) (w 0x130c3dc82a30a0a 0x7ac0944aad8f6a 0x78c0944ac183d2 0x348e560819103ca))) (q (q (w 0x333669183151999 0x4fc66684c501dd 0x8e4127829f00aa 0x33bc6c38aad0c96) (w 0x113c243837306ee 0x1d243a08783187a 0x1cac3af872d0e9a 0x2ab623480c3018a)) (q (w 0x1e43d9811903e1 0x1cac39d819519a6 0x78c09f81289ad7 0x35ac0f2c20f03ca) (w 0x1cfc035874d0ed6 0x22410b4d6b8e5a 0x4643d9818d0856 0x35ac0d980ed054a)))))) (q (q (q (q (q (w 0x131432585a30b42 0x1cfc282806b0986 0x1cac39d872d0eee 0x3b601b8d6f1976) (w 0x1e40f881190119 0x79403cc19519a6 0x1dac077864b0b42 0x1d343a487b911d2)) (q (w 0x6520f8c0370e5a 0x168c08f8113191e 0x10ae01b864b054a 0x22e09f81170115) (w 0x22c094808f00f5 0x18fc15185a90316 0x1cb43a687410856 0x1ee0d980371976))) (q (q (w 0x192c66985a30329 0x46409182a1011a 0xdc65d861100f6 0x18442d4407b8366) (w 0x44c152408f8366 0x47c15241138232 0x85c08980890246 0x6240c6808f0c7e)) (q (w 0x1ee0f881b300f6 0x3b41e683eb07be 0x1eb40a7824f04a2 0x32ec39687770f9e) (w 0x27c01b87b51ade 0x23a46cb81908113 0x3b62f881ca811f 0x2040764085810a)))) (q (q (q (w 0x65c66980850252 0x83c09f8ccc8103 0x6bc18a8081010b 0x1e0c11c824d011e) (w 0x32ec396874d0e82 0x83c14c81288103 0x334c0c880870106 0x94c325875d0b46)) (q (w 0x141426184c50102 0x2066b78cbb0e5a 0x3bc04780850395 0x1d043c18239049a) (w 0x216396874d0e92 0x70c32585a30321 0x4a2076c2db0f72 0x334c0c880870106))) (q (q (w 0xa6c325875d0b46 0x3b4041c29d0532 0xfac1f4808504a6 0x32ec0448081079a) (w 0x1df43e387b51ade 0x20601b809f0e5a 0x62c043c08b1581 0x1e6396874d00f2)) (q (w 0x83c0f1813f1589 0x1ab4077876b00f2 0x53c127806b0c96 0x1cb43a687490e7e) (w 0x16ec3fe4079813e 0x6440b487f50bba 0x200c3968371041e 0x1cac3af829f19a6))))) (q (q (q (q (w 0x22242278487006e 0xdf43d180791a62 0x13a46c383fd080a 0x30f4556808109f6) (w 0x27c06287330e5a 0x113c243897b006e 0x65203cc0c31112 0x1acc3b581e5010e)) (q (w 0x93c035864b0996 0xd545748a35029e 0x113c1d0839d19de 0x1cb43a6873f0186) (w 0xdc062872b0ebe 0x1b4c03d406b813e 0x1f3c0a7824f04a2 0xdc65d872d0eee))) (q (q (w 0xb4c076407b813e 0x20c396877d011e 0x32ec03d808504a6 0xf341ee83e507ce) (w 0x11ac03587270796 0xdc0628c3d00f2 0x113c243897b013e 0xf3c07e80c31112)) (q (w 0x84c1ef8c2480d7 0x546bb83ad053e 0x11ac6a78d670022 0x113c1b983770f26) (w 0x2bec15d833480f3 0x1ccc39680fb1b3a 0xb2c19d407b825e 0x359c097807b041a)))) (q (q (q (w 0x113c2438037013e 0x3043f8407b9112 0x1e403d801708d6 0xdc1e7809f01fa) (w 0x1ac444844f090e 0x3f46c987f280f3 0x1e4035888901ba 0x11bc1f1872680d7)) (q (w 0x19d4456407988da 0x1b4a03dc80114aa 0x31d4235408187ca 0x1ad467382548107) (w 0x113c3a18a350476 0x13bc61b8c3d08de 0x20c1b9844f09c6 0x113c4448487006e))) (q (q (w 0x2142788082810b 0x1e92041c44f090e 0x1e3415c832b0b0e 0xd6412a85730f12) (w 0x8ec44283fd080a 0x121c19487a70006 0x13bc2718889089e 0x3472042c08308d2)) (q (w 0x1e8a043c7271962 0xb6c14e864b14f6 0x1e443c7814f0f02 0x8ec1ac825504ae) (w 0x78411e40038006 0x20b412b81930472 0x1c9c658808702a2 0x25a423480850006)))))))) (q (q (q (q (q (q (q (w 0x22242278487006e 0xe27784e30106 0x31439681371ae5 0x113c2438037013e) (w 0x113c001846f1112 0x6446918172810b 0x21e11c824f01de 0x1ee415182a10251)) (q (w 0x1e92043c0870c96 0x65c0b9824f0366 0x46409a8cd3032a 0x1cb43a48007010e) (w 0x1e8c04f872b0ebe 0x1ccc4428405080e 0x1e2438037013e 0x8e4127820f1b35))) (q (q (w 0x21e395875f0e5a 0x6cc0948135042d 0x1ee415182a10362 0x1cb43bb80870c96) (w 0x1c04f87330f46 0x21461b8885080e 0xc23780c5187a 0x121c01b896909c6)) (q (w 0xe0418889089e 0x31439383dd0ad9 0xc236846b013e 0x22242278487006e) (w 0xe07e806b0106 0x30f41fe83dd1955 0x11b4235856d018a 0xdc041800309e2)))) (q (q (q (w 0x3f42278889090e 0x305441b400380d6 0x3f408180079072 0x1ac27984f109c2) (w 0xf742b740838006 0x27c3c987270262 0x5c6b38037002e 0x113c444846b090e)) (q (w 0x20c001813900d6 0x121c00b8d648007 0x3174227888908d6 0x20e2708c1480d7) (w 0x216227846d1002 0x21e15b83b11491 0x2262fa8c110e32 0x21e2fa808711a1))) (q (q (w 0x2204044853b10e9 0x11bc2708353010a 0x3622042c44f08da 0xd5412988e7029a) (w 0x1ccc57d83d10472 0x49407083310e6a 0xd4c05e80c50236 0x2262a2854b0186)) (q (w 0x22e1aa83791469 0x297c4a382a711ad 0x36242c781d30cb2 0x288c2fa86750bba) (w 0x22c24540c18d6e 0x2f422785450112 0x288c15b80c111ce 0x30c1a986b70a5e))))) (q (q (q (q (w 0x11ac29d87031782 0x30f2044c44f0106 0x22c1e8848b01c2 0x151405e844f06aa) (w 0x22440040ed8a96 0x2164018003010a 0x38424580311ae9 0x15141e88c3d0113)) (q (w 0xa07dc44f0a96 0x21604280fd8a9a 0xd4c56780871001 0x113c236846f09c2) (w 0x239c06088028207 0x30c29780ed19ae 0x44e567880106a6 0x11ac2708bc11001))) (q (q (w 0x2b3c401844f0226 0x30ea081c1030a76 0x36343f641138bea 0x2142a68102822f) (w 0x8c61140858006 0x1a3418e8a8e8207 0x48e070848a823f 0x4a60a782d104b5)) (q (w 0x342208bc1170ff5 0x152c1e841398c26 0x6ce11d87350313 0x72e1e880df0e69) (w 0x72a0f2c16d0b59 0x9543bd848b0a96 0x13ec2788a570366 0x113c23784c708da)))) (q (q (q (w 0x654104842e8367 0x1443d4816b0756 0x25843b688d506f2 0x1e3c3e28c728397) (w 0x122c01683ab06b2 0x92c0e5840307fe 0x2240a786430472 0xd643c787a283e3)) (q (w 0xb401a83ab0b5a 0x192c24583ff0812 0xb04363877b0396 0x2240a781f104aa) (w 0x13ec2788a570366 0x113c23784c708da 0x78411e8d8e8367 0x65c323823905a6))) (q (q (w 0x4c12b825b0326 0x13ec0d9800102a2 0x113c236846f098e 0x1b441f280fa8367) (w 0x93c126864308d2 0x3ee27d80fa8397 0x113c12781cb08d6 0x184c68141cb8366)) (q (w 0x1be20f8c6890b12 0x1b4a107c68d063a 0x46c046421784a2 0x64402c848b03d6) (w 0x23c6cb829f0702 0x94c16082d30ede 0x1ca439c8733042e 0xf941f3872b0ebe)))))) (q (q (q (q (q (w 0x3b41ac83cb07ba 0x31461e87910f32 0x11a422781cb017a 0x3b44b040598366) (w 0x17cc369408d818a 0xeac1ac878f0f8a 0x100c1ff848b005a 0x53c23480c5011a)) (q (w 0x204227808904a2 0x16404482511ae2 0x2140d9844f08d2 0x30f40c440598006) (w 0x13ec1038d7a8113 0xccc08e833a811f 0x152c047c08f01db 0x78c09f8126823b))) (q (q (w 0x1ab446a80ef0412 0xcc0ca879d0c96 0x122c018803906fe 0xf443a7874b01c2) (w 0x1304278844f1b0e 0x22408e854b09f6 0x13ec07d814f04a2 0x72c02c846b0982)) (q (w 0x295c00181b3017a 0x35fa019c44f010a 0xe62458ca90742 0x1661ac87350146) (w 0x1fea042c3f70fe5 0xde409140ef9942 0x476000896101f7 0x2afc1ac878f0eb1)))) (q (q (q (w 0x122c01680350756 0x48e000840307fe 0x14455f80350915 0x1e6c4b0875906f2) (w 0xf62091c0010246 0x1d6c285851b15de 0x1a3441888390e0a 0x48c4a641279072)) (q (w 0xe209fc5450a96 0x258404f87590ec6 0x5c09f8a670246 0x200a01cc5450a96) (w 0x49c400852f15e2 0x197c2c741279002 0x2ee05d8d4e8313 0xcc001854d024d))) (q (q (w 0x2daa093c0030a76 0x163a0d9c6890c42 0x180c0b341cb8b96 0x414080833483d7) (w 0x72e2c481ca820b 0x2afa10bc53b0005 0x100c2458035005a 0x1d143a387690eae)) (q (w 0x160028001018e 0x1fc43f98ab31005 0x1534001852f0066 0xf9401c40358006) (w 0x13fc167846b0da6 0xd40198003089e 0x1be40b088fe818f 0x1a3433e870d04da))))) (q (q (q (q (w 0x14bc3fd8803047e 0x1a9c15b87f1016e 0xe41f28d4d0da6 0x11ac10b80330006) (w 0x8340764039889e 0x168c3d1408f811e 0x2bec0aa864b0322 0x23c15e82cd0d8e)) (q (w 0x100c6c3879b0eaa 0x32bc67880a10916 0x130401a8033089e 0x1e82050c4fb0006) (w 0x3b6103820d0a96 0x13ec00280a11aee 0xc22780390982 0x31c10b80350066))) (q (q (w 0x1dec245400581fa 0x1d8c06f878b00b2 0x4fc3cf83d10eb2 0xe6091854b14ce) (w 0xcc01c854b011d 0x31c400184c708de 0x1423684fb1266 0x65a019c035089e)) (q (w 0x31c400c801301da 0x11b427d846f1266 0x113c0018035000a 0xb62001c1270066) (w 0x28dc67b40058e62 0x200c38680ee8067 0xe605d846e806b 0x1adc45c868d1605)))) (q (q (q (w 0x1fec40188010e0a 0xc3f740598fe2 0xba43278a82811f 0x8fc5c9820f02ae) (w 0x14341ec40a18526 0x1fec01a8cb50c32 0x9ac51086d2806b 0x2f2c0ae867d056e)) (q (w 0x113c23583530526 0x227c40080b7011e 0x18d42fc83188177 0xd411885df0df6) (w 0x1fb43fd81450e22 0x121423387f10186 0x14ec047852f0d2a 0xc6201ac0bb1006))) (q (q (w 0x2ee1a583510446 0x564063c5f90b21 0xd444f40ed8bbe 0x5642fc8592806b) (w 0xd43f940ef8bbe 0x1a3447f8a5e806b 0x45c06183f681fb 0x14ec23686c508ce)) (q (w 0x14bc34a844f090a 0x23341a74035806a 0x2dc44f41178632 0xd2c18b88cc8247) (w 0x2334114412786a2 0x4fe09382e114aa 0x197201ac0350fe5 0x316413e41558c9a))))))) (q (q (q (q (q (q (w 0x33cc0de8245056a 0x2af40b842178d1a 0x8f616486d28453 0x23a126c64304a5) (w 0x24843f8424f8512 0x704199429b9002 0x1dba14ec25319aa 0x23a150c2b9058a)) (q (w 0x227c151c0b7184e 0x164c2e887fc8577 0x100c204814d0b4e 0xb2404685ed04a6) (w 0x1fc4321863f047a 0x11ac1a9889f0536 0x23c15d844f006a 0xf9411e87f0811b))) (q (q (w 0xd4227846b011a 0x132414d408d8576 0xd615d8035011a 0x309a046c24d0d9d) (w 0xd440041238246 0xb6628d83d8806b 0x29cc310861f1882 0x1c1435b868916d6)) (q (w 0x177c2fa859285b7 0xcae30083d88653 0x20943828b9f1725 0x19e4001844f1056) (w 0x14ec091824f047e 0x302091c0350a5e 0x30c3f840c18e06 0x256445843318fda)))) (q (q (q (w 0xc8c382851f0697 0xcc43fd870514e6 0x48c29d868d113e 0xd6401852f006a) (w 0xbe4091c15d04cd 0x17ac0d542678cf2 0x14ec3fd43518466 0x23fc019821686f3)) (q (w 0x2244132864f02ae 0x2d0a019c68d047e 0xbd44c783a191fe 0x23fa1d8c68d047e) (w 0x3c0bc827d1312 0xa0c01983cf8196 0x1a3411f84850762 0xbd41d082e287cf))) (q (q (w 0xce346823f0066 0x13fc047824f07cd 0xde40a2852f006a 0x55c62781a287cf) (w 0xf413e830511fe 0x8fc34680e702f2 0x3c0bc828107d7 0xcc06580d107ce)) (q (w 0x93c346852f011e 0xce0958485047e 0x3a050c7110141 0x23fc056827d02f2) (w 0x43413281d51486 0xa0c346823f0222 0x1a341d88283079e 0x1fb4019823f049e))))) (q (q (q (q (w 0xde427f808f0142 0x286297803509c2 0xc8c47f82e311bd 0xb8c056810c83ab) (w 0x9f40bc817501ce 0x8fc34681d51a82 0xfac09987dc86f3 0x23fc0ab81a3044a)) (q (w 0x5e4140827d007a 0xde406580d1001e 0x12143f680330142 0x23c346824f047e) (w 0x16401a84e109fe 0xd4270852f0a76 0xb7c17781168067 0xd2a02cc7110176))) (q (q (w 0x19d446440a18e0a 0x16614680588177 0x282019c0330fe1 0x1c1435b86f90646) (w 0xd427887fa8143 0x6408e872c8197 0x11bc12a825b0476 0x86c11381bc81a3)) (q (w 0x32c0418872822f 0x2352065c0350a76 0xcd411c81c10616 0x30c4ec825b0676) (w 0x16208ec12f058e 0x1663f687f3028a 0xdfc16fcc390ff9 0x224070848b06e2)))) (q (q (q (w 0x13ec04784c1089e 0x13ec6c382c901a2 0x152c01a84c1089e 0xcc065808f00b2) (w 0x22405088008113 0x138429787ed0d1a 0x1fca044c0cb006a 0x152c08e8801023e)) (q (w 0x14bc04484ff09fa 0xce01980350982 0x48a01acc391085 0xbcc09340898cfa) (w 0x200a050c28d028a 0x37444440338066 0x2140358c708197 0x99c3f6406b8e2e))) (q (q (w 0x13cc04787f11002 0x1ae019806b09e2 0xc74679822316e5 0xcc409580dd117a) (w 0xc63889af1112 0x85a042c249011e 0xc741a482190446 0xbc40658cf281a3)) (q (w 0xc7435b870701a2 0x21445e84851002 0x1ac04780030fe6 0x17941df40858066) (w 0x24041a9839d0fea 0x107c1fe8c37187a 0x1a5424284b90ae6 0x121c1b8856708ce)))))) (q (q (q (q (q (w 0x23c38b8137089e 0x22242278487006e 0x1ae019806b010a 0x157a042c5eb0785) (w 0x32e53989b70832 0x1eda08ec8ff19e5 0x254a091c7030bfa 0x336436e863d03ee)) (q (w 0x85e33c85fb087a 0x1fea111c1d30dc1 0x90c3f6405980b2 0x5e43f681d50487) (w 0x1a3411f826f0502 0x222406e808f09fe 0x47445c880084cf 0x23c44480dd04ce))) (q (q (w 0xcc15d84e10ff6 0x1332133c7f100d6 0x93c3f842bb8d56 0x17ac31d426784ce) (w 0x22c01c434b888a 0xe6275844f06e6 0xcd21bcc06b0ff5 0x22c03c437f9b3a)) (q (w 0x96c237823b0032 0x1e66b8844f04aa 0xe7666a82b90edd 0x113c0358a5700b1) (w 0x34202cc267011e 0x200438886b705e2 0x374242811d0fe6 0x22240018059117a)))) (q (q (q (w 0x1661bc808f0066 0x92414d864319a9 0x2db2068c2c90d8a 0x361c1b987f500ca) (w 0x4cc10287dd01a2 0x6fc6ce83350666 0x295c3f6808f0006 0x1e4062872d089e)) (q (w 0xf941ac40d18592 0x113c235823d0116 0x360214dc2c91ae2 0x5ec2ec87d30cce) (w 0xdcc1be87f50ffa 0x34447f829b1b0e 0x31461e872d0f22 0x23c1648079013e))) (q (q (w 0x1e601b837101ba 0x3462ac85530655 0x29ca091c51f0245 0x1edc09188ff01a2) (w 0x2004346851f0e0a 0x3741bc82490662 0x2224227848700f2 0x1ac13380590066)) (q (w 0x5ec2d487fc8247 0x2d64142860902d2 0x191c11b868d11fe 0xd663db86030537) (w 0x138412a82b70175 0xdfa05dc80108da 0x4bc12d80190e5a 0xd640df87ed058e))))) (q (q (q (q (w 0x1c1406f80bb0536 0x37404783791002 0x22242438079006e 0x11b4270806b0066) (w 0x164227812308de 0x8446ce403384ce 0xa84099833b066a 0x89c31a405995d6)) (q (w 0x200a035c5d70c26 0x8fc60e40338066 0x307433387d280f3 0xca091c5d90177) (w 0x74440042118a9a 0x199c13e41d18fe6 0x17ac617834a84cf 0x26340aa429b8462))) (q (q (w 0xa4c13d8d4102ea 0x3744438305016e 0x7420aac0331112 0x23c1088155016e) (w 0x192c2d0879682ab 0xdc06f81db0116 0x113c24386e9080a 0x222427d84e908de)) (q (w 0xcc22786a9113e 0x23c62a88008117 0x1fcc10881550116 0x28638e80a08117) (w 0x337a045c08b0fe1 0xd5c67c4155914a 0x21e447d881283a3 0x1ff412780788543)))) (q (q (w 0x121c44480dd06ee 0xd66108808f089e 0xdce22782a308dd 0xde604f846915f1) (w 0x168432580a303b5 0xde444f84e90f2e 0x2cc46a6830d080a 0xdc56686a9110e)) (q (w 0x22c444844f090e 0x1a9c63f41db8066 0x76c39b87fb1002 0x227c270821106b2) (w 0xdcc019808b0546 0x117 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180443811881),(2,19345063877848428137775132),(3,990890882524741684),(25,567520080482197589),(26,891818290677858368),(28,230283144579932643653817876486),(44,1819671957122490385),(53,9445881513402145546409),(57,544759511306622050728527675525),(60,1040432681140428950),(61,1148538864211968124),(64,563000536124137532),(65,17114832989),(66,7674750867053080813704),(67,9445872497404447989780),(68,12617949353),(69,54708357918054951510777908),(70,563000534983155748),(71,92365956767829),(73,6494006103054195196039),(80,1139534413736255645),(90,7748447747163028619411),(93,8560329690579155099798),(96,1148557008100204740),(99,1099005867595243684),(101,633902378470275643323539177662),(104,1148557009107034335),(118,134155586609321),(119,13154754729),(120,9224371956933029240979),(125,47834259333127),(126,140754602934444),(129,98967322140813),(130,418870503634346005),(137,139102986444957),(139,12483698857),(142,1148519071593341078),(143,140204712902849),(145,8523301094442914881686),(147,9445602263833815359648),(148,238715522013962260),(156,1153061709118496958),(159,9445872482560236658848),(170,77380033916260054220111924),(184,88859885128367218314510342),(187,1040433780048076967),(196,1130537662728175812),(217,9408979015306290380975),(218,220455974060076),(221,1135011022027219100),(229,134156258173124),(232,27203967239142594794635270),(234,77076068485430615517405332),(242,4058752127206894723113),(245,9335119953376042066052),(248,17114652838),(252,1107986675551035542),(263,1153061709118423233),(264,544992735892529237),(267,77380587633865028164722869),(270,9445602263833815285905),(273,9445872506202152607909),(276,88859885128367218314510359),(286,563009333223759925),(289,99515802632220),(294,67623992074276),(295,833265443845890133),(306,846777897163456660),(307,1108010315655086246),(311,1107989974287294614),(312,9187550532977523703905),(317,104465954029718),(321,6936804533563372576901),(333,42539961376464455385942970261061509289),(334,160950945671151469604966121478),(335,88859885123832280323784710),(336,69520023844893207397449756),(337,815208712997871637),(341,66498963579883003948712076),(344,9076897086833086128283),(345,53332488675393),(349,4612109407376003186714),(364,1139534415615705294),(365,77078356151939224693358810),(367,13288939622),(369,103915996954781),(383,1135012671898681500),(385,140204444541154),(396,140200686117036),(404,139101375635620),(405,139104127500494),(406,9076843046387410583687),(408,98966516178965),(421,9445804946159153053865),(424,7416419872882549727368),(428,6678266347418213326921),(430,77380034150470326601253037),(441,815208712997871684),(453,999917878962102407),(462,8194254428100493942201408725073926),(464,77078097627277074703417513),(473,1062960026334036105),(476,9445804952208077619345),(480,66498890031625530464845957),(488,224306412503116),(504,1153052362061488304),(517,38387453479846891496267846),(518,633900564823228753952791658680),(531,563003284902903825),(555,14647138180724011745284),(573,990910679573102740),(577,1148557009912430812),(583,1153027619828269213),(588,8523395679932774531204),(591,1013428127551529110),(623,9408852908469007302810),(641,29017651170518961356374044),(664,1783478785128718412),(665,1824027674583752780),(667,1648378493358686257),(688,139653010940118),(689,17114800312),(701,68010268698602296885641361),(710,9445872510599729422493),(713,129757942939812),(716,1071984270166614182),(722,2515256503451196037407840697286660),(727,9002984003701568995476),(728,69827176415297),(733,1148545463832068262),(734,9076838540034976899143),(745,1153058410315284696),(752,1139547609419669705),(756,1139547611432681641),(771,1153052362061512877),(791,5071137251765717119358913531846741),(808,1022438075987951764),(809,8560239617486827618436),(843,572010484829167686),(844,9335151507164628623556),(846,9408961008055076266168),(849,1153058409375531192),(850,77379369779402714336886824),(856,69825297096763),(880,1153060608667254972),(882,9408812373322977894598),(889,292763115857453076),(893,1153061708313116862),(894,136901815607460),(907,53332622934081),(915,2804229396311381688324),(916,213856219611140),(917,216055242866692),(918,218254266122244),(919,1121526065158439108),(920,213858904293420),(921,222652312633348),(922,224851335888900),(923,69827176357953),(926,1153060606788051120),(936,9261094285200233324638),(937,3219749),(938,3252517),(944,3252519),(946,3350823),(947,216057927548972),(948,213861052039244),(949,217707194990636),(950,216060075294796),(951,222105241501740),(952,224854020571180),(956,37480242601799905253621788),(959,17114652870),(963,1040435979876663446),(965,3252549),(967,3318085),(971,30830929165428868883472390),(973,222657145061452),(975,217709342736460),(981,3318097),(984,68726725025851),(989,1134992872366907445),(990,18135842856281024290144260),(991,123709353959560),(997,1013428676904157317),(1000,1044962122311188646),(1001,1044962122311188649),(1002,633901772789709572763544789148),(1003,1153052362061652173),(1004,1148541615004664012),(1005,140202833862860),(1007,85771571437601),(1008,1013428676904665284),(1040,201766424133708),(1089,463922444504809545),(1090,463924093772251215),(1091,69827377741886),(1092,51682885672982),(1093,68725181653069),(1094,69825297276990),(1095,77380587633871627382128813),(1097,1153061708313116883),(1098,140754468692181),(1099,51682885394454),(1100,959353042293014660),(1101,4095636601008770613294),(1102,9445881522748330311893),(1103,50583374045204),(1104,69827377725500),(1105,7969952822025367494789),(1107,139104932823224),(1108,119305065365576),(1109,119305065463880),(1110,9408979022452780179644),(1111,8117432152838212583488),(1113,77378373754336014173970577),(1114,1139547610493419735),(1115,9445854497302006997205),(1117,12416524352),(1118,12415664168),(1119,9335174032859279851704),(1120,572017632124526614),(1121,968384434159108228),(1122,73752777004220180550230217),(1123,9445881522748867313852),(1125,1153058408905646264),(1126,106115355779241),(1127,8117540287063462060180),(1128,140754468700348),(1129,139104663568468),(1130,3320765255823988736044),(1131,140203773083820),(1132,9445854496202025525441),(1133,968375086901174407),(1134,959366236432547972),(1136,1010197459030734808591603654679),(1137,9003024538847128756372),(1138,1148522370933604502),(1140,31131979875570177766735876),(1141,9335025395928627650708),(1142,121510330744989),(1143,1153060607593390268),(1144,1153060606586618013),(1145,7969952819276588228755),(1146,572010484829126688),(1147,69822882570179958338142340),(1148,1071984270166769830),(1149,1139511872942481556),(1150,855785096015585430),(1151,17114325164),(1152,47834460618772),(1153,69825498669118),(1154,1139541563179540688),(1155,77380587521269540660576461),(1156,1153060608801570992),(1157,139103053660317),(1158,382843355748802580),(1159,9408961008054606430392),(1160,69822882502621565881204882),(1161,567521729212481564),(1162,1144045712428294318),(1163,1153060608667254963),(1164,9445872504002324045993),(1165,968375086901149846),(1166,7416460413525734768776),(1167,563017030140600349),(1169,117110136283270),(1170,69823350833184),(1171,743151116342337574),(1172,7969952819276588228756),(1173,972894631594893460),(1174,121504424476732),(1175,16711622708),(1176,1071984268421759057),(1178,1130472232456781853),(1179,1121531562716496056),(1180,1044959372659728548),(1181,45633759518740),(1182,74357940935341591244529842),(1183,572010484829143110),(1184,8560262140434176311432),(1185,69825498456112),(1186,109960826789897),(1187,9445881522749001547998),(1188,53332153090118),(1189,16711622720),(1191,2140029502323630850052),(1192,73753182904654535104045138),(1193,139100905971886),(1194,62871706505693199774892168),(1195,1067421839351357493),(1196,139100905914525),(1197,9224471042172615540923),(1198,53330676531248),(1199,436900846605959197),(1200,3320765255824928448516),(1201,12013912236),(1202,69827377856604),(1203,414377900465627165),(1205,1153058409375523029),(1206,140204578291884),(1207,562985691106377760),(1208,114905475416096),(1209,73753035303646265017843804),(1210,414377898519330836),(1211,127556503052325),(1212,9445602263833815408807),(1214,69825498677280),(1215,138001393885276),(1216,38387896237737305700835372),(1217,563017029805252677),(1218,490941842641748012),(1219,1148519071996018838),(1220,101167217877149),(1221,563009333223923732),(1222,106115557138606),(1224,68725651431484),(1225,563000536661000252),(1226,141303955308668),(1227,1139544861714432164),(1228,382843355278901268),(1229,9002839869819446468756),(1230,71333560125763489279221905),(1231,136901949825159),(1232,1121523864994226360),(1233,1139538264241578148),(1234,108307600261140),(1235,1139547611433074872),(1236,69825297104947),(1237,1153061708783009985),(1238,74356280566222827522080855),(1239,563003286044188704),(1240,122606351818844),(1241,121509256011858),(1242,1126004373065261210),(1243,9445881522749001547966),(1244,1121513967375269952),(1245,9445804950007846592688),(1246,69823350931488),(1247,139652338819167),(1248,99516876472454),(1249,1044959372659425413),(1250,53332153073696),(1251,563000534983155732),(1252,572010484829044787),(1253,572025878662783005),(1254,990910679572783237),(1255,69823350874141),(1256,1013430876733325513),(1257,69827377766462),(1258,9371909852130196578344),(1259,436896998315434013),(1260,382841706011574301),(1261,53332622934045),(1262,9076811516241478590614),(1263,563003285574426689),(1264,828761849185075333),(1265,140200686035094),(1266,1121531562246611128),(1267,4058752127208035762198),(1268,562996688168656916),(1269,9445854497301537136824),(1270,139650863194285),(1271,12953575596),(1272,14362534021),(1273,74357239914028594649227462),(1274,118761685827731),(1275,1148555359034204353),(1276,106115557081245),(1277,1107994922089595015),(1278,38387490413869084560539692),(1279,3837386689776091471910),(1280,130857454854319),(1281,1148524020201070752),(1282,9445602261634255159453),(1283,9445746394417134690464),(1284,77379554476576516559077533),(1285,136904701575352),(1286,1153027620096901280),(1287,1040435979876712623),(1288,463922444504735766),(1289,1153052360450842800),(1290,21103259213192929372145870189560504326),(1291,1153052361591693488),(1292,4989928378236460891655544213962887),(1293,1148524020201046182),(1294,9076843046387409870919),(1295,1035937873579024425),(1297,140754468946108),(1298,69827377684542),(1299,1022418282630906004),(1300,127008023036070),(1301,140750441848992),(1302,1040432680938946695),(1303,4990047236500344315685011329433734),(1304,4058752127208035786790),(1305,628947897897755379608933548180),(1307,1108016912322150575),(1308,9335183005970720981142),(1309,1040435979876737174),(1310,74357940935336641697374386),(1311,572025877857574941),(1312,1107986675349635135),(1314,66497856797758229383905413),(1315,69827377684545),(1316,9445872506202152796324),(1317,140203236270257),(1318,140754200477880),(1319,16980582581),(1320,1139534415213011092),(1321,1099005867595505865),(1322,139101174472878),(1323,562996688168853533),(1324,9445881518900173586611),(1325,1108016365787996358),(1326,69827377872958),(1327,9445881518899099844780),(1328,1130537662727880868),(1329,8486403092793753395252),(1330,9445881513402213130416),(1332,959366238378991749),(1333,9445746397716005191887),(1334,17114652841),(1335,9445872506201682968733),(1336,3136320334185749331972),(1337,9445881522749001416894),(1338,752191854459879465),(1339,7121289990348714803263),(1340,53332488708128),(1342,572010485097168925),(1343,572010485097603104),(1344,1148557008100319422),(1345,1098984424568430756),(1346,1148540514956067020),(1347,9445872510600199241915),(1348,9408812373322977894601),(1349,1139528917520589001),(1350,8301940153461960220805),(1352,633901773896676370955582980116),(1353,1107991623957389462),(1354,8523595835),(1355,563003285440167968),(1356,68725651243067),(1357,68725651234845),(1358,9408965508355497582782),(1359,69827176046639),(1360,69825296998447),(1361,9408979022453853921468),(1362,1098981675319459988),(1363,2361444477154332344336),(1364,3542180230654153293840),(1365,3320778767723590647824),(1367,9076798001594171465878),(1368,1148557009711120606),(1369,140202632290485),(1370,118207634522244),(1371,14429642884),(1372,68725651152941),(1373,68725651284027),(1377,9445881511203122577584),(1379,14610258205025279508553),(1380,139101174407332),(1381,1035937876733272169),(1382,69825297129531),(1383,141295700901952),(1384,1153061707843354814),(1385,140203236450505),(1386,9003002018100078477460),(1387,4685909891720273322016),(1388,572025876515348512),(1389,108312969494662),(1390,68723839295520),(1391,468396903785209861),(1392,1148555359436914878),(1393,968380035508904086),(1394,77076142299432356880294033),(1395,8117535783463230546077),(1398,69826370871355),(1400,140204712902837),(1401,1148557009576755388),(1402,1107989973883478039),(1403,1837529677708247086),(1405,1819489987478298665),(1406,1108013067185963183),(1407,140204712566957),(1408,9408947493957323702462),(1410,314465183056012789434441646124),(1411,50583642480708),(1412,76473561164703735578198173),(1413,1148553159809441964),(1414,117110941851805),(1415,1148544912331448513),(1416,131407143452876),(1417,14631444681),(1418,140754468438203),(1419,4095582552865305591824),(1420,4949442797771027061301771655233544),(1421,121502545199136),(1422,77078245480477032680317118),(1423,563003286043754525),(1424,12953534641),(1425,9076798001593969721415),(1426,981902929958609095),(1427,7674633752568625479820),(1428,968391031363379333),(1429,8560262142083443769477),(1430,73752444949314404689027219),(1431,8301958157414907936913),(1432,69827377872990),(1433,66498484090639526938181777),(1434,9445881521099733713071),(1435,1153061709319676109),(1436,1148554810553598168),(1437,4021732521227411881988),(1438,269898736994379865885369737277),(1439,468430992672694351),(1440,53331683303456),(1442,1148538315999994054),(1443,42374132388109497791028127430919815206),(1444,563017030878896181),(1445,119859250946199),(1446,436900845800652817),(1447,9335178504563673677892),(1448,4685909891720541642781),(1449,77379554490087314904653984),(1450,1035950524204638342),(1451,9187451443338951557268),(1452,1153061709319880876),(1453,9335178535360133865692),(1454,122601385640006),(1455,139101174431904),(1456,127556503502957),(1457,1153049061915992240),(1458,9408979019154983493822),(1459,4990042280206309504225034221305990),(1460,990909030104375444),(1461,9408979023553500029150),(1463,135805256892580),(1464,53332488675408),(1466,1099005867595309229),(1467,5132053810961823121390707389276308),(1468,53332153073729),(1469,1099008067021627556),(1470,1139547609687818408),(1471,136905037242564),(1472,604181237950603200797040853126),(1473,959367887847833733),(1474,9076770979996407218326),(1475,1121517267790143636),(1476,74357424264358696855126184),(1477,136905171460193),(1478,120960709206217),(1479,136903627710648),(1480,139104933036216),(1481,9445881505702410076332),(1482,1035925232349929606),(1483,69520245219348836665966726),(1484,9445872506202488479932),(1485,9445795942809799827632),(1486,9445602261634188107837),(1488,563003285842878496),(1489,563000535318634528),(1490,9445746397715669524640),(1491,9224480056519031406770),(1492,1126036811544150194),(1493,9003002018649834406021),(1494,9445854497302812229833),(1495,53332488675357),(1496,9445746397716005183689),(1497,8117540287063193264261),(1498,9408852909568585629841),(1499,9335065933273747423377),(1500,74357719601440902302261449),(1501,9408884439714182586569),(1502,1153061709118496990),(1503,140754468946140),(1504,140754603188444),(1505,1153061707440578750),(1506,53332488675360),(1507,1067452079008948356),(1508,9445872506202152771741),(1510,140204712665261),(1511,9335065929974743187604),(1512,1148554810553467081),(1513,9445854496202495418584),(1514,292768063391268881),(1515,140204444549336),(1516,140754200355032),(1517,1153058410180960472),(1518,9076798002144061571207),(1519,633901772494525641536488841348),(1520,1121530463204942039),(1521,73753182904654541614424245),(1522,8560262141533687939208),(1523,68010268698602297154412704),(1524,9445795942808658911401),(1525,9445795942808658780335),(1526,9003002018649833898131),(1527,9445804952206936891567),(1528,972894630990479507),(1529,74357129233564152391417988),(1530,118211795869897),(1531,9445872510601273245907),(1532,62871706577752443885592712),(1533,139103321890973),(1534,140204712566941),(1535,9445881511201511907504),(1536,9445795942808591663279),(1537,436884902144081949),(1538,4990042282019735149658621567631494),(1539,53330676531260),(1540,9076798003793396162710),(1541,1099008067021463748),(1542,8560302678878136598664),(1543,69824827506758),(1544,139103322210492),(1545,968378385436033174),(1546,17114833116),(1547,6789149499135154405470),(1548,9335065929974743187652),(1549,1148557009039925461),(1550,1040432680939102358),(1551,8781713156154913759408),(1552,101167217803412),(1555,12148088980),(1556,77380587570814084632092829),(1557,1040435979876712614),(1558,47834460635158),(1560,9408911461862038323398),(1561,1837528577726980174),(1562,887308094182588581),(1564,15503769769),(1566,1842018980395655174),(1567,563003285440069692),(1568,77380587633871626241040558),(1569,563017029805056045),(1570,53332622778385),(1571,9003029034199143522468),(1572,807167736690847856388574085126),(1573,572010484829167638),(1574,69824827367446),(1576,35738289143837),(1577,68723839320093),(1579,103912372183072),(1581,127008023060646),(1582,53332622876701),(1583,69825498677277),(1584,140754200461481),(1585,1139538264241643693),(1586,118211795820692),(1587,140204712976574),(1588,4021858626415561875526),(1589,1153061705090981983),(1590,1067469673342738564),(1591,572025879535558743),(1592,563003285574426644),(1595,8560118009301033877637),(1596,591805464962424588981860171977),(1597,1107989974488645798),(1598,136905573990569),(1599,139104999973084),(1600,140204713132220),(1601,9335178535359395307677),(1602,9187541525227841986773),(1603,9261364524271848161428),(1604,77380587633871625771253917),(1605,9408979023550479843517),(1606,572010485164728352),(1608,9445746396616023679136),(1609,140754200223957),(1610,954875284611965093),(1611,9445872504003465158832),(1612,139101979811997),(1613,1153060606586691772),(1614,995412079304810661),(1615,604186074354930022499361554629),(1617,4058752127208774099017),(1618,1153060607593193645),(1619,1013427027637182621),(1620,463918595878494230),(1622,563017029335531597),(1623,1918587496001439842308),(1624,2804224892711754342406),(1625,9408852905719624155286),(1626,9445746397714998100125),(1627,15053115172981817532478),(1628,69826371084375),(1630,53332622811168),(1631,240187571441019956135555612716),(1632,136903760986196),(1633,16980582569),(1634,191870819483724),(1635,69825498456124),(1636,3837386691974174941191),(1637,1825617434191872281639170223775790),(1639,15973802153),(1640,1071984268623061157),(1642,18135842874295424141901830),(1645,563003286044024861),(1646,140204712665279),(1648,122060287959187),(1649,9076667380160198443158),(1650,9445872504003465126064),(1652,5192923329947888899567644306800796),(1653,1062977068563013765),(1654,572004986935435337),(1658,562996686692458525),(1659,9408965512754617893036),(1661,563003286044188737),(1662,563003285440184340),(1663,9371909829592087273534),(1664,963883583378350217),(1666,459421593857802316),(1667,314474553411819013518439956524),(1668,9445881521099197178046),(1669,73753182904654541010337960),(1670,69823350931504),(1671,9335065929974877429893),(1672,121501739794500),(1673,626473226745202399219209117778),(1674,562985691710398512),(1675,33551012259561783922475052),(1676,8117414157133615939717),(1677,69827377872961),(1679,9408911464061128679632),(1680,68726725238869),(1682,69827377856572),(1683,572025878662881333),(1684,162179173105668),(1685,2576175538225075449395465706487852),(1686,4058752127208505663561),(1687,810742502202318997),(1688,68723436593188),(1689,572024229798355023),(1690,200664764760108),(1691,2109625644049131898388847865774084),(1692,436896997912928321),(1693,19647184611749197334495236),(1694,68726725271643),(1695,68726724976693),(1697,1787940598146211846),(1698,963883583378350231),(1699,990910679573217413),(1700,436895898468458528),(1701,1819524072808636460),(1702,563017029469773901),(1704,1139540463197888669),(1705,35738289143825),(1706,554003234286264358),(1707,33551012273072582468943916),(1708,702640713217327184),(1709,436884902143926289),(1710,436895897461628957),(1711,121502545084448),(1712,14647097629632178044934),(1713,4021858607171692167176),(1716,9408979023552627589310),(1718,572025877991931983),(1719,12839492374438441771036),(1720,68725584339004),(1724,626471413061253009550160543838),(1728,1148522370530853014),(1729,2576173057811192995662985037332508),(1730,9445872497403441954844),(1731,1783494178157273166),(1732,139101711401124),(1733,8523409190730717511876),(1740,1148541615004565708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614020,get4 s2614020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc317824f0ea1 0xdc444480dd0fea 0x159c25c844f090e 0x22c2338695090a) (w 0xdcc1a982a3113e 0x1fc4019821106b2 0x76e0e382528117 0x93e37585370665)) (q (w 0xa8e38c84350afd 0xcca1acc725091d 0x640a94373953e 0xb24366825b038e) (w 0x3143968d8686f3 0xdfe237846b017a 0x5144fc87251419 0x1fcc3fd87ed11fa))) (q (q (w 0x13c43aa8379117a 0x37418284691b0e 0x10141bf8a570d52 0x113c24380371662) (w 0x2f4062894e86f3 0x22842368c430d62 0x2cc401b81ef06f2 0x1aa44438889090e)) (q (w 0x22c0198003089e 0x28443c43798422 0xdfe0bd88131086 0xe7205dc5d70175) (w 0xa741c082c50c1a 0x32dc02b83df075a 0xc3c02c86430dde 0x1ebc3f98d6f0e6e)))) (q (q (q (w 0x1cd4050873b0f2a 0x1cac39487330e5a 0x31419880371002 0x11bc24380bd0186) (w 0xcc001844f1112 0xde4108808b0492 0x2843f940038ace 0x15e12483311002)) (q (w 0x31401b873511c1 0x22242378487017a 0x8440458033089e 0x28400187fa8143) (w 0x273c1878d828007 0x305a050c56707c6 0x159c2d2837f0d5e 0xa7406f8038853b))) (q (q (w 0x17d433a81888073 0xca14ecbbf0bbe 0x113c243808b0142 0xa3401c40a18422) (w 0x3741ab8377006a 0x113c243803706e2 0x8c42f58ce4806b 0x1fcc40087f50e3a)) (q (w 0xcc44480a1006a 0xd600183790422 0x1bba01cc8f70245 0x331a050cd4b13fa) (w 0x1de43cd80a1058a 0xb7a050c37d07c6 0x113c243837106ee 0x28469c87968247))))) (q (q (q (q (w 0x2b344e787fb09c6 0x113c243803707c6 0x44c3f640a19112 0x13cc3f984e11002) (w 0x48c1bc80a10ff6 0x84400180350066 0x48426640038116 0x28540e88cb70c86)) (q (w 0x2f4235835519da 0x11b42438037187a 0x1940424035889e 0x15c02c87dd088e) (w 0x10b202bc37106a6 0x15b409a83fd07ba 0x1fd402b87fb0ae2 0x1cb439987ad006a))) (q (q (w 0x11ac2438037187a 0x222444f80bd018a 0xc1bc82110066 0xe047844f0116) (w 0xd62019c3df074d 0x8644fc4035828a 0x1a7202bc127140a 0x310202cc66f0bc6)) (q (w 0x338c51940858646 0x12045c23f1336 0x3232002c1ef0392 0x29c073408f89e2) (w 0x48668081aa8143 0x268a091c66f18c1 0x1941a8412782b2 0x86630b85b68423)))) (q (q (q (w 0x164216fc61d0c71 0x6f21a8c5f50bbe 0xfcc1b743598c06 0xd1e0a0834686f3) (w 0xdfe2ca8c6d0b21 0x16542c8802718d9 0x9040ab81bc8703 0xf621cec26904ca)) (q (w 0xf3e28683b18a3a 0x15a1efc1ff12b1 0xd7c2c94057828a 0x16241a843e78bee) (w 0x45c30d815487d7 0x55636282e712b2 0x48216cc50b05b1 0x9142cc8417022e))) (q (q (w 0x2ee0bd8c1d0176 0xe62090c30d06e5 0xb9e1e283c9081e 0x24321b9c60911f1) (w 0x27ec00743c58032 0xea401785aa87e7 0x13ec27488d4805f 0x100e2f1893687ef)) (q (w 0x101e343829113c9 0x17ca215c2b714ed 0x17e431c442f9a6a 0x105c680448f8c32) (w 0x130e624856c8973 0x18f2262c43f0b05 0xa3402b44c7887a 0x132627f87ec80af)))))) (q (q (q (q (q (w 0x5ec3e983b70355 0xdce1b88372876f 0x2112265c88310ed 0x107c1d344eb8e36) (w 0x1416270889e89fb 0x19d463f865f06a1 0x147c4b388148a6f 0x10fc1ec455f89c2)) (q (w 0x1ae42c3c4350adf 0xd222d0cc7f0faa 0xa3411885fd13de 0x169621483aa8b47) (w 0x3102042c08514e5 0x29cc16d81b30a16 0x30c40c41b38d6e 0x1a1c1478b9085b7))) (q (q (w 0x14ec44145f18fe6 0x1bdc20c8a728c5f 0x12d45d6465d8d6e 0x1ace15b825a8d3b) (w 0x1ad613e89791711 0x1b1e11b8a411351 0x1b4663385fd11fd 0x18ca395c6150c75)) (q (w 0xbc464d47398c2a 0x16440148c3506de 0x19d42fa85cb0b1e 0xc3ff473b8b12) (w 0x7cc47c473f8be2 0x163c0f585948e83 0x5942ca41eb8cea 0x326c1b7474386ca)))) (q (q (q (w 0x1ffa3a4c1650e8f 0x1ae4588474b8be2 0x8ac3a6ca230c6a 0x163c1af8c3505e2) (w 0x19d42c485f50b22 0x107c48c474f8b7e 0x91c13e89ef11ea 0x4ac348817b1222)) (q (w 0x168a3aac23116be 0x2e6c1a5861714aa 0x8c445d87550ff6 0x1ff43fa874f0b7e) (w 0x231a2d1c73f0492 0x1ec52a84cf0656 0x29cc5b2865d0c42 0x1a2433a8bcd0632))) (q (q (w 0x1b143fe85a31006 0x130c61e879880f7 0x18f2261c44f08da 0x2c841af83d90866) (w 0x24222d1c58f0d72 0x2c823aaca550c2e 0x19d44cb4757962a 0x2c5432f85a28eb3)) (q (w 0x168e2fa86751446 0x2d923adcb210ea9 0x1d7666e8a550c42 0x20ba3afc6210b6d) (w 0x168c2c8858f0e92 0x119c33a85890bea 0x1dde03d873f0b7e 0x16fc3bb82e10eb5))))) (q (q (q (q (w 0x5741f5475b8e7e 0x16fc2d143eb8cfa 0x1d6c428883305da 0x1d2203dc07b0e7e) (w 0x1cec2c8858f05da 0x2b2c33a85890bea 0x1d1c2c747498b7e 0x16241a885f502be)) (q (w 0x1ff42df84670cea 0x1d1e233839b0e92 0x1d1c3fe82310ea9 0x119c03d839b0e92) (w 0x1c6c3a5873f0b7e 0x17742d1885280f7 0x17c638d85f110a6 0x18f239fc5a30fe9))) (q (q (w 0x17d44688ce907de 0x16fc39f47478cea 0x17c62f8871b0006 0x17d45cd89d70ff5) (w 0x1fd43f787ed119a 0xbcc17080030b7e 0x1d2c00185c30be2 0x17c417687f100f6)) (q (w 0x197c4a845f18e36 0x17d44688a2309c2 0x1704001473f8cea 0x1ee03d85f10e96) (w 0x168a2f8c601118d 0x111439e45a38bba 0x1d2627080868e7b 0x1d2e18e868d1915)))) (q (q (q (w 0x74c0e68c9b0e99 0x16242c88d0b0b1e 0x170c42186750bea 0x1fca3a6c5bf030e) (w 0x17f4035407b80f6 0x6f40bb875e80d7 0xd7c34c41778d12 0x1cae219872a8d33)) (q (w 0xf6430b84330c65 0x288c58a86b9037a 0xebc3a047558bea 0x254c30b86330c6a) (w 0x318c2c7835f0eaa 0x170c41d88430b12 0x17d433c85bf0b8e 0x1d06227846a875f))) (q (q (w 0x1aec57e83590dc1 0x2bf23aac6df0cbe 0x1a443718b090cbe 0x1ccc57d89428eb7) (w 0x331c62582b901c2 0x2ee23afc0bd018a 0x7cc31a47778c2a 0xbec30d8b588ef3)) (q (w 0x7f43bc477b92b2 0x1df60e6863c8ef3 0xeee68585910776 0x1e062ed858916fe) (w 0x327a3c1c50516f9 0x16245bf8bd30f02 0x74c2c847818bb6 0x195c32c8a231a16))))))) (q (q (q (q (q (q (w 0x176c38985f50cea 0x176c1dd872e8f13 0x288c30e89588777 0xeec219865f0c66) (w 0x1e0c19887f51216 0x1e2434d8b7d0bea 0x1e0e2ed86750e26 0x19d422786b71521)) (q (w 0x1df42c847898bea 0x197c589877d9a16 0x19d437086dd0a26 0x331a3c6c5dd0bea) (w 0x20543c68793856e 0x1ec3c4887f16a2 0x342c0e685908f13 0xa9c14b8b888f2b))) (q (q (w 0x288c28f81cf05fa 0x197c3338589177e 0x18cc0fb87950cb2 0x19d4438873d088a) (w 0x1e6642985dd0bea 0xadc3bd8cc710fd 0x1e2406188150f1a 0x20d403d83270f32)) (q (w 0x1b8a3c4c78310a6 0x1c5a289c6b90a26 0x1c5e38c887109c2 0x1b8c32f89a50b1d) (w 0x17742fa86750e2e 0x21fc29c844f0f26 0x1c64438807b0e06 0x1ec381887f0ebe)))) (q (q (q (w 0x1e2441a871910e2 0x1c5e3f7878310a6 0x1d7e34384b70d35 0x191c11d82391a6d) (w 0x1ba418489fc8f07 0x25141d447898dda 0x1e6657e81bc8f1b 0x32523cec65f0d76)) (q (w 0x197c39785911936 0x17d4389866d1446 0xcc454847a18bb6 0x113c242875f0a3e) (w 0x1c4c33685db0bea 0x2df423387a10daa 0x1d1a36ac7170736 0x1e540e9802917be))) (q (q (w 0x1624685858f0b22 0x1d1e2fa86750b96 0x21dc438844f0c5d 0x1b54233839b0e8e) (w 0x18246bc462f8e2e 0xdbc1f685270c6e 0x16443ca82fb0052 0x172c2c48d0b0b1e)) (q (w 0x17d433a839b08ce 0x1a9c39b45278a72 0x205429384ca8e8f 0x21fc29c807b16a2) (w 0x1b54438862f0e06 0x2342265c44f0e2e 0x149e38c844f0abe 0x21dc2afc377181d))))) (q (q (q (q (w 0x21fc32f8d0b0b96 0x147c17d8bc1177e 0x1c642fa8675089e 0x1b5441a84cb0a4e) (w 0x172c5bd462f8e2e 0x29241a9890c8e2f 0x2efc35d82fd03a6 0x17d403d83270a0a)) (q (w 0x30c29382b70e32 0x132c3178835102a 0x1aec1ac44cb8daa 0x1b6c32f8d0a86b3) (w 0x149e69481728a0b 0xd6636f83590dc1 0xa9c17e462f92b2 0x180c11189a285fb))) (q (q (w 0x1b5618786ee8447 0x94a310c6211401 0x136c232475f829e 0x9144ad82b50166) (w 0x136e02881948167 0x343a3d1c23f14d1 0xa2403c47a58946 0xf9e2ee83e680f3)) (q (w 0x325a2c6c67d0b19 0x19e464147a78e32 0x1a76337869c8f53 0x1d0a1a8c67506a1) (w 0x1c6439e47438cfa 0x1eb63488afc8e7b 0x33da3bbc5d50eed 0xa3409f47af8d1a)))) (q (q (q (w 0x1dee381877a827f 0x7523d9c6750c5d 0x17641db41d58512 0x17663318750876f) (w 0x2ea0aac70302a9 0x1a240d940bb8bae 0xebe1d7874c8367 0x2dda1ddc66f0775)) (q (w 0x35413286790a4a 0x162c351474d85f2 0x1b6c258865b08f2 0x19b44f586570a2e) (w 0xc4658458b8e2a 0x1c5616a8cf48d47 0x6ca0aac2f902a9 0x12d445f41b38e0a))) (q (q (w 0x132e52784ca896b 0x1d462fa8be31445 0x12d2265ccc30995 0x1ffa25ac687051e) (w 0x198c14244cb8996 0x197c37147b58cae 0x2ec20b8d448f6f 0x1b8a05dcccf1872)) (q (w 0x62627083530312 0x288c0de865f18c5 0x18cc0fb8953162a 0x18cc30b89528f73) (w 0x5941b7843f1936 0x172c2c487170b1e 0x1f4e2fa87190cf2 0x1bba3dcc7b90e79)))))) (q (q (q (q (q (w 0xf7439347d5943a 0x7d426786fa87bb 0x177410b86350a52 0x186c5fe8bbf0bea) (w 0x1c0c35b8a2312a6 0xb6e16d8838842f 0xe72294c71317b5 0x26cc3ad439d92a6)) (q (w 0x17d42c481610b1e 0x2a9400185bf089e 0x1c9e265867905f2 0x113c480818908d9) (w 0x62626580030b7e 0x1d6e41285c310dd 0x1fbc416c5c30ff9 0x132c0018727106b))) (q (q (w 0x9743ce8d128e4f 0x162438b8c630b1e 0x20de2fa86790d22 0x2d4440285c31025) (w 0x113c39388370eb6 0x1ec19382970b7e 0x1c9e26580030d2a 0x23fc63382171595)) (q (w 0x17d40c4483795fe 0x200c39380b704be 0xa5c33c8003106e 0x132c34a807b064e) (w 0x1e743a8425f88ce 0x19e4348858918c6 0x20ac2e1887a8e4f 0x2b2c22287b88ea3)))) (q (q (q (w 0x16fc38c85f50e4e 0x1ec19382970006 0x97e12f84cb0d2a 0x130c27784e30f2d) (w 0x130e2278489006e 0xf6428982db1201 0x171c42b87770d32 0x74c2c783531056)) (q (w 0x132c00185bf1a16 0x19d42fa87170b12 0x35e420289808a27 0x1ec2278539127e) (w 0xf62393c6e30d4e 0x162433a87770d32 0x20de3bb83d88f73 0xdba429c6570d72))) (q (q (w 0x186c31943ed87da 0x85c511844512a6 0x21ce2fa86b70e06 0x16fc3ca8a650a25) (w 0x17d433a84cb0006 0x1e745a747958b12 0x163c1a98c6312a6 0x1eb434885f50cea)) (q (w 0x1c0c3ca48778b12 0x195c5a745138a26 0x113c685851303a6 0x16242c783530e2e) (w 0xc2df85f50cea 0x195c10c45138996 0x254c2708779177e 0x163c1a9873f08d6))))) (q (q (q (q (w 0x1de62fa86750b12 0x85c3cac5c7109d 0x214a10bc875104a 0xbe442b8b4f0d32) (w 0x1c0c41588190b8e 0x85c235877909e6 0x16242c783530a26 0xc2df844f08ce)) (q (w 0x85e2fa86750996 0x15b404f803707b9 0x3042978489090e 0x11b4235801706a6) (w 0x1d441cd8c1509c2 0x113c10b8acb0eb6 0x1e52060c4cb0006 0x195c35c88250f72))) (q (q (w 0x6fc0e98b4f0e4e 0x11ac27087170b36 0x19d42c4858f06a6 0x113c00185bf0bea) (w 0x342a10bc4cb0182 0x19d42c4821710ee 0x132c00185bf0bea 0x130c4194217889e)) (q (w 0xf7600184050b3a 0x130e32c866704fd 0x342c1a981d3169d 0x1764261858f0b22) (w 0x1bbc18285f50cea 0xe6c12f85bf07ba 0x122406e893f1596 0xc10b875b0a72)))) (q (q (q (w 0x1a66265844f0182 0x22c05b82630311 0x16fc6c4858f0cb2 0x1b9c2fa867504be) (w 0x14e424480dd1596 0x30400182170eb6 0x22e34c84cb089e 0xbe415085c31009)) (q (w 0xd4c4808b4f016e 0x97c36285d90116 0x14e424480dd16a2 0x30400182170eb6) (w 0x1a64265844f00f6 0x30630c83d88117 0x3054319850b0a36 0x16fc5658751088a))) (q (q (w 0x2c4210bc7190bea 0x214c3198b5b0a16 0x163c3e9835f088a 0x119c10b85890a26) (w 0x19d426580030b7e 0x85e04587190bea 0x162438b81d31a15 0x1cf41028d0c84bf)) (q (w 0x19d42df825f1596 0x1cf2150c2b70bea 0x254c565844517d6 0x85c39f82a10ef2) (w 0x113c2fa808b0e32 0x132c001807b0b7e 0x15343ea84868117 0x16fc2278691061e)))))))) (q (q (q (q (q (q (q (w 0x319c03588fe842f 0xd740bb406b8e06 0xc143774177822e 0x23e43338609050a) (w 0x12241b880dd0b72 0xa8629c8691127e 0x2d3c4eb89591031 0x29b43d6879d10ea)) (q (w 0x22c093844f0d22 0x17d42c4858f06a6 0x132c00185bf0cea 0x144e045806b1072) (w 0x1ec28982170005 0x30a210bc4cb0b12 0x144e38c85f50a3e 0xdbc1ec84450e71))) (q (q (w 0x144c2d0850b0a36 0x163c0af82170e32 0x16fc23385890e2e 0x132c03d83270006) (w 0x85e2fa86750116 0x3054289c4e10565 0x1a6603d88030b43 0x1dec27089671021)) (q (w 0x21d43818c15118e 0x17d433a844f0d32 0x8144b8863c8d33 0x201c09d87278676) (w 0x231c0aa84e1056e 0x20e400388310e06 0x16fc03d86c50d32 0x17d433a84cb0006)))) (q (q (q (w 0xe8c1ee40078116 0x24fc1878b790dde 0x1ec001844f0a72 0x53419441558996) (w 0x11bc15b835304b6 0x19d4045844f0312 0x167424341898bea 0xc3c2a686ef0747)) (q (w 0xc227815510de 0x1c10b84cb00f6 0x1ecc10d873c800f 0x1c643f687f50a3e) (w 0x62406187fd0b82 0x85c04584cb0006 0xe72003c7f1000e 0x29c0fc407b8cf2))) (q (q (w 0xbe44a9802701b6 0x19641448089184e 0x119c0ae83510652 0x6f2003c0070116) (w 0x22e33c8953150e 0x1a6a06dc3711291 0x17d41dd41558966 0x6262c485290e26)) (q (w 0x7ac36b8025170d 0xd8449c81550e5e 0x2df464284b683f3 0x1e0210bc5290bea) (w 0x17d45be8217116e 0x85e2e686830e26 0x172c2fa825f1821 0x143c29083d885f3))))) (q (q (q (q (w 0x17340fc82168653 0x16243ff87f70d06 0x7e600388d3090a 0xd46066845d11d5) (w 0x162a1cec31d0cb9 0x47c40143bb851e 0x87208fc52f0a72 0x4d43f687dd05e6)) (q (w 0x2f2210ec12b0262 0x1d7445643dd8a4a 0x162e30b863a8997 0x24e40f580251489) (w 0x162429285cf06c2 0x270c012847a83d7 0xd042c5461786da 0x32442ea875514aa))) (q (q (w 0x1c7428b8691088a 0x1a442ea87548b17 0x176629c85d88cbb 0x19dc35b888f1139) (w 0x1b8c0e987168d33 0x2b5c2b941d38bfa 0x1b5e11b82848d37 0x1bbc10384011609)) (q (w 0x1e1c18283391206 0x15cc65e84e103a6 0x200c29c85d90ae2 0x1bcc00387f70cee) (w 0x2c6c34c41d38fe6 0x319c5de88ff0a5e 0x32243f645d98d6e 0x1c2ec87f68e73)))) (q (q (q (w 0x1fbc0e9873f8e06 0x345a0e9c7f3026e 0x230422a888d080a 0x2b3465e8489091a) (w 0x1cfc401475b8a72 0x74c06e81370eb6 0x1fc43f982970de6 0x1b5a0e9c6950fde)) (q (w 0x295412a89ef0302 0x1cfe34882b705e2 0xa1430181810379 0x1a9c35d86ed060a) (w 0x1a4436f86e10cc6 0x132c401871b0eb7 0x1fdc33b857109c2 0x1c0e9873f023e))) (q (q (w 0x4c43f6475d8fe2 0x23443c0c5250ef3 0x19dc3c0875a8f0f 0x1c3fb873f023e) (w 0xe761ce83288eb7 0x1a443ad8803115a 0x1cfc00387f70cee 0x1c3c087f68eb7)) (q (w 0x1bbc2de893e8f03 0x3c0c18119111a 0x7ac25e89cd06a2 0x1a442b384850b12) (w 0x1cfc08f80070fee 0x200c09587f101ba 0x1d6c38387810ef2 0x1a543f880dd0eba)))))) (q (q (q (q (q (w 0x345a0f5c1f903a6 0x200c460888d0d62 0x15cc27083fd0996 0x1fdc33b8571197a) (w 0x16f62448455000e 0x1cfe00387870fed 0x1dac2e784570fe9 0x1ac430481ef0b6a)) (q (w 0x1c1c40188c1111a 0xadc2c485bd0e7e 0x95c12a814f02a2 0x1224246889706e2) (w 0x1a440e9811f03d6 0x47e0fc87f10fde 0x24e20e9c151053d 0x5340f5c5890b9e))) (q (q (w 0x145c33b82f883f3 0x47c3fd80070fee 0x16f60fa81bc823f 0x1cfe0bd8691145d) (w 0x2ee146858b0175 0x182447c85991359 0x190444686e9060a 0xa8634885390542)) (q (w 0x150c22a86af0999 0xafc168876e899b 0x96c0a68536857f 0xadc00387f70a2e) (w 0x1a4438c85d70eaa 0x1c3fb85170cee 0x306a168c11f0fe2 0xa82068c1b301a2)))) (q (q (q (w 0x9520d9c17b0ba2 0x1ac40145378472 0x47c16887fb0366 0x96c0e0833a80d7) (w 0xb1c39c411f858a 0x2eda168c677056e 0xd9c1ec458b8286 0x1ce61828cb68d5f)) (q (w 0x1c4c2428c61042d 0x85e33685290966 0x30aa3aac77b11e1 0x1d14064475b82d2) (w 0x38422b40c98e52 0x5412947298e5a 0x27c07082d10192 0x1cdc62689a90d4e))) (q (q (w 0x1c3fb89cf061e 0x2ea070c54d0fe2 0x19dc24282f90cee 0x1fcc00387f70a2e) (w 0x1ac401871901c2 0x1ce414240bb8ff6 0xa7c0b484250eca 0x540088adf075a)) (q (w 0x122406e809f0192 0x11341a9893f01f6 0x1494475847b0cd2 0x1c3fb80b70fda) (w 0x29f456340e18a72 0x1ca414fccbd0ae6 0x38405f80b90262 0x12141cd85c7097a))))) (q (q (q (q (w 0x1a4429c85670b36 0x192412940e18ffe 0x148439583d885a3 0x64432e82050a1e) (w 0x19dc38d874f14aa 0x7e63f781f90baa 0x356c3778903162d 0x4dc1878b79197a)) (q (w 0x5a40c081f90fe6 0x3843fa85d50542 0x1fdc03581b30fde 0x2ec29c87f1000e) (w 0x85c3fb406b9006 0x342035c06b000e 0x1ac00387f70cee 0x1c1c1ce84ca8177))) (q (q (w 0x1762068c6890cee 0x3443f98703026e 0x1fec03580070fee 0x13dc46a406b8176) (w 0x34606e8c4c8177 0x1c5a070c77115ed 0x176c59c41f98cea 0x1774605892a842f)) (q (w 0xbe633b85f506c2 0x19dc287845b08f1 0x132e2088638873b 0x32a290c8950195) (w 0x143c2fe83190d1a 0x12143a588ad1546 0x132a2ecc5670cee 0x23fc4a386d9039e)))) (q (q (q (w 0xf6406586191882 0x22ba265c68d0d6e 0x197637386c50a1e 0xc8c2fe84cb118d) (w 0x121432e80cb11fe 0x2cdc2b38677000e 0xe4a065c5d90d1a 0x172c12f44cb882a)) (q (w 0x1914243425f8bea 0x1fac21c86388bb3 0x8c414983488cbb 0xbc418c8c8a8527) (w 0x19a632488828633 0x10442fe81cf0c71 0x5562f381548823 0x1cba36cc65f1445))) (q (q (w 0x1ae4357470788ee 0x2efa14ecbbf053a 0x185423b86af0d72 0x14a42fa8b8b16fe) (w 0x2dc04344778cee 0x18e2043c6770902 0xa8e21a82a30832 0x10662cb8d2f0901)) (q (w 0x10d431c861d14a9 0xb7a2cbc2e11642 0xb7e1708a551642 0x1a345ac8411128d) (w 0x154c5de42e18c32 0x145c60a88028823 0xd6652a83588e2f 0x49c08b8c010379))))))) (q (q (q (q (q (q (w 0x177c2fa865f0d76 0x1ce621f8638824f 0x145c5df81270539 0x14bc3048d2c824f) (w 0x1d2e63589e68e8b 0x3623a7c4310af1 0x10ec2bc475d814e 0x197c5f14781895e)) (q (w 0x2efc45388d116fa 0x1a7a3c3c5db0bea 0x306234fc687051e 0x19dc357832b17ee) (w 0x329404547958a2e 0x1cee3e9873a8117 0x1e1c3d0859705b1 0x2d6a3d9c6750bea))) (q (q (w 0x10d416c83d90d72 0x177c11887a70c7a 0x23fa3dcc6750bea 0x32c41247d38c0e) (w 0x1e6c57d47d5864e 0x1de63bc85708fd7 0x201e21284f70ae9 0x1caa412c2070671)) (q (w 0xc34412472b8baa 0x20743ea882a904b 0xb7c1bb84fc8fab 0x1abc2df881f1063) (w 0x1414413835306c2 0xbc4176825f0832 0x234432f86610d72 0x214e2fa8677177e)))) (q (q (q (w 0x14e442984e113b5 0x20741ee88050faa 0x20c442b47d58bea 0x1d441a983610d5e) (w 0xbb412f841910f6 0x197c33086b905e2 0x22bc60a8bbf11a2 0x17d433b80070d8a)) (q (w 0x20c42708bc49063 0x32c098881890a7 0x32e42988310a4a 0xb7c20f84391ab1) (w 0x2bd4508443987ba 0x10e4421883b13fe 0x21c12f83610d5e 0x17d448b86770492))) (q (q (w 0x234435c86610cae 0x2efc35386ed060a 0x13f221cc0cb0a72 0xd4c31c882f14c6) (w 0x141420c8b210bba 0x19dc17682f104be 0x198432f88d10bea 0x10e43f98bbf0d76)) (q (w 0x2efc35386e90c12 0xca221cc0cb0a72 0x1d5c31c44fd85be 0x288c35386e90c12) (w 0x1fcc29c85f509fa 0x138427ec56d083e 0x10e606585390872 0x197c17882ed1a15))))) (q (q (q (q (w 0x14162fa8bbf11a2 0x1414270853909f9 0x32c21c85bf075e 0x1ed2065c6770faa) (w 0x27fc18280dd02d2 0x209c40f86ed1422 0x1a9c24286a513aa 0x62c16843af9596)) (q (w 0xea44df89ff1106 0x121443d885706ee 0xd8456583af198e 0x92412f808706a6) (w 0x305433b80070d8a 0x234415b8bbf0cc2 0x29241318480810f 0x84c32e418b8cee))) (q (q (w 0x1abc30e833b040a 0x22c6c2813b0316 0x17d436286a51072 0x2efc35c8661182a) (w 0x2efa045c8d1056e 0x1c043808b0e8e 0x21e3fd80cb0a26 0x305446382e10651)) (q (w 0x32e11081bc8117 0x1e6a0c5c1831855 0x15cc65e8a7d15ae 0xcec19a820d1a96) (w 0x6d43c242218a72 0x115c06f8728836b 0xb46662850681bf 0xb2c4128a7d1609)))) (q (q (q (w 0x4ec29c82210d36 0x21c38d87f28443 0x7bc30742e18ace 0xdc3cb43298dd2) (w 0x123201bc4870912 0x220c1bb86450452 0x1fbc11088028453 0x159c0438cbd0e06)) (q (w 0x23e2110c53b05c2 0x200a1d7c5cb0306 0x1c36282d10d36 0xebc00742d1997a) (w 0xd444e687fd0c12 0x200c3f688831972 0x121425e84550fea 0xdc427085670d2a))) (q (q (w 0x15c41688455090e 0x98c12d87f085a3 0x194437180b7056e 0x36242c7814d0cbe) (w 0x17d416883610bba 0x15c427086770e06 0x14ec1108567010e 0x1bba043c2e1026e)) (q (w 0x34cc3cf42218626 0x8a432084550ec2 0x2a8466542d19106 0x2a5418789431206) (w 0xd4638d8be885c3 0x107c2098d5f0539 0x1c6c11883510c6a 0xd6a14ec5f50bbe)))))) (q (q (q (q (q (w 0xd461d583a70026 0xebe1a8878b0a61 0x1fca0a9c01502a5 0x2d7a14ec087053a) (w 0x22f43f9829d0256 0x148214ec087030e 0x2bcc34c877b05fa 0xbf634686770e06)) (q (w 0x10e62f283610785 0xc9c2b3848505f9 0xa742b884e10492 0x32f4170857285fb) (w 0xbf440182d10d36 0x92403587fd197a 0xb8614e8087030e 0xa2417b83a112a5))) (q (q (w 0x21c044868d047e 0xb4427b857085ef 0x5e446e807a85a3 0x1e8c144827b11fa) (w 0xb2c19b407b81a2 0x15cc65e8ccb13fa 0x223437788850c1a 0xb4403d83051206)) (q (w 0x1fb414e8187159a 0x200c04382890e9a 0x1ee17087f105ee 0x21c03d81b30ff9) (w 0xb843f882f71006 0x1ee14e81370a76 0x10e2041c0830ae1 0x1ac3fe40d180ca)))) (q (q (q (w 0x138415b87268367 0x1adc2fa8c151446 0x1ae1f5806a8597 0xb4643d85c110ad) (w 0xb8641985c1105d 0x17d433b87030115 0x1ff42e087f48117 0xa1217ec07b05ef)) (q (w 0x199c32c84c30336 0x200c4e787f0866f 0x1b8c05b86b28743 0xfae32f86770ca2) (w 0x1fc41f585250fd9 0x163c0a6808b0742 0x19dc17e83611b12 0x17d414e807b0b7e))) (q (q (w 0x45c0ba81a4853b 0x57404482e512a6 0x16fc043829d0512 0x1ae043806b00f6) (w 0x1ee2cb86af0831 0x1cdc2a686411105 0x1ae03587fa810f 0x197c33086b900f5)) (q (w 0x17d46088c7f05e2 0x1c6428b86770fe6 0xbb43f9407b80d6 0x1ac28b807b1822) (w 0x31fc3a3871680f7 0x1ee03d806b0a2e 0x2922011c02302cd 0x1041df429d86a6))))) (q (q (q (q (w 0xb1c62840418792 0xbf60a1857a85cb 0x49a1d0c63f1945 0x1ae03d806b0e32) (w 0x26d203dc1a10791 0x27c0644127862e 0x106638984ea87d7 0x6f209ec13d1699)) (q (w 0x1afc3d685b506ba 0x292c684865f0d7a 0xd7618e870f0c26 0x320222bc1430afd) (w 0x170c2d344898d6e 0x1164251849689d7 0x20e297808289ef 0x2caa27ec5db1169))) (q (q (w 0x185452d45078bba 0x148635784788a27 0x11da298c93b08d9 0x189c66844778e26) (w 0x15ee0db83d3087a 0x1e7c6c384ed0191 0xf942f940c98e5a 0x2cfc1ff85d889db)) (q (w 0x169e3378c7c8b2f 0x185424989fb0725 0x17662db85b90502 0x179635c850b18fd) (w 0xe52307c6870d39 0xa3447e465797ba 0x1a6602682848cbb 0x1c34dc06b0fed)))) (q (q (q (w 0x1a962a9820e8d3b 0xeee03583bb0ffd 0x1eca359c71d0f71 0x1c7434e885f096a) (w 0xd221ddc3bb0d66 0x1c740b089ef0eae 0x12d61438ac905da 0x1b8452482f10045)) (q (w 0x10ec1af860107f2 0x15543a740238e3a 0x15546708bf285e3 0x116425187a50f2a) (w 0x1c742f287f90d26 0x1fe21ddc3bb0fee 0x1a761dd843b800e 0x1c5e38e866d11b1))) (q (q (w 0xe2c6708b2b001d 0x155425484310706 0x1a7438b87fe8863 0x18042f283d88e2f) (w 0x8403b47279aa2 0x12845a5810f021a 0x15542bf8437081e 0x180c33086bb0e4e)) (q (w 0x35440a286df0c02 0x1a4c2f2871d05e6 0x3042010c6750d3a 0x10d438e85f505be) (w 0x24340a6829c80ef 0x180437082b704b6 0x1c7403b833107b2 0xeec25a80210bca))))))))) (q (q (q (q (q (q (q (q (w 0x1fc2010c4b50fe2 0x1cec5654077896a 0x1cec3fe410f8e3a 0x5ac0ca81e70b52) (w 0x9543cd8051057e 0x1924322845114e2 0x544238846d06aa 0xf643f683fb12ea)) (q (w 0x43c38e87ef0fea 0x147c198807708ce 0x12d401084e10a36 0xeec38b86b30bca) (w 0x8e28d80228043 0x1de254855516a5 0x8435984b50045 0xf642ee84308047))) (q (q (w 0x179434e80210046 0x8e3458b6a8043 0x30c2087c493072d 0x1bea0b5c61f071e) (w 0xa76386877f0996 0xafe5988373090d 0xb7e10682cd0675 0xdce34585571ad1)) (q (w 0x1363bf804d03e1 0xf421ddc2d30ebd 0x82c555449389ca 0x19fc06a88e28417) (w 0x132e1228b20896b 0x1a7a300cb89069e 0x150c441461f8e42 0x255c2c9469d88aa)))) (q (q (q (w 0x96c12a814d0c86 0x1ac42d469f8592 0x1c7c5ed46b3800e 0x1bec29789fe8e2f) (w 0x7e238ec5ad0c12 0x130424341f98bea 0xf8c019472788aa 0x140e1f485028067)) (q (w 0x2f9a011c5570045 0x2f46b047298a3a 0x2f4229846c8e6f 0x1d1e1ca84f68e77) (w 0x29323a6c3950941 0xadc4c8474f8e42 0x15b23afc0b708da 0x155c4ee47858a7e))) (q (q (w 0xf5c2a887468f2b 0x1e5e2f689648e8f 0x1ece27f899113d1 0x1bea25ac5190969) (w 0x155c1ca8417063a 0x19fc23c43958e22 0x115469e84868f73 0x207e2a88bdc8fab)) (q (w 0x1af435f81771861 0x2ef430985d70cbe 0x190424541778e1a 0xa240bc81a28baf) (w 0x278c0248a1a904f 0xcea418c23f050e 0x15d2419c2130266 0x144a41cc42509ea))))) (q (q (q (q (w 0x176c45b4853871e 0x174a43bc71f0d0e 0xd8432945d38e42 0x1a1c147874e911b) (w 0x223e2fb858e8e9f 0x338a446c88d1255 0x1054357489192c6 0x116424c849d099e)) (q (w 0xe3c4f948958d1e 0x19fc596489d8d1e 0x131628a84c4914b 0x5c60b887651865) (w 0x229e0e481c50675 0x2472456c73f1055 0x2b408448af851a 0x135407a48b1814e))) (q (q (w 0x117445240f58222 0x15c41ff842c914b 0xb3c419442d8aea 0x11b41a98748916b) (w 0x1544604446f88de 0x22de288847c8e93 0x3a2f0c4ad0bc1 0x2f5245cc0250152)) (q (w 0x1c3456148bb8266 0x13c44458574917f 0x131e2ff84c69183 0x23262fb85df0c79) (w 0x23361e983d70a55 0x1ca469c50907b1 0x1fa039c3d50a3a 0x2406c42018402)))) (q (q (q (w 0x160c2a8858691b3 0x1314469457d8afa 0x1316251857d140e 0x5522bec9f90699) (w 0x132c1a441558ce2 0x237633782168997 0x15345988a1d090d 0x177421e8b6291bf)) (q (w 0x87c52a875691c3 0x2fd446288d28eaf 0x128c22c867b171a 0x126c26c866a91a7) (w 0x19aa054c0a70152 0x11fc2698895015e 0x19ec22c80a908fa 0x214a054c5890d1e))) (q (q (w 0x17dc0e540af8d1e 0x214e1ec86af0937 0xe4a100c41b0401 0x2c2a20dc77f009a) (w 0x1c3c5de48958d1a 0x1b9644986e491c7 0x72a207c413081e 0x2d8436944138bf2)) (q (w 0x1e2e3c583509127 0x1b7e37186290dbd 0x1d5a36ac5410da9 0x29d42c846e38e36) (w 0x11b400b89608eaf 0x1a2c55848e788d6 0x22ce11a88b291d7 0x23ae30c855d11d5)))))) (q (q (q (q (q (w 0x1bb2057c5cb015d 0x10141d343298652 0x23c629e84210dd2 0x23d629e84210ad9) (w 0xa6436580051661 0x1635488871142 0xa0247bc68b1615 0x23e6349824701c6)) (q (w 0x10e602e83870871 0xee611a87250771 0xf62484c53511a9 0x3446c49118a2a) (w 0x15442aa83d891b3 0xcae2ad832a922f 0x246633d836d15a9 0x2cda48ec70f15a1))) (q (q (w 0x1adc04249218e06 0x24ce2108b40810b 0x24de33b87030109 0x244246bc8d70f5d) (w 0xff42cb493b8a12 0xa9c0e785bc87fb 0xe4c20a8b1c839f 0xc2c18387308b2f)) (q (w 0x1a441c6832c8b7b 0x19f42c48b74871b 0x9dc05a45cf8b9e 0xdfa05ac23f04d2) (w 0x19f42c481610b9e 0x28040ff828486ff 0xe4a0ffc6910302 0x105c2e7c3d914a6)))) (q (q (q (w 0x3433e85890fa2 0x9a24a1c46308c2 0xa9e11f82a704e6 0x16441fa883706dd) (w 0x2cc51d825d0b2a 0x2c33e85890d22 0x2c4230845d0cc2 0x250c2db40b388c6)) (q (w 0x1a4405580b3054e 0x173a055c67d0b12 0x16dc142841701c6 0xabc360800d0fa2) (w 0x162411f80ab0cd6 0x20da059c67d0d22 0xe042ca859107ea 0x33c0538a3b04c2))) (q (q (w 0x1b0415780b3016a 0x2ac33582b1055a 0x19f411f85890d22 0x6045ba81bc8157) (w 0x2ce055867d0b12 0xa040de8261018d 0x19f411f80a703fe 0x1a442c480b30156)) (q (w 0x16440ec826c816b 0x21a2063c67d02c2 0x217c438887f0d2e 0x2184616886a819f) (w 0x31c10c81bc84bb 0x1a4405580b3016a 0x2782055c23f0b12 0x19f40b287430702))))) (q (q (q (q (w 0x113424587f88167 0xf640de86c10cd6 0x16542c8836b0bf2 0x144c0c1800f02ca) (w 0x19f411f86910b72 0x2d62c487ad0156 0x9b40de84651479 0xe4c1c085f907ae)) (q (w 0x240b287430b22 0x297443642198cfa 0xabc335844d0916 0x60c1428305064a) (w 0x2d410c800f0096 0x2ac33e823f0d22 0x2d612e85890f5a 0x3c2dc80491459))) (q (q (w 0x162434880b307e6 0x163a12ec0ab047e 0x17d43ce86df06f2 0x16dc02581ff12a6) (w 0x1a441c681830fa2 0x1624631867d047e 0x9b2130c0ab001e 0x27c41c081ff12a6)) (q (w 0x162413081650e86 0x215a130c67d047e 0xc153c82b0b8e 0x297443142b194ba) (w 0x1fe440080cf0562 0xe340c18285060a 0x374144823f0d22 0x215c51f880a8563)))) (q (q (q (w 0x28fc41543259076 0xc942e3881d100a 0x33c3fb83258006 0x9b417187f91002) (w 0x3c0b287430702 0xa2406e81ff0562 0x8fc2c4825d016a 0x2d613080ab0cfa)) (q (w 0x21ac41f8d1b10d9 0x218c192887e819f 0xac652387f284bb 0x33c171880104ba) (w 0x5943a1838104da 0x30e40c08183001e 0x1a4405a83710b72 0x2ac33e823f0b12))) (q (q (w 0x27bc0c540b584c2 0x2cc055837f001e 0x2d42c4823f050e 0x60c10c800e816b) (w 0x1a442db85b51402 0x33e055823f0b12 0xe34007418b8c26 0x31c2ca80270702)) (q (w 0x19f411f858902c2 0x18ac2bc40278156 0xf541b7858f0c52 0x19ac23284d709a2) (w 0xa1425d80b5055e 0x1f444fd804b0516 0x1624348838d0306 0x1824055867d047e))))))) (q (q (q (q (q (q (w 0x6f4055800f019e 0x15e2063c0270316 0x19ac1ec84d709a2 0xab430a86290c56) (w 0xdac13680b50976 0x16542c883810516 0x31c0b287430166 0x162434881bd0316)) (q (w 0x33c304867d047e 0x1d0c1c940b3804e 0x7fc3e8804b001e 0x162405981810c46) (w 0x2ce06780ab047e 0xf6205ac67d16e9 0x19ac22d86af111e 0xe4c0258285055e))) (q (q (w 0x6f433e823f0b66 0x2cc2c487ad016a 0x270205ac6150d22 0x270c00740c78306) (w 0x31e0c180c7019f 0x162405580b50b72 0x33a05ac6910166 0x16da067c00f02ca)) (q (w 0x2cc0558589018e 0x1d0c00740b38d22 0x162405980b5071a 0x2ac06740b38156) (w 0xe4419640b58b12 0xdac58840c78d22 0x27042ca40cf801e 0x9c0de893d019e)))) (q (q (q (w 0x1a442dc85b50302 0x2d4055867d047e 0x33e2c480b3018e 0xdac1ec893d0f31) (w 0x9c00781650b2a 0x2ac33e823f0d22 0xe3c2c480c7016a 0x9e2e580b3019e)) (q (w 0x2ae33e8161188d 0x27bc4c681611505 0x261c51940b38cfa 0x1fda05ac23f1336) (w 0x1abc2c740cf8876 0x40c1fc41818cf6 0x11e428888d88207 0xaea0c1c45b08fe))) (q (q (w 0xafa0c5c45109d2 0x2cc42ce87fd02f6 0xc22785bf090e 0x1024260889a83ff) (w 0xccc37686eb03ce 0x22843548b4907d2 0xd8420942198592 0xf8446a425d8cf6)) (q (w 0xcec19a86d303c6 0x7e2130cba31576 0xa2e2fa81cb193a 0x1b3412783e91041) (w 0x1b3c26086a91142 0x297444384090d52 0xabe2258456849f 0x25b215dc1431769))))) (q (q (q (q (w 0x7d645f8bbd03ea 0x1e5215fc67b174d 0x139465f43258d16 0xcb665e85710ae6) (w 0xb3419981c50d99 0x25941f08c6886f3 0x7bc598437f8066 0x14a21c6c8870703)) (q (w 0x12c087438f8cda 0xe4618d865c821f 0x162a1c9c5150f01 0x12bc46243f38a3e) (w 0xfe635e86a487eb 0x207a178c4a905e1 0x19bc2e9441388be 0x103e2ae840e8877))) (q (q (w 0x168a059c31b0165 0x19d412f44578e36 0xd6638d835884bf 0xd72231c66f0f0d) (w 0x2c039435d8d1a 0x1ce2ae86e48017 0x622232c5dd10e5 0x1c6415141898cda)) (q (w 0x11fe38d85048547 0xa72245c53b0ef1 0x1a442ec404d809a 0x82e1058cca853b) (w 0x21e21cac395072d 0x22fa1cbc8550b82 0x25dc04644bb888a 0xb241a98469047a)))) (q (q (q (w 0x135e2a4876c89a3 0xf640ff8d4d097e 0x30e440083850d52 0x61c2e487c1000e) (w 0xf9c001839b0b36 0x5dc5dd8d988a0b 0x16241f385051006 0x135a0bbc0030b7e)) (q (w 0x200c35481ff1a9a 0x7fa26bc0071002 0x200440184d70a86 0x6640f841ff800e) (w 0x16fc0bb81ff117e 0x61c2e487c1088a 0x5de2cd839b0006 0xc1406e86d70c95))) (q (q (w 0x113c3548a5d185a 0x7fc6a68d0483ff 0x121c2a48cb90d52 0x17e45cd41ff889e) (w 0x17dc08183e6890f 0x135e00388008207 0x1b044fc80f3024d 0x1a4446f84d6824f)) (q (w 0x162400185bf089e 0x2dbc5e381ca8a0b 0xd7c24d45138c9a 0x15e62a680368a53) (w 0x35c46908b3d160d 0xf3622783cd09d2 0x347a16dc2db08d9 0x138428e82db0c26)))))) (q (q (q (q (q (w 0xf641af85f70206 0x113c01386910eee 0x162422280030b7e 0x1042081c50502ee) (w 0x200c0bbc70d0d7a 0x239a081c5050206 0x1aa427f8d4d1ada 0x113c00388010fda)) (q (w 0x4ac688857e85b7 0x170c40e44118672 0x164c1a984111086 0x2e6c1028227039a) (w 0x1be418288ff0bf2 0x1a341fc86bd0aa6 0x104622285bf0e1a 0x12fc1cd82db1005))) (q (q (w 0xc22781030822 0xac601a82b085b7 0x170c1588a471179 0x104416d88030006) (w 0x1c0818801089e 0x35b42bc42b18006 0x21ec16dc6a91a9a 0xc20888010562)) (q (w 0x40c1cd844f000e 0x17b469242b1897e 0xe8e1d18b308823 0x23fc63d44bf8a9a) (w 0x200c5ff83d88a0b 0x40e08187fc8af3 0x18640e683e707b1 0x11142fc86071736)))) (q (q (q (w 0x16762df80fd0b17 0x6640cf8c7b022d 0x1a343ec83e711c2 0x162c47f87ef0b3a) (w 0x170c15885bf1006 0x200a081c0030206 0xda081c1030e1a 0x35346b6854d0746)) (q (w 0xc08186a9079a 0x40e26b839b089e 0x197c4b681f30b6d 0x161c30341178d12) (w 0x1c342df861302ee 0x9cc13c86f88563 0x1af42a981a7035a 0x10fc1b783d9003e))) (q (q (w 0x3bc0ac863d086a 0xac456582270bf2 0xb820d3c70d0b7e 0xcec15b82c90112) (w 0x8cc42187e90266 0x10fc46482050462 0x9ce565887907b2 0x20ba026c6130099)) (q (w 0xcec15b82c90112 0x8cc41d87e30266 0x10fc46482050462 0x9cc2e0885507b2) (w 0x15642a9804d1596 0x1c24280fd11fe 0xc08181a70e1a 0x3414325404d88ce))))) (q (q (q (q (w 0x18240ff8800834f 0x30e4667869106e2 0x5f4401859b000e 0x171c414417d809a) (w 0x9c41741ff90aa 0x171c013881a84e7 0x144c46f427384e6 0x242df890106a6)) (q (w 0x113c00381ff0b12 0x9e600182730492 0x1f3c194854307a1 0x35b41398279187a) (w 0x166c22786a91a9a 0x40c0be81ff0056 0x5f41538003000e 0x5f602681030006))) (q (q (w 0x1f1c4b28c430be5 0x31405e8c3d0192 0x28c0e842798d52 0xe7c2748c2d034e) (w 0x3534227890108da 0x113c07d40a38006 0x215c1e682da834f 0x13422781a7054f)) (q (w 0x28a0d3c59b0206 0x28e2278d6d0d52 0x22b2139c73f04e5 0x1342c4817d0b7e) (w 0xc2e384850206 0x28c13c82728563 0x16242cd85bf090a 0x35342278d6d0006)))) (q (q (q (w 0x69c0be82b10d52 0x13422782a70206 0x7fa051c59b0206 0x162408184850e7e) (w 0x28c0be80030b7e 0x17043fe40a3800e 0x21420bec0a30006 0xb441cb817d097e)) (q (w 0x113c081804d0146 0x1b3a026c003000e 0x130436740a389e2 0x10946a4417d8d56) (w 0x34071874c834f 0x27bc13e41ff8d26 0x13441f4273850e 0x38213cc845107a))) (q (q (w 0x15b44fe81ef0802 0x288a153c8871662 0x19d438d85f514c2 0x1a2c2ab8bdc8563) (w 0xb6e38c8b9885a3 0x2f82170c0cd17d9 0x112c59343978bb6 0x12fe2aa8a6a873f)) (q (w 0x404450451387b2 0xffc59840ff81fe 0x3b40de41018802 0x100626188fd01db) (w 0x304a2a1c2c91aa5 0x914076458b81ca 0x91420040ed8cce 0x7bc2d6427f84fe)))))))) (q (q (q (q (q (q (q (w 0x1ca459241ef83d2 0x116c28489d08803 0x5ec1db829c8b3b 0xede0dd8978853b) (w 0x1e6a06dc0db0efd 0x8fc48d453f8a7e 0x13a427d8aa88b47 0x3b632a80ec8b67)) (q (w 0x15c445080f90009 0x3e629c84e5099a 0x8021c6c5390719 0x18e404b809b0076) (w 0x181c0fa44cd80de 0x184c0bb86fb0b0e 0x28dc5c441f58e1a 0x32e11680ca8b0f))) (q (q (w 0xe5a2dac71f0c1d 0xfdc36543978cde 0xd9403183c887ef 0x172609b897c86cb) (w 0x1994329801d1271 0x174e27887408b9f 0x34822ecc4210ae5 0x183e3e383d10be6)) (q (w 0x1bfa311c4f10b91 0x192e330844d16ba 0x256a326c71107f1 0x7d232ac1bd12da) (w 0xf420fac5570b96 0x9842ba465d87fa 0x19ae27c82cf04c3 0x16b60f081e70b59)))) (q (q (q (w 0x1b2a352c1ef0672 0xf8627a856d07c2 0xeba068c44901a1 0x1c404b43af8ad2) (w 0x1b060318c768ad3 0x4e0098019032d 0x100200cc13b0cd5 0x70c6ab44018952)) (q (w 0x240c54a8cbd0ae6 0xce44de86d51542 0x18e20e1c30f026e 0x186421a86fb039e) (w 0x142c28d83d90ab2 0x1adc63f85f51446 0x19ae4c687f08a17 0x1fc214dc4450535))) (q (q (w 0xf8c4c146d585da 0x1b5e38c890687c7 0x1fc236fc67b10a5 0xa3c46546e5804e) (w 0x13b4238428f8e46 0x1c462b188028dff 0x1af42ad80f11185 0x1ca61608a9881e3)) (q (w 0x233a39fc3e51675 0xe1c1df47418a2a 0x1de614387f08e9b 0xa3411885eb0d81) (w 0x1e062ab80fc8d83 0x2b8c13d83b71121 0x2e221dbc9ef0d26 0xaa60dd83010552))))) (q (q (q (q (w 0xaa2180c4cb0d69 0x18e42ea8587047e 0x1c9401083411736 0xe2459544cb888a) (w 0x189c31d46b58baa 0x14b23c3c4450862 0xbc62aa82f109ee 0x189c48a83d307ae)) (q (w 0xcf40ec86390a5b 0x1c9401089ef0636 0x180219ec693088a 0x14b2300c21f0682) (w 0x8431c84cb036e 0x1c941a78693088a 0x1a4c392833d0c02 0x198c2c3433d806a))) (q (q (w 0xc742ab89f70df6 0x6c61044cb8d26 0x76415481650f96 0x1a4c0108301067a) (w 0x111435a84cb006a 0x59639284a90d82 0xc6c59085dd0f0d 0x1c942658165062e)) (q (w 0x111425486b50d82 0x76616a8d2482cb 0x281c154c3b10b05 0xc0639281451412) (w 0x1fb416a88a11005 0x8440087f1067b 0x1114254830109c2 0x154447083d88763)))) (q (q (q (w 0x1c9414383b11762 0xe0c17843b182ca 0x2002178c3d307ae 0xd0c2c184e1067a) (w 0x59414387f10762 0x1114254830105e2 0x59601087250d26 0x1e041ec822b11c1)) (q (w 0xc04178816507f2 0x1c9401084a90d26 0x8ac2634165888a 0x1fdc08187f885e3) (w 0xe62180c1650207 0x14541e08565161e 0xf5418084af0726 0x24222872507a6))) (q (q (w 0x1754606430182ca 0xf0423d83990036 0x2422283d90a12 0x362a19ec363095e) (w 0xd0c5cb4383870a 0x16044f88a17067e 0x11143928b55082e 0xcf41c186c10012)) (q (w 0x12bc28384af06c6 0x133c2c1433d888a 0xcf4081433f8b02 0x1fc20b2c1650602) (w 0x12bc3f043019456 0x1c942c0841506c2 0x9ea19ec4af088a 0x19a1a1c03f007a)))))) (q (q (q (q (q (w 0xd843df83bf070e 0x51c2ee84af088a 0xd2c3958c788763 0x1c942ee83b10462) (w 0xcf41ec84af088a 0x40c2ce810307b2 0xec63048a5c867b 0xf6219ec1650679)) (q (w 0x12a42188ab70e92 0x1d2459243c18d26 0x1a4c25480e313ea 0x104c24f83d887af) (w 0xfe634984a901ca 0x59419e85dd0781 0xbc455b83b6867b 0x8414685eb00ae))) (q (q (w 0x132c31340578e4a 0x131c2ff85d50c72 0xd41db81b70456 0xf4c22287250042) (w 0xbc40b383e6876f 0xedc14387250bba 0x1d0202bcab700ae 0x13442e43b7895e)) (q (w 0x20c407343c190ce 0xedc053875d0aca 0xf4c3928ca70726 0x2acc3f840e787aa) (w 0x39e07381028827 0xd2c178811d0c4d 0x8c42f580390722 0xe61e98725051a)))) (q (q (q (w 0xfd40c281fd1355 0x117401c8b0f1b02 0x278c06c88d9048e 0xe4c1db8565063a) (w 0x15c0738103194e 0x59419e83d307aa 0x62a01cc7f50e4a 0x15c41f082a7022a)) (q (w 0x1aa42a088870d62 0x15e27889650392 0x1fc2073c0f50211 0x71c12d40f5961a) (w 0x12084c2d31a4a 0x1fdc27883270a82 0x163f887ed161a 0xb0c07c83e1054d))) (q (q (w 0x13e435488a105ae 0x257c59487f681f3 0x3940718131001e 0x2cc07c87f915c6) (w 0x1fc42a08005064e 0x221c21588a0800b 0x1fd4002880081f3 0x4562708b68800b)) (q (w 0x1601c80050ff5 0xd241498a4b1729 0x52c2248a12823b 0x26341a0861b02cb) (w 0x20c450d811d05d6 0x21d418e870f1406 0x280a0c5c23f050e 0xbac143870f02ca))))) (q (q (q (q (w 0x26340fe82dd1642 0x1db42f7876682cb 0x16ac20286110f92 0x2a6c31f86ab0b52) (w 0x21ec27c86d30d9e 0x5943a888811032 0x27bc0ef8a0f02ea 0x8fc1438169131a)) (q (w 0xba417582b70316 0x1a4c5d7886c82cb 0x220440c827309f2 0xbac17481651436) (w 0x5960c5823f050e 0x1c3c418811d1435 0x140b28803063a 0x8fc14387f50072))) (q (q (w 0xbb422b40058fe2 0x163fa87f1000a 0x1fb208ec6b310c9 0x13843fd880318be) (w 0x62e22b87f482cb 0x177433a816508fd 0x62c17987f50072 0x5d4108814a82cb)) (q (w 0x29540b2828d027e 0x1fd401c818b05e6 0x13d4695413f8e36 0x19bc145846282cb) (w 0xa720c5c4770312 0xa44091862d01da 0x3b62c485cd0f5a 0x1fc40e3cd271005)))) (q (q (q (w 0x9ce63788028423 0x162401383030421 0x136436142119002 0xa4e2688992850f) (w 0x62a14ec6210ca9 0x9c10887131986 0x330c12f87a08317 0x24f41ec4211804e)) (q (w 0x342c0de85f7048a 0x1cbc1f6877c84bf 0x25cc12f85f902c6 0x19bc3418bd9096e) (w 0x1aa42e687ad004e 0xc0c4248211108e 0x2ea2153c74f0b12 0x31c56d824708c2))) (q (q (w 0x20fa161c5cd0b12 0x1b0c16182d798de 0xa41b781b907aa 0x18a439785911a16) (w 0x18242b3866f054e 0x21242e682710c2a 0x13c401385890606 0x1d3c41e8211108e)) (q (w 0x3b607685a6854f 0x9c430484a705ad 0x212423b88470b9a 0x2b6a16ec5890606) (w 0x31bc4dc80c70152 0x18a4397859106da 0x211c16e8bd91416 0x182415384770dbe))))))) (q (q (q (w 0x19bc18188490c2a 0x17342c4827101da 0x1272054c74f0316 0x316c1c4845f04ee) (w 0xb5c34184ad171e 0x624294884707b2 0x185442480ed0152 0x9c33783030e9e)) (q (w 0x17342c482710c12 0x190c5a440a98316 0x62438382108317 0x1c4c2fa838f08c6) (w 0x62601385cd0b12 0x1fcc3fc8a471005 0x1fec2c484ab0606 0x8460c488010e9e))) (q (q (w 0xb0c55b82870931 0x17e439785910052 0xc0c2e6866f0372 0x1a0c057825f0b12) (w 0x16242e687ad004e 0x9e33782110312 0x21d40138a4710c9 0x200410887171082)) (w 0x19bc3a783030312 0x13c0a90b12 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,106110992842804),(3,16979255381),(5,8301958159064376705157),(9,468412297619251205),(12,4612122917074501115933),(16,16980385985),(17,1148557009174143191),(19,16711999656),(23,31435871780652443064893447),(25,468425493705203782),(26,123708011643037),(27,252568181091784311385539313736),(28,123708011126856),(32,8560262142083443753095),(38,123703179010133),(43,572025878663045181),(44,1148554809278136489),(53,139102516093015),(57,77380661366789332052598982),(59,9445746393866841956512),(60,127005741097110),(61,574469467897426503481458761893),(64,563000536124137532),(65,1148557008166461472),(66,77380661434359821083853020),(67,572013783363952705),(68,12617949353),(69,17114833109),(70,563000534983155748),(71,4686035998007800537120),(73,6494006103054195196039),(80,117657878831238),(81,563017030140862524),(85,1017926228882399405),(87,15503909071),(89,12953575605),(90,74357940782199960178442388),(93,240188478467435059386320781341),(96,140203773345996),(99,1044962122311327879),(100,309513120224685469469543284740),(101,12483698833),(103,16980295892),(104,959377234837446801),(109,1148544905082757202),(111,1787980734951661572),(112,4095636594410358423596),(115,56826376431345253139759244),(118,136905238569129),(119,13154754729),(120,631415919036265033522105000068),(122,117110941655092),(124,477900472245833618766617624668),(125,47834259333127),(126,140754602934444),(127,572025874367619093),(128,69827377635407),(129,1013427578131259513),(130,418870503634346005),(132,572025875709927444),(135,1035947224730230935),(137,139102986444957),(138,959382182840926301),(139,77078282337941882249027756),(142,1139533865389334624),(143,292763115857379348),(144,572024227247915055),(145,17181909161),(147,986394433817002141),(148,238715522013962260),(156,1153061709118496958),(158,436900845800923153),(159,1144053406526021704),(169,1315075283132653589),(170,1153058410315030729),(178,314474553005990655443782287404),(181,9408884439714182652111),(184,18112841068213528822707608410265026566),(187,140203236532443),(190,68725852823612),(192,8707908162163903733966),(193,73752555643291295095881863),(197,563009331411722291),(211,436895898267099168),(217,139100301344855),(218,175375997321260),(221,1135011022027219100),(225,69825498693697),(227,1143983031338934325),(229,134156258173124),(231,12819341489),(232,27203967239142594794635270),(233,727940178934488086356751859717),(234,9408699764637844086932),(236,572025879400980509),(237,490925348289396781),(242,4058752127206894723113),(245,127007888842916),(247,468430990793498671),(248,17114652838),(250,140203236532439),(252,16980435108),(255,69521425950599287018160275),(256,16040190086),(261,222853690697250034379781521457),(263,1153061709118423233),(267,140204444647640),(268,4686036000755103023157),(270,9445872482560236068897),(272,69826371108911),(273,9445872504003532390573),(276,88859885128365020432375848),(286,563009333223759925),(289,99515802632220),(294,67623992074276),(295,4686036000755103023164),(302,127007888842925),(304,309514329667076999896604573728),(306,846777897163456660),(307,1108010315655086246),(311,1107989974287294614),(313,1143983032211611735),(316,9150598488138068787264),(317,104465954029718),(319,9076897067040131850390),(321,6936804533563372576901),(325,9335151506614537322696),(327,136904298799297),(329,574441960554863155983942066197),(333,5192866378962946214100517860679849),(334,77078024056502702459994284),(335,119688342051743856322674717),(336,8560329672983143260247),(337,76473265967258962538922144),(340,633893310235221331659340382365),(341,66498963579883003948712076),(343,9445746397716004708497),(344,1139518470817808548),(345,53332488675393),(349,9408852909568585605265),(351,9224480049370997866674),(357,77380661434352114636169248),(360,9408852906269715611783),(364,139103322218702),(365,1139540463198052540),(367,562985690569449504),(368,9003002018649833971859),(369,103915996954781),(370,35738289086493),(371,574473699433001609407595872390),(379,126457259958377),(380,1139529467276370068),(382,68010268698602296885616785),(383,1135012671898681500),(384,140750441676852),(396,1148557009710751933),(402,1148541614467752086),(404,13503588686185123004494),(405,9408979018604690989262),(406,309514329740787404001386004512),(408,98966516178965),(411,1022421580360491158),(415,9445746396066469249184),(417,104465953792135),(419,58337681405931764137042065),(424,97926828689898649003040838),(428,1139544860908855470),(430,140203303690433),(434,8560262142083443531909),(441,1148557008301646014),(444,563017027993190445),(447,4686036001855420047430),(448,572025878461538351),(449,8523409190731120189636),(453,999917878962102407),(454,572025878663061551),(458,77077507516126396958646406),(459,16711950551),(462,1139531116745236676),(463,8301823051074750234764),(464,4538394495273078022217),(465,38388006931717495716503634),(471,2109610787862814789968349610188870),(472,131400163369022),(473,1062960026334036105),(476,1071986468787331217),(477,562979093835259945),(480,8486515701484524347494),(482,3136216737647807332357),(486,562999987039543368),(487,123709890871453),(488,224306412503116),(491,1013428127350202515),(494,9445872506201683009693),(495,1139542110183596189),(496,563017030140936269),(497,68727664648261),(499,13758963876),(501,3099179117818564100100),(504,1153052362061488304),(505,1139534415682314385),(507,309521886043722883689045409836),(508,1013428127350202503),(510,468430991934496847),(512,557140121105158536195325821085),(513,1121531561642492073),(515,136904298799273),(517,38387453479846891496267846),(518,633900564823228753952791658680),(519,9445881502405955821775),(520,130300651741244),(521,140202632290356),(524,141304223694912),(525,1148544912935469256),(531,563003284902903825),(534,101553347930352102320373776),(535,490934144717930540),(536,1044958823038181577),(540,7859249837935705792647),(541,136905708208321),(555,139101711376572),(562,1148557007429116085),(567,9445872423179762704404),(573,990910679573102740),(577,1148557009912430812),(579,9445777924561388830893),(580,17114833084),(581,85768417280087),(583,9445881498007372169389),(585,15053106167432971141196),(589,134155922415812),(602,1013428127954018461),(604,1076477972109123721),(605,9408884439714115428528),(607,9445746396616225120463),(609,124807321944214),(610,1153045214095122592),(612,85770296336469),(614,633896634412110227185744453777),(616,70122309606510825361022997),(619,8322211925),(621,3837251556495415623687),(623,9408852908469007302810),(629,4464607518428148318249),(630,200118431686700),(635,9076811516241478590662),(638,139104932790487),(641,32946770778245046251143196),(642,9408947465916891103398),(645,140754603188449),(649,77379554481081215765635276),(656,73752592545788292178264270),(659,3763342978061292322820),(660,134155922415817),(664,414377898989232148),(665,1824027674583752780),(667,32989308690452),(671,1824011181775077452),(673,562985691710398481),(687,572013783364026441),(688,139653010940118),(689,17114800312),(692,62871706577752443885592718),(695,123709689569486),(700,77379812726483350856269950),(701,76775349870719781553152165),(702,77378373754329416970010781),(709,968378385436033159),(710,1153060607123431581),(713,129757942939812),(715,631424986976031819071848169606),(716,1071984270166614182),(718,123709756711113),(720,1148556999710662721),(721,968375087102476438),(722,3837359656632313847816),(723,16711876777),(726,468430990793383983),(727,9002984003701568995476),(728,69827176415297),(729,37782474056700813969571856),(730,16711950537),(733,1148545463832068262),(734,213859374194732),(740,69825498677313),(743,574468561313742256951499489417),(745,563003285574426692),(747,67625804152854),(748,436900846203641888),(752,139104932782281),(754,16980386011),(756,1139547611432681641),(760,9445881522748867059900),(771,1153052362061512877),(775,15053106160834894725164),(779,8560307184677793996933),(783,136905573990593),(784,140203303690415),(785,572025878663045185),(791,9445872510600199127197),(805,77078097870489597529219142),(806,140202833830081),(808,1022438075987951764),(809,8560239617486827618436),(811,4990042282019735149658621567631559),(814,123314270987379752888311884),(820,463922444504735795),(821,106115557081140),(843,572010484829167686),(844,9076694405056497369223),(845,139096341798996),(846,572013783632502857),(847,8560172024452035813396),(849,342312608973602825),(850,3837386676580475330592),(855,119861063303365),(867,9076626837864524267571),(872,140204713025767),(874,139101174472756),(875,9335065933273479381197),(876,140754468757692),(880,1153060608667254972),(881,16980123825),(882,1892404),(889,292763115857453076),(893,1153061708313116862),(894,136901815607460),(895,13429720628603176452116),(904,16711614590),(906,68725181423645),(910,5192928265382676990851507542343718),(915,51133398310982),(916,68725651234869),(918,218254266122244),(919,1121526065158439108),(920,213858904293420),(921,222652312633348),(922,224851335888900),(923,1787975784867209222),(924,9445804952208077856944),(925,50583239565331),(926,139103322054832),(927,490931946432856068),(929,1044959371854258309),(930,8818548027131586863177),(931,609136020865056176127402901638),(932,9076811514592278274198),(933,5192928265382676990855906528378902),(934,70125667467950870096281735),(935,2040001),(937,3219749),(938,1153061709319610525),(939,604186074354929992805298602025),(940,139103792021668),(941,1040435979876712487),(942,810733704968315012),(943,851262251578654805),(944,3252519),(946,3350823),(947,216057927548972),(948,213861052039244),(949,217707194990636),(951,222105241501740),(952,224854020571180),(955,1108012517094449353),(956,12953526324),(957,140204712632477),(959,17114652870),(960,1153061707440644268),(961,257522660593997063020354019332),(962,53332488618063),(964,314473646016437503046470606892),(965,119989724897865631441428550),(966,60451604111439185205297193),(967,3318085),(969,103912372445249),(971,130300651741276),(973,222657145061452),(975,217709342736460),(976,1139547609151111356),(977,117110136447109),(978,1139534415213011077),(979,1139538264174731440),(980,1139548159779184797),(981,3318097),(982,127558852821167),(983,1148555359906676908),(984,68726725025851),(985,562996686692261908),(986,138001461330070),(987,9335151509363719110844),(988,8117540287063797563573),(989,1134992872366907445),(990,18135842856281024290144260),(991,123709353959560),(997,1013428676904157317),(1001,9445881514501724569791),(1002,563009333156831302),(1003,1153052362061652173),(1005,140202833862860),(1007,85771571437601),(1013,27203708975713964821717033),(1027,436891499951816733),(1042,571992889958408224),(1043,6678514081137014407303),(1046,126451958226985),(1049,35738154770449),(1050,126455112474729),(1052,563003284903239712),(1083,16711950549),(1089,463922444504809545),(1090,463924093772251215),(1091,69827377741886),(1092,51682885672982),(1093,68725181653069),(1094,574469468081893935421320233092),(1096,9076667380159930007702),(1097,8560172045896539406396),(1098,140202632290476),(1099,51682885394454),(1100,959353042293014660),(1102,8523409190731657134287),(1103,50583374045204),(1104,69827377725500),(1105,7969952822025367494789),(1106,972894630655205523),(1107,59927746158624),(1108,119305065365576),(1109,119305065463880),(1111,905329639316308104),(1112,6936696433976968110220),(1113,9445602264933595324561),(1114,562985690300915729),(1115,73752555643291296035217556),(1116,98417364869254),(1117,35738288988177),(1118,12415664168),(1119,9408884439714115485872),(1120,563003285440143392),(1121,968384434159108228),(1123,9445881522748867313852),(1126,1135030266232430748),(1128,140754468700348),(1129,123709488275657),(1130,3320765255823988736044),(1131,1148555358832640172),(1132,98966516703367),(1133,968375086901174407),(1134,17114800344),(1136,140751247319216),(1137,1148555359436914881),(1138,1148522370933604502),(1140,31131979875570177766735876),(1141,140204712845519),(1142,121510330744989),(1143,1153060607593390268),(1144,38387896246746154290192452),(1145,7969952819276588228755),(1146,572010485164662857),(1147,1148539965200146604),(1148,118209849376915),(1149,1139511872942481556),(1151,17114325164),(1153,69825498669118),(1154,1139541563179540688),(1156,29319956358351318570876972),(1157,139103053660317),(1158,382843355748802580),(1159,9408961008054606430392),(1160,1013431426824708302),(1161,567521729212481564),(1163,123710025162956),(1164,990910129816895621),(1166,1148544913472233662),(1167,563017030140600349),(1168,140204712829133),(1169,117110136283270),(1170,69823350833184),(1171,743151116342337574),(1172,7969952819276588228756),(1173,972894631594893460),(1174,121504424476732),(1175,16711622708),(1176,1071984268421759057),(1177,53331616145440),(1178,1130472232456781853),(1179,9408979023552426246357),(1180,1044959372659728548),(1181,123709890928846),(1183,572010484829143110),(1184,8560262140434176311432),(1186,109960826789897),(1189,16711622720),(1193,139100905971886),(1194,62871706505693199774892168),(1196,139100905914525),(1198,53330676531248),(1199,436900846605959197),(1200,3320765255824928448516),(1202,69827377856604),(1205,1153058409375523029),(1206,140204578291884),(1207,562985691106377760),(1210,414377898519330836),(1215,138001393885276),(1218,490941842641748012),(1220,101167217877149),(1221,563009333223923732),(1224,68725651431484),(1226,141303955308668),(1228,382843355278901268),(1230,71333560125763489279221905),(1231,136901949825159),(1232,1121523864994226360),(1235,1139547611433074872),(1239,563003286044188704),(1240,122606351818844),(1242,1126004373065261210),(1243,9445881522749001547966),(1245,9445804950007846592688),(1246,69823350931488),(1250,53332153073696),(1251,563000534983155732),(1252,572010484829044787),(1253,572025878662783005),(1254,990910679572783237),(1255,69823350874141),(1257,69827377766462),(1260,382841706011574301),(1262,9076811516241478590614),(1263,563003285574426689),(1264,828761849185075333),(1265,140200686035094),(1267,4058752127208035762198),(1268,562996688168656916),(1269,9445854497301537136824),(1270,139650863194285),(1271,12953575596),(1272,14362534021),(1275,1148555359034204353),(1276,106115557081245),(1278,38387490413869084560539692),(1279,3837386689776091471910),(1288,463922444504735766),(1292,4989928378236460891655544213962887),(1293,1148524020201046182),(1295,1035937873579024425),(1297,140754468946108),(1298,69827377684542),(1299,1022418282630906004),(1300,127008023036070),(1304,4058752127208035786790),(1308,9335183005970720981142),(1315,69827377684545),(1317,140203236270257),(1318,140754200477880),(1320,1139534415213011092),(1322,139101174472878),(1324,9445881518900173586611),(1326,69827377872958),(1327,9445881518899099844780),(1328,1130537662727880868),(1335,9445872506201682968733),(1340,53332488708128),(1342,572010485097168925),(1343,572010485097603104),(1344,1148557008100319422),(1346,1148540514956067020),(1348,9408812373322977894601),(1349,1139528917520589001),(1350,8301940153461960220805),(1353,1107991623957389462),(1354,8523595835),(1355,563003285440167968),(1357,68725651234845),(1358,9408965508355497582782),(1359,69827176046639),(1360,69825296998447),(1362,1098981675319459988),(1363,2361444477154332344336),(1364,3542180230654153293840),(1367,9076798001594171465878),(1370,118207634522244),(1371,14429642884),(1372,68725651152941),(1373,68725651284027),(1383,141295700901952),(1385,140203236450505),(1388,572025876515348512),(1390,68723839295520),(1392,1148555359436914878),(1394,77076142299432356880294033),(1395,8117535783463230546077),(1398,69826370871355),(1400,140204712902837),(1405,1819489987478298665),(1407,140204712566957),(1408,9408947493957323702462),(1410,314465183056012789434441646124),(1413,1148553159809441964),(1417,14631444681),(1420,4949442797771027061301771655233544),(1423,563003286043754525),(1424,12953534641),(1425,9076798001593969721415),(1426,981902929958609095),(1431,8301958157414907936913),(1432,69827377872990),(1433,66498484090639526938181777),(1434,9445881521099733713071),(1442,1148538315999994054),(1443,42374132388109497791028127430919815206),(1444,563017030878896181),(1450,1035950524204638342),(1451,9187451443338951557268),(1453,9335178535360133865692),(1455,139101174431904),(1459,4990042280206309504225034221305990),(1460,990909030104375444),(1463,135805256892580),(1464,53332488675408),(1468,53332153073729),(1472,604181237950603200797040853126),(1473,959367887847833733),(1474,9076770979996407218326),(1476,74357424264358696855126184),(1478,120960709206217),(1480,139104933036216),(1481,9445881505702410076332),(1482,1035925232349929606),(1486,9445602261634188107837),(1488,563003285842878496),(1490,9445746397715669524640),(1493,9003002018649834406021),(1496,9445746397716005183689),(1497,8117540287063193264261),(1502,1153061709118496990),(1503,140754468946140),(1505,1153061707440578750),(1511,9335065929974743187604),(1512,1148554810553467081),(1515,140204444549336),(1518,9076798002144061571207),(1522,8560262141533687939208),(1527,9445804952206936891567),(1528,972894630990479507),(1529,74357129233564152391417988),(1530,118211795869897),(1532,62871706577752443885592712),(1533,139103321890973),(1535,9445881511201511907504),(1537,436884902144081949),(1538,4990042282019735149658621567631494),(1539,53330676531260),(1544,139103322210492),(1546,17114833116),(1551,8781713156154913759408),(1552,101167217803412),(1557,1040435979876712614),(1566,1842018980395655174),(1567,563003285440069692),(1569,563017029805056045),(1570,53332622778385),(1577,68723839320093),(1579,103912372183072),(1582,53332622876701),(1583,69825498677277),(1586,118211795820692),(1592,563003285574426644),(1603,9261364524271848161428),(1609,140754200223957),(1610,954875284611965093),(1612,139101979811997),(1613,1153060606586691772),(1620,463918595878494230),(1622,563017029335531597),(1623,1918587496001439842308),(1625,9408852905719624155286),(1626,9445746397714998100125),(1630,53332622811168),(1632,136903760986196),(1635,69825498456124),(1636,3837386691974174941191),(1639,15973802153),(1640,1071984268623061157),(1642,18135842874295424141901830),(1645,563003286044024861),(1648,122060287959187),(1649,9076667380160198443158),(1652,5192923329947888899567644306800796),(1653,1062977068563013765),(1661,563003286044188737),(1662,563003285440184340),(1663,9371909829592087273534),(1667,314474553411819013518439956524),(1670,69823350931504),(1674,562985691710398512),(1676,8117414157133615939717),(1682,69827377856572),(1683,572025878662881333),(1686,4058752127208505663561),(1688,68723436593188),(1689,572024229798355023),(1693,19647184611749197334495236),(1695,68726724976693),(1697,1787940598146211846),(1699,990910679573217413),(1701,1819524072808636460),(1706,554003234286264358),(1710,436895897461628957),(1713,4021858607171692167176),(1718,572025877991931983),(1720,68725584339004),(1728,1148522370530853014),(1732,139101711401124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e01380ed199d 0x952054c2cd0ee1 0x81c19640ed8316 0x4dc56e833b041a) (w 0xcfc15441898a76 0x44617181108317 0x8460038c711001 0x13c41648293138d)) (q (w 0x9c622d88b684bf 0x21213bc2b7187d 0xb3c40740858e02 0x1c41f4287907e) (w 0x76c3664293907a 0xa4402c41db85a6 0xa9e523885680b3 0xa9c41d87230245))) (q (q (w 0x213442580071002 0x169c02c84b10956 0x14641704007880e 0xd7c03d83e680b3) (w 0xbac3f8407b887a 0xa9e1b685ae8247 0x2fe2154c52f18b9 0x2462161c141046a)) (q (w 0x193c64342d781a6 0x13c402b88a085bb 0x70e2a081c280af 0x1fc2174c5d50975) (w 0x3543f842eb896a 0xbc621f86d685db 0xc0e30d8bef0ded 0x11ea19ec4f9138d)))) (q (q (q (w 0x85a19fc52306ce 0x15c210bc4a70ce2 0x19240ed434189ca 0xdb63d888d48697) (w 0x298206ac0d50221 0x4c440641118c9e 0x2d240e0824c86df 0x93616288a70676)) (q (w 0x1fc217ac2f50fe1 0x9ac3f8415782ae 0x9be13787f084d7 0x1fc2134c2690fe1) (w 0x9943f8426d84da 0xa0e14187f084cb 0x1fc206cc24901b1 0x35c3f8438f8cfa))) (q (q (w 0xe4633987f081af 0x1fc21c9c6790fe1 0x56c3f843b78cfe 0xa2614487f082b7) (w 0x1fc211fc23f0fe1 0x5743f842418482 0x5860b087f082bb 0x59a14bc249052d)) (q (w 0x92417f41678492 0x98e13187f085ff 0x1fc21e9c8fb0fe1 0xb8c3f843d58dfa) (w 0xfb64f187f085c7 0x1fc21fac9530fe1 0x289c3f8440593c2 0x6ee12481ba880f))))) (q (q (q (q (w 0x1fc2215ca930fe1 0x2bfc3f8446395e2 0x11fe57387f088ef 0x1fc224ccaa50fe1) (w 0x267c3f8449d9146 0x12c64c487f0893f 0x1fc225ac2490ca5 0x2fec3f844b79842)) (q (w 0x131e2c687f08977 0x1fc2265c9230fe1 0x28e43f844d98f46 0x14263d487f08a0f) (w 0x1fc2198c2490661 0x1e43f842438486 0x22604487f080f3 0x1fc20eac1d50fe1))) (q (q (w 0x11943f8452d8e86 0x6ce12481b288cb 0x1fc22b2c2490eb9 0x209c3f845838f72) (w 0x163645287f08b0f 0x1fc2059c0b30fe1 0x2ac3f840b5816a 0x60e12481828157)) (q (w 0x1fc22c8c24911b1 0x168c3f845a79706 0x16be12485ce8b47 0x1fc2124c2491119) (w 0xf1412d40d581aa 0x53c12d43c5818a 0x7cc0fd80988b9b 0x2e920f9c2e30286)))) (q (q (q (w 0x19ec29045cf8aae 0x1652290c4a308b2 0x29c5f94407880e 0x1a2c22c87a5179e) (w 0x29e25183250aae 0x2a22054c2bd0151 0x341a300c459094a 0x156c37a46158d52)) (q (w 0x3492314c68b0d7a 0x53c1698191038a 0xecc1de84968c5b 0xb6e2fa82da8767) (w 0x163a1dec14f1ac5 0x194e1af85f70bba 0x2d5c01281d702cd 0x196432d8b6f0e5e))) (q (q (w 0x19be1f485f28cab 0x87e387821f0691 0x19ce2ee8b130791 0x19e64db81cf0c69) (w 0x203a33ec7930f41 0x4cc3f2467f825e 0x6c43378d3e8d07 0x1ac61f7852a8cdf)) (q (w 0x2ea19ec2d50679 0x1f7c2ba40bb89ce 0x111422484e78ff6 0x17741b083bf083e) (w 0x1a4415f43bf89c2 0x116c269892b1172 0xe640f585290a56 0x19ec242806b119a)))))) (q (q (q (q (q (w 0xcf20f5c567077e 0xe741ec42bf816e 0xe765fa83611516 0x31943f682bf1002) (w 0x4720f5c1eb0ff2 0x7ac3fd411d8a2e 0xa6e392829a857f 0x51c495801b00cd)) (q (w 0x2d5414d85810b5e 0x1efc22285dd06c2 0x16bc49540678e4a 0x51e1b080630036) (w 0xe0c033869f0fe5 0x2fc41ec8801016e 0x167428a8147001e 0xd8408e82bf0f7e))) (q (q (w 0x19e0f583bf0bba 0x7ac03388d30ff5 0x20544e5887e80cf 0x25ac314887d10e2) (w 0xf242c9862b0c62 0xd8400d80250ce6 0x4764698c650bba 0x47608e8ce1001d)) (q (w 0x1a842bd807b02cd 0x1ffc1f385dd17a2 0x1ac41f383c9003a 0x47426784950a56) (w 0x19ec4698389073a 0x19c1df85dd06c2 0x19e03387fe80f7 0x1c38f865502a9)))) (q (q (q (w 0x1e2ee83610736 0x23342fa87130c65 0xe641da8417000e 0x1ec033802705ce) (w 0x1e2ee8361077e 0x17432987bf0a55 0x24ac17c82490cca 0x1c00485910306)) (q (w 0x1e2ee83610cf6 0x199422e861701b1 0x19ec003847908f6 0xf62003c5dd06c2) (w 0x3c329805d17ca 0xb84332845b096a 0xd8433d8479139a 0x10e2033c0070bba))) (q (q (w 0xf6425a800f0866 0x1ee2ee836108ba 0x3661ec84330e99 0x36403d88991255) (w 0x1c03385230a22 0x19ca08ec3610bba 0x19c288811d028e 0x1e2ee8361000e)) (q (w 0x199406c852d001d 0xbb4494892b04e2 0x1c2c685dd0cf6 0x1634007406786c2) (w 0x10208ec361000e 0x127206cc0d9087a 0x4720a3c52d0cca 0x1c0a3836101b2))))) (q (q (q (q (w 0x107c27340d98bba 0x1124270859d00ce 0x17740a3800f0082 0xd8400385830b1a) (w 0x1f72003c0d908b6 0x19e2248041826a 0x107c03389c50ff1 0x1fe2033c007094a)) (q (w 0x2dc08a40d980d6 0xb2434f8115811a 0x45412d411d86c2 0x51e28783d8822b) (w 0xf620aac0d91001 0x19c3fd418388b6 0x1fea033c007095e 0x23820f5c007095e))) (q (q (w 0x452124c2310e1e 0xd1413e41158592 0x16ac31b863302d2 0x27bc1e18371082e) (w 0x199c32c8ceb003a 0x17741b0858f0b0a 0xf4142425b8cf6 0xf6214dc3c3007e)) (q (w 0xafe32f86bd0ca6 0x164a025c04b0d31 0x2c02170c5f902c2 0x116c03d42e78cb2) (w 0x235c17f89b480f7 0x144426784d5112a 0x224a17cc8ff0d7a 0xd8408a82c9029a)))) (q (q (q (w 0x200423984e10bba 0x1c25287f900d6 0x1c3c1248578822b 0x3bc2ee86e705f2) (w 0x3e2124c23106c2 0x200c29c85710256 0x1fcc45e82310492 0x1fe40358801022a)) (q (w 0x13840f58007094a 0x30437b40f9830e 0x200c18e870f05f2 0x45440089650fe6) (w 0x164c32f85ed0bf2 0x2dbc1f38d891272 0x30627085dd06c2 0x926304861904e5))) (q (q (w 0x225412d87971005 0xe1420a88350ffa 0x33440b3801d0786 0x148c28883d90492) (w 0x1fcc04682d50fda 0xd843fc81151002 0x7ac03384a50bba 0x53400380f909c2)) (q (w 0xa5c5c440c18182 0x30207cc70f0de2 0x30600384a501b2 0x7ac27082b30ff1) (w 0x143f98007094a 0xb9a060c39b0182 0x18f206ccb550c32 0x199c0e68cd101f2))))))) (q (q (q (q (q (q (w 0x9742fc858f0b26 0xd8433d81b701de 0x19c00384b30bba 0x12c14d40ef8d1a) (w 0x80c02383c281f3 0x186c10d817500ba 0x91449c81bd02ce 0x17741b080f90cce)) (q (w 0x3bc47f868d00ce 0x66c45c8284808f 0x1a3433d816704fe 0x11c05080ef11fe) (w 0xe6208ac007094a 0x1c3c59a40d981b2 0x67414b81850337 0x130c14280d90786))) (q (q (w 0x45449c865f0cce 0x17741b080470142 0x19c00384b3094a 0x11e07788ff0d1a) (w 0x6c49c80d90785 0xd840238009004a 0x19c00384a50bba 0xa72023c0ef11fe)) (q (w 0x19ec07780470b12 0x11e00384750bba 0x2864008b1f0fd9 0xdc406cc9c904ad) (w 0x1f7c05040ef8ff2 0x1fe429c80ef01a2 0x1c25280b7019a 0x11c40185f5029a)))) (q (q (q (w 0x163c2fc816703d6 0x177449c802506c2 0x24e4012800f0cf6 0x22bc41f40a18bba) (w 0xdc406c886b023a 0x2840bc805d0786 0x200c2fa85f902ce 0x24e42c7814d004a)) (q (w 0x19c2ee83610cf6 0x11c23a80b703d6 0x1fe202ec007094a 0x59a050c007094a) (w 0xc1406e8cd1066e 0x1ba437688970c12 0x95c32180a10a72 0x17405b80670bba))) (q (q (w 0x11c4018025029a 0xc1407c402583d6 0x1fb406686ed001e 0x199c32c80b7067a) (w 0x17403385dd0d52 0xd840128d891002 0x1c25287f90a72 0x11e023880303d6)) (q (w 0x11c069833d0fd9 0x362405b81eb1002 0x1dc2012c361004a 0xb4c1e8816503ca) (w 0x34942e184e509ea 0x219c4118d3f12ca 0x1ebc401893f10d6 0xf0c1b88b55082e))))) (q (q (q (q (w 0xfec3bb8009003a 0x57c2f685f50bf2 0x1984226818300f6 0x24e42c786530cb6) (w 0x19ec012865116d2 0x1c25285dd06c2 0x2606081eb00ce 0x10743048a5d1001)) (q (w 0xf0c40185610076 0x3e41c3830511fe 0x11740c185f5001e 0x163c329852d0cb6) (w 0x12bc33d865116d2 0x177417080c100ce 0x1294004823f06c2 0x98c3db4025800e))) (q (q (w 0x19ec2fa8d890b1e 0x2406085dd06c2 0x33fc4014047804a 0x2c1202ec30511fe) (w 0xe3429c8d33059a 0x13d414388131012 0x259469284e509f2 0x163c40185ed0d52)) (q (w 0x132a03dc6590d1a 0x19ec02e807b01f2 0xd842ee82e100ce 0xbb425286e5047e) (w 0x2400281eb004a 0x11c40080070736 0x119c1cd88a8800b 0x3b2003c007000a)))) (q (q (q (w 0x1de413d40098592 0x1c345e140258166 0x14cc1c08902808f 0x1f0c3e289850e62) (w 0x17636485f311ea 0x172033c5411529 0x148c599405d8392 0x641ff8cda80f7)) (q (w 0x13e436786ab0aea 0x2862708c5e8033 0x212060c4a709f9 0xa6402e40858d02) (w 0x28c278896507c2 0x15fa02ec6a9110e 0x97c37240cd8e32 0x34e061853081a3))) (q (q (w 0x30c4ec864908dd 0xeb41bd8d4281b3 0x11ac445837f08a6 0x259427685f308e2) (w 0x102457640ed8b82 0xde2077c985085e 0x153c1e840f9861e 0x7846aa41158a8e)) (q (w 0x5843c0411d953e 0x6763068a5c8307 0x1ce592861900e5 0x8c1b983df0dc1) (w 0x136a011c51f0e0a 0x146c47741c98b8e 0x7ae19887f683cb 0x9f2101c8db1569)))))) (q (q (q (q (q (w 0x92611f868d03aa 0x1ff212bc0ef0f11 0x1fd43f986e5010e 0x1e7c554878a810f) (w 0x182c2a4840a84b7 0x1404341018202 0x22415b80a2800b 0xc02688350ff6)) (q (w 0x1aa437280050fee 0x33a002c8031002 0x16242800500d6 0x1704035c0070fe9) (w 0x136410140878ffa 0x21a03cc28900f2 0x8fc03c42038dca 0x14cc2ec83d080f3))) (q (q (w 0x1dbc3b88a7d100e 0x1b7435386ec84bb 0xc6c52a83050e36 0x200c01087fb0a82) (w 0x27bc3018675063a 0x9ce4e9880284c7 0x17e42e583b10c69 0x9cc3fd87251642)) (q (w 0x195c27b42739006 0x10d434984590946 0x14bc2a686390ff2 0x1c52e88870c12) (w 0x200c3928b210bf2 0x27bc131880104e6 0x9ce18e8305062e 0xc1413989d30ff5)))) (q (q (q (w 0x98c400831d1006 0x9fe02b87f684e7 0x2004139831d1006 0xe43ff428784c6) (w 0x2c8a147c39b051e 0x117c01a83ab04ea 0xf6402a852f0fda 0x1f7444387ef0e2a)) (q (w 0x177c20f843f086a 0x18d431c83b90b7e 0x2c842fc8a5d0c12 0xa3c40087f50e4a) (w 0xc7440182630166 0x1a4c182831713de 0x9cc3fb804d0ff2 0x1ffa131c2870ff6))) (q (q (w 0x98e13182738e9e 0x1b92143c0cb1339 0x1f72147c59b0432 0xd9403087ef1176) (w 0x33841c5800f0f96 0xa662ee84a9088a 0x3b214dc7b107ed 0x1b24054876b0f8e)) (q (w 0x13ec4c240ed857a 0xa6c07688a102fa 0x182c30682990fea 0xde437686eb0a5e) (w 0x1ff4354804d0ff2 0x15c3fd40ed851e 0x98c3f9830501da 0x14cc1bf87f4851f))))) (q (q (q (q (w 0x12843fd8aaf06e2 0x1164175852f04ea 0x1fe444382690d26 0x141db808705da) (w 0xb3c16487ed047e 0x2aec367876f056e 0x1b9c13187f3060a 0x21e14787f70d52)) (q (w 0x5943fc82eb0ff5 0xb2415e87ed000a 0x9d637387f3059e 0x9d469283e91309) (w 0xde430580870982 0x166c4438a5d0c1a 0x1aa413187f3060a 0x1fba043c28f0fee))) (q (q (w 0x7b403c8499124e 0x3843fc82ed153e 0xb3400283b70fda 0x86415b82cf057a) (w 0x221c52e824f0812 0x1ff435486e70fe6 0x1e410c820280f3 0xc1414787f7010e)) (q (w 0x1fba03cc2630fe6 0x7b615b80878112 0xaf455d84690a6d 0x22ec14387dc8407) (w 0x58417180890fde 0x1c3426640898bf2 0x8143fd87dd0896 0xccc09581370266)))) (q (q (q (w 0x17e404482c9066a 0x2422044cc530fda 0x2220b0c32d1266 0x200c19188ff0642) (w 0x98c3f9830500f2 0x440188cae80f3 0x262a008c3ad074e 0x24bc5c8403189e2)) (q (w 0x5743f740898d0e 0x2efc35385b082bb 0x20fc38c850b10da 0x147c33f42758042) (w 0x8441f8275050f 0x81449242758a5e 0x844de883e851f 0xadc38c850b10da))) (q (q (w 0x10fc13a80cc8533 0x32c34140cd8532 0x1aec06683d90546 0x20fc38c8bbf0d72) (w 0xa1c14c85f50042 0x336010883f0532 0x20fc066812b18ad 0x1c64285886d0042)) (q (w 0x18e430486ea819b 0x4bc187828f04eb 0xb64353880f086a 0x3346088a230a3e) (w 0x1c6428585f510da 0x1fba066c021107e 0x90415a41ad835a 0xa1e2e984d68483)))))))) (q (q (q (q (q (q (q (w 0xa3e327866304d1 0x1fba14cc53b10b5 0x4b43f3429d8806 0xa096c7df1022) (w 0x178c3f742a38b86 0x6a60d487ee8567 0x184c20d8a4b1375 0xad62e5870f0efe)) (q (w 0x2bc2e583f107b1 0x5ac32f88e285c3 0x18a417042f98aba 0xb86525870f0c26) (w 0xfaa17fc22b03b9 0x1ecc1214015802a 0xb8a18bc0b71002 0xa2411f827d02ea))) (q (q (w 0xc8638686fa8637 0x15641ec84410ad1 0x7f40fd83210aa6 0x8fc1428b95030a) (w 0x24bc14041fb8d1a 0xc8c03c81850ffe 0x1fb4346823f03f6 0x24bc0e68a1883f7)) (q (w 0xbd403787ff07aa 0x1a3411f88ff00f2 0x1bc1168092839b 0x112c4aa83d88127) (w 0x6f412080f3008e 0x5fc171809312da 0x734142803f008a 0x1fb4346823f03f6)))) (q (q (q (w 0x1162258098807f 0x6dc0fb84dd0f5d 0x35408582ab0fb6 0x146400680910882) (w 0x1f6c15d400d85da 0x114006809500e2 0x12c447f400d8a32 0x1343ff892f093e)) (q (w 0xf43fc800d0fee 0xfc3f680e50086 0x1b9c48981330fba 0x4ac09b87fb025e) (w 0x1bc45880e6801b 0x7ca01ec1b905ea 0x9f41348b930aee 0x8fc497870b121e))) (q (q (w 0x252021c8ff0d1a 0x189420e40458896 0xf6408784370ab2 0x43426f84af05c6) (w 0x1343fb851900b2 0x2b405880430ffe 0x1fda021c0e30ff2 0xe441db87ff009a)) (q (w 0x3c07187f90086 0x10e022807100da 0xe441db81030ffd 0x1662578058808b) (w 0x1ffc455892f121d 0xe6c02280590206 0x1fec007806901c6 0x9b41cf82e2808b))))) (q (q (q (q (w 0x114036801d071e 0xf43fd823f0086 0x25b403e83d88087 0x155c3d780458d7a) (w 0x1eba005c9f10016 0x2b459780450fb6 0x10c100800b001e 0xfc0068243007a)) (q (w 0x1b9c48987fb0256 0x1f7409787ed026e 0x2b4120400b8266 0xa0c14781bd001e) (w 0x9bc18d8175007a 0x1a3412181d50492 0x161a006c2890fda 0x9f447f822502ae))) (q (q (w 0xa24006817900b6 0x4bc09987dd0016 0x2e346812b047e 0x1fea006c12f0fd9) (w 0x1b94005403d826e 0x394202800e8017 0x200403c826f01c6 0x1fe4349823f07a6)) (q (w 0xfe193800b000a 0x27b440085070a11 0x90c072826f00f2 0x143fc8693007e) (w 0x3dc0058327007a 0x1600287f8807f 0x1ffc343871f1499 0xfe006803f007a)))) (q (q (q (w 0xc3c25d80ed1001 0x1417587f71006 0x2c01f892f0ffe 0x1601e800d064e) (w 0x1fba005c71903c9 0xa542f4400d8bd6 0x23c26b403f8fde 0x11622182c28087)) (q (w 0x87a02cc66d0109 0xc7c0cd405b863e 0x1f64d784d680db 0x1d1a042c00708c9) (w 0x19d4145408f91a6 0x24e23081fe8123 0x101a04ac70d0f01 0xf3426b4099871e))) (q (q (w 0x2c60f3811c815b 0x192a06ac4f10b65 0x1aa409040e78cb6 0x3ce381867881db) (w 0x261207bc37d0201 0x89c3f74101838a 0x4360ab87ee8217 0x1fba087c22f0fdd)) (q (w 0x177c3f7411d8462 0x4be2e887ee8243 0x1fba099c2910fdd 0x8cc3f74157851a) (w 0x6660cc87ee82ff 0x1fba0cdc21b0fdd 0x17c3f7406580ca 0x56e0ad87ee80bf)))))) (q (q (q (q (q (w 0x1fba0dcc2890fdd 0x5ec3f7417582ea 0x5660ac87ee82f7 0x1fba0afc15f0fdd) (w 0x67c3f7406380c6 0x6860d087ee833f 0x1fba0bcc1790fdd 0x68c3f741a5834a)) (q (w 0x6ae0d587ee8347 0x59a0c2c1870309 0x61c0344167830e 0x61e0c3829680d3) (w 0x3492059c0b30855 0x29e20e2c2d3077a 0x75c0b341cd89ca 0x16e20eac5950b1e))) (q (q (w 0x4740d541d782f6 0x1a3452c827c83cb 0x75e34881d683e7 0x26820fdc4110b25) (w 0x7fe15981fd8266 0x474100c157069d 0x1a1c0998a4c8437 0x1c7c4f5421f8e3e)) (q (w 0xffc0be8260844b 0x23e400742278aea 0x79200ec01d0342 0x1d3c42141a182ae) (w 0x66c0de41e5804e 0x13c411e41bd8216 0x8be3818754845b 0x8c62fb83670b25)))) (q (q (q (w 0xee04d803b012d 0x200200dc01b00d1 0x14c0e9409b8d36 0x63b080df0002) (w 0x8e4698815304a9 0x37e3a987670582 0x9ea0a9c30f0431 0x351a0e9c17901ca)) (q (w 0xc7410042199276 0x8ce4768bb28403 0x8cc5a2851101e1 0x5fc0d640f18c02) (w 0x8f65b38b8482ff 0x2502120cbab0ac9 0x8f2124c35f0bba 0x291c26b423d88b2))) (q (q (w 0x9a6322855e84c3 0xf443b2854d0451 0x12da114c69d06fe 0x4bc0d5426d82ba) (w 0xb0429b41ab82f6 0xa0e34685048503 0x220c092811b0669 0x73c0d2411b9952)) (q (w 0x17c0bf412584fa 0x676186819c82ff 0x63e0cb859f031d 0x21d442082e110dd) (w 0xa2e34583188513 0xa0c44880490309 0x16c08e8b210456 0xc0a024c31d0692))))) (q (q (q (q (w 0x17c436d83f507de 0x16e1c986b70bf6 0xfd41ec861b0c51 0xa36475868b00b6) (w 0x143c147c0d31079 0x242c40482b709c2 0xa3414588eb182a 0x67c14142918912)) (q (w 0xa3a0ccc199037a 0x138414883d91242 0x30544858809056e 0x1224146828b11d6) (w 0x1260ab8048833f 0xa0e30c840f0c75 0x7ce30d817503e5 0x5346748c9b0561))) (q (q (w 0x19d42988975056e 0x119c27980c30bea 0xa3632f87588187 0xa3e47582d91829) (w 0x163c3ac87a71929 0x2efc156865f037a 0x48433a85f511a2 0xa5636c87588523)) (q (w 0x88c014c02902cd 0x17e4085863c82cf 0x1eec069410b8242 0x5742c940d3902e) (w 0xb4460242978242 0xa5a155c68b0aae 0x45a14bc6af0bee 0x184c45f81178c0e)))) (q (q (q (w 0x58c1b58110855b 0x51465a41118c0a 0x1be435e83d882c7 0xb0e3458557008e) (w 0x15f2170c435091d 0xb5429842eb828a 0x1fdc3f6833109fe 0x12c65943039002)) (q (w 0x254088800f01ca 0x27dc04986610cc6 0x11c1ec868d0aae 0x121a049c64d063a) (w 0x3942d141118bba 0x1222186c1b902f2 0x89c2b8431b8ef6 0x89a18fc2c909e2))) (q (q (w 0x7b6278857103da 0xb2e38181210595 0x264132835304ed 0xb2a04cc12102ba) (w 0xc7c4004265826e 0x7b213bc265007a 0x99413b8801000a 0x2e844c2836c83db)) (q (w 0x7b43fb42658d4a 0x9de210878483db 0x6e4043875f0131 0x7b43f9409989e2) (w 0x5d4171881083db 0x2dc15b81250f66 0x484136815d010e 0x1fea165c23f0372))))))) (q (q (q (q (q (q (w 0x6d418a41ed83da 0x9b415b8316836b 0x1b1418681b9010e 0x8c17287ec85c7) (w 0x20041b985fd060a 0xb960f68023812a 0xb94066c0cd1001 0x42a172c1ed009a)) (q (w 0x1c3403c82c3087e 0x1fe40f682e5012a 0x2002161c1ed009a 0x7b42ab82e588c6) (w 0xb0c17143158586 0x1343fc42c3862a 0x1fdc0f682c3062b 0xa2c02441ed8fe6))) (q (q (w 0xa2e387868b1002 0xc7402481f313f1 0x1c3c19388bd0fda 0xb8c345871503e7) (w 0x20020f6c1ed0516 0x7b43fb40218042 0x1fe417b800283db 0x67a0f6c7f703da)) (q (w 0xa2e423819f959e 0x1b842ad85fd01f9 0x1c0c475890b07b2 0x2004117c22f0ef6) (w 0xf43f6831f0587 0x1b9c14542e39aba 0x1fec17187f28517 0xc5e47582d885c7)))) (q (q (q (w 0x1c34222810b0129 0x22171c1ed05c6 0x1fda004c281085e 0x122440042e385c6) (w 0x200218fc2b70592 0xc6e407825f0636 0x135c03e84f1044d 0x4dc6ae831b044f)) (q (w 0x7b43fd831f001a 0xc6e171831505c6 0x5c4b0888b16e1 0x2b41438211110a) (w 0x2004278844f0736 0x9e4149883f1082 0x7b434a831b1086 0x168442d401785c6))) (q (q (w 0x108c3b982148423 0xcd410585bd03c6 0xd04126896f15ba 0xa6409b8b79197a) (w 0x84443082c910b6 0x82e41e88590736 0xf64470819907cd 0x23fc07e80470aa6)) (q (w 0x666222870d0216 0x7b417180170416 0x7b40428800802f 0x2641654085802e) (w 0x2163458017010a 0x1fe204cc099108d 0x1002105c003010a 0xbf40a183c70a1a))))) (q (q (q (q (w 0x50e254844700ca 0x1474286807307b1 0x155c3868bb10952 0x4340bf800e80e7) (w 0x2540dc8ce10292 0x173c0398557061a 0x664105410d8e1a 0x264420417f83da)) (q (w 0x16fc00b810c8133 0x2140f684a902fe 0x1fe415b8226810b 0x5c00280870ff6) (w 0xa4c04c410d810a 0x6640428017021a 0xd1a00bc7f703da 0x1c544004085821e))) (q (q (w 0xecc2c940998fda 0x23dc0ac85f9035a 0x23841ec855b08be 0x1c3c006811d17fe) (w 0x2c2a086c1570d16 0x2a5c297841f0216 0x20043fd870f00fa 0xc640f6810d0ff2)) (q (w 0xd3c095868d0092 0x55c08e870f063a 0x7b41cd8039002e 0x7c200bc7f7002e) (w 0x3cc463404982f6 0x184c34487030da2 0xab40b5856e81e7 0x1c342ab8bbd0cbe)))) (q (q (q (w 0xbe41ec410d82ee 0xfc4309870f0c52 0x4743878613025e 0x5e0248016821f) (w 0x1ef20b5c16f0391 0x1ab405141778e6e 0x1ca43b540a38582 0x5820bfc73b0e5a)) (q (w 0x4c4cc41999072 0x1fb2009c151018a 0x1fec4008a810552 0x135c18287f90586) (w 0x135c14587f883db 0x82c64c87ec8417 0x14bc2ad8c5d07b2 0x135c3fc8a8111d6))) (q (q (w 0x213a105c7fb1002 0x73429f421195a6 0xb343b788c119f6 0xc1c18581370676) (w 0xd32113c7fb03da 0x9e6525813912fe 0x53c39f82771309 0x35c4369808d07ca)) (q (w 0xa1e27883c5187e 0x114413b81c903a1 0xc467e84710e7e 0x7a40c8815104a2) (w 0xa1c16982c1036a 0x20ea0dac4f10e76 0x1ff40e4c35d15a6 0x7a62df85c30b8e)))))) (q (q (q (q (q (w 0x6d600b86e7036a 0x1c3c20989b10601 0x6d4145c4f10fe6 0x1f20dac1ed044e) (w 0x1fe429d88890232 0x2a1208cc7fb036a 0x1c0c54088eb00b6 0xf94217405b8d16)) (q (w 0x30fc27686d2836b 0x1bfc01841ed89e2 0x1cfc238422789e2 0x10ba018c4f10062) (w 0xa4e36786cd09f6 0x46418283731001 0xa6608c804d019a 0xdd415783530f19))) (q (q (w 0x1ff43fa87ed0156 0xb3c2708bb10536 0x10bc14986cb1692 0x5c1ed83070616) (w 0x1a9c32f8a5f0532 0x1af41ec86fb0c26 0x1c342ab868b0df2 0x2ae08c8305008e)) (q (w 0x45a14cc3150231 0x184c09c82e90baa 0xa6208bc4450e1a 0xe6c04940ab8156) (w 0xc0a049c8470072 0x1c343f9841302c6 0x11c37c86bd07b2 0xdcc386868b0aae)))) (q (q (q (w 0x1343fc83050273 0xafa055c1190156 0x43437c8a1f0c9e 0x1c3400b868b0aae) (w 0x213214cc5bf008e 0x171c14c83c1022e 0x297a08bc0170b86 0x1fe4386868b0aae)) (q (w 0x13408b80ab037e 0x1fea055c3050232 0xb24002411992ba 0x46605581188533) (w 0x19141f186a30b55 0x94423684710c82 0x23a40c88195168e 0x13c439d80130146))) (q (q (w 0x1a2c00b828b0537 0x7c42f687568553 0x13c400b86cb0b96 0x2b84173864f0d4e) (w 0x210415488430c26 0x1ff20f8c1190416 0xa2c48e80170536 0x82c34581f10ff6)) (q (w 0xe9401841f18232 0x654143825108e2 0x4c05188e90322 0x1fca009c4f10e76) (w 0x4c3fe40318232 0x14bc278856d002e 0x14bc2b8812b04f2 0x1fec14584f10e1e))))) (q (q (q (q (w 0x46410581f10062 0xc618e88468027 0x28e01886e7033d 0xcca0c8c0130232) (w 0x7420cfc3390532 0x1e40c841f180a2 0x4e00187f90026 0x1fe4051c0a30415)) (q (w 0xb4c04641918006 0x5c0a7819109e2 0x4643fd81910516 0x8e01180138026) (w 0x2ac01180050671 0x67c0098003019a 0x184c04940238156 0x155c3868a810df6))) (q (q (w 0x1fe2018c28f0062 0x4c01180030272 0x24e18e87f28027 0x4c18e80230fe5) (w 0x8e0f480168027 0x2102055c82d002d 0x113c2df835d01b6 0x8e05580230ff2)) (q (w 0x1f2a06dc0130232 0x3384007814900c2 0x12a42e780390716 0xf0450f855700e6) (w 0x1c3400b85c70b86 0x1f4a030c0db0026 0x184c086884d088a 0x5c2e385bf00c2)))) (q (q (q (w 0x4c02681170e1a 0x20c540401381b6 0x1ce161881680c3 0x1fec400813700c1) (w 0x30fc55d81b480c3 0x20e16484f1045a 0x26140c683750751 0x2aec1018d3107d2)) (q (w 0xb246b8820d0f62 0x5dc31f8cc881b7 0x81c06d876b0526 0x36e16483c5041a) (w 0x1fea004c4fb0011 0x20e10682070106 0xcd415b848900e5 0x1846ae8305026e))) (q (q (w 0x5c00980830ff6 0x18402d880080c3 0x23fc23b880080b7 0x183a02dc06100b6) (w 0x23042ba842d0842 0x1eac3e181ed065e 0x2aec3b787310ee2 0x8343fd806189e2)) (q (w 0x4c00b8213040e 0x13c0c9405b80b6 0x94439b87fd11d2 0x1f0c11381ed018a) (w 0x1cec3b58731154e 0x5c39480131572 0x35543fe404f89e2 0x64a039c4f10d9e))))))))) (q (q (q (q (q (q (q (q (w 0x32b423582510d46 0x35542d6864519fa 0x784278873b0b52 0x2b94421408383ce) (w 0xadc04187e91026 0x7840f3820900e6 0x1c540098205009e 0x20c1434073802e)) (q (w 0x1cc18e804f1086 0x28c1458013002e 0xc3fc87fb00b6 0x19d4079404f8156) (w 0x16e02785cb1002 0x84c103820d00c1 0x1af424d83d880c3 0x24c41ec40738c9e))) (q (q (w 0x20e297855b0ada 0x1cc1ec85f9183d 0x188457086bd12da 0x13c42e580af0106) (w 0x4c102804f0c26 0xe9c29a81f080e7 0x9dc20f856d0756 0x23fc0e485f90c6e)) (q (w 0x184c102873b00e6 0x16c03087f909e2 0x172c00180170026 0x1b94027877f06e2) (w 0x34c469d4061809e 0x13441d4818d00a2 0x244e34073817a 0xdc416483c500e6)))) (q (q (q (w 0x172c3bf86e50422 0x1b9c144820d040e 0x13c02d80130b36 0x5c001806110ca) (w 0x16fc068804e8013 0x24011805b0012 0x305440040098ff6 0xc5c1e780d28047)) (q (w 0x814170802309c2 0x2404a80130e1a 0x334004855705ca 0x1fe2011c009009a) (w 0x8c004804d0062 0xc61e782ae8047 0x8143f182e11016 0x242ab870d0026))) (q (q (w 0x1fa40188812809f 0x814170804f01b6 0x155c00982130e1a 0x8c38a80170012) (w 0x4c10280950222 0x1f72018c0090e1a 0x13e17a81dd00de 0x2a6c16786a70525)) (q (w 0x1e43f686f909fe 0x1a2c1068207009e 0x2542fc85570306 0x1c3401182130062) (w 0x5c0048013040a 0x8c0fa80088047 0x214408880948047 0x16fc2e185c7021a))))) (q (q (q (q (w 0x4c10280170046 0x2418a80090e1a 0x1fe404981388027 0x1fdc0048013009a) (w 0x4e18381608013 0x11fa00bc78f06a1 0x51c49b40238d5e 0xc6345892111d6)) (q (w 0x2eaa00cc2cf0031 0x2a7432786a7125a 0x116440080790592 0x4ec00c404f8012) (w 0x16e1b482dc8033 0x3c446188f31649 0x18630084a50466 0x1be00480311001))) (q (q (w 0x8543fa84270025 0xcd40f180df0eea 0xf412682c90676 0xb5449a401380de) (w 0x1fcc38781f3041e 0x6c44c28d3e80e7 0x1bc00980728107 0x1fb2009c7fb0d16)) (q (w 0x1ce20f857509f2 0x1fea049c70f0401 0x1124096880100e6 0x1841b180630792) (w 0x2f7424b8ce1001e 0x1a2c009800d094a 0x124004803108b2 0x9ac0ad8ab68027)))) (q (q (q (w 0x8fc1db84cb016a 0x4c209830d0372 0xa0a009c68b0012 0x1bd435f81bd0242) (w 0x234c22c82ab0c32 0xc6386868b0946 0x4c018812f0219 0x19ec15340138012)) (q (w 0xcec41c87ea8063 0xf449981cd15ba 0x1bc3f980498592 0x2352030c7f50026) (w 0x16940c78d310412 0x1f740a68933039a 0x22cc17f812b128a 0x1fb41778075069a))) (q (q (w 0x6fc38787fd123e 0x287c2ff83db0456 0x1af430c83d90fea 0x83c48e86fb0d4e) (w 0x1843878b0b063a 0x186009868b00de 0x18e3f980190fd9 0x1fec004800700c1)) (q (w 0xce418580a880c3 0xf443cd8afb0676 0x20e40e68add1266 0x18400987f3000a) (w 0x1fd4030841300de 0x4e3fd8009000e 0x3c3fe889d0431 0x1164168832501c6)))))) (q (q (q (q (q (w 0x13c3f940618946 0x166c1558395082e 0x1a2c27b88d300c2 0xc94071800f014e) (w 0x4c251845905a2 0x132c018404f8012 0xc94071800f009e 0x4c251845905a2)) (q (w 0x248400440138012 0x4c2ae855b07b2 0x155c3fd404f9002 0x9340b040618026) (w 0xb24603830b060e 0xf6c2ab87f3007a 0x4c2ae855b07b2 0x7ca037c061009e))) (q (q (w 0x24c030812b163e 0x1a2c037811d021e 0x18602780130a5e 0x15742ad829707b1) (w 0x18603080090026 0x1fb4176812300f5 0x2bec19d406f8fba 0x1f0c33787f30592)) (q (w 0xf641ed87690f36 0x15cc210855d0ab6 0x14bc030857109ca 0x1b2039c04f0026) (w 0x1fc034801b00b6 0x1c400dc0970076 0x1f7411a80450282 0x10a427080730fda)))) (q (q (q (w 0x15cc2b88b1f083e 0xf64297868b0012 0xe6c009855d0ab6 0x1fca01dc04f00c2) (w 0x148c00d404f807a 0x110c11a804500e2 0x311409887dd0fda 0x1a2c01d812b009e)) (q (w 0x1841cd85570a5e 0x4c2ae855b07b2 0x8c3f6401b8012 0x14bc2b884e109f2) (w 0xf64490801b1002 0x24009855d0ab6 0x4c403787f28047 0x8c095803d026a))) (q (q (w 0xf642ab80090036 0x1fec009855d0ab6 0x2403580130aae 0x6e09b87f28027) (w 0x2062011c17b0b75 0xee42488631aba 0x150401ec0131005 0x352c5508338808b)) (q (w 0xba027c79b160a 0x190c323832906f6 0x30f423481c104a6 0x13c162811f0676) (w 0x1e6c3e683d10ae2 0x69c53f85730842 0x1fcc0898800805f 0x138406a802f009f))))) (q (q (q (q (w 0x15cc2b884290842 0xbe3fb803d008a 0x16e38d82f31165 0x1fb2017c02f0fe9) (w 0x1fdc017804512be 0x102022c137005f 0x1fcc45e8263010a 0x13c440082f30083)) (q (w 0x228440040618fe6 0x10602082b705e6 0xf402287f300c2 0x2952022c7f7005e) (w 0x2d7c04c406182ea 0x4dc45e812b0036 0x1141b7802f008a 0x70c01e401b805e))) (q (q (w 0x7600e81a4805f 0x74c08e817b0356 0x22f43f9826305ee 0x6e00d85bf005e) (w 0x4740d080c70039 0x13aa00ec58902ae 0x34cc30583750c7e 0x27f411088d4808b)) (q (w 0x1440b7819280d3 0x13c40e1804e80db 0x98c02d406f89c2 0x10a440087f30fba) (w 0x70c2a0805d0ada 0xf63fa803d00de 0xf402dc4f30fd9 0x220456780c280bb)))) (q (q (q (w 0x206401d87151aba 0x4c01e81c30ace 0x26415887f28077 0x14c41a9814d056e) (w 0xec198847112ea 0x23c201dc03d00ba 0x5444c2878f06b6 0x34fc3378d310f8a)) (q (w 0x139427a86a90362 0xacc09989a6807b 0x1a2037c68500bb 0x1c62a08069835e) (w 0x1ce29e860b0ddd 0x162037c06f0ffd 0x16647584830656 0x15942c88b8d0479))) (q (q (w 0x1ffc0ff87f680eb 0x4cc2b1407b89e2 0x1c446a407f9102 0xc3c16282b900e6) (w 0x218427784e3198e 0x9c43c82b303fa 0x1bc3ff807b00fe 0x330446e81c680df)) (q (w 0x1c624284f10ffe 0x197c3ac80290e5d 0xa62ed85f5177e 0x218a039c62f036e) (w 0x2654649886100b2 0x1784060867c80b3 0x1c43ff80591002 0x1c4c014405989c2))))))) (q (q (q (q (q (q (w 0x19b438980728053 0x16402d880109c2 0x16603780710ffe 0x16402dc3970ff5) (w 0x176014805c80b3 0x12ac34281330539 0x176c32f822280df 0x1c4c01485fd0db6)) (q (w 0x41c26240718cda 0x1ce52882db0e32 0x144a02cc0590ffd 0x1ee38c82f10bca) (w 0x11f203fc7190521 0x187c3f940858482 0x10ec41e40938ce2 0x24e34280590126))) (q (q (w 0x25642084f1108d 0x16427e80930876 0x6dc02e40938d0a 0x20f427988090c5e) (w 0x19b434284e11082 0x174038803e80bb 0x1a1402c84e10832 0x20f201fc093094e)) (q (w 0x129c01f874f012a 0x173201fc0590126 0xfc3ff405985a6 0x15442aa8520807f) (w 0x1c60ab803480bb 0x1ffa049c4c90fed 0xd2201fc03f072e 0x1860ab827b00c2)))) (q (q (q (w 0x1b2c22883551309 0x115a04ac46d08e2 0x17403d409785e6 0x1fa03dc4a30a2e) (w 0x189a03fc51f00e6 0x28e48281f70862 0x29e0b680b10329 0x2ae2aa891100b9)) (q (w 0x1fea058c2730fe5 0x200205ac8030b92 0xe5c05a40c19a4e 0x2d605887ff007e) (w 0x8bc15b81eb0a61 0x30e10b87f70f42 0x176c061825f1001 0x2d402d82170fee))) (q (q (w 0xfe3ff803f0162 0x179c2568bd70169 0x75a01fc7ff007e 0x55c0bd812f04ce) (w 0x197c2cb405b8d22 0x12e2db85990096 0x1aa445085030d99 0x30e2e289fe816b)) (q (w 0xab2063c2c90311 0x156421a8bbd0b96 0x3463a78848819b 0x34e34381330819) (w 0xa345df40d58736 0x29bc17d802881b7 0x17d43ff87130a4a 0x37e184842e8053))))) (q (q (q (q (w 0xfc06987210fe5 0x3c63ff82b30736 0xacc2b3803f01a5 0x1c4c06040d38ffe) (w 0x200c3ff839b01a6 0x1fca069c56701e2 0x91406540f18e9e 0x37430482850c6a)) (q (w 0x30c2468d2d02d2 0x1fb41638c03060a 0x17142ed80290bea 0x14e409e87dd06ee) (w 0x1fe401387fd0d0e 0x3043ff8713007e 0x200c05880d30fee 0x164c1a983a68053))) (q (q (w 0x42c0ac85f9083e 0x159c06a40c186ee 0xa438482b3007e 0x31c40040c38ffe) (w 0xa401f87f90116 0x1ac3fb80c30162 0x21dc3ff40298fee 0xa63fb80290ff6)) (q (w 0x1ffc2b1869701a1 0x252c014803f0ff2 0x1fe43ff81e506ee 0x1fe426b89df007e) (w 0x1fea045c029007e 0x22e3ff808b043e 0x95437983570f05 0x135c05882c9121a)))) (q (q (q (w 0xfc3fc83770052 0x1ffc01387fd0b8a 0x152c441408b8116 0x31407d80c90163) (w 0x113c27d808b017a 0xfc3fc802909ae 0x22e3ff80270ffa 0xfc3fc889f0051)) (q (w 0x7442a288828187 0x2f43ff80270ffa 0x1fe4227846b0186 0x2c4014808b007e) (w 0x1ff43fc844f01f6 0xfc01487ff004e 0x1fd42da87fe8117 0x2c412f87fa8163))) (q (q (w 0x1d3c3f987f50bce 0xa426b87ff0116 0x1fda014c03f0ff2 0xec3fb403f80d6) (w 0x1d2c508403b8052 0x7bc52e408b86ee 0xdfc08489fd11aa 0xddc2e080f70d3a)) (q (w 0x72058c0290502 0xa4200ec17b025e 0xa82048c7190122 0xfa406f40bd82f6) (w 0x140c39440c39142 0x12c01140c59a7e 0x12e09082948047 0x1d2030c9ef00c1)))))) (q (q (q (q (q (w 0x128c03987a50a2e 0x18341898a5c80e7 0x5f42a780c480eb 0x1312062c2c1152a) (w 0x1fca063c725028a 0x763fc87fd003a 0x242017c02f0051 0x1fea048c39b00f6)) (q (w 0x24604880cb805e 0xa400981531005 0x344048880081a3 0x763fc801d0ffa) (w 0x2460c0850f06b1 0x30a068c1c30ff5 0x12e42cc40c381da 0x98c0d58c2b00b6))) (q (q (w 0x47409788bd02f6 0xe6c3fe84850fe6 0x291c400405b803a 0x16e00e805b0366) (w 0x4bc0bd80790045 0x16c40186130d12 0x7424281b31002 0x761cd80290ffa)) (q (w 0x19c3f681df04b9 0x8741a482f314aa 0x1c6c3fd88bd04c6 0x4c40188010042) (w 0x1fcc08e80290ff2 0x6640b280408047 0x274c2a083131662 0x200c4e587ed00ce)))) (q (q (q (w 0xa400e87f30026 0xf6431387388083 0x23c27085ed097e 0x6ec4508d250946) (w 0x2641a482d50fee 0x1fec03887250fda 0x200c00e859b0082 0x1b1408e80290026)) (q (w 0x98c45e81d30d26 0x8e3fc80230fe6 0x2942020c07f0fd9 0x166c065805b80e6) (w 0x1c63498801003a 0x1fec38c80d90081 0x1c400dc7f70036 0x8c3fc839b1002))) (q (q (w 0x15ac56c40418052 0x34cc2728b0511aa 0x31430a40718d52 0xfa4233830f139e) (w 0x1aa45a482c91142 0x1ce01480131006 0x1cc3fb8d7104ad 0x22845a483e900e2)) (q (w 0x67435482c900e7 0x200c00e80230082 0x8e01487f90026 0x18d452a861d028d) (w 0x17d4025823101b6 0x1c6c08e814d0242 0x68c05b8b808083 0x1b1c02f84e104b2))))) (q (q (q (q (w 0x15040a581750ae2 0x3c15b82f314aa 0x74c10e834901c6 0x98c34980610436) (w 0x116433b8041117a 0x8438d87fb0076 0x4c401839b1002 0x8c0df80290ff2)) (q (w 0x338a020c7f3023a 0x12e34980e3048e 0x57c0d6801f03f5 0x74c025800f0242) (w 0x10416988bd04c6 0x4c40187f3023a 0x8c0df80290ff2 0x166c02d80d0803f))) (q (q (w 0x200c00f801d0d26 0x6c3fc80290026 0xa400f87f90736 0x200435480f88037) (w 0x200c011801f0036 0x6e01487f90026 0x26c1bb80f70451 0x742e0801b0006)) (q (w 0x1824518401f8052 0x9ec33181690dee 0x1a3404580dd11ca 0x200c38788bd04c6) (w 0x742e0801b003e 0x2d200fc7f30052 0x1e6c0388d4b020a 0x1a74450819d0162)))) (q (q (q (w 0xc1bb80f706fe 0x8e16480290b82 0x32a44c88033075d 0x170400183771422) (w 0xebc33440418052 0xddc4e382550097 0x17e01485c10006 0x5466a804b0119)) (q (w 0xa42e0800306ee 0x56020805f013e 0x54073802d1631 0xcfc13883d90c32) (w 0x17041bb805f016e 0x56020867b0052 0x109427a8081074d 0x1e400a87f6805b))) (q (q (w 0xc9c03180231006 0x1a542b384bd0032 0xb2401684850736 0xddc001809b003e) (w 0xa400e85c10036 0xf6430487d6802b 0x3f429785531a5a 0x11c38681210182)) (q (w 0x200c00a87fb0033 0xc04d80790046 0xa400e85c10036 0xd2c49f4015803e) (w 0x4dc12640238d52 0x1704001809b002a 0xa400f801b003a 0x2c407f80b4805b)))))))) (q (q (q (q (q (q (w 0x170400180f70d3a 0x62020c2c90052 0x1fec020880300f2 0x7c00a824d005a) (w 0x170400d80030136 0x24200ac029003a 0x16242e585f50f5a 0xe6c01d8677015e)) (q (w 0x1fcc01087fb0033 0xb640b3401b9002 0x7e42fa86750396 0x1c6405785890b96) (w 0x32c00fc015003b 0x38200dc8010036 0xc4c598835311e2 0x19c4e9854103aa))) (q (q (w 0x172c33d88ed05ae 0xec35480af0b12 0x6c4e587ed0736 0x200c00a85c70ffa) (w 0x2772016c0290026 0x19ec49d808500ba 0x10622c84a3018e 0x58c51484910315)) (q (w 0x6541ec8169087e 0x8d45908945024e 0x98c3d682eb040a 0x1043fb8099028a) (w 0xe6c05785890b96 0x1a3c01480150b8e 0x1c943fe801b0d8a 0x1fca016c02d0ff6)))) (q (q (q (w 0x1ff400d802d02a6 0x6e01480131006 0x77c03380bb18bd 0x1fb433b80a106b2) (w 0xec2fa871b07ba 0x200c00d80450736 0xa400a87f90026 0xb640080210ff6)) (q (w 0x1bb43ee852f07e5 0x1a9c15b830f1066 0x19d428f8b5b0dc2 0x1fdc06c87ed0bea) (w 0xbc3fd871900b6 0x200c00d86930b36 0x1fcc00a80290026 0xb63fc8801005a))) (q (q (w 0xa42e3803d0e51 0x5942178964807b 0x1d42a08b3107c2 0x1aa400d8015007a) (w 0x1fe40098803005a 0x3ac15240418052 0xfa421782390622 0xb540ec80751142)) (q (w 0x1043fd80c70fda 0xb4354801b08ce 0xa43fc80131006 0x3a468c40418fe6) (w 0x138406e800f014a 0xa142c5809d08a6 0x92c0b488e902fe 0x654122873702a2))))) (q (q (q (q (w 0x814590816b032e 0xadc459834d128a 0x1aa41cd82930ed6 0x6c2e3869304c6) (w 0xa40098803002a 0x13a42a78984808b 0x1ca469f8a9509f6 0x5143928075008a)) (q (w 0x1fdc01d83030ff6 0x200c1cd87f30082 0x1fe400d80290026 0x1ca020c02d0d8a) (w 0x6c02082c9033a 0x4c401802d0d52 0x1fca00dc0290ff2 0x7c3fd802f0032))) (q (q (w 0xa7a00cc8010ff2 0x2e439685410262 0x53c0368129017e 0x171c00988030036) (w 0x7e3fc8029002a 0x7c3f68525009d 0x1fcc01087fb0076 0x1ff440087f90736)) (q (w 0xb1468640198032 0x1fe40098803041a 0x6400a801b0052 0x5cc3058b308033) (w 0x17bc3b181150192 0x310c36687330e6a 0xb4c02880530476 0x7141dd862d0d52)))) (q (q (q (w 0x6c0d7801900b2 0x171c3fc80131006 0x1daa00cc029002a 0x153418983110002) (w 0x64001809b144a 0x601480150b8e 0x64242839b0569 0x14402985268037)) (q (w 0x6bc0e2862d0476 0x200c354800103b6 0xc04d87f30036 0xa400a85c70032) (w 0x30c69240018ffa 0x159c024401b849e 0x171c001809b0002 0x7e00c8029002a))) (q (q (w 0x1fec38680cd0835 0x1ff4242839b003e 0x8dc3ad401f8032 0x6c0ed83050c5a) (w 0x7c40186a9049e 0x419382c9030e 0xc04d86950ffa 0xa400a85c70032)) (q (w 0xe3401e876e8003 0x6e01485c70006 0x20c02a80a711a9 0xa42e3837f04b6) (w 0x3dc1bf879b0036 0xa42e380030d3a 0x1f5432e401b86ee 0xa4001842f06a2)))))) (q (q (q (q (q (w 0x7e3b8879106ee 0x26143e283fd002d 0x34fc01987270cde 0xa42e380030e52) (w 0xddc38e401786ee 0x83c3a286f6805b 0xb40b4868d0f6a 0x1c3c18e808b01ba)) (q (w 0xa400a85c70032 0x15412d402f8002 0xdfc00d81c50046 0x171c001869d01ee) (w 0xcca00dc3770052 0xe82011c20703de 0xcc3e786cf0c22 0x5c00f87710796))) (q (q (w 0x6c1bb80290b8e 0xeec324811a802f 0x1fcc1648023002e 0xddc00d8803005e) (w 0x64001809b0002 0x601480150b8e 0x124a00ac00910c5 0x24c450401789ea)) (q (w 0x50c12489168033 0x6e254800d00ca 0xc3c00d85430fb9 0x43fa88d30032) (w 0x6e01480131006 0x1c940a280770315 0x6400d87f3003f 0x234c01480131006)))) (q (q (q (w 0x43fa84450952 0x1fcc00f87ec8033 0x111400c82c905aa 0x6600087f50952) (w 0x6e13f800100d5 0x4c40180190ff6 0x1fca00cc0290ff2 0xa400988031a1a)) (q (w 0x12fc00583d8803f 0x1c642f2851f12b2 0x1fb4163801e8017 0x1fcc102819b0016) (w 0x1fd401084a90e7a 0x200a005c8010002 0x1fec0148013198e 0x7e3fc80190016))) (q (q (w 0x43f68c5d007d 0xa400988030a82 0x1fd400f87f3012e 0x2c3fd88010002) (w 0x1fca00fc7f90032 0x2c065402388ae 0x200400f82b70046 0x1fe400087f50032)) (q (w 0x1fec00381028017 0xa424280010fea 0x3405e80078016 0x6600580010fea) (w 0x7e401806b0011 0x6600080290032 0x135c001844f0745 0x1ff40008539007e))))) (q (q (q (w 0xa400580070032 0x1e0148001003e 0x402005c4d70135 0x34541f484e90a9e) (w 0xc3c69288a1110e 0x1fd446987f70592 0xa400988030002 0x1cf42ee80a28033)) (q (w 0x1fcc00c8801003a 0x43fa8039088a 0x1fec0148013000e 0x6403581028033) (w 0x1fec00087f50052 0x4c401801b0033 0x1fca00dc0290ff2 0x409f801d8386))) (q (w 0x1fe400988030032 0x6e00d88010052 0x170c6b68cad006d 0xc22785390d52) (w 0x243fb8803015a 0x400d800b00d6 0x600c8029000e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(2,4362502177),(4,17114497145),(6,15638011944),(8,257515709381282297887949234194),(9,17114521721),(10,116556689252436),(11,1837537373954220110),(14,12885942369),(16,15101075580),(18,106114013380660),(19,2040039),(22,633902376145346312359803166758),(24,972895731307413637),(26,123708011643037),(33,572010484829167648),(38,123703179010133),(43,69827377766485),(52,314467903286734919235539517487),(53,1744968),(55,136904298913832),(60,12818817145),(61,139103322169557),(62,436900846740611104),(67,12616892456),(68,16980582452),(73,116558702551133),(74,309521885453427073331346374676),(80,121504558489629),(84,1842040971433844782),(85,1013432526336352469),(89,135252883456052),(103,16980295892),(104,15033425985),(107,117107988668468),(119,314469716712357828226470756396),(120,2039872),(122,117110941655092),(123,572025879065714767),(142,12953460776),(144,1908776),(146,609136623999642763803825045544),(170,117662039375993),(174,11073388584),(184,18112841068213528822707608410265026566),(186,11745419304),(188,11208286248),(194,1035923583015108649),(210,8560118009300832780328),(212,8560118003803140194344),(220,12415565864),(225,8523620417),(231,12819341489),(274,1121531562246709432),(287,1466420),(289,81922609283100),(301,2109608310471246862759391677431824),(304,69824827531329),(305,1581247),(306,170158465513742811478793081653307252244512),(308,572013784169373769),(310,101165002293288),(311,1107989974287040564),(312,9002997515050206601364),(314,77379960255384546129690686),(317,104465954029718),(329,37783433251350104408178732),(337,544992185599828009),(345,16712015912),(349,9408852909568585605265),(367,562985690569449504),(374,117108525670452),(379,126457259958377),(390,118206560108584),(415,972894631258988692),(417,104465953792135),(444,563017027993190445),(447,4686036001855420047430),(455,2007092),(459,16711950551),(491,1013428127350202515),(497,68727664648261),(502,140200685781044),(506,139100905914420),(508,1013428127350202503),(581,85768417280087),(611,1153060607123234868),(613,117107988676660),(619,8322211925),(689,17114800312),(723,959367887646138420),(740,69825498677313),(747,67625804152854),(775,15053106160834894725164),(778,38388006922695450907066412),(785,572025878663045185),(821,106115557081140),(846,572013783632502857),(850,3837386676580475330592),(874,139101174472756),(881,16980123825),(882,1892404),(904,16711614590),(932,9076811514592278274198),(935,2040001),(956,12953526324),(1042,571992889958408224),(1046,126451958226985),(1052,563003284903239712),(1091,69827377741886),(1093,68725181653069),(1104,69827377725500),(1114,562985690300915729),(1117,35738288988177),(1128,140754468700348),(1130,3320765255823988736044),(1170,69823350833184),(1175,16711622708),(1186,109960826789897),(1224,68725651431484),(1246,69823350931488),(1262,9076811516241478590614),(1267,4058752127208035762198),(1268,562996688168656916),(1288,463922444504735766),(1293,1148524020201046182),(1297,140754468946108),(1315,69827377684545),(1326,69827377872958),(1350,8301940153461960220805),(1371,14429642884),(1388,572025876515348512),(1463,135805256892580),(1480,139104933036216),(1486,9445602261634188107837),(1620,463918595878494230),(1622,563017029335531597),(1682,69827377856572),(1689,572024229798355023),(1720,68725584339004),(1728,1148522370530853014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x9b2001c7490155 0x40dc830d0996 0x345b78124800f 0x6e411f815d06c2) (w 0x1fb2005c001010e 0x1b5426388d10142 0x200c0e187f30e36 0xd22006c0010026)) (q (w 0x1c6c37186d50ef2 0x200200cc00104c6 0x1ec3fd400d801a 0x360aa8801001a) (w 0x1ffa00dc0d70061 0x5e4265400d801a 0x340008088803f 0x400d400d9002))) (q (q (w 0x128c00189dc8037 0x132c0bc800a8007 0x40dc826d0fea 0x1e400f827a8017) (w 0x400681b904da 0x10240b886cc803f 0x279c2eb86451322 0x28441bb8ca90056)) (q (w 0x1ff417b82b70996 0x6e4043826d01ba 0xe6c006801f0dca 0x400387f90016) (w 0x200c00e87fa800f 0x43fc80130ef2 0x1e455b826e8017 0x8fc349800b0b4e)))) (q (q (q (w 0x2e00087f9001a 0x6c3498ab70005 0xe3fc800b0946 0x2e3f684f90915) (w 0xfec41c82df04c9 0x9c43f983d9000a 0xe3c07a82ed067e 0x1ff41bb85c7001a)) (q (w 0x403586e5000e 0x1ac1cd84bd0016 0x3400184850ff6 0xdfc56c88d48017) (w 0xddc35280f70d3a 0x5a4386802c8027 0xb7c00988031b02 0x1e42e3823f000a))) (q (q (w 0x9a42d5401b8002 0xfb4012880302d2 0xddc2e3801b0fe6 0x6e00086e50ffa) (w 0x4c4a282bb1005 0x141a982df0752 0xbb428c87f30902 0xddc2e3839b01ea)) (q (w 0x140412d40138002 0x1fcc16788b50d9e 0x200a00ec7ed0b8e 0x743bc8a1b0a9a) (w 0x11542d581690026 0x14bc204844d0c8a 0x284465489e70bae 0x1ff41bb801b01ba))))) (q (q (q (q (w 0x2c2b3806b0b8e 0x119c1c786e5047e 0x40018007001a 0x6a40e783428007) (w 0x40bc81b9034a 0xe00187fe800f 0x5c15e80690151 0x17244de84f509ca)) (q (w 0x200c3548d330a82 0x158c013800d0ffa 0x40028003125e 0x1fea005c00301e2) (w 0xc4978687044a 0x1de2001c0010016 0x411f400b8002 0x4e000866a801b))) (q (q (w 0x90a00bc00107e9 0x4372401b8002 0x7e000892e803b 0x2ca011c00102b9) (w 0x400840258002 0x1600080048023 0x21a013c0010371 0x413640298002)) (q (w 0x6000830c8057 0x2a46928d7101dd 0x2a34007402d8c1e 0x2542298010801f) (w 0x13ec65683e31116 0x221c1bc860b005a 0x217a008c6a914ba 0x1bc3fd4015802a)))) (q (q (q (w 0x1ffc0048802805b 0xbe00187f68013 0x1fe434981210249 0x5c0ba802f09ae) (w 0x9c011800d1002 0x228400440178052 0xc601482b70006 0x158c01685c91005)) (q (w 0x400d84ff0062 0x5c01780270056 0x1fec02180088003 0x1fe40018695009a) (w 0x1c4f4801a805b 0x113c01687ff0566 0x8c01780010ff2 0x9c01580b70052))) (q (q (w 0x692000c017000a 0x9c08e801302ea 0xa401181210fe6 0xc00440018002) (w 0x9d2009c0d1000f 0x1f74511844b0d4e 0x26f445d8205056e 0x1c64002830f124a)) (q (w 0x4c40080010bea 0x744164013800e 0xfe400740178002 0xf6c3fa87dd07ae) (w 0x185400888bb040a 0x1fb43fe830f124a 0x1aa416f8293059e 0xbc00e882515b2)))))) (q (q (q (w 0x40688017000a 0x1ffc00980030012 0x7c3498b908013 0x200c31187fa801f) (w 0x2400f802f0ac6 0xe5c004800f1002 0x1f43fb40098012 0x1400187fb0a76)) (q (w 0x2002002c0090ff2 0x3e0048003019e 0x1fe40018a470029 0x1343ff40118012) (w 0x243fc800f0022 0x9843fc4005800a 0x1c4400187f70012 0x1ffa002c005003e))) (q (q (w 0x400e87fd0546 0x6402b88008013 0xbc00287f30ff6 0x6145ce88a0801f) (w 0x1c9413e80e50126 0x2c0108025006a 0xc00787f304c6 0x14000801d001a)) (q (w 0xba000c7f90d26 0x400340038012 0x143f940018006 0x10e9e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h91 h114 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3938 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1171 85),(R u37 Z1961 37),(R u114 Z2796 114)⟩,⟨⟨Z354,Z4167,Z354,Z354⟩,(R u91 Z1391 91),Z2168,(R u121 Z3026 121)⟩,⟨Z684,Z1551,Z2349,Z3291⟩,⟨(R u91 Z980 91),(R Z1788 u33 33),Z2486,Z3604⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1218 120),Z2016,Z2850⟩,⟨(R u1 Z414 1),(R u21 Z1462 21),Z2222,Z3102⟩,⟨(R u15 Z736 15),(R u91 Z1592 91),Z2372,(R u120 Z3308 120)⟩,⟨Z1029,Z1822,Z2606,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),Z2052,(R u57 Z2924 57)⟩,⟨Z477,Z1507,(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨Z817,Z1646,(R u15 Z2392 15),Z3385⟩,⟨(R u21 Z1077 21),Z1866,Z2655,Z3794⟩⟩,⟨⟨⟨Z180,Z4122,Z180,Z180⟩,Z1328,(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨(R u15 Z530 15),Z1530,Z2329,Z3208⟩,⟨(R u114 Z927 114),(R u114 Z1752 114),(R Z2431 u79 79),Z3501⟩,⟨(R u21 Z1130 21),(R u37 Z1908 37),(R u114 Z2687 114),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1188,(R u37 Z1972 37),Z2806⟩,⟨(R Z375 u136 136),(R u91 Z1422 91),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨Z718,Z1557,Z2356,(R u120 Z3295 120)⟩,⟨Z990,Z1799,(R u121 (R u114 Z2516 114) 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,Z2029,(R u120 Z2887 120)⟩,⟨(R u65 Z440 65),(R u85 Z1478 85),Z2254,(R u57 Z3106 57)⟩,⟨(R (R u15 Z748 15) u143 143),Z1608,Z2377,Z3318⟩,⟨Z1039,(R (R Z1842 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨(R Z481 u12 12),Z1513,(R u37 Z2290 37),Z3178⟩,⟨(R (R Z824 u76 76) u79 79),Z1654,Z2399,Z3445⟩,⟨(R u21 Z1085 21),Z1870,(R (R Z2670 u50 50) u56 56),Z3820⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4130,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1337,Z2135,(R u121 Z2944 121)⟩,⟨Z618,Z1537,Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z936,Z1756,Z2437,Z3519⟩,⟨(R u21 Z1140 21),(R u37 Z1913 37),(R u120 Z2691 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3952,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1196,(R u101 Z1986 101),(R (R Z2830 u53 53) u56 56)⟩,⟨Z395,(R u91 Z1429 91),Z2201,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z723,(R u15 Z1569 15),Z2362,Z3300⟩,⟨(R (R Z1011 u28 28) u148 148),Z1811,(R u114 Z2589 114),Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1226 120),Z2042,(R u120 Z2899 120)⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2261,(R u57 Z3118 57)⟩,⟨(R u15 Z781 15),(R (R Z1627 u28 28) u160 160),Z2383,Z3323⟩,⟨(R u21 Z1046 21),Z1846,Z2636,Z3745⟩⟩,⟨⟨⟨Z151,Z4107,Z151,Z151⟩,Z1305,(R u57 Z2070 57),(R u121 Z2932 121)⟩,⟨Z502,Z1517,(R u101 Z2307 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z897,Z1658,Z2409,Z3488⟩,⟨(R u85 Z1106 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2677 114),Z3854⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,(R u91 Z1369 91),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨Z651,Z1541,Z2341,Z3246⟩,⟨(R (R Z957 u17 17) u27 27),Z1765,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R Z1154 u151 151),(R u101 Z1934 101),(R (R (R Z2774 u50 50) u53 53) u56 56),(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1213,(R u101 Z1998 101),(R u120 Z2840 120)⟩,⟨Z404,(R u21 Z1449 21),Z2218,Z3097⟩,⟨(R u15 Z730 15),Z1583,Z2368,(R u120 Z3304 120)⟩,⟨Z1016,(R Z1817 u97 97),(R u114 Z2593 114),Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R u120 Z2047 120),(R u120 Z2909 120)⟩,⟨Z465,Z1501,(R Z2272 u76 76),(R u121 Z3137 121)⟩,⟨Z791,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2388,Z3351⟩,⟨(R u85 Z1062 85),Z1854,Z2644,Z3765⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4114,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1313 u58 58) u154 154),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨(R Z506 u76 76),Z1521,(R u101 Z2316 101),Z3204⟩,⟨(R u114 Z922 114),(R (R Z1735 u33 33) u50 50),Z2416,Z3495⟩,⟨(R u85 Z1111 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2683,Z3871⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4152,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u91 Z1376 91),Z2164,(R u121 Z2979 121)⟩,⟨Z674,Z1545,Z2345,Z3260⟩,⟨(R u91 Z970 91),Z1774,Z2482,Z3560⟩,⟨(R u85 Z1166 85),Z1957,(R u120 (R u114 Z2792 114) 120),(R (R Z3930 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3939 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1180,(R u37 Z1969 37),(R u114 Z2797 114)⟩,⟨Z359,(R u91 Z1392 91),Z2169,(R u121 Z3027 121)⟩,⟨Z689,Z1552,Z2351,(R u120 Z3292 120)⟩,⟨(R u91 Z982 91),Z1796,Z2487,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,Z2020,Z2851⟩,⟨(R u1 Z420 1),(R u21 Z1467 21),Z2250,Z3103⟩,⟨(R u15 Z741 15),(R u91 Z1597 91),Z2373,Z3309⟩,⟨Z1036,Z1824,Z2610,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1271 121),(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨Z478,Z1510,(R u37 Z2284 37),(R Z3155 u117 117)⟩,⟨Z818,Z1649,Z2394,Z3388⟩,⟨(R u21 Z1078 21),Z1867,Z2656,Z3810⟩⟩,⟨⟨⟨Z183,Z4123,Z183,Z183⟩,Z1331,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨(R u91 Z554 91),Z1532,Z2330,Z3209⟩,⟨(R u114 Z928 114),Z1753,(R Z2433 u79 79),Z3505⟩,⟨(R u21 Z1131 21),(R u37 Z1910 37),(R u114 Z2688 114),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3949,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1190,(R u37 Z1974 37),Z2823⟩,⟨(R Z376 u136 136),(R u91 Z1424 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨Z719,(R u15 Z1561 15),Z2358,Z3296⟩,⟨Z992,Z1800,(R u114 Z2579 114),Z3635⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,(R u120 Z1223 120),(R Z2032 u56 56),(R u120 Z2888 120)⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),Z2255,(R u57 Z3111 57)⟩,⟨Z777,Z1609,Z2379,Z3319⟩,⟨Z1040,(R (R Z1843 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3694⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1293,(R u120 Z2057 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z491,Z1514,(R u37 Z2296 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z825 u76 76) u79 79),Z1655,(R u15 Z2400 15),Z3449⟩,⟨(R Z1102 u150 150),(R u37 Z1873 37),(R u120 (R u114 Z2674 114) 120),Z3823⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4131,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1338,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨(R u15 Z621 15),Z1538,Z2336,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z942,(R u114 Z1757 114),Z2439,Z3521⟩,⟨(R u21 Z1141 21),(R u37 Z1914 37),(R u120 Z2692 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1199,(R u101 Z1987 101),(R u120 Z2837 120)⟩,⟨Z400,Z1431,Z2205,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u15 Z725 15),(R u15 Z1573 15),Z2365,(R u120 Z3301 120)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1813 u97 97),(R u114 Z2590 114),Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4043,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u120 Z1227 120),(R u120 Z2043 120),(R u120 Z2906 120)⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),Z2263,(R u57 Z3124 57)⟩,⟨(R u15 Z785 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2385,Z3325⟩,⟨(R u21 Z1050 21),Z1848,Z2639,Z3746⟩⟩,⟨⟨⟨Z157,Z4111,Z157,Z157⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u121 Z2933 121)⟩,⟨Z503,Z1518,(R u101 Z2310 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z906 u17 17) u50 50),Z1712,Z2411,Z3489⟩,⟨(R u85 Z1107 85),(R u101 Z1889 101),(R u120 Z2678 120),Z3866⟩⟩,⟨⟨⟨Z291,Z4139,Z291,Z291⟩,(R u91 Z1372 91),Z2144,(R u121 Z2976 121)⟩,⟨Z654,Z1542,Z2342,Z3257⟩,⟨(R (R Z962 u17 17) u27 27),Z1770,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u85 Z1156 85),(R u101 Z1936 101),(R (R (R Z2776 u50 50) u53 53) u56 56),(R (R Z3925 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1215 120),(R u101 Z2000 101),(R u120 Z2841 120)⟩,⟨Z405,(R u21 Z1455 21),Z2219,Z3099⟩,⟨(R u15 Z731 15),(R u91 Z1584 91),Z2369,(R u120 Z3305 120)⟩,⟨Z1017,Z1818,Z2594,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4067,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1245 57),Z2048,(R u120 Z2910 120)⟩,⟨Z466,Z1503,(R Z2273 u76 76),(R u121 Z3138 121)⟩,⟨Z793,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2389 15),Z3352⟩,⟨(R u85 Z1066 85),Z1855,Z2645,Z3769⟩⟩,⟨⟨⟨Z173,Z4115,Z173,Z173⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨(R Z507 u76 76),Z1524,(R u101 Z2320 101),Z3205⟩,⟨Z923,(R (R Z1737 u33 33) u50 50),Z2420,Z3496⟩,⟨(R u85 Z1112 85),Z1905,(R u120 (R u114 Z2684 114) 120),Z3872⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4153,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u91 Z1388 91),Z2165,(R u121 (R u114 Z2980 114) 121)⟩,⟨Z677,Z1546,Z2346,Z3261⟩,⟨(R u91 Z971 91),Z1775,Z2483,Z3598⟩,⟨(R u85 Z1167 85),Z1958,(R u120 Z2793 120),(R (R Z3931 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3943,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R u37 Z1970 37),(R u114 Z2798 114)⟩,⟨Z364,(R u91 Z1393 91),Z2170,(R u121 Z3028 121)⟩,⟨Z690,Z1553,Z2353,Z3293⟩,⟨(R Z985 u81 81),Z1797,Z2488,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,Z2022,Z2852⟩,⟨(R Z429 u137 137),(R Z1470 u157 157),Z2251,Z3104⟩,⟨(R u15 Z743 15),(R Z1603 u79 79),Z2374,(R u120 Z3310 120)⟩,⟨Z1037,Z1831,Z2613,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨Z479,Z1511,(R u37 Z2285 37),Z3158⟩,⟨Z819,Z1650,(R u15 Z2395 15),Z3412⟩,⟨(R u21 Z1080 21),Z1868,Z2657,Z3816⟩⟩,⟨⟨⟨Z186,Z4124,Z186,Z186⟩,Z1335,(R Z2112 u97 97),(R u121 Z2942 121)⟩,⟨(R u91 Z558 91),Z1533,Z2332,Z3210⟩,⟨(R u114 Z929 114),(R u114 Z1754 114),(R Z2434 u79 79),Z3506⟩,⟨(R u21 Z1132 21),(R u37 Z1911 37),(R u114 Z2689 114),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,(R Z1983 u167 167),Z2824⟩,⟨(R Z377 u136 136),(R u91 Z1425 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z720,Z1562,Z2359,(R u120 Z3298 120)⟩,⟨Z1001,Z1801,(R u114 Z2586 114),Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4035,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1224 120),(R Z2034 u56 56),(R u120 Z2894 120)⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),Z2257,(R u57 Z3112 57)⟩,⟨(R u15 Z779 15),Z1614,Z2380,Z3321⟩,⟨Z1041,(R (R Z1844 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1294,Z2064,(R u121 Z2930 121)⟩,⟨Z492,Z1515,(R Z2299 u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z883,Z1656,(R u15 Z2401 15),Z3471⟩,⟨(R u85 Z1103 85),(R u37 Z1875 37),(R u114 Z2675 114),Z3824⟩⟩,⟨⟨⟨Z284,Z4132,Z284,Z284⟩,Z1339,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨(R u15 Z634 15),Z1539,Z2339,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z943,(R u114 Z1758 114),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u21 Z1142 21),(R u101 Z1932 101),Z2753,(R (R Z3918 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1205 u56 56),(R u101 Z1995 101),(R u120 Z2838 120)⟩,⟨Z401,Z1438,Z2213,Z3052⟩,⟨(R u15 Z727 15),(R Z1575 u27 27),Z2366,Z3302⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1814 u97 97),(R u114 Z2591 114),Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1228 120),(R u120 Z2045 120),(R u120 Z2907 120)⟩,⟨Z455,Z1496,Z2266,(R Z3129 u53 53)⟩,⟨(R u15 Z786 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2386 15),Z3327⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1851,Z2641,Z3749⟩⟩,⟨⟨⟨Z160,Z4112,Z160,Z160⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨Z504,Z1519,(R u101 Z2311 101),Z3194⟩,⟨(R (R Z908 u17 17) u50 50),Z1723,Z2413,Z3491⟩,⟨(R u85 Z1108 85),(R u101 Z1891 101),(R u120 Z2679 120),Z3868⟩⟩,⟨⟨⟨Z293,Z4140,Z293,Z293⟩,(R u91 Z1373 91),Z2147,(R u121 (R u114 Z2977 114) 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1543,Z2343,Z3258⟩,⟨(R u91 Z967 91),Z1771,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩,⟨(R u85 Z1157 85),(R u101 Z1937 101),(R u120 (R u114 Z2790 114) 120),(R (R Z3928 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4019,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1216,Z2009,(R u120 Z2842 120)⟩,⟨Z406,(R u21 Z1456 21),Z2220,Z3100⟩,⟨(R u15 Z734 15),(R u91 Z1586 91),Z2370,Z3306⟩,⟨Z1023,Z1819,Z2600,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4068,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1256 u17 17) u27 27),(R u120 Z2049 120),(R u120 Z2911 120)⟩,⟨Z469,Z1504,(R Z2274 u76 76),(R u121 Z3143 121)⟩,⟨Z797,Z1634,Z2390,Z3359⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1859,Z2646,Z3773⟩⟩,⟨⟨⟨Z177,Z4117,Z177,Z177⟩,Z1325,(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨Z512,Z1527,(R u101 Z2322 101),Z3206⟩,⟨(R u114 Z924 114),Z1749,Z2425,Z3498⟩,⟨Z1128,(R u37 Z1906 37),(R u120 (R u114 Z2685 114) 120),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z336,Z4165,Z336,Z336⟩,(R u91 Z1389 91),Z2166,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z678,Z1547,Z2347,Z3262⟩,⟨Z972,Z1782,Z2484,Z3601⟩,⟨(R u85 Z1168 85),(R u37 Z1959 37),(R u120 Z2794 120),(R (R Z3933 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3944,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1187,(R u37 Z1971 37),Z2799⟩,⟨Z370,(R u91 Z1421 91),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z709,(R u15 Z1556 15),Z2354,Z3294⟩,⟨Z989,Z1798,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1221 120),Z2026,(R Z2858 u117 117)⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),Z2252,Z3105⟩,⟨(R (R u15 Z745 15) u143 143),Z1606,Z2375,Z3317⟩,⟨Z1038,(R (R Z1839 u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4077,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2055,(R u57 Z2927 57)⟩,⟨(R Z480 u12 12),Z1512,(R u37 Z2287 37),Z3168⟩,⟨Z823,Z1653,(R u15 Z2398 15),Z3417⟩,⟨(R u21 Z1083 21),Z1869,Z2667,Z3817⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4126,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1336,Z2117,(R u121 Z2943 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1536,Z2333,Z3211⟩,⟨(R Z930 u81 81),(R u114 Z1755 114),Z2435,Z3517⟩,⟨(R u21 Z1133 21),(R u37 Z1912 37),(R u120 Z2690 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3951,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1194,(R u101 Z1985 101),(R (R Z2829 u53 53) u56 56)⟩,⟨(R Z379 u136 136),(R u91 Z1427 91),Z2198,(R u121 Z3039 121)⟩,⟨Z721,(R u15 Z1563 15),Z2361,(R u120 Z3299 120)⟩,⟨(R (R Z1010 u28 28) u148 148),Z1808,(R u114 Z2588 114),Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4038,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1225,(R Z2035 u56 56),(R u120 Z2896 120)⟩,⟨(R u65 Z446 65),(R u85 Z1488 85),Z2260,(R u57 Z3117 57)⟩,⟨(R u15 Z780 15),Z1620,Z2382,Z3322⟩,⟨(R u21 Z1044 21),Z1845,Z2630,Z3742⟩⟩,⟨⟨⟨Z147,Z4105,Z147,Z147⟩,Z1296,(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨Z495,Z1516,(R u101 Z2304 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z894,Z1657,(R u15 Z2402 15),Z3475⟩,⟨(R u85 Z1104 85),(R u37 Z1879 37),(R u114 Z2676 114),Z3825⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,Z1340,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R Z643 u5 5),Z1540,Z2340,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z946,(R Z1760 u97 97),(R (R Z2457 u44 44) u176 176),Z3524⟩,⟨(R u21 Z1144 21),(R u101 Z1933 101),Z2773,(R (R Z3922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1206 u56 56),(R u101 Z1996 101),(R u120 Z2839 120)⟩,⟨Z403,(R Z1446 u76 76),Z2217,Z3091⟩,⟨(R u15 Z729 15),(R u91 Z1580 91),Z2367,Z3303⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1815 u97 97),(R u114 Z2592 114),Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2046,(R u120 Z2908 120)⟩,⟨Z459,Z1500,(R Z2271 u76 76),(R u121 Z3132 121)⟩,⟨(R u15 Z787 15),(R (R Z1630 u64 64) u160 160),Z2387,Z3328⟩,⟨(R u85 Z1060 85),Z1853,Z2642,Z3756⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4113,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨Z505,Z1520,(R u101 Z2313 101),Z3198⟩,⟨Z920,Z1727,Z2414,Z3493⟩,⟨(R u85 Z1109 85),(R u101 Z1895 101),(R u120 Z2680 120),Z3870⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4151,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u91 Z1375 91),Z2154,(R u121 Z2978 121)⟩,⟨Z671,Z1544,Z2344,Z3259⟩,⟨Z969,Z1773,Z2466,Z3547⟩,⟨(R u85 Z1159 85),(R u101 Z1939 101),(R u120 (R u114 Z2791 114) 120),(R (R Z3929 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1217 120),Z2011,Z2849⟩,⟨(R u1 Z408 1),(R u21 Z1458 21),Z2221,Z3101⟩,⟨(R u15 Z735 15),Z1588,Z2371,(R u120 Z3307 120)⟩,⟨Z1026,Z1821,Z2604,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u120 Z2051 120),(R u57 Z2923 57)⟩,⟨Z476,Z1506,Z2276,(R u121 Z3144 121)⟩,⟨(R Z803 u12 12),Z1640,(R u15 Z2391 15),Z3375⟩,⟨Z1076,Z1865,Z2647,Z3774⟩⟩,⟨⟨⟨Z179,Z4121,Z179,Z179⟩,Z1326,(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨(R u15 Z525 15),Z1529,Z2325,Z3207⟩,⟨(R u114 Z925 114),(R u114 Z1750 114),(R Z2430 u79 79),Z3500⟩,⟨Z1129,(R u37 Z1907 37),(R u120 (R u114 Z2686 114) 120),Z3896⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4166,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u91 Z1390 91),Z2167,(R u121 Z2982 121)⟩,⟨Z683,Z1549,Z2348,Z3263⟩,⟨(R u91 Z979 91),Z1785,Z2485,Z3602⟩,⟨(R u85 Z1170 85),(R u37 Z1960 37),(R u120 Z2795 120),(R (R Z3937 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
